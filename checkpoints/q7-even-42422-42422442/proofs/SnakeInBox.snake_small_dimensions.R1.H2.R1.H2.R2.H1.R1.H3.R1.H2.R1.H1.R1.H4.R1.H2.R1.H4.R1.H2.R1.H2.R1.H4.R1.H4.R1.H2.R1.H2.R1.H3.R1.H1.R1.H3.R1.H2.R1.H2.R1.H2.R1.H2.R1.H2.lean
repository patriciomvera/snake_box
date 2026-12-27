import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s26590 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195253) (lf 155653) (lf 155653)) (node (lf 11142328842320922066958) (lf 1008923970718318608) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322920488879407054862) (lf 1130537658029604902) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298226494919463764140) (lf 15839199340) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812293645844612) (lf 900827139132686376) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106115288719529) (lf 9150404810258172526636) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061571270) (lf 792716006916276232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905775538391)) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 12282159239) (lf 12282159239)) (node (lf 21475369022) (lf 963875879145439284) (lf 21475369022) (lf 21475369022)) (node (lf 1040479) (lf 107761535320076) (lf 1040479) (lf 1040479)) (lf 115457101795695841518534718)) (node (node (lf 8486285992611741450374) (lf 1144050653250650179) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614661) (lf 9298276015816687157320) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 114359276273686) (lf 7986864231) (lf 7986864231)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 106114751783085) (lf 900812289283096616) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432137) (lf 2056376) (lf 14027432137) (lf 14027432137)) (node (lf 16040927441) (lf 8707800060372300988486) (lf 16040927441) (lf 16040927441))) (node (node (lf 42334217707533) (lf 918828887084204067) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 14564384969) (lf 12349145096) (lf 14564384969) (lf 14564384969)) (lf 9372063017957968363702)) (node (node (lf 156136825651212) (lf 1135012667535679552) (lf 156136825651212) (lf 156136825651212)) (node (lf 1728707) (lf 1135024762163740724) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 7305649321597894688782) (lf 15101305049) (lf 15101305049)) (lf 3547567)) (node (node (lf 97318121808009) (lf 918828887084204048) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668971721) (lf 9372081014206750490710) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 8781532974780047196196) (lf 1908841) (lf 1908841)) (lf 3375433))) (node (node (node (lf 13221601413) (lf 3489947664) (lf 13221601413) (lf 13221601413)) (node (lf 16308953267) (lf 9371846801737359360040) (lf 16308953267) (lf 16308953267)) (node (lf 16443449541) (lf 1130538759688732742) (lf 16443449541) (lf 16443449541)) (node (lf 16443662515) (lf 134154915053656) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 107214061076526) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 1135002771930906670) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 127552476479496) (lf 680011) (lf 680011)) (lf 136905775456441)) (node (node (lf 1351717) (lf 1144024269602144328) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8265060179407863906358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 828752501322055700) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 3154468875) (lf 100059182432272) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921925) (lf 1130531058946473992) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016041) (lf 114360350015526) (lf 16712016041) (lf 16712016041)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 123151745310736) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 8264925065921484406828) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 1130538762775740532) (lf 65426781003799) (lf 65426781003799)) (lf 139104933028069)) (node (node (lf 12013723795) (lf 112163272884276) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 9150548926545760272430) (lf 8523341871) (lf 8523341871)) (node (lf 794717) (lf 7305649320498383061004) (lf 794717) (lf 794717)) (lf 2056435)) (node (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 9150548936441364922432) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 7674737328758622568468) (lf 15906709733) (lf 15906709733)) (lf 3457327)) (node (node (lf 130304007577771) (lf 900825483422728208) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301325) (lf 16845471756) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429720636300764741676) (lf 1062968271127281752) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 131403519221931) (lf 1117015860944044048) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436448841) (lf 138001998282822) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 7969885260326791331908) (lf 8523735087) (lf 8523735087))) (node (node (lf 5033271307) (lf 1008913530189774888) (lf 5033271307) (lf 5033271307)) (node (lf 105565532897448) (lf 9150449846254446313516) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798002144061472918) (lf 90169080578056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204444672183)) (node (node (lf 1543675913) (lf 900825483422752832) (lf 1543675913) (lf 1543675913)) (node (lf 12953559225) (lf 963880277192015924) (lf 12953559225) (lf 12953559225)) (node (lf 17114587351) (lf 9076689873965052117004) (lf 17114587351) (lf 17114587351)) (lf 1148555359906676926)) (node (node (lf 22542605918217) (lf 1144052856904466556) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 9150548943038434689100) (lf 119311039013063) (lf 119311039013063)) (node (lf 6912794663) (lf 130851950936086) (lf 6912794663) (lf 6912794663)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 12953460911) (lf 1116985074618105896) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 1130531062973005892) (lf 1728595) (lf 1728595)) (node (lf 15906709681) (lf 129755660517446) (lf 15906709681) (lf 15906709681))) (node (node (lf 112711552835723) (lf 963864889196724268) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 136903762043081) (lf 8560172030501967134728) (lf 136903762043081) (lf 136903762043081)) (lf 9372058511608756486326)) (node (node (lf 1826959) (lf 918844286085726280) (lf 1826959) (lf 1826959)) (node (lf 97926681079912863791333380) (lf 1144037459110920244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 792724803412082702) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 101716705222793) (lf 1135001672419213328) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 9372081032898448162936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 114360215797796) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457357))) (node (node (node (lf 1105927) (lf 105564055535632) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 9371864816135868874792) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832672917) (lf 16846028880) (lf 14832672917) (lf 14832672917)) (lf 9224480056519836713138)) (node (node (lf 44531361898509) (lf 900827139535339566) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107757) (lf 8264961095818015064110) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 792711609138135052) (lf 1810635) (lf 1810635)) (lf 136905641107641)) (node (node (lf 55528894341157) (lf 1008918473160097859) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789314) (lf 9371909859828724056118) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 882802293920530452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 15772000427) (lf 117653515960336) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1130538755527983112) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 129754721550444) (lf 7449976939) (lf 7449976939)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 138546787147792) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669479) (lf 900814488306352172) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7231754255613330292744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135043461982863588)) (node (node (lf 172037) (lf 136350381572148) (lf 172037) (lf 172037)) (node (lf 17114341567) (lf 9298167915131978907694) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 7674593209172499939340) (lf 1843421) (lf 1843421)) (lf 14020088513050138345532)) (node (node (lf 88859811084653856798556166) (lf 1144031961552699427) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 7896125307828606435400) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 118757188632596) (lf 16443613413) (lf 16443613413)) (lf 3424565)) (node (node (lf 130304007577741) (lf 1144019866924613648) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 16845488142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 15973351534) (lf 139104127639757) (lf 139104127639757)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 1144050653250650128) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 138005219508342) (lf 5436416017) (lf 5436416017)) (node (lf 16040911023) (lf 8560226106682844512324) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 783720904101576748) (lf 13624500363) (lf 13624500363)) (node (lf 516157) (lf 8265042159511796252716) (lf 516157) (lf 516157)) (node (lf 66526426882121) (lf 101166882029576) (lf 66526426882121) (lf 66526426882121)) (lf 140204310421719)) (node (node (lf 153933104447496) (lf 963875879145439267) (lf 153933104447496) (lf 153933104447496)) (node (lf 1597507) (lf 1144024264971190324) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 114358605185036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139)) (node (node (lf 1333122667058085896) (lf 1116985074618007568) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 119310502125705) (lf 9298167931624653324364) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 101166882258980) (lf 15638257831) (lf 15638257831)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 112163272884259) (lf 4630683653) (lf 4630683653)) (node (lf 12953460905) (lf 8264961092519480180776) (lf 12953460905) (lf 12953460905)) (node (lf 1728659) (lf 1130538759554515012) (lf 1728659) (lf 1728659)) (node (lf 130857723297968) (lf 8560262142076933308496) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 918828891447050372) (lf 1116987276527599660) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056371) (lf 9298276000423524368428) (lf 2056371) (lf 2056371)) (node (lf 136904298930377) (lf 8560181037701221892104) (lf 136904298930377) (lf 136904298930377)) (lf 66528306077785)) (node (node (lf 1335331) (lf 963880284506996808) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 7379562420672666271798) (lf 15369609413) (lf 15369609413)) (node (lf 1990885) (lf 11812323342) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 6789194545579406164104) (lf 864786790262095888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 1130485978969063432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 127554355527716) (lf 15638257865) (lf 15638257865)) (lf 3211601))) (node (node (node (lf 2617434119) (lf 109955995164688) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 9371909852132142661672) (lf 1499191) (lf 1499191)) (node (lf 1098999269854691476) (lf 1130533264412213352) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 68727597867109)) (node (node (lf 10035389073414974177288) (lf 105564055535668) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16980091053) (lf 9371810776238875213870) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 792714907673067532) (lf 2056415) (lf 2056415)) (lf 1121531563521802424)) (node (node (lf 95119098552453) (lf 1135019267223158860) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 7896107289032050409536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 1044931880506163220) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 59926403964965) (lf 139646432870416) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082885) (lf 138000521592844) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1044942877501489220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490139))) (node (node (node (lf 4899086345) (lf 774711505823563816) (lf 4899086345) (lf 4899086345)) (node (lf 135802505322663) (lf 1116987273641361452) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 76974940848136) (lf 119311441748119) (lf 119311441748119)) (lf 66528440279127)) (node (node (lf 3691175955) (lf 138551552344116) (lf 3691175955) (lf 3691175955)) (node (lf 1564847) (lf 900819985864507444) (lf 1564847) (lf 1564847)) (node (lf 2072797) (lf 936845488912203788) (lf 2072797) (lf 2072797)) (lf 1139548161054572732)) (node (node (lf 96218610196615) (lf 1135030259721961539) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166948361) (lf 9371864833728054919240) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 972874286602321942) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 8707709976289488486564) (lf 1117002666804314128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 972886383511928902) (lf 15906676941) (lf 15906676941)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651726) (lf 7895981175048344272936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 138003206307928) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 118760409858116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3020005387) (lf 107213926858796) (lf 3020005387) (lf 3020005387)) (node (lf 516147) (lf 7896125292435443646508) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 972874285662797832) (lf 6510288969) (lf 6510288969)) (lf 140204310323383)) (node (node (lf 153937533632520) (lf 1116998271643877440) (lf 153937533632520) (lf 153937533632520)) (node (lf 680003) (lf 1135019264605519924) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 828743704826249230) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3416479)) (node (node (lf 128104984289447) (lf 94561490010128) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 9298167937122211463254) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 11812503588) (lf 16577781959) (lf 16577781959)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 94568939094032) (lf 11074084997) (lf 11074084997)) (node (lf 3691405331) (lf 7896107275837910876200) (lf 3691405331) (lf 3691405331)) (node (lf 16443449555) (lf 1130522267014070342) (lf 16443449555) (lf 16443449555)) (node (lf 129757943038128) (lf 130855843250256) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1171471) (lf 1135014320024813612) (lf 1171471) (lf 1171471)) (node (lf 4362575925) (lf 918829986595897390) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 8707800026287440527368) (lf 1007709) (lf 1007709)) (lf 136905775554793)) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 118756785979406) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 8560118009301034123400) (lf 1008901980485435408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15772262603) (lf 1130511267736879112) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 972874287676063782) (lf 15638241481) (lf 15638241481)) (lf 3277139))) (node (node (node (lf 10134560903) (lf 112155286855696) (lf 10134560903) (lf 10134560903)) (node (lf 11437512784544503578662) (lf 9372062974519473537064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 1130534364192292972) (lf 1761367) (lf 1761367)) (lf 13724918087124272316468)) (node (node (lf 5570224147) (lf 109955995164724) (lf 5570224147) (lf 5570224147)) (node (lf 4362592303) (lf 9150485876150976970798) (lf 4362592303) (lf 4362592303)) (node (lf 1126021967398977738) (lf 7674521151578461880332) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1024123)) (node (node (lf 1026915284316102818) (lf 1144026468625399884) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259987013) (lf 9371846814931498893376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 12349243412) (lf 7315693605) (lf 7315693605)) (lf 3457321)) (node (node (lf 11068532857727317475340) (lf 1008906378532012048) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429645) (lf 1062958375522631750) (lf 68726792429645) (lf 68726792429645)) (lf 3408225))) (node (node (node (lf 110512261111941) (lf 107213658423336) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651925142) (lf 7379517379178834346028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 7231790284410349322248) (lf 135804250415255) (lf 135804250415255)) (lf 69826975162455)) (node (node (lf 5838921751) (lf 900819985864613942) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028284) (lf 1135007169977434164) (lf 175926223028284) (lf 175926223028284)) (node (lf 794719) (lf 12349177868) (lf 794719) (lf 794719)) (lf 14093884496544902529118)) (node (node (lf 100617059360903) (lf 1135043456478969976) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 9371909869724328706120) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1107986673470193686) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 8707709976289488437388) (lf 1008918473160097808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747471) (lf 1130512369261789222) (lf 7449747471) (lf 7449747471)) (node (lf 15906480301) (lf 13960151120) (lf 15906480301) (lf 15906480301)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 286725) (lf 286725)) (node (lf 11142328850567594852366) (lf 1117010363385823248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879407022094) (lf 16845684774) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1957999) (lf 15973417070) (lf 1957999) (lf 1957999))) (node (node (lf 109962438189190) (lf 918841537642201128) (lf 109962438189190) (lf 109962438189190)) (node (lf 136902151184567) (lf 7379562415175108132908) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191327264458147414166) (lf 82472499068936) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775538359)) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 14429642887) (lf 14429642887)) (node (lf 21475369020) (lf 1135012667535654964) (lf 21475369020) (lf 21475369020)) (node (lf 15101321431) (lf 7674737324360576057356) (lf 15101321431) (lf 15101321431)) (lf 1148555360443678942)) (node (node (lf 8486322021408760414342) (lf 1144050657881211000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125765) (lf 9372062992111659581512) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 118757322850326) (lf 7449927751) (lf 7449927751)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702701) (lf 918826688061014056) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 1130512371275055172) (lf 15101206733) (lf 15101206733)) (node (lf 16040927409) (lf 114362497499206) (lf 16040927409) (lf 16040927409))) (node (node (lf 3020005381) (lf 918828892922937388) (lf 3020005381) (lf 3020005381)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 16711885015) (lf 7305793433487435923464) (lf 16711885015) (lf 16711885015)) (lf 9372063017957968232630)) (node (node (lf 1279072875734794252) (lf 1144019869408149568) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1613893) (lf 1144031961552699444) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 8560027918612425900046) (lf 15101305041) (lf 15101305041)) (lf 3383707)) (node (node (lf 101716168319113) (lf 963864884028997648) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 9298276029010826690656) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004680) (lf 7969885242734605287460) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 10939170832) (lf 11074183301) (lf 11074183301)) (node (lf 16308920467) (lf 7896125290236420390952) (lf 16308920467) (lf 16308920467)) (node (lf 14564237461) (lf 16845946950) (lf 14564237461) (lf 14564237461)) (node (lf 16577880275) (lf 134155988795496) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 864786796906020910) (lf 11745222791) (lf 11745222791)) (node (lf 499765) (lf 1144009971319865390) (lf 499765) (lf 499765)) (node (lf 12765696389844770111562) (lf 134149546344456) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 136905775325369)) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 8265105215404137693238) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 8781388850795878055956) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 7181033515) (lf 105557411659792) (lf 7181033515) (lf 7181033515)) (node (lf 51132727140421) (lf 1130533257969762312) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638012073) (lf 118758396592166) (lf 15638012073) (lf 15638012073)) (lf 3473751))) (node (node (node (lf 13355835527) (lf 123158389325840) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669491) (lf 9297942734051098345516) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 16846323828) (lf 65426780905495) (lf 65426780905495)) (lf 16980582645)) (node (node (lf 945853788350218387) (lf 117658683621428) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953575607) (lf 9298122879135705120814) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 8781388846397831544844) (lf 8389369933) (lf 8389369933)) (lf 2056427)) (node (node (lf 30239724216359) (lf 1135024764781297750) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 9298122889031309770816) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 108861583835156) (lf 16443580645) (lf 16443580645)) (lf 3277107)) (node (node (lf 130303739125901) (lf 918839882200645648) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1130494775464869902) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 14496956504) (lf 16980484331) (lf 16980484331)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 1135030259721961488) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223437) (lf 138004279984232) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 8560181070686570725444) (lf 17114718443) (lf 17114718443))) (node (node (lf 9597722763) (lf 1134999476013858856) (lf 9597722763) (lf 9597722763)) (node (lf 136352328261814) (lf 9371810775139363586092) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798001593970114710) (lf 792724803009429512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775440087)) (node (node (lf 5972877333) (lf 918839888039215168) (lf 5972877333) (lf 5972877333)) (node (lf 12953559217) (lf 1008916274136809524) (lf 12953559217) (lf 12953559217)) (node (lf 1827031) (lf 108861046964236) (lf 1827031) (lf 1827031)) (lf 9408965512754617893054)) (node (node (lf 57727112241189) (lf 92362466721808) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 9298122895628379537484) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 792724804888477732) (lf 16040927463) (lf 16040927463)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 106114751766697) (lf 1144006672784982056) (lf 106114751766697) (lf 106114751766697)) (node (lf 12470512451469747699730) (lf 1130533261996294212) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 15906513073) (lf 130855172161606) (lf 15906513073) (lf 15906513073))) (node (node (lf 112711552835717) (lf 1008900885470511148) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564843) (lf 9150593961442522431532) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 107761266884616) (lf 15101272265) (lf 15101272265)) (lf 2039929)) (node (node (lf 122058542596238) (lf 918844280247222339) (lf 122058542596238) (lf 122058542596238)) (node (lf 11953940559313576148996) (lf 1135043453861691444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 106994141370981130044981282) (lf 936845489046421518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 128105521225897) (lf 1144008871808172048) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 1130480481410842632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757367775272) (lf 8781623046772594769956) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490125))) (node (node (node (lf 2617319431) (lf 105557613084688) (lf 2617319431) (lf 2617319431)) (node (lf 11363464594523139899412) (lf 8265105207707556298792) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443285653) (lf 1130533263338471512) (lf 16443285653) (lf 16443285653)) (lf 2007157)) (node (node (lf 44531361898505) (lf 918829986596020270) (lf 44531361898505) (lf 44531361898505)) (node (lf 1024061) (lf 9371765740242601426990) (lf 1024061) (lf 1024061)) (node (lf 2056413) (lf 7674485122781442850828) (lf 2056413) (lf 2056413)) (lf 136904835801273)) (node (node (lf 88255274414894044227608610) (lf 1008918479804039244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 963880284776317062) (lf 9150593966940080570422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 891809493175287828) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 11745452171) (lf 123151745187856) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 16845438984) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 1507504) (lf 16040960235) (lf 16040960235)) (lf 3391835))) (node (node (node (lf 1122313) (lf 138551552344080) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 918828887084269612) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 7305541231908302716936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023543)) (node (node (lf 434197) (lf 136347495456820) (lf 434197) (lf 434197)) (node (lf 12819292335) (lf 9298276001523035996206) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 101166882062348) (lf 15101305037) (lf 15101305037)) (lf 114852565098911132447113276)) (node (node (lf 88859811120682653817520134) (lf 1144031966183538774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 8265060189303468556360) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 127553281785876) (lf 15906676933) (lf 15906676933)) (lf 3506485)) (node (node (lf 103915460010125) (lf 918844280247222288) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 96766956363796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 16376004724) (lf 139104127639725) (lf 139104127639725)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 7010555477762724118670) (lf 1144052852273938448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223377) (lf 2056368) (lf 6510223377) (lf 6510223377)) (node (lf 17114718383) (lf 8707800059272789360708) (lf 17114718383) (lf 17114718383))) (node (node (lf 909820592747806859) (lf 878297596391964716) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 499763) (lf 9150485875051465343020) (lf 499763) (lf 499763)) (node (lf 5973401673) (lf 882802293115224072) (lf 5973401673) (lf 5973401673)) (lf 140204310421687)) (node (node (lf 1261056275651919880) (lf 963875884313002048) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 565315) (lf 963882476215304244) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 8560262104693537964044) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3219847)) (node (node (lf 101716168335525) (lf 1134999473395925008) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 9372062994310682837068) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 891809494249029668) (lf 16577847527) (lf 16577847527)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 136350381572163) (lf 4630814725) (lf 4630814725)) (node (lf 864788446912544936) (lf 7379562412976084877352) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16309215443) (lf 13154345028) (lf 16309215443) (lf 16309215443)) (node (lf 1071986469257216176) (lf 118761215164496) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 112161729912970) (lf 1116987273641484332) (lf 112161729912970) (lf 112161729912970)) (node (lf 2056363) (lf 9372080991117006307372) (lf 2056363) (lf 2056363)) (node (lf 1117015867454570696) (lf 108860778528776) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1693419988264583256)) (node (node (lf 303139) (lf 1008916274136809539) (lf 303139) (lf 303139)) (node (lf 13758931077) (lf 7527136373262611120182) (lf 13758931077) (lf 13758931077)) (node (lf 1876163) (lf 12349194254) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 8560118009301034123428) (lf 900815587817930768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 9076870031144286797860) (lf 15638257833) (lf 15638257833)) (lf 3244369))) (node (node (node (lf 4764917767) (lf 109964249595920) (lf 4764917767) (lf 4764917767)) (node (lf 30239992635415) (lf 9150593959243499175976) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070428668052) (lf 1130537662458789992) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 68727597867061)) (node (node (lf 1225023080250851340) (lf 105557613084724) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 138551351550124) (lf 7527172397661583638574) (lf 138551351550124) (lf 138551351550124)) (node (lf 1728715) (lf 828743704692031500) (lf 1728715) (lf 1728715)) (lf 1121531562716496056)) (node (node (lf 125905692598437) (lf 1135019264605519939) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1098975076034707476) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 59926403964941) (lf 900819985864507408) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 138001058463756) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 13154779204) (lf 1941613) (lf 1941613)) (lf 3539291))) (node (node (node (lf 4899282953) (lf 878296496611885096) (lf 4899282953) (lf 4899282953)) (node (lf 135801968320663) (lf 1135001672419278892) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 792711608869699592) (lf 122610110881943) (lf 122610110881943)) (lf 66528440148023)) (node (node (lf 5838659603) (lf 139648916504628) (lf 5838659603) (lf 5838659603)) (node (lf 17114325167) (lf 918834384642424884) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 972874285931233292) (lf 16980353229) (lf 16980353229)) (lf 1139548160517701820)) (node (node (lf 127005338443943) (lf 1135030264486920288) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 11812388886) (lf 15369543845) (lf 15369543845)) (lf 3473719)) (node (node (lf 8707655931444491223180) (lf 1135017065582231568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 138000521805862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 1107994372333289542) (lf 15906676909) (lf 15906676909)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 8264916056523206393896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750363153) (lf 138004548485228) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960233) (lf 127556503011396) (lf 16040960233) (lf 16040960233))) (node (node (lf 1140957189) (lf 864785697394393132) (lf 1140957189) (lf 1140957189)) (node (lf 516139) (lf 8265060173910305767468) (lf 516139) (lf 516139)) (node (lf 8120967257) (lf 1044931879700856840) (lf 8120967257) (lf 8120967257)) (lf 140204310192311)) (node (node (lf 156134677839884) (lf 1116998268757762112) (lf 156134677839884) (lf 156134677839884)) (node (lf 1614019) (lf 1144026463994478644) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098192) (lf 82472901722126) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3449251)) (node (node (lf 101716168335497) (lf 819749693805658128) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 9371954913417183887446) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 891813892295540772) (lf 16577781927) (lf 16577781927)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 107213926793232) (lf 13221568645) (lf 13221568645)) (node (lf 7717969971) (lf 8265042157312772997160) (lf 7717969971) (lf 7717969971)) (node (lf 16443400389) (lf 1130531063107223622) (lf 16443400389) (lf 16443400389)) (node (lf 7986913395) (lf 135253889826896) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154255887) (lf 1144008874291871788) (lf 3154255887) (lf 3154255887)) (node (lf 4362575917) (lf 963865983540690990) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 114358336749576) (lf 778323) (lf 778323)) (lf 136905775554777)) (node (node (lf 1368227) (lf 1135017065582231619) (lf 1368227) (lf 1368227)) (node (lf 5839069255) (lf 8265042165009354391606) (lf 5839069255) (lf 5839069255)) (node (lf 1892547) (lf 792716007721582612) (lf 1892547) (lf 1892547)) (lf 3473689)) (node (node (lf 8560118009301034107016) (lf 1116988373152940048) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980235) (lf 1130512367248523272) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 1044931881714122790) (lf 15638241449) (lf 15638241449)) (lf 3342675))) (node (node (node (lf 11208302727) (lf 112163272884240) (lf 11208302727) (lf 11208302727)) (node (lf 11437512784544503578646) (lf 783720896652492844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426915254343) (lf 1130537662727225452) (lf 65426915254343) (lf 65426915254343)) (lf 139104933028083)) (node (node (lf 10134659219) (lf 112155286732835) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 9298059828740921819182) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 82472767504396) (lf 1810525) (lf 1810525)) (lf 1040507)) (node (node (lf 8412490009117514285188) (lf 1008923970718318659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 7896125303430559924288) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 7305793440084505690132) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 11068532865973856059404) (lf 1116992771199516688) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510062301381) (lf 1130531059214909452) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429613) (lf 13288996934) (lf 68726792429613) (lf 68726792429613)) (lf 3440993))) (node (node (node (lf 92368171745412) (lf 878301994170105896) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076626847213796245654) (lf 7527091331768779194412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 7305577260705321746440) (lf 135804116164807) (lf 135804116164807)) (lf 69826975162423)) (node (node (lf 12282159251) (lf 900827140072210486) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 1144014369366392884) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 7305793435686459179020) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902529086)) (node (node (lf 127005875364007) (lf 1135043453861691459) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 9150593976835685220424) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 12349259798) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 1433647) (lf 1117004865827602448) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 1130522264866586662) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590605) (lf 1108004267937939544) (lf 139104127590605) (lf 139104127590605)) (lf 3244397))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 1135024762163740688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879004368910) (lf 16845832368) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8523735147) (lf 16376070260) (lf 8523735147) (lf 8523735147))) (node (node (lf 109962438189188) (lf 963877533915988008) (lf 109962438189188) (lf 109962438189188)) (node (lf 136901614297257) (lf 7527136367765052981292) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002144061571222) (lf 792723703497785352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204444672231)) (node (node (lf 14429905047) (lf 1144014371850010678) (lf 14429905047) (lf 14429905047)) (node (lf 12953575609) (lf 1144019866924613684) (lf 12953575609) (lf 12953575609)) (node (lf 17114603743) (lf 7969885229540465754124) (lf 17114603743) (lf 17114603743)) (lf 1148555360443678910)) (node (node (lf 8486322024707295297670) (lf 1144052854756982908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 9372081006510169096264) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 127553416003606) (lf 7986798663) (lf 7986798663)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783081) (lf 963862685005807656) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101206729) (lf 1130517868833275972) (lf 15101206729) (lf 15101206729)) (node (lf 16040730801) (lf 118760544075846) (lf 16040730801) (lf 16040730801))) (node (node (lf 5167751181) (lf 918841537910636588) (lf 5167751181) (lf 5167751181)) (node (lf 1548459) (lf 9150548925446248644652) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 7674728314962298044424) (lf 123709622509769) (lf 123709622509769)) (lf 9150697582724241866934)) (node (node (lf 1237135) (lf 1144019866924638272) (lf 1237135) (lf 1237135)) (node (lf 11953940561512800755778) (lf 1117015860944044084) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15101272273) (lf 8781388847497343172622) (lf 15101272273) (lf 15101272273)) (lf 3293449)) (node (node (lf 128105521160357) (lf 1008900880973791248) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 9372063005305799114848) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757368004648) (lf 8781541981979301953572) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490121))) (node (node (node (lf 13221666949) (lf 4496719888) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177395601554) (lf 8265060171711282511912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443449493) (lf 1130522267685158992) (lf 16443449493) (lf 16443449493)) (node (lf 16577880243) (lf 135255500439656) (lf 16577880243) (lf 16577880243))) (node (node (lf 95667109314694) (lf 900815593925050414) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107765) (lf 7379517380278345973806) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 135249057988616) (lf 1827037) (lf 1827037)) (lf 136905641238745)) (node (node (lf 29139809902597) (lf 963882483530252364) (lf 29139809902597) (lf 29139809902597)) (node (lf 118210990497927) (lf 9150548930943806783542) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 792724803814735892) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 11745468587) (lf 109955995041808) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 127554489745446) (lf 136904835670185) (lf 136904835670185)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 136347495456784) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091751) (lf 9371729710346070769708) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 16846340214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712114405)) (node (node (lf 1220629) (lf 123151745310772) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 9371909855430677545006) (lf 12953575599) (lf 12953575599)) (node (lf 761933) (lf 90169349013516) (lf 761933) (lf 761933)) (lf 2072701)) (node (node (lf 30239724199943) (lf 1135024762163740739) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 9371909865326282195008) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 8560226080294565445652) (lf 15638241477) (lf 15638241477)) (lf 3375413)) (node (node (lf 97318390243469) (lf 963875879145439248) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1130511268139532302) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 15570698344) (lf 15906726093) (lf 15906726093)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 1144037459110920208) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448785) (lf 138004548419692) (lf 5436448785) (lf 5436448785)) (node (lf 16040943791) (lf 108864805060676) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 1135014319756378152) (lf 13624254603) (lf 13624254603)) (node (lf 136351858475176) (lf 7527172396562072010796) (lf 136351858475176) (lf 136351858475176)) (node (lf 1777753) (lf 828753600028393480) (lf 1777753) (lf 1777753)) (lf 136905775440055)) (node (node (lf 5972877321) (lf 918839882200670272) (lf 5972877321) (lf 5972877321)) (node (lf 12953526449) (lf 1117002666804314164) (lf 12953526449) (lf 12953526449)) (node (lf 2089183) (lf 8560226075896518934540) (lf 2089183) (lf 2089183)) (lf 3162371)) (node (node (lf 57727112241161) (lf 864783491727163408) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 9371909871923351961676) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 828753601907441700) (lf 16577798375) (lf 16577798375)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 11879686313) (lf 7379517376979811090472) (lf 11879686313) (lf 11879686313)) (node (lf 1761491) (lf 1130534361507938372) (lf 1761491) (lf 1761491)) (node (lf 15638077617) (lf 134153707094086) (lf 15638077617) (lf 15638077617))) (node (node (lf 94567463469188) (lf 1008900880973979692) (lf 94567463469188) (lf 94567463469188)) (node (lf 2056383) (lf 9298167914032467279916) (lf 2056383) (lf 2056383)) (node (lf 16711950553) (lf 7674737322161552801800) (lf 16711950553) (lf 16711950553)) (lf 66528440393833)) (node (node (lf 1843393) (lf 918844288233209928) (lf 1843393) (lf 1843393)) (node (lf 13758963909) (lf 1144050653250650164) (lf 13758963909) (lf 13758963909)) (node (lf 1892581) (lf 972874286065451022) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 128104984289417) (lf 95661001654288) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 1130481580922486792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757233557544) (lf 118758262374436) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3359055))) (node (node (node (lf 4764803079) (lf 107215269134352) (lf 4764803079) (lf 4764803079)) (node (lf 11363716799950764785684) (lf 9150548923247225389096) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098999269854691524) (lf 14496522328) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 68727597867123)) (node (node (lf 44531361882121) (lf 1008913530592428078) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559213) (lf 7379562416274619760686) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 7969633027961332547596) (lf 1827027) (lf 1827027)) (lf 1121531563521933528)) (node (node (lf 88255274378863047984037892) (lf 1117004865827602499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 9298167919530025418806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 936845489449074708) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 8633859947400709554314) (lf 136347495333904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 1130481581190922252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 891820490170613828) (lf 15906726091) (lf 15906726091)) (lf 3440987))) (node (node (node (lf 1140924423) (lf 139646432993296) (lf 1140924423) (lf 1140924423)) (node (lf 135801968418983) (lf 963864884029063212) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215052822) (lf 7674476113383164837896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69827109511255)) (node (node (lf 10000416900) (lf 138549404860468) (lf 10000416900) (lf 10000416900)) (node (lf 1564855) (lf 9372062977818008420398) (lf 1564855) (lf 1564855)) (node (lf 16980386013) (lf 882802293383659532) (lf 16980386013) (lf 16980386013)) (lf 1139548161054703836)) (node (node (lf 88859811120685952352403462) (lf 1117015860944044099) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 9150503904843137646664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 90170020102166) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 130303739076749) (lf 963880277192015888) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 16845537300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 16510222454) (lf 130307900154029) (lf 130307900154029)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651750) (lf 774711498374479912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 138001864130628) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 114362363281476) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 94568939159596) (lf 1155085) (lf 1155085)) (node (lf 499755) (lf 9298059827641410191404) (lf 499755) (lf 499755)) (node (lf 8120901719) (lf 891809492369981448) (lf 8120901719) (lf 8120901719)) (lf 135805995245751)) (node (node (lf 153937533648916) (lf 963875879145463872) (lf 153937533648916) (lf 153937533648916)) (node (lf 581699) (lf 1008918473160097844) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 118756651761676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293443)) (node (node (lf 101716705222823) (lf 1144006672784883728) (lf 101716705222823) (lf 101716705222823)) (node (lf 119311039013061) (lf 9372081008709192351820) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 972874287541846052) (lf 16040911047) (lf 16040911047)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 92369915805712) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 7896071247040891846696) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 16845930564) (lf 14430134419) (lf 14430134419)) (node (lf 130857723101360) (lf 8707908152260916215888) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 918828891447050372) (lf 1116999921515298860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126004373065187498) (lf 819750793317351470) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778333) (lf 7969930263337716285448) (lf 778333) (lf 778333)) (lf 1693419988264484952)) (node (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 15369543813) (lf 7896071254737473241142) (lf 15369543813) (lf 15369543813)) (node (lf 1876131) (lf 108861181181966) (lf 1876131) (lf 1876131)) (lf 3375385)) (node (node (lf 8560081976655523119240) (lf 918829986595848208) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 630859) (lf 138000521560072) (lf 630859) (lf 630859)) (node (lf 136904835915945) (lf 101166882275366) (lf 136904835915945) (lf 136904835915945)) (lf 3293521))) (node (node (node (lf 4765048839) (lf 112155286593552) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 9298167911833444024360) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269451923604) (lf 1130538761970434152) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 68727329300533)) (node (node (lf 1225023080250851336) (lf 107215269134388) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1564735) (lf 7896107279136445759534) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 7674512144379207122956) (lf 2056403) (lf 2056403)) (lf 1121530463204868280)) (node (node (lf 125905692565637) (lf 1135019269370642508) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 9150485886046581620800) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 11812372500) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 59926403915789) (lf 918834384642424848) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1130511268005314572) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478797) (lf 972886382975057990) (lf 68726792478797) (lf 68726792478797)) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 878297596123529256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7010591510958326464662) (lf 1144008871808237612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 792714907404632072) (lf 135804250415303) (lf 135804250415303)) (lf 69826975260759)) (node (node (lf 3691175943) (lf 139646432993332) (lf 3691175943) (lf 3691175943)) (node (lf 2089151) (lf 963870381587218484) (lf 2089151) (lf 2089151)) (node (lf 1826911) (lf 11812306956) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 100616656707719) (lf 1144037459110920259) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333810761) (lf 9150548940839411433544) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 891813891356016662) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506487)) (node (node (lf 8707709976289488486540) (lf 1144024264971190288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747527) (lf 138001058676774) (lf 7449747527) (lf 7449747527)) (node (lf 16980484301) (lf 13289062470) (lf 16980484301) (lf 16980484301)) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 9150359772062875484200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632368042000) (lf 138004682702958) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040960209) (lf 7969930297422576746566) (lf 16040960209) (lf 16040960209))) (node (node (lf 3020038157) (lf 864785690951942188) (lf 3020038157) (lf 3020038157)) (node (lf 417835) (lf 9150503889449974857772) (lf 417835) (lf 417835)) (node (lf 8120901705) (lf 1107982274484158472) (lf 8120901705) (lf 8120901705)) (lf 135805189939383)) (node (node (lf 156136825323532) (lf 1116999922857476160) (lf 156136825323532) (lf 156136825323532)) (node (lf 1630403) (lf 1008923970718318644) (lf 1630403) (lf 1630403)) (node (lf 15101321433) (lf 828752500919402510) (lf 15101321433) (lf 15101321433)) (lf 3482023)) (node (node (lf 128105521160359) (lf 864785690750451728) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 9298276023513268551766) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1107986674409717796) (lf 15503777959) (lf 15503777959)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 95668450738192) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 9150485872852442087464) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14161584277) (lf 1130533262130511942) (lf 14161584277) (lf 14161584277)) (node (lf 7852679251) (lf 127557845188696) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 1144021519279570988) (lf 3154239499) (lf 3154239499)) (node (lf 532541) (lf 1008901980485484590) (lf 532541) (lf 532541)) (node (lf 778315) (lf 8560262102494514708488) (lf 778315) (lf 778315)) (lf 136905775554745)) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 6912925767) (lf 9298059833138968330294) (lf 6912925767) (lf 6912925767)) (node (lf 1892515) (lf 82473304375316) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 1400875) (lf 1135002771930857488) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 1130517864806744072) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835899561) (lf 11812519974) (lf 136904835899561) (lf 136904835899561)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 117653515821072) (lf 13355786375) (lf 13355786375)) (node (lf 11437512780695877238806) (lf 7527055302971760164908) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 16846258284) (lf 48934106488855) (lf 48934106488855)) (lf 16712114419)) (node (node (lf 12013707411) (lf 112161125400628) (lf 12013707411) (lf 12013707411)) (node (lf 4228309039) (lf 7896125293534955274286) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 792723703766220812) (lf 6510321741) (lf 6510321741)) (lf 2072827)) (node (node (lf 1026913085091496068) (lf 1117010366271782998) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 48933703852103) (lf 9150503900445091135552) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 7674728321559367811092) (lf 7852564517) (lf 7852564517)) (lf 3506477)) (node (node (lf 90673421238057828838834188) (lf 1135007169977434128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1130533258238197772) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 13960085584) (lf 68726792233005) (lf 68726792233005)) (lf 3473761))) (node (node (node (lf 109960357789828) (lf 864783498371137576) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 7896026213243641315372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 7674512142180183867400) (lf 135804653068487) (lf 135804653068487)) (lf 69826975031351)) (node (node (lf 14429642899) (lf 1008906378532118582) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028284) (lf 900825483422728244) (lf 175926223028284) (lf 175926223028284)) (node (lf 778327) (lf 7969876222341210996748) (lf 778327) (lf 778327)) (lf 14093884496544902398014)) (node (node (lf 6715398561535624495238) (lf 1135043458626453624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99135754527527676485877828) (lf 9298167929425630068808) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 107762206408726) (lf 7047274567) (lf 7047274567)) (lf 3440955)) (node (node (lf 61026049777679) (lf 1135019264605519888) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407054918) (lf 1130531060959739942) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 130307497500845) (lf 14497022040) (lf 130307497500845) (lf 130307497500845)) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 91277957943849737030778894) (lf 1144031961552699408) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 138001864065092) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 7674737355146901635140) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 1008898686447255592) (lf 1006739467) (lf 1006739467)) (node (lf 136902151184553) (lf 7896071249239915102252) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076770979996205891734) (lf 828752500516749320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204444672215)) (node (node (lf 963870385950048390) (lf 900825489529700416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575601) (lf 918844280247222324) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 8560181039900245147660) (lf 1843423) (lf 1843423)) (lf 1148555360443547838)) (node (node (lf 1384489) (lf 1144052852273938499) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 8265105227498765598796) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 129752439291926) (lf 7986798631) (lf 7986798631)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 11879702697) (lf 1008898681950601256) (lf 11879702697) (lf 11879702697)) (node (lf 123159329734856) (lf 1130522266879852612) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906709713) (lf 127556637229126) (lf 15906709713) (lf 15906709713))) (node (node (lf 81000834017446539126980612) (lf 963864884028997667) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2056381) (lf 9298122878036193493036) (lf 2056381) (lf 2056381)) (node (lf 136904298930391) (lf 7969876220142187741192) (lf 136904298930391) (lf 136904298930391)) (lf 9372063017957162926262)) (node (node (lf 1826967) (lf 1144021520621748288) (lf 1826967) (lf 1826967)) (node (lf 11953832472922519257092) (lf 1135030259721961524) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764496) (lf 90169483231246) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326217)) (node (node (lf 128104447385737) (lf 1116987273641295888) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 9372081019704308629600) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 108862657576996) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 13086654480) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 9150503887250951602216) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482309) (lf 1130533262801600592) (lf 16443482309) (lf 16443482309)) (node (lf 16309182643) (lf 135255768875116) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 900815587818102830) (lf 9346855575561) (lf 9346855575561)) (node (lf 499757) (lf 7896026214343152943150) (lf 499757) (lf 499757)) (node (lf 1810643) (lf 6051171644292049518604) (lf 1810643) (lf 1810643)) (lf 136905641238713)) (node (node (lf 29140078338053) (lf 1008918477656555596) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023044231) (lf 9298122883533751631926) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 101166882127892) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 11611234443) (lf 112155286732816) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1130537656016338952) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 127555698294888) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539287))) (node (node (node (lf 13355901063) (lf 138549404860432) (lf 13355901063) (lf 13355901063)) (node (lf 101717107859607) (lf 819749693805723692) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 792710509358055432) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980549861)) (node (node (lf 172051) (lf 123158389325876) (lf 172051) (lf 172051)) (node (lf 1581247) (lf 9150593962542034059310) (lf 1581247) (lf 1581247)) (node (lf 1024093) (lf 792724803277864972) (lf 1024093) (lf 1024093)) (lf 14020088513050675216444)) (node (node (lf 56628540203047) (lf 1135024766928781398) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 114359142055956) (lf 15638241445) (lf 15638241445)) (lf 3391797)) (node (node (lf 130304007577765) (lf 1116998268757737488) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 1130537656418992142) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 15839133804) (lf 15906726061) (lf 15906726061)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 131403519221903) (lf 1135043453861691408) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223433) (lf 138004682637422) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 7969930296323065118788) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 1144021519011135528) (lf 13624270987) (lf 13624270987)) (node (lf 136352328261800) (lf 7896107278036934131756) (lf 136352328261800) (lf 136352328261800)) (node (lf 6510288983) (lf 91268592222216) (lf 6510288983) (lf 6510288983)) (lf 136905775308983)) (node (node (lf 5972860937) (lf 918841539252813888) (lf 5972860937) (lf 5972860937)) (node (lf 869299194305118384) (lf 1135017065582231604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 8707800028486463782924) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 57727112224777) (lf 1008898681950502928) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 9150593979034708475980) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 91270471270436) (lf 15638257863) (lf 15638257863)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 12953460909) (lf 7896026211044618059816) (lf 12953460909) (lf 12953460909)) (node (lf 1990867) (lf 1130537660042870852) (lf 1990867) (lf 1990867)) (node (lf 130857723298000) (lf 135253218738246) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 112159649513604) (lf 1008913530458210348) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466539) (lf 9371954890327439704108) (lf 1466539) (lf 1466539)) (node (lf 16711885001) (lf 7969885227341442498568) (lf 16711885001) (lf 16711885001)) (lf 66528440295513)) (node (node (lf 1835200) (lf 963880277192015939) (lf 1835200) (lf 1835200)) (node (lf 15369576645) (lf 1144052852273938484) (lf 15369576645) (lf 15369576645)) (node (lf 1925349) (lf 1044931880103510030) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 128105521160329) (lf 819750793317302288) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 1130484879457419272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016103) (lf 8781695104366632828964) (lf 16712016103) (lf 16712016103)) (lf 3457359))) (node (node (node (lf 2617368583) (lf 109955994902544) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950764670996) (lf 9298122875837170237480) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 990910679371776148) (lf 16846094424) (lf 990910679371776148) (lf 990910679371776148)) (lf 68727329415221)) (node (node (lf 1224988445433233416) (lf 100066497314868) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16980123837) (lf 7896071250339426730030) (lf 16980123837) (lf 16980123837)) (node (lf 1827019) (lf 6051198665889813790732) (lf 1827019) (lf 1827019)) (lf 1121531563521933496)) (node (node (lf 88255274414891845003001860) (lf 1117004870861127756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 7527172407557188288576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 972874286468104212) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 1417261) (lf 138546787024912) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1130494775330652172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 972885283463430212) (lf 16040943819) (lf 16040943819)) (lf 3473755))) (node (node (node (lf 2751602697) (lf 139651063988240) (lf 2751602697) (lf 2751602697)) (node (lf 135801968418967) (lf 1008900880973856812) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 7969624018563054534664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 69827109511223)) (node (node (lf 1237015) (lf 138546787147828) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 9372080992216517935150) (lf 17114325175) (lf 17114325175)) (node (lf 1810637) (lf 891809492638416908) (lf 1810637) (lf 1810637)) (lf 1139548161054703804)) (node (node (lf 100617059377319) (lf 1117015865977405536) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 9298077857433082495048) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 91269531746326) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 6936768500368374268044) (lf 1008916274136809488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 16845553686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 13154844740) (lf 16980484325) (lf 16980484325)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 8781442908838841073806) (lf 7379472340983537303592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388905489) (lf 138001998348358) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 8560262135479863541828) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957195) (lf 94562496708652) (lf 1140957195) (lf 1140957195)) (node (lf 1007677) (lf 9371846803936382615596) (lf 1007677) (lf 1007677)) (node (lf 66526963769417) (lf 936845488643768328) (lf 66526963769417) (lf 66526963769417)) (lf 140204310323415)) (node (node (lf 153937533648904) (lf 1008911876090257472) (lf 153937533648904) (lf 153937533648904)) (node (lf 614467) (lf 1117004865827602484) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 135249326424076) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326211)) (node (node (lf 97318121824393) (lf 783720896249823248) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 9150593984532266614870) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1044931881579905060) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 107213658325008) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 7527172394363048755240) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 1130517868967493702) (lf 14564352197) (lf 14564352197)) (node (lf 130857454665904) (lf 127557308317776) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 112161729912964) (lf 1135001675037114412) (lf 112161729912964) (lf 112161729912964)) (node (lf 1548349) (lf 900815587817979950) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 8560226073697495678984) (lf 761939) (lf 761939)) (lf 1693419988130267224)) (node (node (lf 417827) (lf 1117002666804314179) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 7527172402059630149686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 114358739402766) (lf 1925351) (lf 1925351)) (lf 3408153)) (node (node (lf 8560118005452542083208) (lf 963865983540641808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876619) (lf 138001058430984) (lf 876619) (lf 876619)) (node (lf 16712016101) (lf 936845490657034278) (lf 16712016101) (lf 16712016101)) (lf 3162451))) (node (node (node (lf 9597689991) (lf 112161125400592) (lf 9597689991) (lf 9597689991)) (node (lf 11437260579116744491030) (lf 9371954888128416448552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269854576788) (lf 16846225512) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 13724936103172250681444)) (node (node (lf 1225023080250834952) (lf 109962102112308) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362592311) (lf 8265042160611307880494) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 81373255860236) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 774711505958748292) (lf 1144026463994478659) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 48933166964805) (lf 9298059838636526469184) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 1044936278552674324) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 11068316684945203691532) (lf 963870381587218448) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871749) (lf 1130512367516958732) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 1044943977013116998) (lf 68726792478765) (lf 68726792478765)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 92369915904040) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076653869361651925158) (lf 7084369473998944649260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 828743704423596040) (lf 119311441649815) (lf 119311441649815)) (lf 69826975260727)) (node (node (lf 5838659591) (lf 864791194952532022) (lf 5838659591) (lf 5838659591)) (node (lf 1581121) (lf 1008906378532012084) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 936849886958714892) (lf 6510338135) (lf 6510338135)) (lf 69826975227999)) (node (node (lf 127005875314855) (lf 1144037463741677664) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852041) (lf 9298122893429356281928) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 972878684648833046) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 8707709974640019669132) (lf 963882476215304208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436399631) (lf 1130511269750145062) (lf 5436399631) (lf 5436399631)) (node (lf 16980484269) (lf 1062963873617641552) (lf 16980484269) (lf 16980484269)) (lf 3342697)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 97318524526761) (lf 8264925063722461151272) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556937) (lf 138005085356148) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960177) (lf 8560226107782356140102) (lf 16040960177) (lf 16040960177))) (node (node (lf 5167521805) (lf 900827139401121836) (lf 5167521805) (lf 5167521805)) (node (lf 11585104751533025017898) (lf 9298077842039919706156) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101272279) (lf 11812274184) (lf 15101272279) (lf 15101272279)) (lf 9372063017957968363734)) (node (node (lf 156136825651220) (lf 1135012670153392192) (lf 156136825651220) (lf 156136825651220)) (node (lf 1663171) (lf 1117010363385823284) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 7231862345302922264590) (lf 15101321425) (lf 15101321425)) (lf 3514795)) (node (node (lf 101716705222821) (lf 900814488306286608) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595131529) (lf 9372062999808240975958) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 12349374500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 95662008287248) (lf 11074117765) (lf 11074117765)) (node (lf 12282388627) (lf 9298059825442386935848) (lf 12282388627) (lf 12282388627)) (node (lf 16443482329) (lf 1130537660177088582) (lf 16443482329) (lf 16443482329)) (node (lf 16577896691) (lf 129756868477016) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 95661001654307) (lf 3154239495) (lf 3154239495)) (node (lf 8389140541) (lf 1116988373152989230) (lf 8389140541) (lf 8389140541)) (node (lf 1007711) (lf 118756383326216) (lf 1007711) (lf 1007711)) (lf 136905775456473)) (node (node (lf 1466531) (lf 1144024264971190339) (lf 1466531) (lf 1466531)) (node (lf 5839052807) (lf 7896125297933001785398) (lf 5839052807) (lf 5839052807)) (node (lf 1990891) (lf 792723704303091732) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 3154485291) (lf 1144009971319816208) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1130522262853320712) (lf 1679437) (lf 1679437)) (node (lf 16712016073) (lf 12349390886) (lf 16712016073) (lf 16712016073)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 117653516083216) (lf 10134610055) (lf 10134610055)) (node (lf 11437512784544503480342) (lf 7895990184446622285868) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65426915254295) (lf 16846274670) (lf 65426915254295) (lf 65426915254295)) (lf 16980549875)) (node (node (lf 14161191059) (lf 112155286855732) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 8265105211006091182126) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 828752500785184780) (lf 8389402717) (lf 8389402717)) (lf 2089211)) (node (node (lf 1026915284114751620) (lf 1117010363385823299) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 9371864829330008408128) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 107762072190996) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 11068532865973856010252) (lf 1144014369366392848) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 1130537656284774412) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 1044953872617767000) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490145))) (node (node (node (lf 900812293645844612) (lf 900812295390167080) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 81372987424776) (lf 135804116066455) (lf 135804116066455)) (lf 140204444672243)) (node (node (lf 118209782145171) (lf 1008913531129298998) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028284) (lf 918839882200645684) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523604055) (lf 8560172032700990390284) (lf 8523604055) (lf 8523604055)) (lf 14093884496544365527102)) (node (node (lf 8486322024707362447522) (lf 1144050655733727352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99135164195684672269221896) (lf 9371954905720602493000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 108861718052886) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 11142328850567594852390) (lf 1144026463994478608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12322848423588385046542) (lf 1130533259983028262) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127393965) (lf 15570763880) (lf 139104127393965) (lf 139104127393965)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p26590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac7a683409f3b0eec1f74f9b84c20ad27ccc1a900f53e5e02b807c9f2b01ec7c9c00901893e4677985a6873b00ec1ce827c9f1f041c005807a9d533bcc2d44273827609cc7544f8d827609a42cd817e9ea304ec7a84f1d8b323c72195c3130aa20caa7c1ce6b05f1112618a8f82887b112421e4f8b86260caa7c4c13502d50616032813b04e606127c3c54f0d623c4a74ac13b1d293e1627485269f0711741a047cd88ca1f0626187c1101e1f3274ac2671d293e060318ea29ea3166c7a8472780d23a820a6c727029a169a23ec14d0e4d11ee23e847a9eff1d5c29587810fdd3c960338f2488ff0c74033847f069d3df627784509d9313ec7644f7b806e02027bcc03b00f91de64138779053d3dde31f869e9eeb061c0414f73806e01f21a6c31d0b1e0e4c1a6445782763a52229c453098e115a7b8c2cd03dd3dbe01b807a9edb134c26784809ed700d403d4f69854a084a7b3c03500f93d561cf8f549ecb09ac0834f63861a0a3a7b0c5c90bc13c962c7831d071e3c927afc20b03313d7618a82551e563d1479ecf3d0f390f961f283d909b111ee23d84d89eb711e40834f5983f6031240ac03d015d09c633f854884db09b413882b48fcf20543f3852a830704ec0c14f578b1e0e147aac5650b8d3d4e04580c49ea309a40c14f4f8626009c1954f4d88b23d2e12881069e93009c7994f47826a161c12a816a9e8b04d42c4816a9d8b16447624f43862a161422d83409e8306a40414f3f8f261e6a79ec7d50ea93cee26783e89e73164c35484738a7e1862238c47308e2136279bc5a91e6b3bb43f84f338626156c19544898d4218542a44487890e13342444eab80d23aaa798c42d09093cbe31f856f0a913cb601e8efc9e4709547914f2b8b0a118c1a04725807a006407642a98faa1c9213ec059010109ee13d82a904f93ca62b186c50b8d3c8e09a8f229e4f1c1c30c4f2588ee0d3a791c57f00a205aa1a4c31d06913c860d783a501053c7e031834c9d2b01a474a4f1d88ea0d2278dc03500f6004405844478d12111a78cc139007e055a78bc0db01d93c5615382a10e111d6e3ff875a9e2715f42d44f11837e080a787c57302bd3c36139826b036510f621e84d89e17022c0564f098c7e19a2783c56f0cd1343e0508d0e8fef0bac13a414d8f021fda015c133005607540a646a7811602c2351c6a30a721a9a782c13b030b166c0c24ed385ca3b4a781c25b10561dc640787709e0307c40fc81c7015d3bfe350869f04e6120a77ec08b015d19262178648900320544004efb827a071c0114ef9802a152277bc31500aa0d02401c7fd10053bd609d85970a913bce3f287f08f6b1f543da4ef1838a084a777c5490dc2190c26c481985b20bea38cc8190e321f6428a480d903a1acc38dc71b10190ca618983289ddb204c3cc4eeb82660532774c05900f93b9e189855106d60ca2772c55106de16a205bc50d05ea1c22059c0b3001202da76bced70a293b8e277832d07d51a6e36f85090d361c1a770c5bf084218e276fc2e90dbe19fc3834ebf85b23afa76ec6670cbe152276dc6db0cda1be276cc2c90bba1ba276bc2ff1dab1f7c3f0878a9da7071411082189da31b7c17487088de713cc3794ecf8dba1bc4379863f0ad21522389c2290c61021609c80390ae2068c0ae4083810a001c0414711800a1c4c3884ecd8b9e0ef21a8c06706a13b2e36f867f0e0e13343244ec98a2e1bfc763c8250fad1ce6407873886a30c7423f859906a13b1609d8267033a060a223c2ef0e0910ee21d844709b1066609d859103320602761c24105693b0627783ee9d7f0afc17f4ebd90261fc2385c6df0e150d2e18e834a9d7710b426c4eb98ae6011c19b47978faa1e5a3a6c8150e990d2e23b838906953ade1c58eb58b1e3aba759c0dd05693ac618e834a9d5f0c741a64eab863a3aaa72cc4e709c22ab23d7ce590f5d3ab636f81850b2e166c3854eab8b3a0d32754c59b03053a9e09d81848f5b1eb441387d69d4b13bc2274ea3863a0d42750c31d0b3a0d4274fc13b0b3a061274ec4eb083e0faa394c8070e513a6e41387ac8ff7201c3fd4e998bea17e45564e978dba1bca3c9c8150f253a562ce81828f7b209c3de4e938e821f6238ec71d0f5d3a4672a87d88f8b1f843e2474f8f2e1f543a74e8f859a39d2746c769101e1d0a745c2870b8a1b4a382c6df0e093a263c988150fe53a1e32982c50dcd3a163b4880f10393a0e0e282149d0307142fe815303e139fe72688209cfb02542e98e749cf7164c3504e79904a205a738c2c31ce139de09e813f056939d60e281f49ce70a9410a4e5b8db2396a738c6d909ce194c3734e6f85ae3972736c0b90e3a1cbc0694e6b8f0a1d0640d87408e63397c17d471f8e3e1cc2734c2bf05762a523b3c81b0ecd399e18f832109b139961ea84d89cc7039432584509cc3139c08f4e5f9caa1e12391c7230f7a11a2562c2d905ae2b1272ec23704b5396e27386e68e971d2c3f2c8130ea11e3617d87218e421e32387c70f0fca14aa72cc7ff10591d863ff87608ebf209c3af4e57885a114272ac81b1031209641388249ca70bfc728c825104e1e0a727c2d9057a0bfc04e878b0242393638f87469c9702740908e4981a61cb63a0881b0e59146e28d8a9d013e269a28dc09d014a27ea181c4f90a2d0c0618182910601146628d84b50a31) (q (ReplayFast.packedGroup 6 0x91e11b877883bb091c0ee5013a01e0f32808d0070221403e3d487448f8b1f14417500d8b323e9a3d2c7a51041402e2b88158a0130ef426c50078e821cda802c451089a400e0228e8681bf010c06f50018086055a7ffc16f04253ff62b381589ff7019c7584ff98ace00e40ad4f8787263e1a7fbc58902d1037606e82448423018410840df81be03b27fac2f50e0d3fce28287069fe3018c7d04d4380c2350a7f7c55f1b5d190615a8641048915ce2b9804702b93fb6032826703053fae0218fd0811b02347664fe98f0a0bf27f3c52f039a0ad274ac1931d2905360a680749ccb0f8473247fd83fa0fca1cbc565072e01043fe4fe5879e3f8e3d487ba9fc3019c75a4fdf8abe0ca27edc58f1fb53f761dc85d09fb70e2c7874fd98b3a06027ebcf9300f93f5622c852509653f4e1948e890b4d3f462b8815c9f9f13142424fc98a5a3aba7e3c03901013f162b3815a9cf339e437f4eeb807201f23a7c55f1dd61d3c7c54fc18ace05727dcc3a301053d662b9815a9e9b07940ad434d80ba0d327a5c03902ad3cbe01c807a9d430e3403e4e4b841e03126d9c20f1ea536be0198f8a87e715fc0c6816887db0fb426483f29b571f946d58f1f00323d2a6d5c58900aa1f947ac8168842308442cb8ea69a8708447254d279e5e3ab2224c05308910cae6938da907ee350c6d483f70655369e28a877f0fb1366e2cd818086573f047e3832b1b36066c02d8fc11b4e01ea6d1c48f1405366e6d18d9a9b4f00ec75083a69b470cac02d8ea086573664693832b1b520fdc6a1cfc10726369a195c32b07ee36a268fc79306490cae6d48fc106563f2468f86ab1a860e447b18d9a9a87368c02e8d429a3f36a46d3805d1a3d349602e807a9a430f147734d1f87f236bc75186af0b3216546d9432b9f8236a419583931a3e34843118d249b4b07a478d4d238a0e149a68fcfc106560e4c6d486231b490cae693832b1f7236a268ec4ed0dd91fbe2a685a28657363c7e0838700ba0d4c6d4832b1a46347c2bf85511a3a1fbc6638ead0f261fcc2d14da18b2a3a8a195cfc100ba0e446d48d9f0656350e1fc8ea30b2a36aa195cda91b4201747a6805d0fde0c4c027813507f236bc75185951a86338c018832b010e3f126d0cfc1070e36a402e8da09f9b1ee439f4ebd8aa23af27e5c4e9089d3f266cc81a91b3d3f1e1c88da69b5f0fe475185951b5d3f163c880e7000936861fc8ea30b2a3682756c02d1d593f0e0968b549f83349c0418d991f4a36a40d483f71b353efe150827e9f7b00ec7ddc565066d3ee61fb8da69f6f163436085c69f6b06b40414fb38076017403e4fb180623cca7d7c08d015d3dde2c686b91eed3cfe79f83408f67113c2d6c4d307d516ae3d987948a5316b429485aa9f5b1fc42d14da587f20fdc6d24fa580ba3ac27c3c05d10353d76286812a9e7b0eec04947558e2a1d52362c6c508a93cbe7448eda9e573b6c2a880311dff1fcc3c98f8a8f6b1ed43fa4edb8aa2169a76ccf3d1e3d3ab61e38ee69d0f15ac19b4d2587ee0fd46924e81841a392e2cb8180904f16741a7481b8b1e0d3a244c5930911204e2cd8efe901f0b1c7254807807a3e923ffc13b1d591ff618d8fac8fdf00d47cc47ed80ae3e623f5c3631f0d1fa618d8f2e8fc301547ae47df862a3caa3eac6d91db11f4e27f8eda8dd71b64375414b8266052a0a7c133029d0c961898324864f0c4c193416d826a05b21a0c315068105a609a81688df71b6c37d47018db61c0237ec6db0df91be636d86f88fa3087c740478f8db23a1a373c6d90dcd1ba636c86e88dff1b6c37f432b86de0caa3bbc78f0eed1d263c787488e671e3c39947b78fc21eda3d5c7e10fbd1e963f087aa8f031f843d2473d8fc21cf238bc7810e2d1c563ea87148f3b1f543ce47a98ffe1ea23d1c7ff0f451d663ff87588e5f1ffc3974769901e1da23bfc81b0efd1c3640d870c8f4f206c3d347b9904e1ee23b6c8270ed91dee3fe877a847b1ff411e47b3900e1eca3bec8130ef9001640980048a571fbc29547cf8fda14aa3e5c7eb0a551f263f4852a89871f4c26147bb8f9e130a3dcc7c909851ede3e884c28eff1f2c261442b8f7610aa3bec7b708551dee3dc842a853f1dfc14f47638efa0a7a386c77b053d08f63b1823c800b1c3400247158e2a001238bc71700093d162ca83489e3f01547a24f0f863a3c7a324c1391e1d15663708648805715640154f158a0a3c52766c31f1d991bce36e86f28697019c1a541cd827a0732381c6df0e051c1e36f87068e131b7c3844181827606020bfc13b02fd0ef618f83bc82bf04e40af415d827205720acc13902b1056e09c815a82fb04ec0be45d18dc61742378c6dd0de11bbe36e86ee8ddb1b74376434f863a0d3a122c13f0489055e09c81569cb70b2c72d433786360cda139c06504e511fe2cc847e9d8b01947624f5f80c23d7a34dc2ef0d3502de36f80b69d3f01a474f4eb986363ae27d6c3df066d3eae15782ab04ed3ea6011853b03013aa6216848083f3066c74a416b8afe04d4754816a832f016c09d8197041606020f9c1f3054a07e27d3c05d1d5d0cae018832a9f4b03b400c80ac9f4701747d0c5951d5d3af62bd8ea91e451d462be87511d7a3c4a7cfc05900f53d360d48f6e8e8f1d1c14f87e10efd1e6602d819b1ea11d5e3c087568ea304d418a87510f32) (ReplayFast.packedGroup 6 0x45ce8b98b4ca3030afc373517f99ea031c6984fdd9f06046a2f2c5e51fb945f62c986a8a2f717e40f94f3f816e182c79f51799cce3b3a3ffcf8321d108463ff82110e051bce2fa86f2a2ef17e40f85175857a43a28b9ca5502c62ba2813c501204d17162e286d4a2e31e2417c516f8b8218c27aec223038a0bcc3098f5d2296166c741516d8dd239fc7fb516b8dc6072415a5169837a07c28b3c4e70596459408f5155818645523d2c7d50f4a44a28b2ce7f1cb5458e3ad8744a2c302e4789515f818a3c4a8aec1bf20ba44428adc32d07d944a627185dd225145662e581f08fff06143ff80611e25084610887ff00ca04aa8abc0f9022945560608022a2a70b5c17f48ab915622bc2a4473d8e7a1e2a8a8c3f1072a0fba8a7c0b901a94536277832d2226113282ed05d0e7d44b634c912ca29708548a28218a2930cb41d54fc5807e3f128a3c0611ea145160308182a2870c6c18e83a6a2833e7c789513f8032041a321c6430a9144f61d883a700ba3a8a89dc05b02f944e602b8f12a26f032467a5135853a07fa899c32d07d144c630187038a1a1c0a897c65910061f2a30bc6170a9144b63498548a25702ec20680d4a253028482ac40d20a9449e0e48fdca24b396c072864b08a5448e3a090e8a22b0a7488a51218d123fd288fc613044618c288ed11122371d043c283009e9b00fc7a651198f06445e3af91158176080a889c4d307d14446273908aa21f089c87886308e43208c3908300a21b01bc08b510b8d061a342a45109881a43da883c1c503e143de0509094a1e3183430885489d931b6c7644171844e05c2739c2e51ce53bfe1ac8efea1b315fc86c4d2786d6349a872c22321ed426e2a790e4829f15740a750918816426a812c4f321210e6e2b2839a8ffb0b0c812477d80961ff23a7c0330e9d1dee18c877c88570c643bd423d863210aa09bc137047905ce10f8172a16b0b1c85a501b85be406a7fbc2cb21e13f7e0198fde9eb301547fb4f1d863a3c723efc0530fbd0f8e2b683e2808f011c7ac4ff9834e3fe27dec39f1f79209e03488268c93011c324417385e6185c0b98e82a16b139485a510589c20b0c24d85151d2642923fbc16f0fed406e27f901aa2071a0c34690b2a20313fc16d866d20ee0c0287fc50505de1c1a87ec4eb0846149a87dc2bb05f143a627290e8a1f313ec28a417182e206cc0d8861b00ae085a87bc1730c223a0a87ac4f709c21452879c613016d39ce1148e73061d3b1e28a8ec70df93ffe1758ffe9feb14347fa50f189ce0482877c09f169d43b60308f04a1d717fc37950e9813e04827aec2f30c261c12138c68504e13cfe17a850d016e1c1c30782709e270bd47ae43e3807e07b40af43d787ae0f8c26c4eff8afa009c2a8825f1e26125479f8f8a84bf009c77f425d84be0a6412e43f380960fca697c7931fdd34a66398d2f031a34a2873c49d093612545b950e58af61ab42d4414f8492053a7c8cf9102d13be600b8ef8a18f154419443818702431a871ce910dd1438601f856d03da056a86fc58d1ea941a60f39068a1bb00d405750db80ca099c0be50d98a9a06342d350d789ce0b2c3744fd980d23f6286ac4e70dd1430e34384808ad715ac01d83992185434e4f580a5133d43460219084a19f02944cb50cd808a3c5a865c04d06813bd62e58ef4a1930c6c18e83aca18f15ac86150c58af61abc2d450c387ba0cda860c6630de142fe29b860087370e6c36585c6a17b267c04f8a8ca1770d9c0a650b98b22060285bc09f107542d60528120a16717942f88548a1630c8418e8482a15f15ac2b4844ca15b142c3478105090942ae17e87710f0d42a637190a78b9e1362852c4e12049428e07e81030045428627d86db09c21dfa84fc42d0915427618d831f07d1426e26e9054a13317bc2f18548a12f13ec80a8ec70a29425603780d6a1270ec41d4858f1d451f0e38e87c2a12317d41f8508f89c2422a80ac2df20294236270908b1d2614523f1c41309f21cce270908b052b3a4c28b41df8e661f8a0ecc1df052a0762843c227210d422e163809d024142267088cb706b6387a843c16f042d09ee0ba827aa10b15c40af421b8d0e1424383421784360aac10b50838bea0fa283fc61320fd3eae0b78fab04294206282907f85e61c2283ec66f166141ee3048202a0f30bec83bce510df905fe2cd817ea0eb137c3c75073886a038a838c2cf1d2d41be030817ca0db1424768506b8582050c12750698ada056a833c17102f20a32832c80d1cb5418e2b68158a0c31a24383505f8eba3934091505d8ebe080a80ac4fb2029416e0df81da8fab138c3ea50598532093282bc5c1037541561da83cea0a71c543e750518be6179c2a4503989fe40e2827c2db0df941363e28468a05f0b44817504b86461132820c6632081412626783eea08f1cc4373504582ea09d2821c2fb1cbe1ba2820c2d1207f13b43784e85858a3a14373502f89da40ba81ec56f066d40ee41286fe9b7706246dd48118e42204281cc66d0df940de2b6815ca06b10b4241503382c60962818c3b508011dce3b08772a05f17dc74b502d8ec207fa815c599069140a628083b52045409e30486fea04b03ac08f4e859d0a0932811c6ff0f5e1002810c0950245407e2809016a03b0b9410c44398872136280dc67d0df9406607c825aa02f0b7c80ac66f0df9))) (q (q (ReplayFast.packedGroup 6 0x1b32971c6810d164142970c68b21653bbe2cc8eeea5bf105c06b529b8a5a4a6a96ec7010cd6495a96dc49d02314b663049292a5af0b1437552d58a5a15b48f952d38a7211ca968c2850fed4b3e072824c9d1712a474552cd835a372a875c2d121d54b2e88d87fca573054495c4277850a09da964c15303e546a62dd91a8a58f1de40a09168a58b023c1de45eb85ea1b7c73b85eb1d2d4b0e00c8013018917ae2f5917887b313bc26c83d908a94b062e981f2848f0b741235157892a455a25cc2c30eca1dac3bc8e4d09721ff295fc0eb05864aec12584b90ec53a3674687fca57b0ad40a0823525770b0c0759233a4661ff295cc0ab03dd4ade17492768c8f191c21a8244a56b174c82a52b385b64a7a958c24104ed4abe10f816f05d63a0a903c2db240d359e65d8d6702123602956c6e104860ad2955c019001602ba954c5f709e23a5a953c23701d6092a952c2b920a54a8e2e9864b0dd54a8633686b28fff0af43ff525f8b8618c2730ce611cb6039492f52898a164a2294fcf830ff94a7609c813b03654a6e2978618a53307d40e48618a52f0b9c146830e8e4b1c9440a529585060c3a860c4f12181495e14e823524ad4a4e1da840d08013d662fb8f58a523054405581f2a51f0b34946c22b24e53c0e07c8f02a51708fc13c528989463cc2943c5f50dd91d5618a8754a50b1984138502586360c7c90d9024a5071d0408d466189e61982940c42124ff170c31c5259836649640dc463f8c7e1a8293ec4e520a949ee746811aa4f30b941129277850e0c3a93ac2cf0de119862fd86610dd949ce1718281061d49c62c78548a4df198c376526d800e03128f0c2ed23c1477605d91dca4d7192c93147638ed21d8a934c2cf23311d1e3a3811aa4cf08dc16780eb023649963a1876924c6192c126526389e21bc2930c5d31eb313c4838475580aa1d547ac525da4ba3ffa92fc64b23d1497615787f6a3eb47d43a1525b886210bc12252598072421292bc27702c207fa91fd23f1cf9044e03881129e070b7c33e8f032035495612c870102c2180c739525381d60932928c2990405493e32586cea49b0cec635524b83e2492601f8fc0a48f090432e8558a48b174c770420581d64042100c205053608023aed1eb0eba3934921c0eb023549062e983eca2b710848ad520ba416134c771523f8e92208c73851eb828647aa91ec0eb247733ac4038d46a4730cc42ba50aba15639ba918d2311a8d39f627387fc8ee30b2c27387411caa39f212dc237105220ac3b387710e36093412d810b0d6548de01b80eca46b14b43344e7d9fee39f437452338e861da412552319ede00dc00980eca33708a48cd522f857e397e72f82f8a45b06f43bc522b813e46ba914c23709ce03ac3fe92279d1a0932912c8211c9a1ff2911c00b002601ea742c4e71d0948863328548a35f139c16591af1fed487e00d800d015d185e190831b0899185630a8616a43b0aec0ed521b803a003c056521989de0fc426984549fbf0d4c7ef52179cd643ea90ac0d707f2033a909c50107f21bfa908c72f2129483e04e8cf4a41b1284216920b865a3a928cbc5af232d482615f8501240f394c37f52059b9236440ea8ceaa40710b425084ef065a113207dc10101f6008a032d20100ca084a900c2190426165c0c14ebb89de3aea8d5cf6b006a00440564d2ba35634ac06380cb19e1462e05c918aa3ff104465d51fda27201f28fdc3010f06209480f51f98e82422a6a2c1631a89406633990188f8b1f1423251f7886a13628fac739022946261769188928f251c4a58022a0c30bbc830504585da41128f9c1b30376016c75351f1a2c6076a829c2db05fd05960b3816520a547be0378118a3db2094813c2e1204d47ae04e81bf03ad47a62518e56a3cf1cfc41286090e01479602b807a8983142c095446989fa3a6c3de8401098211a272fce5f1cb541ee17080bb20f5478e27783e8a3c3142c082812aa3bf166435051dd881a203a417ce4d105d476e174830ea3b3458c0eb51af8e9246ba8ebc09d2349179630585e4a3ab1334262844ea3a71354265844ea397143473340d3881a034a8cbc59b0d9d401e0e2821f03e136ee80381189b2f3dac01a91969b17362c6cb8dbb1935362e8e5818d031e362a8e8c5b10c65408e2809022a39f015c02d8212a2f31b747fa80b70a1a164c8bc51cd993e36f40c48d98a39732140c58c8aa3930b94110830e81a702ec06951c78a16040c09551c5802205f28e1c5f70c61047604f811ca3830b2c87451bf859639828dec59b0da546ee1ac8caca37301c424e8116a36f12cc64c513980b244e28cfc095233d46d664f8d55021235ca8b6c2cb09ce45b28d9c10b18fd46c631083a8a35f208c37551ada2fe327a40bc817104a406a695cc731992033469551ab98e6319c0648c96a35316cc2a44c899912323a8d3c58d0d4146967fb872d019d468e1709038a0230b2c8088e60a3431db439f519f9c9a3fda7cac0571f29467602c8106a3370b941874f8f80b23e3a8ccc2e7061d465e00880aea08b0404822519585ee04ba8c9cc9f227636f28c8c083231f01bc64f518d8106327a8c5c0ef02554626347810504f13eb627183c90dd119de33b867b0e1e3eb28c3c00702f905fe0bf8e9f02fa01942434c899912062c660518580e202ec8c1c41101a9084628682f50421) (ReplayFast.packedGroup 6 0x308a565c353033e020a3aac1350ea915de35693a718c511d635586e10dbe309c2bb8475186115de35586ad274e30ba0b6c16d186a0d1e0cf8572843b15cc5dc416d863a1b8c15984d70dc2134415684cb0dbe0ac409c8313275e15441b98d8d26aa3bbc2a485770b2a3f1c024806700c601741a38bb104fe08745d68bb317922f1412a81fd026a2b1c565816d0c0a19d47bf4fc7a75e0dcc1a98bcb033e3f1a6c6d3af06d60dbc1b98353033e09d46c68bbc84eb15c42b6852d0aa20c4c15682b11e1e3f24024806700d201745d88bb3177e2f0c5e38bad0afe4e8c5e285c903fa4ecc5e493a904ea4e6a9d9c1350c760954295875702d94ec60cf8080a75f315c938c1390ace49c29d1c62527454e6e37086df0b324e6a9d6c0271a414d5637186e1063a4d523f3c31d1885000e2ea80030fcd4eae37086df0b361a7a9d4c6e10dbe1b0c23a51df8dc21b7c8ef4fb186b23ec29d3c6e10dba4c4a23ac59908ea1a7a620c551274d30fe61f86ad18814e9e1b98f4ea74b1b8436e86c92625067e610819f18254e8e37182b3055a1b7c2ca8ff1042618629d0c6e10dbe1a7c350845904a23b629cfc66d18c923ee49c866f11f53b6676c8ef6a4e31b8c370831d24e11a9e01f81e50d4d4e761e58328a73711d4354539986ce0dcc61153978a9a16929cacc43272730d41ad8bca9ff73fec5df8c3906b6309a7fdcffb17720d946114ffb86ae0dc45dd447788ee3fea607c595181d30ee61d8c2906b62f029c8c1a301054e3e21180b30c4a33d29c6c56f1cad4b362c58597036941de2bf85a89e131ae478445ad89de16b422a4f918afe3e427dac2cd0ee1369617487068f831f046d28cb29c07094478f46bf8d7e388c70683691c49369670683711c491f063e08cbf06b638623e0c35706ca32aa35fc6bf1c320d5471946bf86720d749c743858d821f041c28ca1073e4b3404143858d7e1b046fe8e030f821b046d28df5070a11fa6d2c6c11b961b040928d3307ee41da3e0c6c11b961b0435f8dfd1b4a32843e08e03821a35ea3e0c6c10c5a37e435f8da51c060d441d4446f8f8211ba701c47f1bea188c1fa8e029c03010c0ae4da5a71a1ae436086bf1bfa37bc7028dcb20ee369422c8f871bea11746bd8f871bea0fdc0928d329b4b06b42ad8fb51bea369419287911dda3bdc6df827300b635ec7b7810b1ab136961df83c5078e38046d28cf89f6b0e4c7da4ef78b123bda9c6c6c11bde1afc6fe858d06a64e329c7ce1506ae388a83bc62d1bf139be16d84ff20ee411a17dc2fb0f061db407c8e6ea71b0d5c1b88ca11f4e37d29c5c4e908994e2626984c908994e1e274844d270b1334293538389de11329c0c68f08ad4dfe0418cbea6fb13ac79d8526a6f70b3c3774e5789d2127c72b537989ce14447488e5aa4831f643a08e551fee435c04a92409e0708dc7815181901a46029bbc5f524dd4a169378ff50bd24a129bac49b0a314dce16786f2a6e30bdc992536f8b1e0d229b6c2b905f94dae161811ea6d3018485c536785c236529a6d34d06e60d9c6e651c3845e470a08ec4e502393bfe0268efe829f00bc0a750a5858642923a8c0550ea136ae02f8daa9b6f0af46db53658d1e120281dc4fb207614529b1c47726b14d8616d82d905ae2b2a65ecca706d632f29afc2c90dcd3ea616381209f0704ec7d44a77a16a29da6dbcf830241325e64b81891b6d4d7673f87d4a6b74704559535980ce0d3a9abc011000e02b29aac59d0a914d4e24c8a96a6a3126424789eca69f09cc240534d9ba20d6c6eb4c939936324c1ac8c94a697134c2648450a07740ec3eb53499daa0c02999c13926654d1e0c68bf2a68b0b6c76453438932126c4f8534180e2045a99fc3731c1d4cf6270880ea677216c20a8852a6730c842a2853b0d42120224bca59092e290299bc3210a8a14ec350848aa66b0af40905333827a07c2823c2bf20a53b1e84b89d49b730b6c8234d9589f63b1a64ccd951b72062464c5331830a1202995c13926554cbe29a85430c0142fe29690bea65b137c26e89fc9b47126c247849916e910fe24d8da2887310fc21c4a8996ba42d4544532b827606c2994c7412169363602e8fc6991b37fc6c6818b031e32326c6cc87031a3632993c5790b4d4c96287812ea08f0afc823503399e607546ca4d7185ba40ca6a7cd71193204246a7532389361ad2990c2bb057e26a298fc49900e2106c1bf513f802244fa910c5450a761a9232ec65d24414c7690b90b4a6370b6c729ce53207149be278926e81c303840955319837e07fa960c04720c63c641f650d585961d0472a8ff721aa025496053178e7e1d9416180eb0ffa093426d864b0de14b3e32592ce84c30ad41308212a62b05dc0dc53138ae219a2988c28104894c3e2b6815e81c3038415a530d8d86378a985c2f52242086c083426fa5864c1a070c26f01c142ae16b90aaa61300d477e526d801249b2321ce670c861362070c0e1260f191412253058e8239f296cc50101764b6289ac163226a40ca981c4f108994c0627392caa42348443a252ff8176035297ec69d090d4bee2858f30a017402c8318f190c92400490c52f9a016418c37752f7859e4bd61719294a5e70b3c86052f19a624bbe0fe8dbca5db0ae412652d1847e4b42975c66b0d994ba62b581b4a5c31a0497052e78d0210cc24052e58c96)) (q (ReplayFast.packedGroup 6 0x82c01c8d2484bf0e44040420b84160c741068047033e1b8c370813917822f145dc854d0b2a0f142a48571178e097c13a87ef1a3e1fca13acbc10afe15ec5d98bc900d23a047a88c0484bf1ab43588bc9177e4ea45db420b841a011c0cf85c904be2f045dc854d0af20f145da827517563ab43c887950f261fec3f985df0fde0fe45d683251766082c7ec432597720c4c09a870f176e19340168bc684eb0834203816d0d4e0fe45d6425f80ba195a106c043275e31241068003188609d45e5420d808608346248c450a9a0c9412f8c5e871306341c4425f8dc61b7c2ca86190c4a07ec12f9347008e2fcc1c4c04b1f210c961068c49180a189460e420d989208346028c49188a2ec4106832517960e243c98c450a9a011c60a8027175e431c3f68bd2871315e42a6804702721fcc2d190d917ea4d542b88c1f0d623aac1c48c18841b2ec41928579188a1534023819f041a1fcc3f887930fca304c12f857717722ebc5658baa8aef1e4c622854d008e067c2bb877d17ee2ebc5658bce8aef31143c9802d008e15dc2a68c010d8a07ec1f9402d833e3fac01646c5985e2f9c5d780631ea62f7a2bbc7930c961b12106cc450a9a011c2d186ab274e0c7462280470dc6135c26884cb027215dc5dd86b118ca3bbc9d487df17f64364106847497772f1c63090d90fbe30022bbc6ab0aed2ec61928579188a15340018047184630245dd8c1717621e4c3f990d90b462fe435587df274e30fa5d8c047033e2ebc5eb8acb83ca3c623f6c3bf03ca02ca192c003188609d601c805d071a4ec212fc19f09a213542ce845700d23a541348eaf1d460e24242420d977e0e2413a40438006310a016d3a523a5000e5d887ed0006188c60940038fda000c0b6819f04be010c87081e717b60fdc5e6819f1a862fcc016819f031a0c945da404384be1fb4016800302da1b8c36f8639041a315c1fb8acb0d4e2f3c0c68bab00862f4a565c19f17c62f340c68c291759097e0018acb0c72315c36f86e30fda083461a83f71d5a1e4c3f9825e841b08342cb861884bf308461a85510afa011c5f4804304bd2b2e001816d03ce304a3f6c3f518bd0c9e1e38bd083cf1b8c36e856d03ce1802192c0571e5d010e01c87ec805b30d4001816d008e067c37186e10272010c016856717620f1451b8883159500b601680e509961354192857108a90c9602185d3005a00c40018047033e315c1928f4d0c710c962ab857d0b4e1fcc3c98d21175e2f62021c003189200b407291d3005a0394001816d008e067c26584d508aa010c193832517fa28dc2578a4697fb067c0238327064a102c5fe8a3d095a28ea5fec4af0956294a193c4a1093e28dc2058a3a864b011c0cf86df064a0c9c5fe8a390956102c5254bfd8dbe19b452084ab0816295a193ca490cda290a192c5710dc61b74192860103ce304436f8f7718150c9636f8c511eee391a021c57d1e5500b6001816d008e067c26586df09aa2fb47f5844d1762010c01683c7146e220c5248327095e12843c88a4714861f943368bfd064a15f46934bfd8dc61b8409c8567159716c42a443258dbe31549d586a31c062ff2021cbb1033e2fb47f584d509961134001816d008e010c5658c53078a0c943c987f318ae15f476d4c53833e38042b6900117ba07946064acb8aa2156c6294043808636342b3819f159643847a68c0c9b1b159c023819f0dc61b8436f8139078a28dc4418a49095e12842a48a47148616349cf4c2983ca3c6a5d8c00318912ebe016939c9597067c5ee906917a120062df91428007000c246819f1596000c24684cb09aa113232bc039033e01ea001cc210006195c63247df8dc21b7c2cd82690d41195e62793a50996135422a86c3043a011c0cf86e10dbe3804800854b0a5a15b4146869f04d211647dc865718522f046288bfd004e3bdc3cd8c0b0f26079419483cb17b5195e5e58c03031a4e8212fcf7f0b4d000e10e83391842195c0018fc70759000e32b8c210b0a087418a8047033e4e941d18c3504be2f045e385510d5a168c3f987f10f263bb47d887df175e2ec40018e0084bf30d410e8c570b0a011c2a8825f1001195e6108c4f0cae30d2400c0471b1a168a32bcf49043a3f240cf8fc5274a161418a84cb09aa000c700845480071544023819f0a5a15b47f68003178e316c6008f4f1d124362001c5510c761ab42d187f30f2620046208f8b064a195c0018bc29f93315c0238585033e15446c685a30fe61fc43c98eed0fbe31040418bb09f8f132c26a808508993f1601c83a304f93dfe5e5818d180536366c68c38988b31146094f49843a315a6c6d3a5184131163158c5c9873315c3568c62986f132c26a844d033e2b2e7f591d28d8b30d47a48c62843b18b4609404786a62b2c0238eb91b1905b60cf84d709960fac87083e8808f2b2c0b693950d8a0874565816d088630dc1ef8046986f31145dd8c3706ee30e2362c21d0ace0d4c0cf86c50b8e162c02390e11f8a07947bf83970c6931166228bbd06ba2efa622c36106ca31127bfcacb1b1b05b49ca4047833e135c2658d8d008e0fac31383f08d8b0874565816d033e132c26a85730d8a3fea6c6c2b309ae0a9c26585f907de18b40fa421d843a2b2c0b6819f0ae630ea613d39917760d645dc421d82da2b2c0cf8c2717760d6410e4c2782da067c1b983670ae6) (ReplayFast.packedGroup 6 0x3dc13a8353002e09947b387310efb0d6c65d473181ee0c74711434786e646ea132c0f704ca09d42a0853b0a660c742a283470e621d2441190d70faa174c1e588ab1a0608b41ad835903e631b40d38d0c8e6303dc1a382cb1485067e18d85190fb21d0472a819f1fee435c04a85d307da39f4470472981ee0c6c70a831d0636383413a835306360d8430b8caa84cb09d41a98017001e020407b827504ca32ec18e872906aa32ca394c31b1955099607b8275063a0c6c39887290fb2099428c836d06c23832132c37104c91ca613a831b0e8239543948ff721ae02542e983ed00e6220a398c27500e62222394c31b0aee067c70a40f78e5203da32bc657237d1ca613a86c586a6185a07bc0f704ea0c74010800f063603b463f8d6306b6357a07bc0f70ce303ac4734389a6ba42d207bc407063619c41c480f68d4f0b3411592b681ef146424680f68ce309d41a984268c2f005c007807c8bbf149428e85211892399a2adc5071ccd153618e8017001e0c6c21283a9074e170c03d427584ea156c255854c8ab7022413a88e70bbe156c257923f1261177e04488630042005c007831b003a13bc2ef894723821d244118e5b0c961df22efc08904ea12bc49884e7126a208472687fd11cd156e18d83210bbd03de18d83211d4a168c30b40898e62139c18180f701120c6c1c4c7d90e8239548df8ff71cb6435c07280950623192c1c440f78fda03dc3ec819f8e8239547fb83cb21ad03de39884e70605029e362896a81131cc427380890fde145c27a8aca811320c43f6873104ea0c4418d87d70fb21f6c74d87bd0e82395439c91bf1fee396c86b8031033e156c52386a70f221e544a7848d09421fec394864d128a039c27b80f70ce2029c04380891ec2100207bd1bf01ce3fdc4188311012e001403680f7022d2b2e18e83210a32145c24684f709f625148618958897b12f428b4a49813e404a30bc4ef0c2d291e25786a692c33a4486b47efa6ea253a3f6c31b0e620c946f7812f061a374a192c7ed0a460c923f6c31b1c291cc613a87ef0e621fb42578961080e0d1a4b0c7310fda24c416584ab12c220847268a43a1d2218a4b0c4e7126b1e3c4734931895625ba3f6c731091a139c49885770fb21fb2498c73109ce24d43ec89309273104c42d4935882624d2338c0990bae001438780f7067e19c42364935880e0c6c3a08ff7012a395486b85d307da216a498c48d0fd91fbe2558730868f252c27783468fdb13e428a473186361b942998021001e151439886690efb03b42294731880e2002362d0b1063a041499c46b18936123c4b0457785961d0472a8fad1fed11d624d840b129d09d62bb893508ea139c18e832104ea1ac428c851709ea13dc27d893112821204343849b12711ac623a831b0fb21a9e3a08e55224a46fa13ac577126a11d4203840b04ea24b22efc5df0899195e73f90d68a9b0c6c19084e90a9a177e2d1844e8aef11d418d83210aee24b4275844d1d4a168e32580e522cd15de4298475059643a43a488231cb6192c2a6c31b06424e2a23ac2cb001e00742468475125a153442980af013e43a43a087490fb2208c87a90d7126a0c6c68083c50a4a34422abc6df0a0a399a2a6c48d08ea24b42a682cb09ce24c424f89350a2a1f643a090e910a5153627e8931093e153223ac4750aae14942a64557868e13ac2a6c4f9126911d62a684070a4a11d449a454d89ce0c6c1a384eb126a490428a4475863614649bc87d90c961d0472a91bf1fee435c07280950713174c90c4347863e0c6c84e83eb0ba60c9e04a916c864b0c6c61a851f1ccd09d618f831b064213bc22691e307d6192c2e98095235d099618e831b06ee0d94703425f8842450a106c2651f35082e2a985a683cf46c42e341e5a69a324a0cfc557175d05b6345848080d311745f7404785961cc486b4043873e020a001c347000500b662f83f51885000e021802d00d21674938800300d608342038eab1d4612841d8402d82da301c106802d008e000c021927102da302c9d687930fe643645f9416d808649c462b802d00060834203816d008e067c37186df0a9a07945fb857f031a012c86c83890fe207ec3f28f8903ce0f245ea8f4d0d4e14b45f2877d0c3230b20f3c251008649c4001806b041a101c0b68047033e1b7c51b8a49076212349cd84751862291c33e84a9148507960238003005a08349d687930fe64364601402d841a067c01681e718560f1c5ee803f181a07940ab41e7805a0834203816d033e43840f38327041a101c0b6820a805b0834203816d005a30ac105c1e7180d00b60219271041a101c0b682750006009c035804324e20834203825f076205b4023819f0dbe154477387910f261f943f9802d1492082c99383248417154401680430006011c1058bff0afe012c83b8f8904a219bc9cd8e46841715440168043008e04e49aa857118b6426c72393a9183500b6021820d080e05b4023820b03ce306c01693a918b6391c2bd86ad0b45097e021927100060834203816d008e067c51b820b03ce31440c68eab17fd082e0219271000604e46058c0d031a15b49aa8bf28007000c10592711885082e021820d080e05b4105825f1786079c5da425f84be30da192c31d041a101c0b686e30dc204e42b681e7181e152212fc05d0072067c12f427598a2079c605420b833e)))) (q (q (ReplayFast.packedGroup 6 0xc6c190808901da26247648967089e0b7c26286bf12052fae5f2840711e32ec407b88f097cf0b7c7644be58c3a49ba5d8cbb121492f8e0e685410a761862464c50f084d222618e831b17c5218e46481cd10c6180c4444be380e22eb66558be3196522264c484fb09c203dc764851705221f643a08889023d218e203886301ee2eb25f1c35919812f7e27c85128aaf048c274855697b7000c0f84795984e30ea053c265024613ec27b8795014d2f5e89187d8931303dc4c44bd380060acc153822103e122ae11088aa97a313844bb4bcf852a1ff25e2c0f710d5252e18e831b129642241ac897d86ce32924a5c31d0636381c1a38e1e91c30b4495448c9a1d64092460c40b0a2d07369b881cc912703dc4be488981d623c243ac2f504351ac647090b51131079e85288c0839b07343588889264a143429d8533063a008400b800f0636007476890f31fea03140c08f131f3e4c2c43a82cd23b62f1436281e7075a220446480bb1a5121d600e8017018a14cc007815b243621d4439889300de02ec63948758a76005c0c088751b161884695487590ea027405d8cc89113222426d850d0d6207344a58533002e003c992822f1da208a40ad8e810c4601ec1868c8d10e621d405d880e8d63143c3588231025d2f3605080d28d634c942998017001e007435882cd02be2f345e780c517a644845e84bd38b863fd47868f1297a31ac41678bd10d8a24d25e8c50f179a1a6c2594bcf8502184c0b78e72979b1ac40078533059a057c15282e90a762f3414385c123e641fc309812904312f3600b853b1786184c75386b10a660b34007815f0612005c00781b303621dae2e1807c8d634adc9398bc30c261ac400b801d018a1daa5e3c4df09ba25525e1c2e91da21c142849220907702ec949476b8a661514334831b178e3fd4789922108f2114a358c4f1111107364a586df0a8200842a2801d109a0ba407b886b059e1ac4118927723b64c4415a90f3039a1dac37746b181ee21ac00e800f26e602bc42d84f90a76005c41d86b11786060c83f86130252085a5e1c2e9059e00740079373015e1b7c2a085330042003c2a2801d02ba091415a81cd0bee07ca358c2e9059e138494a869b0d62211c4bbc51312e73a4c852483b906e14cc18e8017001e0074117822902b620ec06280a5108e050c6d48ce1198e18941fd8ce292df13bc22a494b929623fc203831f063617e48f1494b91fe101c4a2c00f063e0c6c00e80ad127313bc1f548ff881624e2473c143119b08dc95d48af81d60452444c6df23951bbe16885f70ddd1ade2d086b690c713cc4a2481d8b7e43223f7d2172221048e091812e8ce30c3464241238042003c07688af0fde218c473867111fe08dc091467191ce19c4141896f1786354c3b5c5330a8a3d6433444b98bee41c2091c7ef10c625dc46688e7058619c429d8017024609345e1896f050e0a0c44481811a8a23fa091c86312ee23344738533001e1dac726881d12de0a1c141815d11fe048c16e81bd097120763b4881d0ed6393447386711786252c8df87fd12e6136c838494b915e239c16185d30bee25cc27386ea824722bc16687ef11ce0b0c33881f103de17dc04a897309ce048a457c7ef10c625dc46688e7058619c4010800f115e06fc4a58287050203b44b788ff046e0b745e1824d0eca2fac3bc4bc386360c843258653178625ca3b1c7630495252e299800f02be22bc4738671004222240a180ed1a7d218e5e687ef8fde25cc4bb88cd11ce0b0c3388231045e4dcc4448863115e252c8f5809d09ca417a5e6c7ef24d225ca3f7c6e50fdd25de5e690f312ed2f363f786db05ca239c16180210a8a1b741678bcd1112089493988ff048a08dc16f82b5245a4c5a5e6c2cf11ce19c42998021001e00740c3815d26e608a44a58bc9115e02d40a180a501da333a5e4c5f7220d2f1e010800f01d92f0616d8bc0978b008400b826b1eb52f0e278845497830ae47294bbf9cd6047a5ddc2bf22a52ee62df8638976742d45d8ce930a312ebe49680a5113d2eb6209886a9757189405b4acba5263a6c39f4a478832145a4a3c0ef021204ac05c80d08a9b02ec66642658a9a09924a2c31f0636420a132c94504ca1b14007831f064200744a3862d0a3e189c2118853125a136436e82a70566000c49e81f1113e02c42ee80a117b92516362894494870b0c959455b89da1b742ad496b89da1414293432584423a3a132c31b063a0c941d3896b0dba09924b5c31b063a0c941d3841f075a007486e80f712aa21ac04f8be104c90c96362831d002e003c4a3840704ca0c946218c4f18ae01f44298bcb00de3bfa4a3c6c51a462516276893581ee24f2498cdd91b26075467748ab85ca3bc2418c31b10620d5c1b18e1a90630c7418d8e0d06de389a3f7c0f712e51cc627685030a4d0f2e0ea83ca8d8b1b1439843cb879622923f6c50909b11e56331831b06424c0a398c31b063a1f02132c31f06420992394c5c1044e18c235fc31d06424d9213ac4eb213903de13a80f7033f067c18e831f06421afc2ef851d0a420d5462184d88d7f1afc0cf831d189e0d5c62146bf863a0c7c18d83210d7e0996291851f09b1067e18e831b064a101c35f831b0a3a148461a8e6681ef09d418e831b01ee067c24686be833f09d418e8729033e0db41aa86c51965067e39480f7033e) (q (ReplayFast.packedGroup 6 0x1f940fe804f02d114ee37186e10aca3be4757444b8b32112c7d38bca889711fc5f78c2127520434627431f88962fb218dc6e10dbe469a13ac00f02761b8c370836306ae315c61a85910aca1522132c00317e20d741b183571892315c61a83970ad62f840158c5c83b3164c37086df1cf61aa422c834106c60e1462b419f8a5a1a7a091c00f030e000c5f886e30dc2304c0418bcb031e062462b8c031ebe04ec2c8862917d215242b2862d186a317426b84cb18920fa4065836d078a27aa07bc41306050076216849f0899005e0a181d8801f005c09182650bbe067c00b812301ee156c203800f063e0c6c00e840d10e63a7413a85f90159067e00b885b024503de00b8123033e03dc206893d125a40bc812419f802e067a299c4e121f211d676a83ca802f143c00b812e87970af482943a185de1c220e6c6dd0569022669892ef1bd1008617282211d05005e01082cd08ea1afc01082cd045e466400b800f00f614ec01082cd08ea08bc97a80891d4e04b409181cd0a6605748e68017001e01ec447887b10f23c0c442854107960e84440454189522072044c021059a4bd4044853b05ca071493c914a88eb04b4091847511262f1424d841311e1148627d8a4688eb238401040a7846249ca010c12d0246138401087d90e824294423812d0246138401087d90e82422c8528898804304b409184750042101c04485170a3213d42468ed1014d11d6096812301ee2f143f188b888e303ac66943cb9102222441b43a18d961b1218ec231050e415a12fc4df26bd06666448189031e37120add1f90fb102d64378d90816316fc369407f859e49da010c945025a048c1e5877d07960c7400b800f0636056c0108e211c2602c403f80b481630c6c0ad80211c260c7471080b10796022429d8545033206bc143828119722f0c350835b128223ec723419982b600846fb40b599720d6c0cc40218a66003c010815f08e9008609685410a66180405883a10b820f2c05a86c504be0084007831f035e12cc07684f108e2359a23ac5410a6614ec30082cf016218a41d092730796005c23a8ea70c2e06c21d0c3cb0162150429986290c0202d436282cf0a76171c3659198816b003c00e80b5175e3442058c3cb0042005c007801d0a420e84118822920d202c403f8f831b52252c4408baf10d514860ad83cb063a0c6c7108e131c6a0d640ccc92d113e003c00e80b11a1e214a0adc0890ba618bc2e980890c6a0f2c29d85330462171c979800f0a6608c40ad8da9002e0f2c03f81990d610f2e18e8017001e0c6c1e5852107550f2e1e587130c523772389c3cb01120c7400b801d0c6a08a40628e231c720fec69b45218a420e820ccc229033232ec0c48dc08a4308c403d4475845202242a085330c6a466c1678600879704b447f81228743022431b425f825a048c2a085330dba0e84362825f0a4218043898795079611d462543cb825a048c12f852107951e562a086dd0a6618041e58c468e27150436e85330c021df444f893d125a177462345218a42097e00b801d0fce03141d086c5025a048c12f889f0fc6214a12fc089043a0e8436e85410a66097c30087128a3b0b8430480bb20450e8628e87e70742218c28e86dd063a0c6c21086170f2a24d2431c7e7002e0074431851d0112150436e85330c021f9c31883a1854e134415686df025a14ec299831d074218b418786cb0966171c9398125266d218e11480c48fcf1f9c5f4808907f6317a290c31b0996148228ec4cb06360c7c28e88628e331c64374486381120c7436e812d024615042998601079630f462c83f5188d0f2e007801d0162000c18d88ff1b5230941e58bd8909b0acc5ed455786be0de46514321992e36a20cfc19f024502260448123064213ac21182750bf20c6c290c31f0a3b486c1f5432190c621cc43185570112048c13285410a66003c00e85210a3a02bc42686011cce0c8405290b686430c6c1908bdd078a2f52426c22f1105155e2ab884d09ce218c4aa484d89ca155e007801d0aae243c057884d013e0224091840d0641220e73382a70566000c0f7487381ee2552437cdb50316371a435cce903163432358c883111a177443945578d62155c43189888aaf02242ab48638112156c09146b18112048c358885b81ee156c43546b1906203dc358483185b636da358c0890246027c4aa809d205e2292190c2650a4a09945ec85210a3a399a044c6030d6220c427093450c06218c358883101120c84270890f09f63b2428b829117ad200605c92928643216c190884c81132f8c41880890452377223ac48d100211d2418c86311fd1df699d8419083624b235fc231050e4662358c1cd10c6256420588630112003c00e86b1015e3442358c1cd10de218c04f895883cf38543be8e228113218c31281cd011222f44c440898112218c270840709f6145c3ec874103ce253c44990b511c222d20f3c60310c6101c35f86250c3a138476484fb0a2e1f643a082e1001e00740f380af1d1e441435846bf8112218c20381cd0c061afc41848bd92b2003c00e88e1016a22f40528cf49063253c48e832113051afe2038863039a126c28c87d90e8220c435f88e109c21ff43584831924e235427d91048d7f101c43181cd0c062f1c9a28988864313749a2408990c62f945e38621080e07343018beb091a20c42478021001e) (ReplayFast.packedGroup 6 0x13e4882403380b23d9a016c4e71b6d0096091802518ae00cc6218c2109a21354016804d0d821b2c02f8481189e04cc1b28357179630d40d7803b04f90136016802518ae00cc6218c2109a21b7c26a804d009e014c627836506ba2f2c62481af1f7a437c52c8497084612042488b9a80a7014c0128c57184200cc621802d009e159426886df09aa3edc632806917de122c2318a50809f30d41aa831e809b00b40128c570066310c61084d109aa01342c6831b009e09ac241805302d10136016802518ae00cc6218c2109a2135402684810916014c06d8069873a2f2c1b0831e809b3194026802d004a315c0198c43184201a45f78133189e05ac0d78bcb272604241a5416b984200cc621802518ae00b40268c6500d204cc62782ad056229343378a2f04fe16440b4c39b01b504ce5f78c65055a0ac41b282751796300c13f81af04aa28ba034c04d005a009462b8033188630847628c0300a629343378f1f0ea61d340348c4f06ca09945e54069805a009462b80331886308403480db9e424e4a034c00317e211042218c63029e2fb2027c6e10dbe163434f404d8066310c19d802d804a315c0198c4318421b7c027845900be00b4601819d275629049cf8a3c805b30840128c57009a00b202fc6c10d96319422d8c4e805b003c0128c57005a317c2c5804f08b200cc621800317e21b8c37086df10fe29042a4854b0aca30d40f487531e3e094433e86a918c900b60128c570066180c609802d0c5a3122029c02518ae0134610404f804a315c0198c431842013c02f8c5f0b06014c3cf875700d2300c02a8169182606ac36f8609148101a626884d51d8a122c24186c30fbd014e77b83411806014c7628bee80bf003c027802518ae00cc6218c2100062fc437186e109a213542c5804d10fe15242a58565186a07a43cd8ef718063b1424585b70fbd013e0128c57184228e4026c1ab182500960198c43062a30840018bf10266134436f84d50aa60094627836302d6317c0268c650902116c3578b7916ea013c51c82850c0a19dc59c404d9842000c5f8804d0316063c6018799179501360b58c5f0066310c0128c4f06c6308436f805f0fbe300c02686a304a209ac0348ed8809b00cc6218025189e0d8c2be8459009a3bda02fc3630afa000c5f885530d561af42d48c630fe61fc43a68eed029e11241fd8bed17de2fa406d826b00be1d440838c0308b21e648658bca82d700cc6218025189e0d8c2be8c2100062fc437084d10dbe13540b58c030b2e065440982690f321af43548bcb18c611640c790cb1e6a1faa0cac00f0dc600cc6218025189e05ac601859702760d8c2d084d109aa3194240845b0d5e2dd432e86cc82d70d8c0018bf10aa6062c02a816b18ca431479a8f4282d701540018bf103160d8c2be85530b264e84355907702d61fc41288eed03b10096012853b1795009661080250d861f7c601804f0066310c2be83672742164c62f83f5189201347ea90ca809b000c5f8879d0fea082a012c04f0066310c61084d109aa319429d8bcb06ce00945f7848b08c61f8451c8195180500960198c430a762f2c1b3800317e23194027857d03fa300c1058367009a000c5f880250afa1fc43fa87e51dda0aa41f990cb00ea116405d8dab17d107f60018bf10aa600cc6218c210dbe099c0fe8195832a304a0fec3670afa2904516867d0cde3cdc865404f9842000c5f8818f0a8100ce0918c21009e313c01981fd18ae163c792844307362fbc5f681af02122f2a0fecc21009e313c01981fd17da08743a687f3089631942bd800317e2154c2d08441187216921a5c44317d908760018bf10dc21b740a78c630d923c1a0fec033009e110c6274033809e313c2258c65186a07f429d8bcb0066087462b83c106962fba1e0c10917da000c5f8855f088a318c6d78e89213507a63c98dae8067304c624853b179607f461a804f189e112c63286e30dae1b7436f854517c2156c51f8a41006628dc1e183c5078231740f490bf0c0218a450b93630ad2187c62b87d517de318c62f88210c76426c37b87b70fe20364230877a806707f40018bf1186a157c019844b18ca135c26583bf07d218a462b857b1fa5156e0fe800317e230d42af80330896319461081950356300c62b85870ab60efc7e9455b8896319461081951806161c0d58c5703fa30d40278c4f0dc61b742ad83c518ba07a485f860126c615a45f78c391d79156e0018bf10abe00cc7e94545989230d426b84cb012a03341e383eb13d514ee29d8c2083fb30d461081fd18ae0dcc2a0cbcb0a773d0460941fd986a07f45e5836d063f087462441fd8b1e013c6278c210996135402e81af1ef63ca422a404f8896319426882ad05621354246804f186a07f45f7848508be209c601827f04aa2ce41b7837118ae3e1c5e541fd809e112c63281fd1fc2315a0fec00317e230d42bd86af06de3b9469787f283f300ec774404f8896013c2ce858f03f2319462b86af1806123426882ad056213545f7848504fe117c12a8b4502160c7c366404f891a112c632800317e2134426a853b18ae154c02790c50fe21f940fc8bef090a3c8c4138c0283f307e45e5810f219a2fb20fcc0671ef1013e2258c650a76315c357857b091a308426884d506f60dd45e58c4900ba3e842b58f0f069e317c62e8be9090a4e5c0fc87f11806))) (q (q (ReplayFast.packedGroup 6 0x23cc433c09d2485218e88d91748cab0af41fd46018dba1802327c2bd09ca047a295c6550c9e14aa419c7410fb215123f5c10525f51e7e17e8e5f0f0a192c3a087eb237d19a632587ea826309dc0988535001a007c2a3866901da395a33cc3cb0f062094280904e8ceb07dc31581ee8a83027404f88a2826304c413b853d002a151c4298ff51d461a9405b801500361e7c0628df51b9634cc31283f71bf104c613b82bd0262218c16d8541106625e44ae84ff09960f2c0238e5f0f06155441286ff209e172433c8675225d150643182db10ce15044b1486790c60b6c15e91011cbe194c4714863930a25fc91f88f290b7141487e48538a0a41fa423c4df01ed20de2838f84904f01cc650481d86763422409c49b212d204665f8d83021235a23f0c7e1001a210c00f80ed01d635523fac4f3250d1fc6281849f0a4d1fae0728e568fcf4a0c39b47e589f61bfa3f0c0b507ca1f7e13b812e8ed7027408d46fb884618e22e8c6df05ea39da1f2c5d107ca02d414545d18ba202d4468889b001a007c00d80ad01da02740758cd68ba30f942e886fb0ed6225415c82ed11220b6417c8783104a04ec09f879f11764404454810504fe19ac82784b50d7d1e7e00a801b1fea09ac8af46fb85da04ec09e813f1ffe0854092860304fe19ac30986fa8ed7003400d80ad241d1bee3b583010f06209437d82db0f3623ca3cec41317bd1e6e15d879a8df70aec37d88f30f3702741fd476b91760b6c1808e510df51abe26f83010f161eac07b45d191d2003400f801b015a1744076847181d633421f2c76b26550f7617e88110d6902d617380b4864310dc1f241e5884244ca05acc13027a04fc05a82cf056902d605a813d027e0c2415a40b58642079405a85350a8e0f7433486af1c090f762e085bf07b902d609d813901690f760068015010107960f283dd19ea04e40ea8d9887bb003400d80ac8643079473b830926560c841ee887086434cac006801b06421e6c05684708f3704e40ea8d9088e304ec09c8ce718ce062466e4321801a006c05688350d1221dc006801f01da11c20f2c1e506411e6609c8d988ef70dac7e943dd861204ec09c8d91192206246da432190ce210c273922521ad079673b853d001a00546f3932f0642189c1ee84211d5e01f409d8139036a362c0f2887e8643003400d80ad0ef60c24675932b027604e43448321019a32423bdc3090ed6003400a807a8ed7003400a876b25391bde09e813f059a0ad22ffc5ff05a24cca300c2e7059e39da2e2c2870b8909de09682770c02234437b88ed057e13a43bd88cf05ae135c7f4460184ee1bdc006801f0c020ae43bd80ed10ea13a48f4864b0f32261491489048f3313a48f4864b0572132c48080eb046e09343b387958f0a0f2a3bec53d002a1094757460184ee10b427486f7123e0b14253800d003e1dec07688f708a203ac11b864b244e46fa17dc67d1cb909de37b850704ee23b448f8963057a12b4300898522423fd417d89008c03219c1e587850e8245d487e895085f719ac16b82fa84ef09dc98084ad09d2141c2938913109214f40068015003643f421280af12163a8c483807d013e01c49264277803e003407680150036210c46888e304ee041c46780f90c0223cc78980b71c9635ca300c67d1cdd09de273813b027e0bb489088f305b639bc335827f04ee03bc43b806f06021ffc6db878711ba025439c8601022e124c46b477b827604fc17681050d1e09fa3abc4e9095a149a3a8c7510eae35841b68d5a8eaf0d6c1b08d5c8ea331ec63c835518f91bde256801f001a03b437b4719883e149a37bc6f709da14d4006866308a2114c26683370e27109429346f789da141c293926f0cc60f7422946d7801a006c05690eb243d1b2627690fd084617d482446c5984239da35fc2c3253d1af61118bc88d6301c496d46af9162225432988b68d13027443845d1813a22c20f4c6850cfe07a493744c98bc6132438484c5099e3a5c15285d089930a841558e970992174210cc58f1f01084e10c8275042519de30b92008cbb115c01046298c2e060a05ac1b3016a21c230bc011000e02ba30ad1f5237d1806274832d1d3a12ac269844e8bbf0b6498e45a9959643a22c3c4fd08220cec2014583883614621d6c3b5081a1cbc3d4871d01a20f341ff806b06460ce41d6456980e204620efc1df01a9157e247851482d305a4383455b886a03f424245498d2e1a440994545891e43d22a0d0391ca20f2a29dc2bf208514de15e8bbf0795135e3a08e551cc1134622890cd0899132e16d84978572139c94f438189da140c293926f0cc6395c00e9035008a0e02244c7411caa46fc73186e688c3194c8c041698b263a5c2e5816888971a2487f43fb81d6446c08d43f380c63ac21f4d0c124de0a8c1508ecb0e0a183c0f443c38a063aa2007c00f25090f06007865c81f7003c07d439d801e4b821cdc00f25c50d2e0078614863f003c8aa431b801e3cfa154c00f225909c6007827084fb003c8814275801e3bd2132c00f20a1095600790f0843b003c887420b801e442a0fec00f214507a6007909883b3003c85941b1801e12220cac00f1df505ae0078edc82d3003c7674133801e1522011c00f0045048e2e3862d0361036e7578537077901a616c876122e1017e26f84fb0e31014e01e8f0a809f003c99591a8809b) (ReplayFast.packedGroup 6 0x1334389808d0e7b3fd434b80b70c16141436f83bf09d210b426c8ecd00120064076844f00a2395a2ffc337003913363898505011a18042748527080e3fd405b902b0c4a133439e85ff10a11cf618a84931ba9133642f873d125d11462748527099a198c937938720061142389c71309d202346914713880e13942ff87128f2f139435f477f997e38647d98e24873f12441cf43c98b323c3a046c77f011a180449f873d10d9023627485050dbe0efc3008313062a02dc3c5860b1c1a149421b8e2309b20ef404680091a163a1c1e48e288f173c747fa478186260c54038837e8eff12b424f877f05b61b1c3ff885e8eff180449b88650e7b105c2ff472186021cf48dc47198f021e2a389c86d14862112363c4950d5d180621286008d8b03e443746bd8e4239c2357c2db073d1a7e82c82f8873f0c6418a84ff0cda1f1481c4327865a0e7c325914d2712174c1938ee28d13139c16d82bf0db20c6418b84ff0f721e0c17e464385b60afc29b86691cbd180625588368bff0c4c18b917509ca29222c4cfe30799157627587188ab3142c81a4549845a054c2dd81ba8a870764095453d838a0a8c11f81f1101a00fc00f45358a6a386c1ad8e268a6b0dcc1b38e0c8a430c6c74983e489e7138c290445f859a207222dc7fd23423972224c31706321dfa1e0c2b901d63f721cfc4ef22ce396c0728821233e1eca1cec5bf08420ec21cdc21f1ffd0896175822505023eaa1a5c2e108260d063048ec8863f17e4192431b89ba14820b4c2e9059e13cc0b4430b88be116c6ba42a99aea35e422d8d7684fb0684797400d801a224a13bc00d0ab107a600681e882d300340b44271801a1e62132c00d0f8109560068548801f00340074249801a190a10ec00d078103ee00680fa841700341ce41fd801a0e6a0fbc00d06950766006831e8363003418d416b801a0aa209ec00d04e104ee006827c827300341324133801a0952098c00d0439034e006820a816b00340fe4081801a076202ac00d0361014600687e8805f00340b54023801a04ca00fc00d004500560288f46801b0054006801f01d9006e085810f1901005605a8187003604ec0068015027235546cc86bd1b96473401780550d561b1c3608deb1bda09242ae863b0cb220143cb808106a60e7c7998dd280ab02d409d801b027247346e586bd1b7a36640c3853d0a6a005400f85c71eaa0d4c1d283931ba6378c6ed8fef00aa16243c88eed08920d047a18d7308b23d946f640b581a6006c05a87e1059a304c34f83052331034e097801b027204f405a87e103ee0b440f785ff243d02d641a80b510fa034c09888870d5e222a05ac139003602d4166813d03e2174c300888b064e09da069c0d3106909de00d813d02723dc405a423389363b5a0c4cdbf1b3e062465041999bfe36fc0c58d9e827f06646448d8f031a36c200dc13f003507de096827703ed006e0978277003604b40fbc131123e246491f88d0839b13a4389413f861a0c1c18586c4815b10b424f84848037006c0698227046208b42a1883901a6212441e82d9263a08ca00dc01b027a04fc0568307039902b600d86dd03ee39da00dc7df01a620d4006813900360c2c1688839015a210c0a18cdf014a08ce42b8689025d07de17881f704651f7e18687df1ec5226e21684a31e624e04241489988ae4d3a44ac6370b9618e2449c0c30182008c07d92d091231704113888f837200e40d9488d847e41ca444c1bf053d221629683368ab313c4331926f0bde178c37886cd054616bc2ac81329107138c1da84c290371d4463e8d5d10360dcc6b24881885a42b2406c2231ce91e3e26f8653101a1e3a389c4ab0e250f6e19b83db07a210dc26c41078016001c08348339456295c5288573906642921f4c1f30ae60fb20f4c1e90cc60fa22e8c5d122f11506209854083cb13bc0f2434786d60d1a3f8c4e90fe121fe01b8f9e8787127c1e1455b8a16156a43dc2cd23910076274801c8ac7158c784484d854e213243cc5ed224d21de1c68fa282cb04d40b2426185d60982439c2dd226921c614c925690df0ae4855486b8ac24b5240ec23124ed17ae16885ea8f8314242a487068f330b3c174816982d23b4210dc2e904351df604f916c8def4bc476446d78a0216a2364c4e51b6d1af609d87991b7a062c6f2469f8dee02d214ac4fb0529151e16886bc8a87003400d80ad243e08b42ff41f785a204f409c85f70dae07da2a0c0bb2679034e0698601025d0f9616190e881a704b436483e50dae1a24485902f113642d43a2872f11a209dc48c854109da1b742a1853d0a8e006c1de80d30efa109428f938f120e136478a842d12461a7c489866d1039034e20681391b52050c43e8cf101a6089c46146c987ca1b5c344890b205e226c85a87450f5213942a084ed256a3a5a1f2c6d7205e0f9467c85410d1313b42fa84230f821b221f2c6d709da0f9429286890bea1f061f684410dd91a2681783010f0a1d048ba88a30f3623721f2c507001a005413b86d7205e0f947cc8689044e0c043c287410f063a6c27685350d92149c3be84250c56189419b8e971e2a1f0415b886b12524b64462468984ee1b5c81782f710de1a241478cf890df04ec0068015027221bc6df8d9f031201ec650486f84ee0bdc14743e58276003400a813907ca21bc03d91cc90df1a2467a486b9176)) (q (ReplayFast.packedGroup 6 0xc5c18c86d909f21edc41086e90ba611bc26187491fee025423380e5091a396c325934b08921f6428b84071d82211c42c446f801e138418c8317062a0a5c36c8718862b003c2708319062e0c5423786010d5e13d46d3446f88de003c979898109f211bc007910511e90c56237800f25e60c4c24d898086271434357429785ee11bc0078987052e126c247873c852f003c27c800f09c214543ec874106320c5c6d382970fba1e8c189831510d243a498f89530d8e24ea39ec73d12f51a7e28482a10e1242a413246878a1210b427886dd0dda3a5c33382a104ca429c384460189e20c4c93a8c3308823132237c687001e13ec2708319062e42843ec8517080e1b6c6d3848d09361264237893711822534193937312f511be00784e106320c5c36d84fb1b4e126423787490ffa42843ec8545091a180416f869f001e138423787490522048404a811f01ca1a1c27d8319062e42843ec8517080e1b6c6d3848d0f6e2084979920b11de3eb446f469f925e220447c46018f320c6418b800f214220a427d86ff0c061bf433584e10db6369c24c846f0e921ff434382f70fb2145c20387b710421a7c3258e5b0c0216fc4228637211e08bc44b4799801e13ec2708319062e42843b2c7d911811a7e00784e106320c5c36d84fb1b4e126423787490ffa123436685bf11b11a1e00784e108de1d2434387fd11a51a1e0078319062e42843ca46818b7218e2321c4f1005e1bb2237c00f09c20c6418b86db09f6130a232cea306a2018c7894405843a1b3c2db9247004509c693784a304ee17bc2f1808d8d161a04011400f811a119448b800f12ea1b6c18c8317080a25c427382710d0d072e0e580fa880b02342328917001e25d41e5808d080a25242328917001e25d416d87870e72239407583c1012a4ddc2fa915b12da24cc3588860880b1394202446786320c5c3214465811a101427384e512e24dcc4a44405811a0c5c18c800f12ea1b6c20287b90e7e02343cc4405811a003c280897484e314043dc400f811a11bc4b8827112da4bcc48b90c105a222b40079121129223f416b931c84e309c4046846f12e213c43259275025d09c6046846f12e213c42028271122d101604688e5057a02343d0895b092a03ac20287650f061a7a202c4fd06320c5418b8e9b0f7a119c0778f1308ca02e433591310809132630584c88f43023423789710a121abc09746878f060c02237c08d0f42245c47282f50a1a1c1c384866b0c0611bc35e895b0d0e25b23d0c08d0f4225b410d895b016e3fd4301866b08df139c36c8319062a0c5c27e87bb08de1c740779161080911be27386d906320c5418b846e8f4302343d0865311c91e868b2808d09ce1e663fe88e48f1b13fc903478b8a1602d4095420b8b7e1b4c1058ee087d74e241f546c7865a1b1a3c0c2550a1210b417a80b50e0604ac97d848b09423fc23bfc2d71dad1cf64b2821b12411c6627c8da68e27023409742718a1a09c2363c31306320c5c6198da68d5f13c413846258c264aba300c90912564dcc49d449182c60972046c491011a04b449285050c4a2454300890905ea1dfc425458981d61d42248c12d09221b6c312808d0c02242448d891509fe1a24486858910951a26256850721f91246046860106320c5435786c709fe19b409689090d12243424884e708ca24843df8741011a1bcc817884b056e227443388d28d8f1894046812d12291abe272812d0d13189404686011212245424886db06320c5418b84ff0cda1f322c4c4170b11189624f812d011a1a2448686250e7a2492344c12d011a189442d89248c4b0234300812d121218944868689082e212a344c12d011a212c096808d0c4a243436d85010b1313941898319062e027c2c446698772008a0dbc1b7061a06d2321d1bf09ce3f321cfce550e8246fc3348e5a811b18041cf864306320c5418b808d091a127c49786af127e3fd442980b710a219ac463860309fa119405d87c308090236321839f0c020234495885b127e1b1c49786258a0643f21cfc643093a13a4283808d0d121e2c1cf842d0c4a1c4c38c90fd10b11c661e587190f011896283808d0dbe214c42d80b709b2149c46588590c160ef431280bb011e34b21cfc507011a0e7c38982f510b621643d089428e2718044ab871310d90e7e321808d0c020b6c1cf894310be1c4e03884230e251e2e27484070a4d1a263218319062a127c344841110be0af435784fd10da3fd4429866b107e119416c878d0f8d1a2624f85250c86180418a868910be1abc436878b1c451a2624f85070c86023434489430d5e1e62344c49f0a4a141c30083150d1210dc711847706923ac42ca858f00c618bc09582ad07ad1a261898e14815b140c0564643811a190c34484ad12991e663d082f512ad1a2632184ad0d111dfe20887a08d13190c2468601126e2194344897b205e1bcc45982b7013a23ac07580710fce0462344c77f12be219430089370a0e1a244c0841109fa0bd43cc477f893e190e04685070c8643f44a646438a0e023487e877f128621d44ab83810c86254a1c0c4e9085a0e0433184d08eff023428390fd10b21804495807109260c4c18a877e8e270c4c18a87128f4313f43ccc319062a0c5c24987810f423a6c3de83ff2316119a321c4e70c851c4e65a8e1d1f66383a266c3491d6214b40038336811b) (ReplayFast.packedGroup 6 0x1b841064317859a0c5a215c22905ca0b342fc81c5063e117c925863887e308bc8ed40f1825a0352000c0d5000203c2089c0710822035a06cc3b308221472000c6890bbe2d9405e8b5b001e47043a488231cb6192c04f916d0baa17643a187390e8a1ea439f8e9b104a139c48886d90a0210341da888307e20f34214863d0f961c3c1918791085613a4226800101ce036424681131f15180603892de8bbf141c05e8853159e02ec2ef8b5b084607345a88071082232ec69b91391f2647f22efc0bb0b0b027c206852a864f107c25583268a5739247fb44f5874e166489e44bd8a4a32fa233c5251c310e7619684af07390f3e21084af229902862ee80a1103e20843d487ab097a0f3a1fec2dd1cb90fc630386f90b0a0ff206ac0d5025d0d2e16c86be81e32d8491f8b0081ab02f406a8b9901e2143476890f30c062b7c05d84e705962c743fe80eb0e7e1d0c3af876d0ed20d2c55182cd07e22e5c329824d053a49421f8cff50cd643cc56f82e7224220745a18a4b046e35c21a5c4e7163a1ff43a2875b0e7e1d7c165809d037e475c10081d700d601c4037816102822dcc52585c3036d03c606a8b9b01e22e6411480bd09ce2c743fe87450e921ea44118e71172e0d2c16681c525ea2d0c11b92bb028207c40f785d30bf2025482a8b8686972c741148aa3069602f4551809d163a0c2491e434b845249e497a8a4b11ce2d0a078c0d5173203c456f4191a5b21ebc81340f185ce02f458e84e70ffa1d244118e71172e1d0c3b487390e8a1d6439f876d0ebe03ac16580f115460b34117845f25ea292c5a1806f23de058c11b8d7103221234126866b0b424b92078c1bf20f5035606a90f301e109660758c7481e303542338229017a03c412c82cd0ee20cbe3ec884684b31f8c536923f154903c605e80f1082613ec11484df0a2e1f643a08733214a3ed453640f1817a104c1738b23214a1d143d48229017a137c27c8977091a12645bc85bf01e22e3404f9129075a415455480b90ba60b3422f8ed311560c9497a86110c5103c6210832d0c6e184489e40d588ce035407840f5865a12cc9a540d581aa143436f80bd1da2182c7fa86030c1e19ac07a8abb04b22b8207ac2cb09be03d4197923f09f2104c05d88470b521f5c3ec8b131d361d042fc84ef08023fdc1d9809504920cc41f8432f963e13e420980bb214a25dc2d4873f1b462e2474d832d0bf2108420083b323c503d607a923f0a8229b212cc49b0f1d03d62a08aa481ab02f420981b10b6e02dc305850d1b4a1a1489084df01aa2aec563823709f24aec4bb8141091a126410e8ad5065e44f430e857481ab02f41739121042202dc0d885b70c0614346d286850cd63b7c07a82cd01aa0a1c11881b923e6496443580390daa18e40e0c3a323f903d616580bd0d0a19ac26f86d9103a035411781390c7213e405d85a901ea0b740e090a5046e1cfc96392ba838302f45128b1300de10848c640f5967e2bd4210897709322ce206ac541017629b453e8a19046e01bc6b880d50e3e1dd2078c467017a03c407a8b9f247e2c8a07ac41301e905164b9884681e313d416680bd05ce08bc22f92f501e213ec07a84070832106c0a28add08ca2b520a2c2e1028a16fc31c86370ba6180c73c90d6828b02f48c88a3881eb13ec26f85170fb21d0407a90a5157503d626f834a81e3003c26f86d912d22b945918a5116920b2c85280eb00de0b740b182370e7e1d143a1901125761de43b687590ed203d407881450382070c12c8191049a1c5c2bd852a89eb02f427a841309f602f426f85170fb21d0488890a514d913d657285411551119e05e84f50a1a41fc23384f908260b3427085df173a126c4bb8b208bbf0b9c286907f15c63fd43359121103a2d1c5278b21046e42948d08d7089eb02f42098ba109f613845e78b2088eb13841a5446f8ee21f62233cae30a822a9a232c5f91dc110fe09c853c882b18242059028847b493c37540bd817a12d411e846f13c90c6614d9163243908f609680bd09f2280205ec0bd140208f409689e50632281c17a84ed0bd6268c28387070e12164c429860b136e177c4fb85f50c850c6611e80bd140240bc4d1812d13ca0af416d84ed0a0e0c6450183cb0f0e4c74903871b13ee180c21185f521fa1bb4317848d0c961ada18cc9c90d7e13949bb89f6847b281405e8a01047a279418c8a07082a280c91f89c8882b139c22589d705ae1afc4e443198996272218ac4ad21f908f618c80bd817a28144708466817b0c5450380bd21e626da05ec00f062a281c05b86030db2138442e846513ee102c1da88c10fae1f6474d87b90e82395420091bf1cb602f405f80e901ce18f438b823c862b138418a89e5082a11d428b4415862a279423289f70aee1e5218ac46513ee119c27082cd045e0c544db87710ec90c56287846708ca27dc18a85d3045e138417084f5080e105431a863913da180c2df843f207513d617084e10681119e23389e509c211be96589c888cf268c237846726e62812237c9a308ce281427089f7216a1d043ec851525e610fa233c38913ee11964e484e1214a1d043ec85170a2a101c246832726a1112615f90171ca2454a18cc12d14010c5e11792f4862b280427184f912c2230214bc59908c9003e3898315052e1b6400784e109f211243ec88c1062a0a5c165800f09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x142c0b648438fc2109c2fc86310c3214bc0e481f503e202ac0ae483fa49607d241cc5e7107120f631c8895107307f410e86cc906f36f46f2818b1b3120d637085ed1099207e6ff8ca1031a36fa40dc22f2649203697d88059fc21202401c06100ae06e23fdcf2f03dd19767f8865c8ff3049497d47e98c2e3d9a3f3c0571fad1f8631b88950c311f7e16681c5044249e40f7856d1c01191e8e78f6a8adb07d42b681ee89ab135432382b4886710cc32387cfa2d6008a3e6c08d260e45aa3e5c22d24bd1f2611b92528f8b0dec1b78ca48f87126c5b343af874e00ec1d747c18a1241fa3dfc5f910f218c42d780228f77131c88947b988161c823dbc0351e011ece0e485e48f5f102c4ff47ab885a12040338f308f430d0c0b643ff89f20ed420583fe8f33180c94945a3a406168c9064791885a128c856470f8e1e1c223c7c40f13891e2605586f88e13128c97d84a30d161c223bac33301560fb23b2cddd1a62032c64f4759807e3bf21f4c0ab25220fa237cc6f90152007a29ac7590a6a3c9a3acc5390a7e3c9a2e7c5cf25891cf617a85e70be60992390c49b13f5060e122853903051c7e2638fce8bfb180c81d45ed8bfa17b401146f98df2007a38cc4a30ab11c5e0e2821f03dd1c5689b8ddc83bf077c28c4713a1120d1c4be8e068a870bc42a147119bfa35ec0868ca08a6b09148b543d38a6a2eb20f0c3d303c234aa387d0a910f11c26216821d011a1c1619893828df3065479e46f3891a4bea2adc48b0de6121221ac4350a16156c24586f389521bae7558ff11d051b1e00c843520111aee2fb880c8d6f01747504685838a088c0f7466188ea2baa32dc475157d095e0b182568cb3065415a463d800a3d6404d4601800a4bcc04d45f58a32126c5cf420d841a0c9c0998214860b0c14320459b82123562222c06f14310a2e115807e849b197c099409b800a04bc14583fb09da108c2838527205e17d437686f3056e02f412681cd017a111422083ed012a4d5c7b3859b05b60be43c28741023603ac04d8b088b372c8c5bc80eb0822206a126c42309da141c293848d0bea1bb432586f3056e40bc5438b01013a03ac08d873f0e861d7c39c876923de28d41fd8b650c022d84358824d16a20a7411b85c320f62cd42cd8ace8c031bcc580848d01d60adc8178a87013a046c3a1873923de28d43a2872f09da17d437686610962170432d813116a2461456743fb8de613b42fa86ed054a3c542f2860f005d0a2e0978507051602f4002902f0166180405e8005205e02cc1fd81cd01e218f45b484111a2118f607891750cb21d1498e872f05b618f21fdc0bd000a40bc0788407084a0fec078917509ca1d1439780d70c7a0b6c03886bf161119665548a6d05b61e5a300c0f116b62a1c32c90b5081a1d14397860121ee2d4451a8425044e33c21fdc2bd07f62c4a145c0bd000a04bc81780f101660014097902f1fea02dc307860b271e25ac34286430c1617bc30f816b051633aa342cff503621aec2f78d1c8cb32d6c5438acf09ca477231ecb8d0c022de2303c4291fc9175605d85a88b370b048358119049e28d40358141044e05bc0da41f78cfe07da0b9c1730c260bcc2e0911f0e0a19fc09c45918b361aa2279d1c11d2613ca295c5910ba9070e26f85171d221f52080caa50cde29f2078c09f013a2a62002c005017a035431e81c301e22d8c15e82f10a0e214c5d082db05fe1e243978689173a04043038b76820300140788b63017a035431e885317420b6c0e182bd05fe1a245ce842323f62d1c2808783104a1bfc30187890e5e141c255832d0202030c849806b242a025404e852b07d9040619682f10256421c08090931ed63dbc905463d81aa141c0028ae30c7a0b6405e82bd05fe1e2439781cd230a2dda31ec00501e22d8a295c5f9154d070e00280bd01e22d8c4318b8a82cb027c295400581aa059431e8005000202f4429911d0385181e2ef918b0e41070e1df88a715520b6c1e587830f0a209472a90d71cb6155428086ff209e18143038f610c76070a068c0710822034231ec0d5000200140b288530c7a180c27392cb16460b6c904463d884617e411186348c5f1554314c6591006171a193c6e11d85059600080bd09ce4b2c18087850e8245d45894005800202f406a8165000a0c9c88e8a5e864f0c9c05e45e1837e444405d905c864f3afc3c4872f09ce393c19380bb0bbe2a3a2ecc505062900160b28001000a0352100c5e103871fec2ec4005800a1a24570923f1575026e03891fe800b02f40028ebf0f061e24412872f064e02ec81385df16f1001605b86031fea0a5c05e82d90bf2108c0e784eb077e3afc3c187850f121d7c3a08e550e5e139c99a91bf1cb6435c04a80970136039c2aa83ef077602ec10082030bbe04d40e185e10ff23bb40028ef70092031469a45df80e2460a11ec16b1fe90596000823d01a9003e0078164800b003c00245d9801e1f222eac00f0f9d171e00787ca8b23003c38a4567801e1c4211ec0bd047a159c5c4923f1625159e43180bc847b139c11e8add05b2147635f8b12847b45d43a087851d7e08f48238ae4847b112c5dd8ac6800303c4000413b8c72174c09d823c885708a416685f910f6071421586350c7207c430881a50ace171a232c22f08c906762b082cd10f6071476980210bce06742c891450046) (q (ReplayFast.packedGroup 6 0x3d641468151086613ec1ea851520761f6472a86090a6905b611782cd05ce0c3c285842d0436128c143816d1086120436087aa82db128c21685390a5a16bc0b687cd0b2a1e82240c8431d5e1b04240453d9d8e27ea29ac9bb137a41d44d64473893628421d6c00b024a49b41d644339422284c91f89d087ab0b7c1ea4151845e142476881a30be6054c0f985bb0d360b348ed885d107a06dc0a842679fb23e341338486885741bc1f0d1e1238a21421eac2e1135d0eb62ac92fb00c6477c157d3070cb1099674f933084571a2c2cf4061a64a14d4030822b04ca0abc061c5f917a60c7c05482e50442071416680c3056a14f494b42b3a3c20a32132d32500c208ac43d82e5038a14d4166850b04ca04943ac85f30ff20acc09c8133068600848a3909e85670c9c146426585ca1972115d32500c221ec1728221038a14d416690e504ca0c7c95c81b7045620d421581d90a160f541f091f684cb4c94166806110f6088493981c505ca135487285350a160acc060812500ab1d642f38139077a1b8415a84d900aa1c7c132848a85670b3443d82211da622ac0cd81930b96401a157c87b05ca3b4c45585971fda1302132c4a10dd508ae1668221038a4ae43e882e51da622ac42c859703264ab442f802283df07148e781ee80ab08840e282cd0c8a4c1c95587170ada064c02a802083df071432387fa8347182c42240618346018499281ef1f2a020c173850b045507be40d932505ce01840d1800b04ca49b42fc884d0a1610b475d81ef09de0f441ea81f31fa203b422a42658a1604ac8d681030f1108ae095887f241907b62cd8d7a836f17e494041a380c24c94166822b05ce002c0d181b724da0786076920c836f142c09581030df24ae494880ab00f20acc0f08eba83474c94166822b24e6018429a850b05ce0c3c0d185f9109a18c431a85bb0b6606942198e6503e5068e16682e70016142c115927302a211cc96985f9048a2134948916b056a18640e38595016a427a0a8c22b059a0b9c005850b24e61c1c348869704224c1c2f6916b252221148fe85bb02a606da07ecb9323822ea2030c1a301fa4c9440d853502a204943fc82cd05ce0c3c94b81ed001649b477e80610c623f0478040618be640dc1318675055e0654030827e83db18dc31a93690ac216c413182650271068e07e9325059a206c173830f02a207b40d781a30c6e232402b807900163bf40ca867483db4c9407e812505ce002c93680ed264a206c0a8906d0a6a07b42e187cb0c6e470c2e9840709c2162c24d83ad09f6198432d8517058a438a2c5c4a110210eb65d4877d172507b6287858a830b2ec459640fd81fa4c9440d8535059a478494b40fda64a0b9c285812b02064784166881b02a21fe42e187cb0c6e06141c683a300f2304c07e41858b8606120f1c3ad0e890616173850b0256478416691ad03da078c0db84d51d3e061425084808ff3143c40d858b8826109c6ee43c98ab20f243fc42638d2a1a7413141ef882637720a8c535264a0b340a8926d03de206c77e883f10ca162c30d929890cb4c9429a815124da07bc40d883f059a049477e850b10ca18740fa8f0103920574296861890cb1f842c9886490cf13e4818486590ca1f8241fc2cd0d364a5a0f7d32502a20b9c93692c3059a08ac1878efd107e015c0d1819503dd20fe0a8932504560b341738125061e142c9618535107e3fd4969931122d61864432c595213d20fe166822b24e6164c239869110ba182c3dbc5bb00450996120827e81c715b40f9815501c5054640d9325059a054430d858b04ca1a6c9398619039220fa132c1510b16186c40d8535264a0b3431082650c3207240f881f524924c9416681f1034e1d92132c2cd05d2476c30582650b760a320a8d1e102a1172e30e876482a34c9429a815110360b3494b415190364c94166919902a21edc30e85cb0be621149699325059a46643db82e700164c4421f81e318260ad2422c2e904c9054699282cd1036466442e92d3059a142c173800b02564c4408188450006054432c485d85d2182c42e826490c321dc2ca87e088e739ec2c9847290bf07248ac485d842220e241ec03510791c561718326887f1c54698417982f210fc15a475984420714166875890b322ac83386f8887f09040bd843e8f9f05e4455426384c61f3a3f6c6df0fd913162628f3a81c70abc071819490a347848c3878a909710b4428884b00f9215e5ca83e5165d214601d8037089d212e02c805d2069212615781c904f21a5401140fd8a1603f40ca80e109aa120207fc0ff111921160da92cd1d4d1ede0d187b703e520f60d18f009073054c0da4535a64a0b3429a81c504420b9443d927925ea142c26a84830d86156c32eced3115604ac3088fec8ab704942ad4483859a071411092f505ca135428592790cba0494241855b08ca07f43acc3250eb207c232ec50b05ca22ac44c812a8907049432e8482901b0b3414387bf8456466229ac4a30a691e863df84268a6b206c99282cd23324c9440d880d003310b42df82cd25ea086c28582e700161e8441c85348017006400592c30f151f362168637107a16540b64535909a18c430c85350a5e1f32406d325059a206c97a850f108a16dc2d786c1059a142c17384331019211614382cd0436210c29c852d085a212421388450f7d212631b88458b2a) (ReplayFast.packedGroup 6 0x1384203809100c2104c207827113aa27ac39f82df094616fc1218825032618da07ec06106061f04048841301f90c0e03080910f82006418189ff0fc62a82181c4e1003213ec28b87d90e82056c39982718ffa271a133c7fd162d097e27890af0d0d064e301860d0e020874975409181221f040304091812213e49a482668123102c18182710606006412f84dd0122064a181c4dd07124ca43ec83028713006426e8389135608041dbc7410fb203da1c4c01909ba13ec28b87d90e820b24106d1c104190b263fe899884bf097c287812f01231b7428584f1012241c42f186c684bf143c097806104520a5400c84dd04be11cc21a80f70fb21d040bc425f89ba13ec28b87d90e8242d412f429585064bd4151918884bf1d0400c84dd0ffa0f544cc41938326126c3e182951511090e30884d682db000c0b6420d8ffa42d453942018ffa42d453a41ff838a1a142b680030419078e16e8163263107760c7919282f33fdc85a8ab281430b242ee86d9216a029439f8745235e1de43ad81dc81230b3c36e850b05ce10b42788e970de213642f183bd011e02448f0864080c3018400c80a114ba1f8c4da40a189c202820adc7fd14d503f64fd89ff09f644144e340e393f648fc4e340a18032018499280a101c6086c4ff85411541038e99280610142038c285801909f203f42a08a9d220a29aa07ec9fd0d5e27fa071c0610032038c24d87210a822a72071d32500c20284071850b05ce006405d841301ee1f5c3ec87db1d36395438d854109f22a7455088a11da2068c9bc90d70e0e180c2a5864d0cd6100c20093230afa0edc10040e38db2142c12189ff037e0b2427c8ed103461a6c28a86030a9627543eb87d905ba1d7c3bc87411caa08ec07140a180c202840ad847504e227f2050c06103c60064992815b01fa123424c8179014211d416481bf05c21b6c4ea90270c1220a4416870d0e8239543b0823b04723ea408f825f0dd207fc01480990aaa175c00741e388ea090a050c68f014105e64f587e31519056e07e84750e4103f617086092075038e11c8fa90dd2026405185d7001e07fa050c283016101862058019082a137499280e300c2056c10d80fd15de14f40508a6482b7105400c80e300c205e40ad849b0f4a2baa0adc4dd02b614620bcca6309f2099c1c487d880c326f4030899681fb105400c80e30dea03f400c84fb0e6613cc53140fd82f226f2071c433082a03f4992821b07fe038c24680190a1e02cc21a8d11084e16fc2a084dd26b613e405d81e28867105407e9325043611d4071c01901c6284c03089aa87ff4c9407e821b0032143c0598433086a345468884a9084d0f561c4852114e50e263a091c0867302ec3cc40fd80321054992850b08f203f419c83d50176126c4d38389141d0ce67198bab1bc503f623c80190166105419c80fd09f2099c05d87d723da11ca19cc5190fae3a6c25080b9024a0ffc19c85588943006428c87d7104a409c21a854d08e511e6285932505ce123428c87d71d36128476887070c0611e41d6cf1301720eb2250c48d0a16006499284a10a3202cc28784270a8614643ee872f0fb21d043eb882505ce0494813843508e633644a3811c8a871f5c4129027086a11cc05d8cca87ab03f427c82671da21f5c301854281fb13e413383d50fb211cc3a0849b01f9150e74d83ac8a7b2bbc3ea8a648a1307b465044338866146226bc5b10c6d1056205841489031f842cb8636882b006420a932509ba02cc26b84fb0a2e1f643d380e30902498484840e389ba038a26bc435090b33d4241c30d19f111ce4d584731765120604f90ce886b027c05289aa886747b43eb4415a64a142435743d985760afc54f43d585c21052133c4dd118105fe133817e836f08b40db43ad8816219a1cdc2c30f910006372800084c70b7c131438785a21aea1a2c0190c790d061c38fb285f7015c7b542b3838a0e6a13fc2cb09ad09962a8877a84c703e417d4243803226820f0c4130f5d070e24d903a82f3265c4da8179137d064e27085190fae1f6441287411512064c5af90971665064e85a8a77202a2a2a0bcc4fb0385054631d862881c70b841a0406189f2070a02ac1b31dd606e200cc05521d64c9400c82e504420714166831f0bf202ac0548bd303e2142c05a878b0a86054411082cd05ca0c3c24186c308690156992801904420b34172830f038a015418b9273064e0acc08287590be604e4106826302f60ac413f4055a64a00640308221059a0b9418787c102f2038c092828d21ca071426a850b01820152071c28d04420b3476988ab0c06064c2a380e282f3006499282cd05ca071426a817905ca0884285855b03fa1d620bcc019264a0b3493c822105ca07148e3920082db07140bc4151885a142c0ec82b504863acc98983d881c74cb421984fb01c6145c5f387d90ee22772071c7b9081614f200cd325045e0b34173830f0a1610b4005816d0942006408291e1090a156493686950d3a098c1a280ed03c23bf409c80e280334c940b6822f09420064030850b09c20b34173830f1eb210b41d6828d025605442e181b704ca10cc1ea8481080e1ee42fe8636890313ec28b86f70fb2395429a416d80c24c942708f590a1e05b49a184810d3610cc27d85150fae1f644128e55204e14d2240c0610a1e4c940b6934309c208bc16682e7061e))) (q (q (ReplayFast.packedGroup 6 0x1286341924689231234368448988ea2cba23cc4990b050fb634c869301020fb2239c23705ba1d8a19ec2c109ca0cf414e92ba87db0fb476083310cd110ce2228432888f0a8c7df42d385a60ad2222c4450f8a0a2a222c36906ea0ddc6544433997a32d220cc045066d102e20590e7172d006e6a7801b1a76043463a4415800e03b2027c023009e4c52126c4f10dda18d4333824c822b03e420a409181d6024408a425b84b61bf220ac0eb092a455c33984fd01230554048873481a7034c011440fa05a20b2205c493092a2dea201c6670e090ffe2f485fb02d5097e216825e87fb03948104285837e0282069c2eb02de0a1406992b087e716dc2f9863887ab13f42d443ad859612221c4c16b21fd0e1e25884251a450cfe0a18ce4842f085c1a44305838a08bc16686dd0bee0e1c377919b0eb24aac1308304867b02948ec90b4863739b4789428b9c2238c41b88cb6842f0fcc10b419b8b6a066c8de42178b2a3aac10b42718762163c1d442678ca648ba0f1c5b70045056e248877303c5055614587fc812312dc391406d81220084030806d02aa026a036c06d052a143418d406d8042024414a80610a1e035427081850fb21d04138812f09c206143ec874100da099c3ed8739091e13dc2b98af301f244348468a230d4e056a036c4e1030a1f6c38d87390fb239543a087d70eda123c27b910515e6236c58c80f90ce6455c86b8ff72682045c12e932301ce03a404b806d0ace1fcc86c4155891e13dc2b98af315fe138415e877e8123055414a850d0042018418d80908467132405b8ff502d6183c2f7864281234484270833d09ee06143ec87410122099c3fe82bd04660b648798ab8867b2c4c0268b8886371abc14a4313867a0cfc2954155a64a0a542708061004200140c287d90e821ff458c874102aa29ac88889c682ab3fd42868ed10c1605ac12b822f21aa0a041358155138e288c78991e5231d0b2624784fb05be19f407884b71b290aee04e81da81e3406c07c80f0852b13840308021052a0aec24781850fb21d043fe853316350aee5c682db0a390a562708295057600840c287d90e820b2497980908607275404e8a7a85930aec0c287d90e821f5c4128295004202443fe8b1b1632406c579831705910a5601082bb062606143ec874104ce02441818294862706143eb87d9104a1d0472a82670ffa2c6c58c91a305962bfc3fe812116322ae404a90d70ba60c94164c15b222209c215dc02100c22e345ad80610042143c15d8b8925e6035215dc4fb220a2c4a14ac7fd16350a2e07591f484af0b341f841cb846e072a106c0f908b5080625785c4830b13dc2af4021a6e200820b9c61302e6111c7ae4021a64a008428686af00420614286820104ae1374247841909ee0834289425780c21abc002420184024c92125c0f907f9080616684dd030a0d14247841909ee144c3ed87390fae3a6c010850d00c208bc76883f10c0620047fa8f1301de09ac89f8107022e02bc8bf4185830a137403080bd09ee123c28a87d90e8242d416441cb85ba095a0c2c061030a026c2b989c2830b06148798020830b01840108185017a0c4c26e82cd091e13dc28a87db0e361ce43ec8e550e821f5c3de876d045e476c7fa866b261a123c27b90a5051a14d44e089cf139a061c07c825d20ca455c99180e9022e11b402581670ca242ea0c2c02109ba018405e84f7091e14543ec8741030a1ff44e14185859a137427b848f0a2a1f5c74d850d045e3b448ed8ff50c0609ac1d64101853a092a006c285044e05bc448800d1ffe072c92e4021a64a0084080417981f24432080c0610202061421a8201051615143ec874125e605e2145d2f30009080620c84dd04021d043ec85450be90616080841909ba0d1427b848f0a2606143ee872f0fb21d0417380610a1e0aec419828b05290aee20c82ba830b04041a2831b09ba123c20c84f70a261f643a087d70eda061487483e505220a4c80c8afa8637040403084dd068a123c20c84f70a261f7439782cd0a1e0aec9468832857701bc04f80d6852b470442b410189ba018405e85450fb21d043fe89d081e319f482640218202102c078802101660aec14a4303859e13ec24785150fb61c6c336926b0d650aee173848f09ba13ec28a87d7104a406c04f87330fb21d04874829120720b3c6888d15057608c440e927315010aee7dc8c7100de4bcc50e429589ba13ec24785150fb21d0424784fb17a242d44cc4101804203c424784fb09ba14543ec810108321d042bb90b51351040607884fb091e008408084dd09f6123c28a820d8fb21d04106410189ba14543ec874117660b22010c40b1eb203c401084fb091e137428887d7104a406c08084f30a422be2080d01b091e13ec5e889c080430b3408081c50e2a0a542f98139026605ec0104295838a08bc1668bd30eb209848cc410181e213ec24784dd0a221f643eb8825062e04043a090e909e60a4481c86608203395424784fb0a6a468c5e889cc81e3018405e8345016603c405e831b0fba1cbc3ec8741068a001420c829525e613ec3518d170e66040214ac0bd08320d1400282cf014e035c85a8444848749bc13b85ef0bc6034a0f0c4950cda4d9a0efc78321f5064e15d82b914d503f603781de80c3018499240918ffa2bfa030c30300c21f040f0806101fa08a414a830309f6) (ReplayFast.packedGroup 6 0x183c31b41e187e606c2078c4ff01e1066e9bb819a83bb17c429041d7891a11120cec61b033907569b983048387006455e41b3855621220cdc4ad08a106163f18a0e83030cec498417fa0663782080c10103ad05a621a89fe82bf027c181415795021f8c4ed413f858e47c47d44121877210e207ec2c709c2047a06acff71f5226a2051c42d09de1fb41dc84dc813318d431b85af0101024e9b9806c80ab0cb48ad92a30b590066049850d00aa143c9928ff5135a01b427c841309c205a456082cb01322afc24d85130fc600649bc87d914b62aec14b864b0e8217e41fe8ab70966132204cc0550a1a05a456082cb09c213e47fa866b1da2182c307906110ea06c410e8ab5157617c407c848f0a261f5c3ec87bd0e8211b41fe833b156d024e02a850f264a26b445f8ac3052a13ec9b98ac109be0b2c00c8abb091e0b240c2908d00be2ad43eb87d90fba296c2e988250e8239543d183171fee46fc72d8abf07de0254014809701ca039c32585550c9a1f4c21092190b922adc1918313263d006602a89ad00321f8c52d40898a7248d203dc3b30a163aea02ad37100aa01ec04984e1138601b487589cf068a123c27b81850fae1f643ee87bd0e8239543d191bf1fee396c86b80e5012a192c2e9921906460cb44e2808906760df41bf810900e611b44c586ad0d4e2732049c05500f60d14036932521d6151424784f70032143436f87b31da208bc301860f1fea19ac049809900da17e4247850f0fb61c6c35a85a10c721084259848f1bc5026659584b109c202ec209852b0fb213bc07e83b321aa09240a98a28812708bc16683f10d4e11943618083027e463c0388a2080f701542869371013201ec4e189cd00da126c0b489cf13320b1c27086df09f214543ec87411caa3ea48df86e91cb602540ea80e50ba6192c90c915b0c920cc419980891b5a0f6c6d4407b80aa01b42868099264a05a42878ed10c16180c7fa866b01460354049848f047a17c405d841301fa01ec118852109e5028e76886030dbe13843f18a71093613e429583b31d75026602a850d26e204844cc84e11386210403681bf058e086c8308da502d202f44e0866b139e13dc247854505ba03e436c87d70fb21c343de87411caa08ec11c846d1f52435c04c80a30bae176c189412180aa143417a86df0a1e21d40d880b7224214b429786031e4e04bc33580938a1e01b40b480d509ee123c0ab84df030a1f5c8468a6701f211a202ad37100aa057c1a2809313a213840f089cc81270d1400c850f052a17e423a8b0526e613842a28b2f0fb21f7416587411caa1e8c090811f1cb60fbc04a80e50c96108490c8093064605f619d931e82bf01540af89d109c2273417086090385057e23a81598fc629d20abd08d14e504fe406937e80ab4dc422a8055045e0b9c22f829508ca020c299809300e6327a02ad37108aa01549b98294820706cc447930e8113104c3c7407b9316150450a4055a6e21154173850f00aa035427b848f00f6001c936815709be14543ec8e5502060a0c143830d02fa041c0448f391b4235cc6ed84631bd9040e0ab84df000e0a54081881d0462170415b888f0e4e04fc01b803500761b9c18886e882af12244e7413f8b820c7432483d3012610841d541038a6614d439390b90302366c8cb86d3088212bc04183d3012501ee287805501aa123c14a937108aa055c03d810304621704401813f00fa108477087e10c6e4c3c2cb81b28207143c06a848f02ae4794081853282af0a0c143830d02ae14cc6f18d990d9620dc6f2816103b901ee14a805526e2115403d82310b8204fc0ac805b00fa108424041598366022494d815e827f1704118831d03721924987872707a63b84049407b82ae14cc09f808300f616fc02d8198827f14cc287805501aa123c081cdfd095e209c049c9c508ea2c4202ad37108aa0b9c030800b02061234049800924da01548f0828706120c341f0853301124b4c122813f239a020c2df842110c20eba09fc0031fce0562049c103091a4dc422a8093024a14f4143817f23ca055c299813f0b7e1b042d78f0f090d024e285937108aa0b9c0958093050e0c347cf83e102ae47342994103a6e211540818055061a128c6f14055a4da4784003937108aa150c11885c10a8e01e401c805523e6128c0cd45478b8208c4003831d0372192401f8f051d3e0f4c8d68e8b1389150e9b8845505ce0f84299853583123d2c04185bf033106260c48ffd103d040e9b884550a6a049429e8283050e0c3483791e5020514f6030850b26e211541738543103a08c42e088030546462429e820b00f9150e8f281570a66226c0c445358a164dc422a82e7025647840498287061a3e7c215810382ae14cc64c86cb027d024e030937108aa0b9c3c583bb0a1604ac08191e10a6a207411882a5012614f47b3820b8952082a29ec5c104620c740dc9085232e3a9a29ac50b0256040c8f0842b02ae01ec0c48533931611d45154455938611d458243ef89de1d0472a91bf1fee396c86b80e5012a192c2e983ef01eb134c27780f508a914ae29587ad0f3914ae20980bb08011486210868088d3104c05d84688a3b19cc4ef45118cda19f44ed43fd89de0794196915b09a60ff422a44f38966378a26ec33306621e02010c0211631135e24c851489930cec71244b78fc6298a258c8471655)) (q (ReplayFast.packedGroup 6 0x65a00cc0190815105e00c91728827006474c4403803227621fec01913710fc600c8a6087df006457443e180322e8a1edc01917210f4e00c8b8e877700644fc43b7803210721d9c01915910ebe00c8af6875b00645a0437f80322cea1bec01916950d2e00c8b4c868b0064551433380322e5a197c01917310c4e00c8b5286230064537430580322c52181c01913950bce00c8b1c8593006459242b780322c9a159c01916510a5e00c89a4852b006453f428b80322ab213fc019153509be00c8aaa849b006451342498032287a11fc0191435088e00c8a308443006452a421f8032295a10dc0191489085e00c898e83ef006451d41eb8032294a0f3c0191411076600c8a0a83af0064573418f80322df20c2c019174d060600c8ba482fb0064506417b80322aba0acc01916fd051600c8b6a826700645bd411f803227ba07fc0191615035600c8ad681a7006454840af858e1daa051c69f0b9a1742045cc0b031e2ed201ec21f007a071495782b302de0bac872860d008204cc19382cd0b9e0354092812f0252111c2748248808317cc964403d815e07ac10f816f05664c240da85bb255e183417590e50c4a02bc0f582cd056e0acc04580950c0602e410f816f01a63bf486e8041007a06d431085c31fe2028c08f814501fe05640b6d23f15f905663a881e701d6102457f4145960a16245ac411f960616245ab40ff93ce1b5c5ae40a38146047c07580ff1cfe046a08fcb111636274420b81e681ff03ac3a88b831ce22e12051c02d01461d043ca40a3a486028a016c2db005902be159808b043e071407e81f1007e02ba07ec5f30289035637086e30045024e04982f31fe5024e0fb908080db08b42fc929080c310cc0eb806105160db470b406186f24cfa02fc8170dcd0136288826e80434a84404880b104a1d9c82c86fc803303543f18093264a0bdc07e800100da13ec026829501aa0b2c270802100c2006427785a314d2126423c841b00be1f649bc85d30e8209fc325811f1fee29c407280951026486407f8a6681fb01b427d8093009a0a5406a82cb09c20084030848f0a8a423402f87d90fba174c3a08e550f46047c7fb8e5b01ca0254325921922b60c8c0be8a6881ab024c16586e509c201b427d8021264a0bdc0308019009a266414a84ef02b200042d189c50932145402f87d90ba61d0472a827f01aa03f472d89cd012a039432588132432270407fc33301fe47820acc06100da024c02682950042266416586e509c20064992822908b2123c2a2805f0fb2174c3a08e5501aa03f472d809501ca192c8ad9219138a085c324818081270084992806102b2024c1264159a64a018404989ce80db0084030804d02b22742010d32500da05b40309325003207541a28021059217e40558af882db4c9400c81d500c20134597806d868a123c110406182f601840b6806d03b20614247800509de09fc197418580c205ec0b6818500da076427084fb091a006424780050932429407584cb0e821d248b387d91046192c28b90d7080e174c2d189e109de10b411484d10c6a183438441d9843612342478499214a00144f98743085a480c3b4864b073642b44ee418582f60184026806d030a07642478345000a168c3f1935283b301840bd806d030a01342478499000a168c4fa4185809a284c247830482db05ec030848d09c201b424d848f068a0014277842d030a168c1d6832f268501860b6817b264a0bdc27081d9044615cc0028061085a128c27783ad0fb214642098312844300641a28221059a11bc87a4223809a15cc00280610b462ec491f8a1108362e0a0ecc04d1426104c5d840ab97a602aa0b6c4fb02d905ee049932481570bac0e282cd064a0ad405580a9047e07643e7801e82db13844b9851482af4834967920281ff03fc0ec4145838a0bac193813301ef088c0e282eb064e0a5c0bd816d027207c200cc019028a03dc0ab8573214a0d143a0832f096d055e270815709f6006485287410fb2145424c857301ee013414a8145137a02f42d189b282af01340a289be81ef024c00c815701ee4a94188878481ef051400c84e1214a1d043ec80f71361055e0a28019009a055c5688ae509c2429435f84f90e824d8488287d9020a2bb428a868f0de5095675a8632828b051417080190c12429441787e4828b0064181814500320c0c12a82f70627137c026829509f215cc85280010e82168c3ec84d713e90c0e026829500320c0c99293730ae60c161a2830486231d0485243058fc62aca181c255009a024c509425580321384026834b13d1028e4e79175163100be28686df085a3aec20183b90776095405187031eda4e242ca802e809b0134992424d8fc629ca0c2c1851561086e27083b721490136049804d21e6086c00281578ae60062026c09321e6006427082c30ae600141a2869b214a1d0472687d9009a055c11b80f71376283c4d382dd0db22222026c04d0031089e04f8a848263089c278824d0dda109c333865f0b8604c2058c42101610aae0df91d884df147450840b18b7e12bc19684f50161078e118916e81c309bc07041c18e861ce48f7413da1e6448410881b10b6e143476f80b70c163fd42c98231050e21ac8f981b9111e078c0e086d30daa15c409e429784463a0a122c1dd02d5078e31a86390c16078a11dc0f902a908e614b8ff4843b) (ReplayFast.packedGroup 6 0xbf414d829925da192c37686f10ba60b4415d8a96830703ac588417d825a05620adcb85247e2c420aad101013503c6263938481bf1b940788131025a055437280f1026240bc276815b0512170433187f51a3a1bc478a817d04be066c2568277200a18ac21784310b22060c22980df01da00dc0da41838c924ba20bec6e501e204c4276838682c7027c68a415582aa1b9407881310cc612b493786270da9055637280f102aa04c2078c0f125e604ba0add26f0dca056c098861f25ee04ba0adcbe502ab13b42568d22824f11e485e4121a6f63474097411da4b60b4a078c4ad0485036606c8b31025a0dfa06cc0d9167a139c9658af081b30dfc0968b3113a6036453c90eb10c62cda06cc9d3013a195457840a1a71a0cda028c56f00a210ec1dc833680bf017c05083ae80bf04bc03f80a1056604c4165805f0a1610b480f88290e82395487491111fee435c1828311012a174c2d184ef045e0c9442680ff09b20364219405f8596139c16f86ab05e640e407c849500be20a4415861501e2192c3a08e550e72039421490e91fee435c8dc8305012a174c07f84ef1efa03d48a840a1a47e04c203fc12f05ce028403f8297059a08bc187407f80fe079c08e923f060504760e780a103b24dcc23f80b319f10286181807f03ce0c2491f81d902624dcc14082171eb20a5c05992f908fe0cfa045c2cf24c501fe050840300fe04c4273812f05ce117c1818217046e39f495d873f01161db41fe8d71039619ac07780f9251202f2070c63b0b9219ec31740a1825e0c5c03fc12f052e056c0be82e7014219ac07082830606047400682310b82207403f83fd0d9e1b4c15182a703b20b84142925904f20eec0bb81270242101208ec30305060a5c10b8143023a07649b9833d07750476273814301d639f495d8743046a1da413c906b01de192c248815481c30a5c050840301c2139c3358303023a239c10b411d850e170408e86ce81430a5c0ad817d0a02058c1fe810106060284070840309ce0b7c11b88e7042e0a1c982818281430c0c07582970506003497b821703b2050c24384e7257635046ce829d0532201c34686830142481404083ba82c70b9c14b815b02fa14041708163046201fc0ec830323ce39f20b1c29702b605f417081bf05ce140436d82c7042e058c201828304461c041058829105a0584386876110e20e140c44223852e056c304817c82c706fc28081630445056e87980b70a1a0bd443a812f22420ff43018707017a04f4201866b01f2056c10b42238c12082e170840f0e01081e0318da083a313f42ea419d81de0c6a0c1c8290ede4952045c1c505ca0b34117814103e21a14205819d2556185c900930901160ad40c18d8a83230f4c0c8818082e3027c23f827e82630384097411d8c96057a070c13106960b9c15b81d9023a1b7c879850d016e3fd41f7860302e206f40df828b059a038415a417186960fbc16e80bb046e0b0c07592bf028205c408d873f0e8a1d7c74d87790e5e3c4410384bf01a20a2c20b883b031e06dc1ed4171812a027c04e83db051617e411781f2823b076415b8237058603ac0c2845905be088c1f78171053e393408d811d012a02741ed831f051505c615b81d904460fbc0808185037a05c404e8489059a0a2a0b8c1bd03b20adc11b82c301d6046c21c873f0e8a1d0c0a0876d0f521ce43b48263065e11cc145814303a2088493e83db091e0a1c18e8dc91a8e05c41058f72891f0adc1f086b102ae063a239c2cd081607c41ed85d324f9088e0c282df08b208dc16180eb04460a2c11782cd08e606f4244811b08721cfc0a08e9b08164b641ed44898516025404f81f508260f6a239c2c3046e11640c282df04460a2c14f84731c9a050408d811d012a45ec1ed4223813a06fc3a3415f9d1a0e6a098cf5926e6122424783ad075e0a540af83e509ca1d1439787a920aa44245e685d3044604c41d9448f89124dcc247831104fe0f9404f84e50e8a1d0c3d487690736192c95a937a891f4dcc244848f060a42d43a2872f093244241264499a6e60c1485a87450f521cbc2729373060a11fc82a8bcd0ba604c40e1448f858e4dcc23f926689134dcc167840307760c0c11b80eb05861394932936a85d707ec08082eb05021224151830e8913049414087f6879b0ed420683cc833f14c40cf4487830e073c8008d468903459c110447f813a02941dd4169839e02740b44479839e02748694469808a17fa113c09d044d011600e80451cad09a62348b54837706d40dd826921d911d66b98de302163552237c5b30f6d11a683e8b5888cb056406982df0ef20b34117916888b31b6c36c818488ab027c10d43819b0a33040848d6a86170c2c6f9434787021c4c1a3855687031c4c1c0836d06aa32c21c0cca906c2382a12fc4a70701028e276849f085a1a1c12f80a30fd911461cf8784888f03e4048444585b641e2048c091096a0552033cfdb1e2611fc0338fa10e050a4e07d928b003d01a614e829300d2080a0e0c0eb038246fa160c66b0333127c3f5418983123d2c0cc424984de050c1644101845204020edc2c720be076a080c22f07e20ff4118824903860b040a1809d01d6046c3a287430eb61da4080443981d649ec95340d781ae1cb408d4433a47e070a20ec0bb049106460c881d688374b0c095440b859a08bc8bb41978b3a)))) (q (q (ReplayFast.packedGroup 6 0x1364047812a80d30eac1a38020805f11b425d846a805b050c1104021805a01a44f0802d00d200845ac809116a20c4c01780bf169d00be034802d00422d641898853159a02ec017858516ad02460488069005a00bc5ab82cb00422d64189809321d21cfc74d8853016e2b3427e8338812300b40348b4f012204cc017816d16ad024e016806913c102460168069005e2d5c070802d00d20c4c0178b57059600845ac844b01b203e47fa866b095a19fc4f080b70b260bd427586df0e7e1d0c3b6876915fa4a9c1cd820504960504325825d00d601bc56681611466024c2de83310aea06d422685ed04120472017c02d00d200bc5a784e5062600845ac8afd0122123424f8b51047608cc06c4091805a01a40108b59062625ac20380df02662bf42768ff50bd6028c3358091150500be0168069062600845ac80ff12d60bd47f9866b21d62a0c57e840703d204cc017809196a201a401689e1013a00845ac80eb092a02bc048819d0e8903fe0168069062600845ac84ed0a0a127c2568afd16a204cc292811501b243fc1d083ff0d3203fc8548642804300b4034802115f903fe21b87ba80430084325802d00d20c4c27489e101fe12b4099865301d62d5c81f86ed05a2174c541809d015e1d143d4927d0fea2d3a07fc069005a0c4c07f8b570a0e1404010864b005a01a418984e913c21b6c87e85270dda2d3c87784070ba6401427283b50c0d03fe0108069005a0c4c32981330d12140427380210c9600b4034831309d2278436d8b4f21de47041da87450e92130c3d4842920960f32010c069005a03fc5ab80df06261bd4010849f023e09a457e8021005a01a4189849f01fe2d5c08f80d901be04cc161815f096a0b7c12d411f820a0f248f04021805a01a407f8b5701be04cc5a88afd058603ac24a866d09fe008207fce5b10423934016806901c339f457e4069825a01a206ac6530735034e04f927c80d303fc16180eb00d21b6473e923f0cae1cfc3a287430266174c3ad876901a6035406c80e1020208c408f91eb03ed03861418dca81ab03fc03486d91cfa1cfc91f813301d6195c2e987430ed2034c27388e703ee08c41438dca81a70b0c069822f062e0b3406c8237254e050423281f102e606f412380d480d303fc075818f02620b3c9b980a7023e05140fb8083013e01bc638872518fd00b603480e1005a465405fc49f10b501a6093813700d22b6c016919501c204dc42d848d09ce05540998ff50cd6118455b406985ee026c09382bd01c200b40aa8133232a0b6442d8423091a05644f984e71fea02dc335860323020bf41ee8db70ca21e0c3c28787012a1d7c3b687410e720fb48df80d901d221cc80c80f900d2045c12e80bf02ce05320acc02d232a038417b809b08460b6409382bd02aa04cc7fa80b70c0620643c187850eda1d040ac829d02b6406406c83ed012a0f04587415b81c24654016842305b205540998ff7203202541f680d882b30b6488c4127a32a03841fd802d805a049c4f981371366055409982d904ce2712093c137005a26cc16c919513d640bc98e899e805b0554099802d024e03644318b7102b208cc5b74127857a055409982d705f21e143a09175024e2dbc0acc6bd160d049e01682bd05ae056c17c87850e8245d45b8919502b240bc4b58127271e02da0adc2d7026e1ffc5694159805a0af416b815502660be43c2874122ea2dc48ca87830eda1d7c17b849f016e026c3019115203105568ca80e1089603640aa82f7026e21d404d80f91fea19ac05b860301be0af4562815902b62adc0e88b0682b703848ca8ff50cd60bdc43a809b08961b1406c415993e627ac4e284e308b5055607085d9232904de0708853232903860168158816b11448a9402d8cf205f405a899f02b6140442781551cd20b6c36d84e703be209437f80e10996160430282ff0a7636e43c2802d0a6e176c31d81d301ce171c09b870c82fb056c05a817d099629a20bec15b05b61fba0adc155016a39a416d919505ee056c09982ff0f06209481c809b0a0247ec82782c101b1056e0aa80b5152a0b6c87d91950a0e055405a8a950f0a1d048ca90b5062a2dba05ac0b502aa2c3c15f80b502fa0b6c8ca87ff05fe2c1c0ad8507062a04ca0c1c5f90df5056e16d919505ee1e0c3c2882520720e7c04d40b585b64db43c191950a0e0ae417b86bf07821e5c26d84b502b6025422284230bf20c543358f9d0eea04cc98d809b016a02b20bec15513e6132c4e2415585b605540be8127079620c43c186c902b505f6817919482ab465417b80df084604cc3f8815481c30b6c15f8497008e48bc224844501c2481a099c9f103062e0c0be8b5505b604cc549809d07822c32099c133205e2e040be8b5503062e0c2658b0c830704cc7e1818313e204cc5b68b0d22ea1d043c2936d05b2214c56c418382663f0c4f8818309ce2e048758a930f362c320c1d2cb161905f6096813282b7051441282f7096a139c5b7815b16e2037c8278b6d0cd619b4337809b033203620adc4e716de136c58385eb024e0f020acc15b02fa2e140ac8b11058603ac979904124de2d6454b85d313ea027408d8319078105f60ac817d025a2d620bed3011621056e5c1815b02fa2d640c182bd0312193c08d8b7121d627d404e8a9683132c440c1815909da0af43a287430e821d6c3b4878513ea) (q (ReplayFast.packedGroup 6 0x321a0f5c1e7045e08c4210808300e20c348058c8683d308bc0f3937304620a2c1108101013a07a20f3c22f03ce02cc04f848283cf08c40f3812d0435079e11781e7025a09fc0b881e9858e1d7403d41e7825a04020efc4a50e6107662ca935883a720943af92dd0ef101462818051206907466e88dd7026e377a0e5cdcf02c2373203ac35300e907261a985a683870d4c1db41b986a60ca20d9c3530a5100861b88020833b0dcc010419b86de00820c7c41100410626204802082fb1274010417586da00820b9c36b004105b61bb802082d7124c010416986ce00820b3c365004105861b1802082b70d84010415986be00820aac35d004105361ad8020828b0d64010413786ae0082099c355004104a61bd8020824f0de4010411d86ea008208bc2c32465033e21a80ce82270bb414940678716019a020c22d008101562108054815b159420c401380261052028c4e90a0602b42168e570b32113c757800700a103ee1b4802081ef3cc4216880481eb026c838800481a3071416682e5056901c60388020819f05a455040c3892a045a030c06107620082060c33b004102ae2b48020815302cc0b884848047008c027403f88660fba011d373062e08bc171807b01d600fc01181d707c239f48b387450c961cbc0554023807e4dcc03d923f07de17e411782e3058603ac060802108420cb48ad83e90f76131404a80a9023603ec3a1802302561ce408c92c3091a03b475240c1817601ec07586b10e761cbc2ef40ab8156461401040ab8bf210842d1832d03ca0fa426280f51e2e106c076402380f6013c2fc9373045e0b3417180eb00d601c4037802108420fa406080230a620c9c12080c3050202aa061c0c1084217e49b9822f036648fc11085c3208a03448a44023845e17e442682cd05c6030c14085c30a9206e40118175039207d413680a90525030e9b980ab81561202060c4210bf208bc2d88638809f08bc166807b01d603dc9b587430e7203042e985e70bee17cc08980c30e2a04e406786b10042049c08c91ef00d60474140804e824f123424a800506864bf2089c0c10bee174c03d80eb01ee4dac3a18739062e03bc082800502260f4c3be83e08227125445740c3818217dc2e9807b007e0b34089806f0186029c08ec21b015648ac11040c3862e030c14081ea8227071c06085f70ba601ec07580f726d61d0c39c87450f5200fc18b81190226045606983d28227123424a81130009030603d80eb01ee4dac3a18739007e08bc16682e30182033c07e80ef0126071c08c848d092a044c7ac80048227142c8f080c500c640d207bc4db09ce139407b40fd80f603ac10281110e6e1d049b583e509b603de25c83da819f0c5c01f80c100f60f4c0eb83e50e8a1cbc89540c3862e095c0c840c1859a029c038806f062e073c03d82c301d607ac10d84e5013e0f943a287430f521da4055824f0e9e0f32055c6531eb20882049c84d257a07c201fc22f059a0b8c03d80eb038a075408987150156024c5e981f1007e0ad40a0806f046a4aec2738220812707142f980fd0182084a01fc1c5059a0c945e981f10eb2365c955803f04c203b463b407b825e01ec16a8093019e08bc07b81c3038a044c126806f018502ae2fc80aa81870714117811303aa0adc0e28317045e0b3443d81ff0c8e02545e5916d04c2174c061875881ef04bc0678093062e0b2411782cd00f60a440fd82e10566143434d8ed104ae0bcc0538ff50c06182c27e84950176093413585a900de3c4c1828f9501ee46da067c0cf00f5024e03d8093019f0ebc16f82dd056643cc0e140938622033c15b809d025e024c08a824d00de469405d81010612372a08ac093054a0c4406782b722221d143d49129060a1cbc03d812f0462045408981c2822b0b8405d82b30bbe3fd42f282450041044e1758ffe81270c4406782b722221d143d49129060a1cfc41284e7013a01ec14d812f014e09340378093234a04fc20880b901760fe42e9802123c2070c0808ee105e643cc16487d30565033e188809d025e1b94167937302620c1405384e5081a024c126407b825e01ec15b82cf0262029c1269373060a027c272840d01263d641884093a422422a03dc1130622024c15980cf03860b2c097822f0a0202ec30485a9060a17e44268115105220b43a0871d1fee02548ad80210822161c200807b05e504560e190270565044e04982b3019e070c88881bf0e7e1d7c83d4093819e070c097850d0126044c1888ed10c061782089c22f025d024e06781c30176024c2c28304812704bc06781c30a1a3b4430180bb22ba0c4406781c3025e02ec2868ed10c16180c16682570bf203dc0108093012a07d40de91170e56177a049c0931fed03de2fc84211fea078431c85c30b7205ac14640cf819e04bc87982b30a02071416681fb02020b9c3b888290dfe1bf4301866b203a085406080f700be0ebc164901b08be0bcc092812908ae135424540cf819e43cc15940cf862244443a2872f0e7e209404e8113049a01bc84a9213019d044e18891110e92208c39f8825025e139c16586f50dd2174c28086ff0dfa180c335822500be1ca416440ff82260082070c23f0622070414540d99f420952068c0d11d61013602680bc81a336848e88ea280cb0bc40928064817f09240f540938e5a0342039c073004102461eb8e86811f) (ReplayFast.packedGroup 6 0xb343df406f825e0b1c2e9807f013a01bc3a2875b20b6040409c828100ef02740e7923a80df04e43b5400d8f2204bc979800d065e061427f845905061284176807f056e0b0c04c813900de0c5c2e0819305160b840df80af022a1cfc04081d30c06078a037c22100fe04e403780768133076c097400d825e0c5c0064077a4623242006c12f00ee02643c8860100fe0a0c979800d01c205ac058803c80ef04bc03b809980fe44443a287490e5e208c03f809d03b60b2c2738283022a03fc2df801b027501de09792f30596139c14184a10f220d141f881db062201fc73e87450e921cbc41180770206026409d80e10b7e05aa081c407003601c497f4081810205dc08140998b82026431c85f104ea040a089c27b0225064e06f800d07dd05360c98e19029a32fa0a1c17b043e050c15941d189d201f4083849f1095034e0698e148397072c0c9c19302ce008470641cb897a119c0a6c14d1c4907060e08e0f194a059c70341c1838200840a68e1c838332b409b8cb4801f003c5424165883210f4296816500223aba0d1c1a3194237e40ad81271bea3d5c6ff41a3994237bc0ba8df8832b0654099815b1955065665981751c1906467a2902b0e15003e0078a9c82cb14bc19883bc82bb0e0c22180a1069d054e71e81271c6504e6075807a805f03040b5802e80831434768860b1fea084436f82cd03b60b9c0d1887500161a4494b930708de010415a8839006a44e40ca411583b611fc0598cf481bb14fc06e916a81fb039c05c816702d238f2069ccbb029a388a068c3d1087902e66598e231c4e14940948e24812b07440e5814503363752042c2a11ed1013e00d8426807b04bc01cc04f09ce01fc0ed801b007216fc31c85d3007a021403f83170c72174c31b807b1cfa07043a4848d1046078496b864b0d9a07f48be86451e721b8406840858436093406983e4807b076c372815280731b9403f81530072021200dc425084201fc01e81f503b6006c01c804f0dca054c042c065051a095c02f819080cb008c03f404f826201fc02780a8807301fc01c806503aa02a2032c13100fe008c0a9403985ca01fc3728153059a43cc0e2802300f1006e0fa85bf01be108421281db007a01fc0a98317059a466405c809508aa01bc01c8c9b010a07143ef8065095e006a042c07f00f60b9c22a806f010a322c7ec90db1f1a3254640842b193a118c002408580de04c4273818b013e03f495d8253075900e60fa8425084200f40ed80df02a602e404a82e7059a466418b85bf07320e8c1c6922303de44ec7ca81df007207cc30e80850a164b9c1158138810b48dc8ce91d5025500e6042803902ba1b347cf85310a5a130435440b983ea1094210803d03b6037c0a98317080e04c403f807b022a365c392825900de086c0b282e70172075c20e411580fe045410d80eb02ca33443ef841c82a701fc059817100f607dc10d8153201e0f920fbc07f00f604560378c67244648dc238403d884a00f40974077816601da01ec425007a108404bc0b303b601fc03bc17119e900f62128421045a07d4166807705ca07140ea90f308be00f4098807980fe139c03d87fd00be1d143d480930ba6045203bc42503ea01fc01181f505ce117c210842500fe101c09886e5007e02ec03b805f02ca0f4a03bc42500fe07d4173845f02621b9401f80bb059a08b42e186df1fea02dc307860b00f208e43528645056a071c6988187018a049403b8013003635cc64f8395021235246a88d4b012e31020fac425025d06d6305823c82a708fc10d9129044101e616682111fea0ba436f8421108a002c02081530c2e06d403c82ae81a7403c06941dfa2823c4c01a80391f1e1cf40f941d78166071433b4193995604dc65941799982066c65540e998d231ac09b8c6e81cf32fc66081611965031e0638d131a0e04dc67f40c7818e33f40a28d04818f05840cd8cfa81870e2430583a0807f00fc0eb40978aa215f43c987f3039101d603a847d0391003e13f83010f0a0bdc0ef8a9f032629ec1cf809b0ce612540c98a7b05ae077c13f89a106021e1472a8a9f0f0e1c6c39c87410f061ef43b6875f05ee1acc328864d237e3fdc86b839f01d2039c04b809b203203e40bc829d0186097401780c70eaa080c2e4800e8327077c1808a9f0f0e1c6c0c98aa105ee1a6c04d84951fea19ac359865314d5077e0c98aa104fe0c043c3873905ee29ac07580a30136455c1198a7a8327268413f84e903ea064c98d8a990a06127c0ef817d00e2212c65f41f587b22a7c13f82db26360bf42288a9883d70aa40f58df108c637ea0f5c45d0615077e21281de83b7076c0f4c12d00fd076e096805583d201ec08081e7045e08c40f5823f01d6139c0df809d2222076c3a285d30e5e03fc0f88231045e08fc04e807b03d244443a2872f01fe1d2441184e7058a079c114805526ae3d4c20e830d1a3107c6403915a83d707ac03d81e903ce4dcc11782290462050c070806f040a03bc0f880131ede13bc1868bb7060e07d41a2842d0982142c04780c483eb05ac24a839d04dd07c603d806f03d2081407781f1061a14220f8c07b03d208bc73e87491046079c9b98e5904620b148d58055010507ae0f4807b058a04040f3822f045208c40f592c11b5207d40f89223010648dc9068f95065507d6066806f047e0aac88841f18ce2))) (q (q (ReplayFast.packedGroup 6 0x2e400040d3897a0002028c051000103162ae8000817f060c00040bb81e20002022c045000102860508000816b11a400040b18eae0002057c1cd000102ae1e18000803b007400040a9a71e0002053ce570001028e9be8000813b140c0004097893e0002049c4ad00010236255800080ff1294000407b89d2000203cc505000101de283800080db04b400040638846000202fc41f000101562938000809f148c00040418a3e000201fc4eb000100f604b800080731fc400040239022008c8d98c828047043c0868d3c803301746d040178a4a0006000807e800716cc10e40018032000400190f3004600e400b804f0529005e03d801921e600e401184e70ffa1d143ad872f0006017c04e812f00f603ac000805501fe045467a8ee10b7e0efc1f1880707ce174c6cc8d491aa2005c0a3814903723a240d9403980f6008c27387fd0e861da43a287a90e5e1cfc3b68003003243cc02f800105960df41378181225208dc04e826307a60ccc0ab80fe803300040978055003200e4011800309ce01ec07587fd01761d143a1872f0ed200f40df809d101e04fc07f84070ba601dc93f828c807b09bc06a8294807300fc3728023800604c200cc001025e037c00c83ef00460fc40278115036204f48058665007100660018019026204bc000807b0152139c466804f02be05040d8864b007316dc2f89238803304c4097800100aa0a540df80bb022a139c04e91d7027e49140384001800604bc00c8001051a095c03c4001826204bc166805505ee01ec09c84e71cfa0b9c3a18739007201040498071014e071c0e28205000203bc285812b018a018c38c4039826204bc03d8e7d0e861ce400c813905ee17e401c8001007a029a01cc12f00f604c42738e7d0e92208c2e992d70c9617e43a18739003204e428580a303fa00e407b86cc8083006c5dc401980322034097401980f2006409886e5025e01e4879803f011a02ec1d782c505ee0eb405b80410c060f54000401980da06dc097807121e601048fe84b3003232fa046c12f00f604c4372807921e600fc16e82f71fea0104273866b041a000203cc12f02621b64166805505ce01ec02f82c31cfa139c0c0837d0e7e233416f823702821de40de840b00f1013e03d80eb09ce39f411b8e85022e1cfc3a287430e5e1ce4027808d025e01ec07580df05ce02ac203842100e2029c088800501de453c26040ab80aa1db4412864b00f603ac06f80ab031e16fc31b8603015e08040a140af84c60b7c2808701000a19ac05186cc815701543b6864b00f603ac06f80af015602740bd826309de001428580a323d210b4901884b07d6004c2688071177a0f5c06c8718815f01544038d4c815733dc66a828700263dbc1ce807118d902360b880b3025e079c67a404f80f639f43a1873901d6094406f80ab009e04bc0f382e7059a20341f98039010601c40c780a718fa044408c800501ba03bc246808d25f502ae03d8e7d0e861ce411b80eb1d0a192c06f85f909de0f3c03880a702220014077850b085a1c3a053c07102d60462051c48d095202aa04cce411c5a05847214097811e0084233819d1c79008609480211c35023e0bc8cbe811305b40aa80fb1945011e0ca80d2805f011c01789fe808f01fc096804713c60b6c04489d5057a271c35f83c1096a1114335819901362f04032404780fe04b44f189fd09ce132c16d82bd10aa01fc0238537245e1554072864b1cae001427f878d263611142e4858102a102264e3807f025a278c01789ff011227f416b82bd00fe3c0c35f80bd096a111412f866f13f5022601784cb13fd00be03f802f025a278a017c07f0112275415e802f017a028c05a89fc8113022403f402f80fe00bc4ea8089846627f40968088805f01fc7fa866b10a626d407c802f0f8e1ddc12589c68113278c04489d505ae125c4e3402f80fe14140e6802e811301fc22580e2810b15e40e187b50391020671e936f1c4901be0f4899d00de02f403f808113524c8404289ab05b61e7a042c07f0d3602d44cd408183d201bc05e899d133201fc3f880a313560b6c3cb8423134101be03781e9133901be4cc89a7092a01bc4cd8673088d01be4d39101247e26ac11989a880cb40bc06f851a80b327f405289a8805b01640e8402380060eca00fcdff1bde05146fa400d9c3237f47128145035e38f2005c5530295000e001850d0d3604bc357906100fe04e403d82c303b63b4401181b501520774038801900160a2c04e818f01ad002e03d8dbb1cf9000e097802d03b6000c175816f010a029a001c065025e01fc0548065025e076c016828100de01fc0069373007e000c00f800b00f5007e00d85c303ca0cb40f8863309a60ee44b780890c31002e09c801900e2046439a8737104a1d048138e7d0309000e27782ed085a04148f0800b24da03b490687e7003e0ac437086e3000609e423781ba803f4784082850b05da136404783b90226007c34a846f100500b6097807f0046020409781db001a01fc04b93730059025e04b812e810304bc03f900b015101be097807f001a01bc032906301024dcc054408183b600b66cc80bf00f648fc016828a80cb0194097406f825e0a04040800d00fe01bc03d82c3013209bc0b8923f08250266037812f00fe003403d813902361d24411809904de39c414582cf014d0266947812e8103) (ReplayFast.packedGroup 6 0x3ec0368d828033346c1c983f71afd0026013802f1a36002400c8cda805f36140138023005e35cc0cb8d6f0afe01749848cdb04fa349c0c58d6c805f009c0118d851afe15f400c83f507ee336c6c48d1b1a4e35cc0c3820f1f29009e00c8407022a0c8c49c84cf011a031200cc407022a00d40138019005e0f146c393091a360fdc1fc8d7f1b120e4430f804a803300d40138d850aa2101c08a83bf00ca070c6b687b10f2606e40188d3d007e0efc6c280531a360fdc6bf805d00323dac6c481870109014e17d81a1017e014a013c407022a36146418023004e0efc77385ab038500d620381151b0a0c8c01a83bf007e01846418069004e032c68d82071b1215e4132872700d501862038115006a003c2038115072235fc1fa83f71b12346c02b8db31ae500d62038115004600d41c88d7f07ee018201ac023006a101c08a8323074e01746b98f991af501869848d1a80970c8c1d3805d0c6e00e46d04023990601bc66d804b0196346c7968023011a05d2025cc83004e05d41918407005e0f146c3806100fe01cc6c280690aa21c9c6b7857f031a012c03a4073871e186c6bf83f51b11018601783c51b0e320c0ba8323080e0184022827100f602747c080718c36346c1fc8d8880df03341e3802e80db101c03680dd1afa04547908d7a80db101c6bf80db02b23ef46c2406b831a35ba033c0c900c7005c071405f8182042a002c09b0116001202cc10f1e3d00fe02f803f013901460c38110808b0ea4044403d80f6044402a402180ee000403d8054803b000401c401b800202c2007c0770189003638880ef001705ac0854001801a0074031801b0016188405b806d002e00040388073004a008401e800f014d00f62d0809b01820202007c07701ee01442c6800e804301dc0be816b132202f42d985bb01ee02d40078050803b018c00d800b0c4202dc00b800100e201cc03b80ad001a00840be816b132202f42d980f7003a047c31f40218036018c005800d0c5a189c00b800100e2008447081210166434403740218036018c00580ad002e00040358077025a03dc2b1801c801b006c0058621016e01b4000807100e6037c2e08993131a2654265898a8017005c00d800100d600f400d80630002009400b806b080e001c06b400180c6006c000862d1756076c0058f41002e011402c801b011e00340104059868203bc01d809b1dd20cdc0cf81ea808b006c03186d30daa403400680e50043006c070400b802e006c000862d00c60094073802080030004069801b00ce000400b811b00da006c0b5809b0002019c00b800b01b201dc031801b1d723eec2b280ab206a0114139858d1f6e1ae4091400b80c6006c31080b700da05ac04d817d0002019c00b80770b8216cc00580b30a3603a47dd80ab206a003c022400b8036002c1cb80d8801f041431f400b80c6006c31381f31d720362000c067002e01b4000800d0036018c3f4801b0106018c00581f30c4e031a005ceb9034e0382000c01b00c6019c00b806d00023fe475c800d01c10006033801700da018c00d8001001e188430e80a9014a003415e87e902fe016400580cf23fa00ec04a400b8106061c2658e3d1c4a36b4005857d0aa603bc3a6809b0fe64c6c2d2405980b2027c54f400f80da005c033801b0106018c3f4800d0256189c2e0800f02c601ba095c01b0c62031e2b580e0801b006c09540018036018c3f48001018e3ba401d800d19de33cc09b8cec801b006c0418063001904ae0b580ef0135000606f806300361874054800102fa003c04f806e818f006c03187e9010602dc095809b025e189c2b580c70002029488080ce825f18c409081af1eee07aa095c01b01dd0036000817d0019019e00d8067011f03bc7d240678036018c0338bb5000d019e027801700ee018c00d808f00ce3adc7f08fdb26de163c008812b23c20ab407b847b077a14fc35086c11921023e00d808e81cf001c07340ef812e03ba096c017007a4dbc0a6407980f202ba076c07b01d901be0f9806e81c30384712411b880e035a072c03b2079038e0708e2501ca3832070c0e301c10296113802f014a2672037c17f00dd03860708e18823338bc71d815b198902c603b80b0802b15ec2d28ef30029045e65581271c3504566c081731b0903fe6fc8dff02b237d206dc0ff1afd027604e807f00a9032606480db026605cc71340c99c2a032471b4113886e01ec26c83211f5d04460368017011a020c049828f0345040e08981030222056c66041139c6e388c0b48cba8223056408140db9c2a38340ac8e1a8193051471140a183e624c40374009878e0322003c4cd013a05940508009000e3abc06d852d087602d2087c74b029d037602e803b01b904366aa8083035a06a46ab410b80da026a081ce27024e32ca080c1011c6632fc0ad8e24820304040b681671c45040665981551975023e00b803c8043023c0108e3d033a386207fcd7d0266360207ec06b1ace049c1c040dd910a0372007c17f03e6003a078c18f031200ba077c09d00f6212a076c07700a902260e08089038203b46538133195d03b60e0815b02ea3822064c0c9005d03ae6ac810b1af503960cd8e2681c7051409b8e3c81c3058470d4065838616ac7ef400180ca000206ec15d000100b6016800081b3072c00040c38186000206bc0fd000103567e580008173)) (q (ReplayFast.packedGroup 5 0xe03b807b001a0094003801b001200047fa800f0006001401c805506a200b402f86a5020e040c0238df5085e044c04881a5014100360038001000a049421f80330ec9001e010800d002a001c0334015803a017c000862326de00147118e2b024a0fe469a4007800e00040814013812e047a008c0010c6d003e03b80790d36002406185bb05de06440338331066a47f402f80f10171003623b80048017005c71d8005020e3ba46628119024e3c947224009800201dc01e400783f200160058007000a00240068f41001e005c23a400f806e1adc031400d8016001c0028009001a00dc35b801e801b001c00b80eb1bf9002e00380170012020c0d7800d1bf9001e0048083000e06bc0028df9069a37d40998dee800f002404180071bf206a46ee4007800a0024041800702e637bc0d48dd2800f00240418dff03523792002c00f00120d040418005035206bc6ed8de502b23772002c00f0072004c004803b00fa016c7cb83410022003c7ba80070656002c22080051bf203e400a8d6302b2043200acdf51c0a01646df400b801637f2009c0090076004c03e401180124e440048083034e0d0407f800f802e00242b5803b000e020c1a0807d030e004402d804f001e03bc7dd8eb9066e03d40b580f90ade38fc7128dc31b5a3c7c04c87530e9a00ac0a78d15102a35a2007c0090682005c2ac804f0082002401d807d00b6012404181871f2e0d0400b856b000e03d400783df004a05ac07c80f31c4a370c68a8f1f026a021c3a9856701a200a46b4400f9a72117469a40098012005c00c800f0b42040c01c8348801f00642d08009000e00540ce8127001e385200ac5a1020616642ce8cbb191e33140b98cab0882330c2a786ad00a2005200cc0190046009c65940238032008c66040198012006471b802f0886359a013c03900bd006600c8027005f008c023402782b6001c0048443012607b40848d631eae06ac8da401982ea045c004800f888603f2004c0010202008c004800f1c6e05b4660400f8252047465d40098202008c0a98cbe800f001c0008d80800f101c003808d01d9001e00780091afa001c6c2812702b204746418d7f01ba360a003c00f001235f45f78fbd000e320c0ad8d7e801f00246be800f0032009c6bf815b1906010c0d78d7a804f00640078407004700e49b74019801e00246be8d85024e05646418fb31afd003e046800e801300640048323080e05d406d834d190500660048019071e35fc1fa8d890c4635ca00cc023003200fc0048323080e0114051821900e1008e00c8009074a003a00cc0230012009c00c8057074a101c05d83230b863dbc06a40278046) (ReplayFast.packedGroup 1 0x1dc05780070002004c02f8021000a376c79281d90021000603b800300f6003400080550036025c351804d0015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26590 : (runProg 6 (evenMask 217) (s26590,get4 s26590 0) p26590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h64 h72 h76 h78 h79 h80 h90 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26590 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1171 u24 24),(R Z4889 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z2001 39),Z6440,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2785,(R (R (R Z7726 u28 28) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z191 u76 76),Z4276,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1444,Z5451,Z1444,Z1444⟩,⟨Z2236,(R Z6767 u24 24),Z2236,Z2236⟩,Z3028⟩,⟨⟨(R u79 Z555 79),Z4506,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5602 u90 90),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7000 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3237⟩,⟨⟨Z985,Z4727,Z985,Z985⟩,⟨Z1845,Z5786,Z1845,Z1845⟩,⟨(R u49 Z2586 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1229,(R Z5342 u90 90),Z1229,Z1229⟩,⟨(R u120 Z2068 120),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2872 120),Z7771,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z263,Z4333,Z263,Z263⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2270 106),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3047⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4547,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5641 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),Z7086,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3339⟩,⟨⟨Z1027,(R Z4804 u72 72),Z1027,Z1027⟩,⟨Z1861,Z5862,Z1861,Z1861⟩,⟨Z2628,Z7527,Z2628,Z2628⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3997 u72 72) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),Z5381,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2176 106),Z6596,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2928 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4372 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1505 29),(R Z5519 u90 90),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3087⟩,⟨⟨Z883,Z4588,Z883,Z883⟩,⟨Z1789,Z5675,Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R Z7204 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3452⟩,⟨⟨(R u29 Z1056 29),(R (R Z4826 u72 72) u90 90),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1925,Z6008,Z1925,Z1925⟩,⟨(R u120 Z2672 120),(R (R Z7611 u64 64) u128 128),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,Z5426,Z1388,Z1388⟩,⟨Z2205,Z6704,Z2205,Z2205⟩,Z2983⟩,⟨⟨(R u65 Z446 65),(R Z4436 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1568 29),Z5574,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6950,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z936,Z4684,Z936,Z936⟩,⟨Z1825,Z5740,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z7257,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3540⟩,⟨⟨Z1125,(R Z4849 u72 72),Z1125,Z1125⟩,⟨Z1965,(R (R Z6100 u64 64) u128 128),Z1965,Z1965⟩,⟨(R Z2757 u56 56),(R Z7668 u24 24),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1178,(R Z4895 u72 72),Z1178,Z1178⟩,⟨(R u39 Z2031 39),(R Z6460 u24 24),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2807 39),Z7734,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z201 1),Z4296,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5461,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2240,(R (R Z6805 u64 64) u128 128),Z2240,Z2240⟩,Z3032⟩,⟨⟨(R u12 Z567 12),Z4515,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u80 Z1644 80),(R Z5611 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2420 109),Z7007,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z992,Z4732,Z992,Z992⟩,⟨Z1849,Z5804,Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R (R Z7394 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1236 120),(R Z5349 u90 90),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2083,Z6548,Z2083,Z2083⟩,⟨(R u120 Z2879 120),(R (R Z7790 u64 64) u128 128),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z283,Z4346,Z283,Z283⟩,⟨(R u93 Z1489 93),Z5498,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2276,Z6842,Z2276,Z2276⟩,Z3051⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4554,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1735,(R Z5646 u90 90),Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R Z7095 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨Z1032,(R Z4811 u72 72),Z1032,Z1032⟩,⟨Z1866,Z5872,Z1866,Z1866⟩,⟨Z2652,(R (R Z7545 u64 64) u128 128),Z2652,Z2652⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R Z4006 u72 72),Z88,Z88⟩,⟨Z1327,Z5389,Z1327,Z1327⟩,⟨(R u106 Z2180 106),(R (R Z6628 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2942⟩,⟨⟨Z357,Z4384,Z357,Z357⟩,⟨(R u29 Z1509 29),Z5527,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),(R Z6889 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3094⟩,⟨⟨Z901,Z4603,Z901,Z901⟩,⟨(R Z1812 u103 103),Z5697,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),(R Z7228 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3458⟩,⟨⟨(R u93 Z1077 93),(R (R Z4832 u72 72) u90 90),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,Z6024,Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R (R Z7638 u24 24) u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4043 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1395,(R Z5433 u90 90),Z1395,Z1395⟩,⟨Z2212,Z6721,Z2212,Z2212⟩,(R Z2994 u90 90)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4458 u90 90),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1583 93),Z5579,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6963,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z959,Z4689,Z959,Z959⟩,⟨Z1829,Z5755,Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3566⟩,⟨⟨Z1137,(R Z4858 u72 72),Z1137,Z1137⟩,⟨Z1971,(R (R Z6168 u64 64) u128 128),Z1971,Z1971⟩,⟨Z2768,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2768,Z2768⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R Z4902 u72 72),Z1193,Z1193⟩,⟨(R u39 Z2037 39),(R Z6488 u24 24),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2820 120),Z7742,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4314,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1468 29),Z5468,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2250,(R (R Z6818 u24 24) u28 28),Z2250,Z2250⟩,Z3037⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4529,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1659,(R Z5616 u90 90),Z1659,Z1659⟩,⟨(R Z2456 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3319⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4796 u72 72),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1853,Z5809,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R (R Z7501 u24 24) u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3938,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1245 120),Z5358,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6564,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u120 Z2888 120) u128 128),Z7797,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z4358,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1495 93),Z5506,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2285,Z6850,Z2285,Z2285⟩,Z3066⟩,⟨⟨Z830,Z4568,Z830,Z830⟩,⟨(R u106 Z1755 106),Z5653,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2508 113),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3397⟩,⟨⟨Z1036,(R Z4815 u72 72),Z1036,Z1036⟩,⟨Z1870,Z5968,Z1870,Z1870⟩,⟨(R u120 Z2660 120),(R (R Z7556 u64 64) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4011 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,Z5407,Z1360,Z1360⟩,⟨(R u106 Z2185 106),Z6656,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z2957⟩,⟨⟨(R Z375 u16 16),(R Z4426 u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1535 93),Z5541,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),(R Z6905 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z921,Z4614,Z921,Z921⟩,⟨(R Z1817 u103 103),Z5711,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),(R Z7232 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3498⟩,⟨⟨Z1102,(R (R Z4837 u72 72) u90 90),Z1102,Z1102⟩,⟨Z1951,(R Z6056 u24 24),Z1951,Z1951⟩,⟨Z2731,(R Z7646 u24 24),Z2731,Z2731⟩,Z3739⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4254,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1404,(R Z5440 u90 90),Z1404,Z1404⟩,⟨Z2219,(R (R Z6730 u64 64) u128 128),Z2219,Z2219⟩,Z3007⟩,⟨⟨(R u12 Z515 12),(R Z4464 u90 90),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5588 u90 90),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6974 u24 24),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z968,Z4703,Z968,Z968⟩,⟨Z1833,Z5760,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R Z7336 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨Z1143,(R Z4865 u72 72),Z1143,Z1143⟩,⟨Z1975,(R (R Z6400 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R Z7698 u28 28),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1198,Z5321,Z1198,Z1198⟩,⟨Z2045,(R Z6508 u28 28),Z2045,Z2045⟩,⟨(R Z2839 u103 103),(R (R Z7753 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4320 u90 90),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1473 29),Z5475,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2260 12),(R Z6822 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3043⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4542,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5623 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7042 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3331⟩,⟨⟨Z1022,(R (R Z4800 u72 72) u90 90),Z1022,Z1022⟩,⟨Z1857,Z5855,Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3990 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1266 29),Z5376,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2165 106),Z6576,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7814 u64 64) u128 128),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨(R u29 Z1501 29),(R Z5512 u90 90),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),Z6858,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3080⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4580,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5666,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨Z1040,(R Z4821 u72 72),Z1040,Z1040⟩,⟨(R u109 Z1905 109),Z5992,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2666 120),(R Z7571 u24 24),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4015 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1382 u28 28),Z5416,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2189,Z6676,Z2189,Z2189⟩,(R Z2970 u42 42)⟩,⟨⟨(R u1 Z421 1),(R Z4431 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1555 29),Z5548,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6924,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z931 u90 90),Z4620,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1821,Z5716,Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3512⟩,⟨⟨(R Z1118 u24 24),(R Z4844 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1957,Z6072,Z1957,Z1957⟩,⟨Z2751,(R Z7655 u24 24),Z2751,Z2751⟩,Z3759⟩⟩,⟨⟨⟨Z183,(R Z4264 u90 90),Z183,Z183⟩,⟨Z1409,Z5444,Z1409,Z1409⟩,⟨Z2225,Z6754,Z2225,Z2225⟩,Z3016⟩,⟨⟨(R u12 Z522 12),Z4475,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5596 u90 90),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z979,Z4722,Z979,Z979⟩,⟨Z1837,Z5778,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z7351 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩,⟨⟨Z1147,(R Z4871 u72 72),Z1147,Z1147⟩,⟨(R u39 Z1987 39),Z6416,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2776 120),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1172 u24 24),(R Z4891 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2002 39),(R (R Z6448 u64 64) u128 128),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2787,(R (R (R Z7729 u28 28) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4280,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1446,Z5454,Z1446,Z1446⟩,⟨Z2237,(R (R Z6778 u64 64) u128 128),Z2237,Z2237⟩,Z3029⟩,⟨⟨(R u79 Z556 79),Z4508,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5606 u90 90),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2409 109),Z7001,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z986,Z4728,Z986,Z986⟩,⟨Z1846,Z5787,Z1846,Z1846⟩,⟨(R u49 Z2587 49),(R (R Z7382 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 Z1231 120),(R Z5343 u90 90),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 Z2070 120),Z6536,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2873 120),(R (R Z7775 u64 64) u128 128),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4334,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2271 106),Z6839,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3048⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4550,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1712,(R Z5642 u90 90),Z1712,Z1712⟩,⟨(R u80 Z2476 80),Z7089,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3341⟩,⟨⟨Z1029,(R Z4807 u72 72),Z1029,Z1029⟩,⟨Z1862,Z5866,Z1862,Z1862⟩,⟨(R Z2649 u56 56),Z7532,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3998 u72 72) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),Z5384,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2177 106),(R (R Z6600 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2933 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4378,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5520 u90 90),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3088⟩,⟨⟨Z894,Z4599,Z894,Z894⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z7211,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3454⟩,⟨⟨(R u29 Z1057 29),(R (R Z4827 u72 72) u90 90),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1935,Z6012,Z1935,Z1935⟩,⟨(R u120 Z2673 120),(R (R Z7617 u64 64) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1390,Z5429,Z1390,Z1390⟩,⟨Z2209,(R (R Z6708 u64 64) u128 128),Z2209,Z2209⟩,(R u106 Z2984 106)⟩,⟨⟨(R Z455 u77 77),(R Z4446 u90 90),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1580 93),Z5575,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),Z6955,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z941,Z4686,Z941,Z941⟩,⟨Z1826,Z5741,Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3559⟩,⟨⟨Z1131,(R Z4850 u72 72),Z1131,Z1131⟩,⟨Z1967,Z6120,Z1967,Z1967⟩,⟨(R u120 Z2762 120),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,(R Z4896 u72 72),Z1180,Z1180⟩,⟨(R u39 Z2032 39),(R Z6472 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2815 120),Z7735,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4306,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5463,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2241,(R Z6806 u24 24),Z2241,Z2241⟩,Z3033⟩,⟨⟨(R u12 Z569 12),Z4518,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u80 Z1646 80),(R Z5612 u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7008 u64 64) u128 128),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3263⟩,⟨⟨Z993,(R (R Z4786 u72 72) u90 90),Z993,Z993⟩,⟨Z1850,Z5805,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z7489 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1238,(R Z5351 u90 90),Z1238,Z1238⟩,⟨(R Z2107 u42 42),Z6552,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u120 Z2882 120),(R (R Z7793 u64 64) u128 128),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z292,Z4350,Z292,Z292⟩,⟨(R u93 Z1490 93),Z5500,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2279 106),(R (R Z6847 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3052⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4555,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1736 u42 42),(R Z5650 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2505 49),(R Z7110 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3392⟩,⟨⟨Z1033,(R Z4812 u72 72),Z1033,Z1033⟩,⟨Z1867,Z5956,Z1867,Z1867⟩,⟨(R Z2653 u56 56),Z7548,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4007 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1328 u28 28),Z5403,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2182 106),Z6636,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z2946⟩,⟨⟨Z360,Z4387,Z360,Z360⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5531,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2316 109),Z6893,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3098⟩,⟨⟨Z905,Z4604,Z905,Z905⟩,⟨(R Z1813 u103 103),Z5699,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,(R Z7229 u24 24),Z2522,Z2522⟩,Z3488⟩,⟨⟨(R u93 Z1082 93),(R (R Z4833 u72 72) u90 90),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R Z6028 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R Z4044 u72 72),Z141,Z141⟩,⟨Z1396,(R Z5434 u90 90),Z1396,Z1396⟩,⟨Z2213,Z6722,Z2213,Z2213⟩,Z2999⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4459 u90 90),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1590 93),Z5584,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),(R (R Z6971 u24 24) u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3183⟩,⟨⟨Z960,Z4692,Z960,Z960⟩,⟨Z1830,Z5756,Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3569⟩,⟨⟨Z1138,(R Z4859 u72 72),Z1138,Z1138⟩,⟨Z1972,(R Z6187 u24 24),Z1972,Z1972⟩,⟨Z2769,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2769,Z2769⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1195,(R Z4903 u72 72),Z1195,Z1195⟩,⟨(R u39 Z2039 39),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2822 120),Z7743,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z244 u77 77),Z4316,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1469 29),Z5470,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2251 12),(R Z6819 u24 24),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3038⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4530,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5619 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z7016,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3320⟩,⟨⟨Z1017,(R Z4797 u72 72),Z1017,Z1017⟩,⟨Z1854,Z5815,Z1854,Z1854⟩,⟨(R u113 Z2612 113),(R Z7503 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1248 u72 72),Z5363,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u109 Z2121 109),(R (R Z6567 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2889 120),(R (R Z7802 u64 64) u128 128),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4359,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1497 93),Z5508,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2293 u76 76),(R (R Z6855 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1756 106),Z5654,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2509 113),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩,⟨⟨Z1037,(R Z4816 u72 72),Z1037,Z1037⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u120 Z2661 120),Z7562,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1374,Z5409,Z1374,Z1374⟩,⟨(R u106 Z2186 106),Z6664,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z2959⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4427 u90 90),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1552 u78 78) u90 90),Z5542,(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u109 Z2322 109),(R Z6906 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z922,Z4615,Z922,Z922⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u49 Z2526 49),(R Z7235 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3500⟩,⟨⟨Z1105,(R Z4839 u72 72),Z1105,Z1105⟩,⟨Z1953,(R Z6060 u28 28),Z1953,Z1953⟩,⟨Z2734,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2734,Z2734⟩,Z3741⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4256,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1406,(R Z5441 u90 90),Z1406,Z1406⟩,⟨Z2222,(R Z6736 u24 24),Z2222,Z2222⟩,Z3009⟩,⟨⟨(R u12 Z516 12),(R Z4466 u90 90),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1594 93),(R Z5589 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),(R Z6975 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z969,Z4704,Z969,Z969⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3577⟩,⟨⟨Z1144,(R Z4866 u72 72),Z1144,Z1144⟩,⟨Z1976,(R Z6404 u24 24),Z1976,Z1976⟩,⟨(R u120 Z2773 120),(R Z7703 u28 28),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1199,Z5322,Z1199,Z1199⟩,⟨Z2048,(R Z6516 u28 28),Z2048,Z2048⟩,⟨(R u120 Z2867 120),(R (R Z7758 u64 64) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u14 Z258 14),Z4326,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1474 29),Z5476,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2261 12),(R Z6823 u24 24),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3044⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4543,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5624 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7067 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3333⟩,⟨⟨Z1023,(R Z4801 u72 72),Z1023,Z1023⟩,⟨Z1858,Z5856,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7513 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3992 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1267 29),Z5377,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2170 106),Z6580,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2895 49),(R (R Z7817 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4366,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1502 29),(R Z5515 u90 90),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3081⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4583,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1770 39),Z5667,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2513 113),(R Z7176 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3436⟩,⟨⟨Z1041,(R Z4823 u72 72),Z1041,Z1041⟩,⟨(R u109 Z1906 109),Z5996,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2667 120),(R Z7572 u24 24),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4016 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1383 u28 28),(R Z5418 u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,Z6680,Z2197,Z2197⟩,Z2973⟩,⟨⟨(R u65 Z434 65),(R Z4433 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1557 29),Z5549,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,(R (R Z6931 u64 64) u128 128),Z2329,Z2329⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z932,Z4675,Z932,Z932⟩,⟨Z1822,Z5719,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z7248,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩,⟨⟨(R Z1119 u24 24),(R Z4846 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1961,Z6080,Z1961,Z1961⟩,⟨Z2752,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2752,Z2752⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4268,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1410,Z5445,Z1410,Z1410⟩,⟨Z2229,Z6755,Z2229,Z2229⟩,Z3017⟩,⟨⟨(R u79 Z550 79),Z4476,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5597 u90 90),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2385 45),Z6992,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3233 u64 64)⟩,⟨⟨Z980,Z4723,Z980,Z980⟩,⟨Z1838,Z5780,Z1838,Z1838⟩,⟨(R u49 Z2577 49),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3591⟩,⟨⟨Z1148,(R Z4873 u72 72),Z1148,Z1148⟩,⟨(R u39 Z1996 39),Z6424,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2777,(R Z7716 u28 28),Z2777,Z2777⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1173 u24 24),(R Z4892 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2003 39),(R (R Z6452 u24 24) u28 28),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u39 Z2801 39),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4292,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1448,Z5455,Z1448,Z1448⟩,⟨Z2238,(R Z6794 u24 24),Z2238,Z2238⟩,Z3030⟩,⟨⟨(R u79 Z557 79),Z4510,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u80 Z1638 80),(R Z5607 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2411 109),Z7002,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z988,Z4730,Z988,Z988⟩,⟨Z1847,Z5788,Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R (R Z7387 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1232,(R Z5346 u90 90),Z1232,Z1232⟩,⟨(R u120 Z2073 120),Z6540,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2876 120),(R (R Z7781 u64 64) u128 128),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4336,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1486 93),Z5496,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z6840,Z2273,Z2273⟩,Z3049⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4551,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1733 u42 42),(R Z5644 u90 90),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u80 Z2479 80),Z7091,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3357⟩,⟨⟨Z1030,(R Z4808 u72 72),Z1030,Z1030⟩,⟨Z1864,Z5867,Z1864,Z1864⟩,⟨(R Z2650 u56 56),Z7535,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3999 u72 72) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1304 u90 90),Z5385,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u106 Z2178 106),Z6604,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2934 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4382,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1507 29),Z5522,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3092⟩,⟨⟨Z897,Z4600,Z897,Z897⟩,⟨Z1800,Z5695,Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R Z7215 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3455⟩,⟨⟨(R u93 Z1070 93),(R (R Z4828 u72 72) u90 90),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨Z2674,(R (R Z7622 u64 64) u128 128),Z2674,Z2674⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4039 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1391,Z5430,Z1391,Z1391⟩,⟨Z2210,(R (R Z6712 u64 64) u128 128),Z2210,Z2210⟩,(R u106 Z2986 106)⟩,⟨⟨Z459,(R Z4451 u90 90),Z459,Z459⟩,⟨(R u93 Z1581 93),Z5576,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6958 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3158⟩,⟨⟨Z953,Z4687,Z953,Z953⟩,⟨Z1827,Z5742,Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z7266,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3563⟩,⟨⟨Z1133,(R Z4853 u72 72),Z1133,Z1133⟩,⟨Z1968,Z6132,Z1968,Z1968⟩,⟨(R u120 Z2763 120),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R Z4897 u72 72),Z1181,Z1181⟩,⟨(R u39 Z2034 39),(R Z6476 u24 24),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2817 120),(R (R Z7740 u64 64) u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4308,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5464,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2242,(R Z6807 u28 28),Z2242,Z2242⟩,Z3034⟩,⟨⟨(R u12 Z574 12),Z4519,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u80 Z1649 80),(R Z5614 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z7010,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3317⟩,⟨⟨Z999,(R Z4788 u72 72),Z999,Z999⟩,⟨Z1851,Z5806,Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R Z7490 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1240 120),Z5353,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6556,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u120 Z2885 120),(R (R Z7795 u64 64) u128 128),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4351,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1492 93),Z5501,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2280 106),Z6848,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3054⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4556,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u106 Z1749 106),(R Z5651 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2506 113),(R Z7111 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3393⟩,⟨⟨Z1034,(R (R Z4813 u72 72) u90 90),Z1034,Z1034⟩,⟨Z1868,Z5960,Z1868,Z1868⟩,⟨(R Z2654 u56 56),(R (R Z7551 u64 64) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4008 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1330 u28 28),Z5405,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2183 106),(R (R Z6651 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z2947⟩,⟨⟨Z366,Z4404,Z366,Z366⟩,⟨(R u93 Z1528 93),Z5532,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z6894,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z906,Z4611,Z906,Z906⟩,⟨(R Z1814 u103 103),Z5700,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),(R Z7230 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨Z1091,(R (R Z4835 u72 72) u90 90),Z1091,Z1091⟩,⟨Z1946,Z6032,Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z7643 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4047 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1401,(R Z5437 u90 90),Z1401,Z1401⟩,⟨Z2214,Z6723,Z2214,Z2214⟩,Z3005⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4462 u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5585,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2358 109),(R Z6972 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z962,Z4699,Z962,Z962⟩,⟨Z1831,Z5758,Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩,⟨⟨Z1140,(R Z4862 u72 72),Z1140,Z1140⟩,⟨Z1973,(R (R Z6232 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2770,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2770,Z2770⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1196,(R Z5314 u90 90),Z1196,Z1196⟩,⟨Z2041,(R Z6496 u28 28),Z2041,Z2041⟩,⟨Z2828,(R (R Z7747 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z247,(R Z4318 u90 90),Z247,Z247⟩,⟨(R u29 Z1470 29),Z5471,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2252 12),(R Z6820 u24 24),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3041⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4531,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5620 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3325⟩,⟨⟨Z1020,(R Z4798 u72 72),Z1020,Z1020⟩,⟨Z1855,Z5816,Z1855,Z1855⟩,⟨(R u113 Z2613 113),(R Z7505 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3986 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,Z5367,Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u120 Z2890 120) u128 128),Z7803,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z298 u78 78),Z4360,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5509 u90 90),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2297 45),Z6856,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1758 106),Z5657,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2510 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3432⟩,⟨⟨Z1038,(R Z4817 u72 72),Z1038,Z1038⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5984 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2663,(R (R Z7567 u24 24) u28 28),Z2663,Z2663⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4013 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,Z5410,Z1380,Z1380⟩,⟨(R u106 Z2187 106),Z6668,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z2964⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4428 u90 90),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z6909,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z928,Z4616,Z928,Z928⟩,⟨Z1819,Z5714,Z1819,Z1819⟩,⟨(R u49 Z2527 49),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3505⟩,⟨⟨Z1114,(R Z4840 u72 72),Z1114,Z1114⟩,⟨Z1954,Z6064,Z1954,Z1954⟩,⟨Z2742,(R Z7653 u24 24),Z2742,Z2742⟩,Z3756⟩⟩,⟨⟨⟨Z164,Z4260,Z164,Z164⟩,⟨Z1407,(R Z5442 u90 90),Z1407,Z1407⟩,⟨Z2223,(R Z6752 u24 24),Z2223,Z2223⟩,Z3011⟩,⟨⟨(R u12 Z520 12),(R Z4467 u90 90),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5592 u90 90),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2382,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2382,Z2382⟩,Z3211⟩,⟨⟨Z970,Z4707,Z970,Z970⟩,⟨Z1835,Z5776,Z1835,Z1835⟩,⟨Z2574,(R Z7344 u28 28),Z2574,Z2574⟩,Z3578⟩,⟨⟨Z1145,(R Z4867 u72 72),Z1145,Z1145⟩,⟨(R u39 Z1983 39),(R Z6408 u28 28),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2774 120),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1200,Z5324,Z1200,Z1200⟩,⟨(R Z2056 u56 56),(R Z6520 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2869 120),Z7769,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u14 Z261 14),Z4327,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1477 29),Z5478,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2262 12),(R Z6827 u24 24),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3045⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4544,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5638 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2468 80),(R Z7084 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3335⟩,⟨⟨Z1024,(R Z4802 u72 72),Z1024,Z1024⟩,⟨Z1859,Z5860,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z7520 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1278,Z5379,Z1278,Z1278⟩,⟨(R u106 Z2171 106),Z6584,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2901 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u39 Z316 39),Z4368,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5516 u90 90),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2303 45),Z6863,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3082⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1782 39),Z5670,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2514 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3437⟩,⟨⟨Z1042,(R Z4824 u72 72),Z1042,Z1042⟩,⟨(R Z1920 u103 103),Z6000,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2669,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2669,Z2669⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4025 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1384 u28 28),Z5422,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2198,(R (R Z6688 u64 64) u128 128),Z2198,Z2198⟩,(R u106 Z2975 106)⟩,⟨⟨(R u65 Z440 65),(R Z4434 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1564 29),Z5553,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),(R Z6947 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z933 u90 90),Z4682,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1823,Z5722,Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z7249,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3533⟩,⟨⟨Z1120,(R Z4847 u72 72),Z1120,Z1120⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨Z2754,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2754,Z2754⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4270,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1411,Z5448,Z1411,Z1411⟩,⟨Z2232,Z6756,Z2232,Z2232⟩,Z3018⟩,⟨⟨(R u79 Z551 79),Z4495,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5598 u90 90),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6994,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z983,Z4724,Z983,Z983⟩,⟨Z1839,Z5781,Z1839,Z1839⟩,⟨(R u49 Z2578 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3593⟩,⟨⟨Z1167,(R Z4874 u72 72),Z1167,Z1167⟩,⟨(R u39 Z1998 39),Z6428,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2779,(R (R (R Z7717 u28 28) u64 64) u128 128),Z2779,Z2779⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1174,(R Z4893 u72 72),Z1174,Z1174⟩,⟨Z2030,(R Z6456 u24 24),Z2030,Z2030⟩,⟨(R u39 Z2804 39),Z7733,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u1 Z195 1),Z4294,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1457,Z5458,Z1457,Z1457⟩,⟨Z2239,(R Z6795 u28 28),Z2239,Z2239⟩,Z3031⟩,⟨⟨(R Z562 u76 76),Z4514,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1640 80),(R Z5608 u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z7003,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z989,Z4731,Z989,Z989⟩,⟨Z1848,Z5802,Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R (R Z7391 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1234 120),(R Z5347 u90 90),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6544,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2878 120),(R (R Z7786 u64 64) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z270,Z4345,Z270,Z270⟩,⟨(R u93 Z1488 93),Z5497,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2274,Z6841,Z2274,Z2274⟩,Z3050⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4552,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R Z1734 u42 42),(R Z5645 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2482 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3359⟩,⟨⟨Z1031,(R Z4810 u72 72),Z1031,Z1031⟩,⟨Z1865,Z5868,Z1865,Z1865⟩,⟨(R Z2651 u56 56),(R (R Z7538 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4000 u72 72) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,Z5387,Z1316,Z1316⟩,⟨(R u106 Z2179 106),Z6612,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2939 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z354,Z4383,Z354,Z354⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5526,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2314 109),Z6887,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3093⟩,⟨⟨Z900,Z4602,Z900,Z900⟩,⟨Z1811,Z5696,Z1811,Z1811⟩,⟨(R u113 Z2519 113),(R (R Z7227 u24 24) u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3456⟩,⟨⟨(R u93 Z1076 93),(R (R Z4829 u72 72) u90 90),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨Z2678,(R (R Z7637 u24 24) u28 28),Z2678,Z2678⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4042 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,(R Z5431 u90 90),Z1394,Z1394⟩,⟨Z2211,(R Z6719 u24 24),Z2211,Z2211⟩,(R u106 Z2989 106)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4452 u90 90),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5578,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6959 u24 24),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z954,Z4688,Z954,Z954⟩,⟨Z1828,Z5751,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3564⟩,⟨⟨Z1134,(R Z4856 u72 72),Z1134,Z1134⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨(R u120 Z2764 120),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1184,(R Z4901 u72 72),Z1184,Z1184⟩,⟨(R u39 Z2035 39),(R Z6480 u24 24),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2818 120),Z7741,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4312,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5467,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u12 Z2249 12),(R (R Z6817 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3035⟩,⟨⟨(R u12 Z580 12),Z4520,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1654 u128 128),(R Z5615 u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2435,Z7011,Z2435,Z2435⟩,Z3318⟩,⟨⟨Z1005,(R Z4794 u72 72),Z1005,Z1005⟩,⟨Z1852,Z5808,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 Z1242 120),Z5357,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6560,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7796 u64 64) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4352,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1493 93),Z5502,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2282 106),Z6849,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3060⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4567,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u106 Z1752 106),(R Z5652 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2507 113),(R Z7112 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩,⟨⟨Z1035,(R Z4814 u72 72),Z1035,Z1035⟩,⟨Z1869,Z5964,Z1869,Z1869⟩,⟨(R u120 Z2659 120),Z7553,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4009 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1333 u28 28),Z5406,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2184 106),(R (R Z6652 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z2953⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4422 u90 90),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1530 93),Z5536,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2319 109),Z6903,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z907,Z4612,Z907,Z907⟩,⟨Z1815,Z5708,Z1815,Z1815⟩,⟨(R u49 Z2524 49),(R Z7231 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨Z1095,(R (R Z4836 u72 72) u90 90),Z1095,Z1095⟩,⟨Z1948,Z6052,Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R Z7645 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4048 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1402,(R Z5438 u90 90),Z1402,Z1402⟩,⟨Z2215,Z6724,Z2215,Z2215⟩,Z3006⟩,⟨⟨Z512,(R Z4463 u90 90),Z512,Z512⟩,⟨(R u93 Z1592 93),Z5586,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6973 u24 24),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z967,Z4700,Z967,Z967⟩,⟨Z1832,Z5759,Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3574⟩,⟨⟨Z1142,(R Z4863 u72 72),Z1142,Z1142⟩,⟨Z1974,(R (R Z6292 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u120 Z2771 120),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1197,Z5317,Z1197,Z1197⟩,⟨Z2043,(R Z6500 u28 28),Z2043,Z2043⟩,⟨Z2831,Z7748,Z2831,Z2831⟩⟩,⟨⟨(R u14 Z249 14),(R Z4319 u90 90),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1472 29),Z5472,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2259,(R Z6821 u24 24),Z2259,Z2259⟩,Z3042⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4535,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5622 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3327⟩,⟨⟨Z1021,(R Z4799 u72 72),Z1021,Z1021⟩,⟨Z1856,Z5854,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z7506 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3988 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1255 29),Z5373,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2164 106),Z6572,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7807 u64 64) u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4362,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1500,(R Z5511 u90 90),Z1500,Z1500⟩,⟨(R u45 Z2298 45),Z6857,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4579,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z5663,Z1761,Z1761⟩,⟨(R u113 Z2511 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3433⟩,⟨⟨Z1039,(R Z4820 u72 72),Z1039,Z1039⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5988 u28 28),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2665 120),(R Z7570 u24 24),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4014 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1381 u28 28),Z5411,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2188 106),(R (R Z6672 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z2967 u42 42)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4430 u90 90),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1554 29),Z5546,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨(R Z930 u90 90),Z4619,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1820,Z5715,Z1820,Z1820⟩,⟨(R u49 Z2528 49),(R Z7242 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩,⟨⟨(R Z1116 u24 24),(R Z4843 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1956,Z6068,Z1956,Z1956⟩,⟨Z2743,(R Z7654 u24 24),Z2743,Z2743⟩,Z3758⟩⟩,⟨⟨⟨Z177,(R Z4262 u90 90),Z177,Z177⟩,⟨Z1408,Z5443,Z1408,Z1408⟩,⟨Z2224,(R Z6753 u28 28),Z2224,Z2224⟩,Z3012⟩,⟨⟨(R u12 Z521 12),Z4470,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1606,(R Z5593 u90 90),Z1606,Z1606⟩,⟨(R u45 Z2383 45),(R Z6984 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3228⟩,⟨⟨Z971,Z4708,Z971,Z971⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨Z2575,(R Z7346 u28 28),Z2575,Z2575⟩,Z3579⟩,⟨⟨Z1146,(R Z4870 u72 72),Z1146,Z1146⟩,⟨(R u39 Z1984 39),Z6412,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2775 120),(R Z7707 u28 28),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1228,Z5335,Z1228,Z1228⟩,⟨Z2067,(R Z6524 u28 28),Z2067,Z2067⟩,⟨(R u120 Z2870 120),Z7770,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4332,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5479,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u106 Z2269 106),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3046⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4546,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5640 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2470 80),Z7085,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3337⟩,⟨⟨Z1026,(R Z4803 u72 72),Z1026,Z1026⟩,⟨Z1860,Z5861,Z1860,Z1860⟩,⟨Z2626,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2626,Z2626⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3995 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),Z5380,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2174 106),Z6592,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2921 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4369 u90 90),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u29 Z1504 29),(R Z5518 u90 90),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2304 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3086⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4587,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1783 39),Z5674,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2515 113),(R Z7203 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨(R u29 Z1044 29),(R Z4825 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6004,Z1924,Z1924⟩,⟨(R u120 Z2671 120),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4027 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1385 u28 28),Z5425,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2199,(R (R Z6700 u64 64) u128 128),Z2199,Z2199⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z441 65),(R Z4435 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1566 29),Z5572,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),(R Z6948 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z934 u90 90),Z4683,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1824,Z5724,Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3536⟩,⟨⟨(R Z1121 u24 24),(R Z4848 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,Z6092,Z1963,Z1963⟩,⟨(R Z2755 u56 56),(R Z7667 u24 24),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3762⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4274,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1412,Z5449,Z1412,Z1412⟩,⟨Z2235,(R (R Z6763 u64 64) u128 128),Z2235,Z2235⟩,Z3026⟩,⟨⟨Z554,Z4496,Z554,Z554⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5599 u90 90),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),Z6995,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z984,Z4726,Z984,Z984⟩,⟨Z1840,Z5782,Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩,⟨⟨(R Z1170 u24 24),(R Z4875 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1999 39),Z6432,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2780,(R (R (R Z7722 u28 28) u64 64) u128 128),Z2780,Z2780⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26590 ok26590)
