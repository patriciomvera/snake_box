import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s27369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 8855401011470265925660) (lf 1384489) (lf 1384489)) (node (lf 16040681671) (lf 16845553686) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 135249997512726) (lf 1957999) (lf 1957999))) (node (node (lf 11342651529) (lf 1080950779504255006) (lf 11342651529) (lf 11342651529)) (node (lf 855780147877691534) (lf 92363809013800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415255) (lf 138003205521456) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705476960436) (lf 17180917808) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 117108257235091) (lf 14227767331) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813337) (lf 1080962874132201524) (lf 31339772813337) (lf 31339772813337)) (node (lf 761933) (lf 1098953083654012936) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 1044936275599491108) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007049) (lf 1143997876692123672) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441222253865271344) (lf 1144030862041055308) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 7852564549) (lf 130851414065166) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 1153052355081388080) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 8264925058224903012382) (lf 57727112224777) (lf 57727112224777)) (node (lf 184725470445640) (lf 13153894427) (lf 184725470445640) (lf 184725470445640)) (node (lf 17114718443) (lf 1062931982679670806) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 864790095440904244) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 48934106505241) (lf 1130522266879852612) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056427) (lf 135253084520516) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309074) (lf 17046986878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105565532782744) (lf 954868679756480566) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 1099008059235991588) (lf 3277079) (lf 3277079))) (node (node (lf 1279072873654468620) (lf 9372026936926361485336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1728707) (lf 123159664394326) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 9445804900524521013262) (lf 7449927751) (lf 7449927751)) (node (lf 3162439) (lf 9076689904751377694788) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 13221666949) (lf 13221666949)) (node (lf 385067) (lf 8265006123018195828766) (lf 385067) (lf 385067)) (node (lf 102762974726248130400518164) (lf 16846323828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8657969257) (lf 9445777883324803252246) (lf 8657969257) (lf 8657969257))) (node (node (lf 10671480967) (lf 139648916504630) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 8855301942174068244526) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866671256) (lf 1130538759688732742) (lf 123159866671256) (lf 123159866671256)) (node (lf 9445881521099733975230) (lf 135255500439656) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118207768879251) (lf 7084261376612771282968) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 15033172022) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 9445777875628221857800) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178789) (lf 9076689888258703278118) (lf 3178789) (lf 3178789))) (node (node (lf 999886538786652302) (lf 95667980976156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503909063) (lf 1130531058946473992) (lf 15503909063) (lf 15503909063)) (node (lf 62129453998121) (lf 134150351650836) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424597) (lf 9445840960107865620550) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208351879) (lf 963856087936163868) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265060618276) (lf 8855401012569777553438) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 1761367) (lf 138004547862564) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 118758396592166) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 1335368) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 9371909855430677545006) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 9127100424) (lf 2056415) (lf 2056415)) (node (lf 141304291786976) (lf 972868784883023908) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 31337759301641) (lf 8855247886883911794712) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228243487) (lf 117660629778496) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 972854491231944716) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 1062957271447273520) (lf 3178801) (lf 3178801))) (node (node (lf 88255274414891845003001860) (lf 105563585773596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 1130504671069667342) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 9002983966861419020308) (lf 16040960235) (lf 16040960235)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 9371954881531346681884) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040648847) (lf 882790749182656534) (lf 16040648847) (lf 16040648847)) (node (lf 69826438324271) (lf 828744798566645782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476770955) (lf 92369915920424) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 105564391079976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 138004682096688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 127555697705016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86321931657349) (lf 1144030862041055299) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542185) (lf 1008905279020564532) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 9002758780282980319240) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 1098986069003108388) (lf 3227913) (lf 3227913))) (node (node (lf 7969822186296669536392) (lf 1143997876692156440) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231151800) (lf 1080987063388209228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 78068547092494) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 7305793459875714990136) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 8855247890182446678046) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309215443) (lf 13288824902) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 7305793441184017317910) (lf 17114718383) (lf 17114718383))) (node (node (lf 1215997189164187654) (lf 12080930868) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7717969971) (lf 98967723868206) (lf 7717969971) (lf 7717969971)) (node (lf 53332287234073) (lf 1098986069003108379) (lf 53332287234073) (lf 53332287234073)) (node (lf 208915800096860) (lf 129755660517446) (lf 208915800096860) (lf 208915800096860))) (node (node (lf 1237015) (lf 6420169582758764707864) (lf 1237015) (lf 1237015)) (node (lf 516123) (lf 117653516124214) (lf 516123) (lf 516123)) (node (lf 2089183) (lf 9002893888271801679880) (lf 2089183) (lf 2089183)) (node (lf 3490073) (lf 972868784883105830) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 711654508132024348) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 131956428636256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 675621311187435540) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 8781623064364780814404) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 83567984533528) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 954849988058873886) (lf 15772016811) (lf 15772016811)) (node (lf 134705007239381) (lf 91269867290660) (lf 134705007239381) (lf 134705007239381)) (node (lf 111225898279995991999184944) (lf 13153894436) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9530605704) (lf 1008911880586788928) (lf 9530605704) (lf 9530605704)) (node (lf 11363716797751741530132) (lf 1080959575597318190) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778323) (lf 1071975468972752984) (lf 778323) (lf 778323)) (node (lf 8658083953) (lf 135255768875116) (lf 8658083953) (lf 8658083953))) (node (node (lf 118208171532435) (lf 8264852997332330070040) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 17046683702) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 9445840926023005159432) (lf 827459) (lf 827459)) (node (lf 3326245) (lf 9003074048749571244070) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 8264952078723155656732) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 10403020812) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960348811304) (lf 1062930883167944724) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359063) (lf 8781713156148537688168) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 123155906297886) (lf 1433647) (lf 1433647)) (node (lf 65426915254295) (lf 91269867372582) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 134151559610406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509587) (lf 116553870311491) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 131953073193006) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 107761266884616) (lf 1728667) (lf 1728667)) (node (lf 141303352131776) (lf 101158828245028) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48932092846101) (lf 954846689523843096) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575583) (lf 139650862661696) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 8560172032700990390284) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1044943972181000240) (lf 3375413) (lf 3375413))) (node (node (lf 56628540203047) (lf 1144000075715379228) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286921) (lf 9932333076) (lf 5973286921) (lf 5973286921)) (node (lf 1941613) (lf 9003074038853966594068) (lf 1941613) (lf 1941613)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 756691602441043998) (lf 31338833174537) (lf 31338833174537)) (node (lf 130856783528078) (lf 1269796) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503584177088541540398) (lf 1044917583901655062) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1155085) (lf 95668450803758) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 1080956277062434856) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061472918) (lf 1130531062167699512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 135252279214136) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511025036863824265240) (lf 116560312827956) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523620447) (lf 972852292208689160) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 1044953867785797668) (lf 3162383) (lf 3162383))) (node (node (lf 237595) (lf 9371900836136794882072) (lf 237595) (lf 237595)) (node (lf 140750441906360) (lf 17046683724) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 972855590743474190) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 9002902921859335503928) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 86866519310366) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 16846094424) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 9076680872263355498518) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480967) (lf 105557613084726) (lf 10671480967) (lf 10671480967)) (node (lf 16308920467) (lf 954858784151748654) (lf 16308920467) (lf 16308920467)) (node (lf 119311441764505) (lf 1107993270875504708) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093889002893308969022) (lf 127557845188696) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 30238650327059) (lf 702645109854011416) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 622646) (lf 1548467) (lf 1548467)) (node (lf 6510338137) (lf 9002902895471056437256) (lf 6510338137) (lf 6510338137)) (node (lf 3473693) (lf 1153012772662280230) (lf 3473693) (lf 3473693))) (node (node (lf 8117414155484147122316) (lf 756690502929416220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357547602052) (lf 16845438984) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 9932505108) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 9076843027138708570180) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (node (lf 3288686605) (lf 963857187447865374) (lf 3288686605) (lf 3288686605)) (node (lf 134704738771093) (lf 138001057775652) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 15838576676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1163400) (lf 12885450816) (lf 1163400) (lf 1163400)) (node (lf 134702322573461) (lf 1008901980485681198) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765570287955020955674) (lf 1130537662727225452) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 8657969249) (lf 140753461313646) (lf 8657969249) (lf 8657969249))) (node (node (lf 963857191877664914) (lf 756688305114120216) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 954868679756578880) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 9395634188) (lf 942147) (lf 942147)) (node (lf 3326247) (lf 1044936275599491120) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 85767007682588) (lf 1368227) (lf 1368227)) (node (lf 7047028807) (lf 137998104920076) (lf 7047028807) (lf 7047028807)) (node (lf 131957033582820) (lf 1153002877057630228) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539287) (lf 9445840978799563292776) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740205152082650513412) (lf 89620801454110) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 7084333443002902364200) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 1130533259983028262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 13153894448) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 131954482479180) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 963869282075590708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 129751499767816) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 127550328537124) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 864774696171208728) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 963886874261880904) (lf 17114325151) (lf 17114325151)) (node (lf 8929278100447367282850) (lf 81373390077966) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 1062968266563715120) (lf 3359031) (lf 3359031))) (node (node (lf 96218610196615) (lf 1080949679992700956) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663115) (lf 137998641790996) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 101165136543766) (lf 7584194637) (lf 7584194637)) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3342711) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 783713200205316126) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583932489) (lf 1269808) (lf 7583932489) (lf 7583932489)) (node (lf 132507192058031) (lf 747680004737122326) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5167620109) (lf 1008901980485607470) (lf 5167620109) (lf 5167620109)) (node (lf 7583703081) (lf 1144006672785178664) (lf 7583703081) (lf 7583703081)) (node (lf 48934106603593) (lf 1130537659237564472) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805928259798) (lf 127556503011396) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288604825) (lf 9371954894725486215220) (lf 106115288604825) (lf 106115288604825)) (node (lf 8523603999) (lf 1098953083654111240) (lf 8523603999) (lf 8523603999)) (node (lf 3178773) (lf 1071984262045827108) (lf 3178773) (lf 3178773))) (node (node (lf 1269907) (lf 8855446045267516456984) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 8855446078252865290324) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1107963581577854990) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 8781713129760258621496) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 10603642910) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135043605) (lf 16846258284) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584210993) (lf 8707836062781040951318) (lf 7584210993) (lf 7584210993))) (node (node (lf 1302671) (lf 123151745310774) (lf 1302671) (lf 1302671)) (node (lf 29140480991253) (lf 1144009971319881774) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905638552) (lf 1130533262130511942) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304358953151) (lf 135254426697816) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 84023517546408279848181778) (lf 9371648634557661675544) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564843) (lf 1008923970718318646) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 8707836055084459556872) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408159) (lf 7969876236634862157862) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777399830) (lf 92369446043676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736550504451858498) (lf 1130504670667014152) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781959) (lf 118757188632596) (lf 16577781959) (lf 16577781959)) (node (lf 3293521) (lf 9002983994349209714758) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 864776894858919964) (lf 10134560903) (lf 10134560903)) (node (lf 7315267621) (lf 8265096195010743402526) (lf 7315267621) (lf 7315267621)) (node (lf 9003002018649834406036) (lf 138001997414436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663525096) (lf 17180917796) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3422740499) (lf 5100863523) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 7896161322331974303790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 81372987424776) (lf 2056413) (lf 2056413)) (node (lf 141304358904033) (lf 91262686642212) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1253401) (lf 8264925054926368129048) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 7896161332227578953792) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 129751768203276) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 1153022668266995760) (lf 3506477) (lf 3506477))) (node (node (lf 2751766533) (lf 7822284264148849655836) (lf 2751766533) (lf 2751766533)) (node (lf 57729259986953) (lf 1130537656284774412) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582760) (lf 8560172037099036901396) (lf 131957033582760) (lf 131957033582760)) (lf 3391835))) (node (node (node (lf 10268778631) (lf 107212987531294) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122169894) (lf 95668786282536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748119) (lf 138001057775664) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 15838576688) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83418980840614172431630340) (lf 1597516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 7896071253637961613364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 140746616209416) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 140746078683172) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007063) (lf 105563317338136) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047669808) (lf 16107044936) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 9529851918) (lf 7047258181) (lf 7047258181)) (node (lf 3211577) (lf 1108013059601662000) (lf 3211577) (lf 3211577))) (node (node (lf 1035923583082487970) (lf 8265096193911231774748) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7315497029) (lf 1130533258775068692) (lf 7315497029) (lf 7315497029)) (node (lf 131957302051044) (lf 127553416003606) (lf 131957302051044) (lf 131957302051044)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 117658213859356) (lf 26940786663461) (lf 26940786663461)) (node (lf 13624729743) (lf 85222217777174) (lf 13624729743) (lf 13624729743)) (node (lf 62129856929839) (lf 140747555733526) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 756688309476966532) (lf 10940039198) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664260774) (lf 11274731560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 127553751547952) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 107764488110136) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626131) (lf 14228414548) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 12080185396) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 7231871349203642138632) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1062950674377408548) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 963853888912982040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744825) (lf 1080981565829988428) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 135249460641806) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 1108019656671526960) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 8855220868584682405918) (lf 31339370061833) (lf 31339370061833)) (node (lf 5839167571) (lf 13154607172) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 1098960780235505686) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603750411) (lf 864790088998453300) (lf 25840603750411) (lf 25840603750411)) (node (lf 3557187603) (lf 9371954888128416448552) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 1044942876092203076) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658002029) (lf 140750642741316) (lf 8658002029) (lf 8658002029))) (node (node (lf 7822230218758660702340) (lf 17046683715) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845361676440) (lf 963875879145439286) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827031) (lf 7969876220142187741192) (lf 1827031) (lf 1827031)) (node (lf 3326231) (lf 1153051255569743908) (lf 3326231) (lf 3326231))) (node (node (lf 10478164980977407000588) (lf 139648178307096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 131955757547606) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 82473304375316) (lf 7449927719) (lf 7449927719)) (node (lf 3211591) (lf 9445624786226239815748) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 89620398800920) (lf 1006706695) (lf 1006706695)) (node (lf 352267) (lf 8855301933377975222302) (lf 352267) (lf 352267)) (node (lf 119311307530437) (lf 16510050422) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084153393) (lf 11140382756) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11745222791) (lf 105564055633984) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 105564793733166) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 1044953871208480856) (lf 778333) (lf 778333)) (node (lf 9445881521099197104318) (lf 140753058660456) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 87421443301511) (lf 711652308840333336) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 1144037459110920246) (lf 1400987) (lf 1400987)) (node (lf 140752589668568) (lf 8781713103371979554824) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195173) (lf 8560262118987189125158) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 810733698457960476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14430036103) (lf 1130533257969762312) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 135249863294996) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473749) (lf 8707908156658962727000) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13355835527) (lf 1008892084880957468) (lf 13355835527) (lf 13355835527)) (node (lf 1351139265060618252) (lf 117658348077086) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 65426915254355) (lf 130852286480420) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880275) (lf 127554489745446) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 589891) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 8855446057362144362542) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826971) (lf 91268592222216) (lf 1826971) (lf 1826971)) (node (lf 141304291786944) (lf 1044926379994693668) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 48932092846103) (lf 98966247473176) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341871) (lf 9371909865326282195008) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 7231952416195958210572) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 1071964470836232240) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 9371810766343270563868) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 882790748645785614) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 8707908119275567382548) (lf 15906726091) (lf 15906726091)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 131951865233436) (lf 31339370061863) (lf 31339370061863)) (node (lf 130856783528134) (lf 891797948437413910) (lf 130856783528134) (lf 130856783528134)) (node (lf 13503584177088541573222) (lf 882787994900398102) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13624254603) (lf 92369916067880) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 9371810772940340330536) (lf 3288719401) (lf 3288719401)) (node (lf 8191327264458147414166) (lf 138005084799024) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 129754720993336) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339658901) (lf 1080981565829988419) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953542169) (lf 1080962874132234292) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803997) (lf 9445480638052814864392) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 972886377069330468) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850667656) (lf 8265096191712208519192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 15033172044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 828740400520134670) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 7969876246530466807864) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 98966650126366) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430134419) (lf 16845946950) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 8560172038198548529174) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997190170861574) (lf 12080144436) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 92487031301390908245950482) (lf 864786790262161454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691792317210438565960) (lf 1098986071620747332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 208914994790492) (lf 134153707094086) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 30238650343447) (lf 6641530511643681980440) (lf 30238650343447) (lf 30238650343447)) (node (lf 417835) (lf 589878) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 9076680864566774104072) (lf 1826975) (lf 1826975)) (node (lf 3375389) (lf 1044926379994775590) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 8264852999531353325596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943859833552900) (lf 139653010145376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 8559964871516177481748) (lf 16040927463) (lf 16040927463)) (node (lf 3375437) (lf 9002983993249698086980) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543626759) (lf 954846689523949592) (lf 1543626759) (lf 1543626759)) (node (lf 15771984011) (lf 963857187447832606) (lf 15771984011) (lf 15771984011)) (node (lf 121510599237781) (lf 137999849668644) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107241) (lf 13288128548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9530605704) (lf 1008911876090257472) (lf 9530605704) (lf 9530605704)) (node (lf 11363716796102272647188) (lf 11677532206) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 778267) (lf 1130537661385048152) (lf 778267) (lf 778267)) (node (lf 8658083937) (lf 140753327095916) (lf 8658083937) (lf 8658083937))) (node (node (lf 118208171532423) (lf 8855148807692109463576) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 963875879145504832) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 9445804913718660546598) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 16845471756) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960214593576) (lf 8707610881700160389140) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408215) (lf 9003074085033454960744) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 810734798842003486) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 9371954882630858309662) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 882796796832153638) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 117653516156995) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424633258023) (lf 139649654702126) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056395) (lf 108860778528776) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 107756703318052) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988180) (lf 1008889885857595416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114341567) (lf 116553870311496) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 8560181039900245147660) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1062958370958917680) (lf 3424565) (lf 3424565))) (node (node (lf 88859811084653856798556166) (lf 954848888547278876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028745) (lf 10403086356) (lf 7047028745) (lf 7047028745)) (node (lf 893035) (lf 10066624534) (lf 893035) (lf 893035)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 7084306415907579953182) (lf 57728185999399) (lf 57728185999399)) (node (lf 130856783495310) (lf 2056228) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735787) (lf 1071939182068531222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1946263563) (lf 864786796906020910) (lf 1946263563) (lf 1946263563)) (node (lf 62125695688745) (lf 11274879016) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 1130533261190987832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 140749837434936) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 117110136316053) (lf 1144031961552699459) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288703145) (lf 8855401024664405458996) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338079) (lf 1044909887320358920) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 1062968266563715108) (lf 3211535) (lf 3211535))) (node (node (lf 253979) (lf 8265105198911463276568) (lf 253979) (lf 253979)) (node (lf 565315) (lf 8265105231896812109908) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 1044913185855143950) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3547567) (lf 9076689898154307928120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 954849988058726430) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327403610181) (lf 15570526312) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 8560181045397803286550) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222791) (lf 10939334710) (lf 11745222791) (lf 11745222791)) (node (lf 1089970077883973778) (lf 963865983540707374) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709622509721) (lf 972886381565771846) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093889002893308837950) (lf 129756868477016) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 47830836371475) (lf 8264843990133075312664) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 963886874261880886) (lf 1548459) (lf 1548459)) (node (lf 8657838169) (lf 9076689871766028861448) (lf 8657838169) (lf 8657838169)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 7084306414808068325404) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 137997836386312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 101165002326036) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 9445777908613570691140) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (node (lf 7315267627) (lf 1080950779504328734) (lf 7315267627) (lf 7315267627)) (node (lf 134704470204565) (lf 107762541953060) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990184) (lf 15972810788) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1147016) (lf 13087801408) (lf 1147016) (lf 1147016)) (node (lf 134702859460757) (lf 1080959575597350958) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 1099009161364930670) (lf 1827037) (lf 1827037)) (node (lf 8657969217) (lf 135256305746036) (lf 8657969217) (lf 8657969217))) (node (node (lf 963853893275631750) (lf 92369177608216) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592311) (lf 963875879145537600) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 101164465455116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 1062950674377408560) (lf 3375405) (lf 3375405))) (node (node (lf 1400995) (lf 954848888547098652) (lf 1400995) (lf 1400995)) (node (lf 4899528713) (lf 1130504670935449612) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461608) (lf 7305739396888977145876) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178841) (lf 9003083094431732973676) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79791760605869319544422404) (lf 86866250981406) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34637770711055) (lf 783718698971414568) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215052822) (lf 1071947981182058534) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 134706483601589) (lf 13288128560) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004465157) (lf 622627) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 1008905279020384308) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 130851011411976) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 129749620228132) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 864774696439644184) (lf 101715094462613) (lf 101715094462613)) (node (lf 1144019871287591070) (lf 14227767368) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 675618011847245838) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 1108004263508508720) (lf 3408183) (lf 3408183))) (node (node (lf 127005338443943) (lf 10469605404) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 1130504671472320532) (lf 15772246155) (lf 15772246155)) (node (lf 893005) (lf 107762206408726) (lf 893005) (lf 893005)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 7084333437505344225310) (lf 57727649128485) (lf 57727649128485)) (node (lf 7584096333) (lf 2056240) (lf 7584096333) (lf 7584096333)) (node (lf 17114734831) (lf 828744798566744086) (lf 17114734831) (lf 17114734831))) (node (node (lf 10537246859) (lf 1080959579020197934) (lf 10537246859) (lf 10537246859)) (node (lf 7583834161) (lf 116559507521576) (lf 7583834161) (lf 7583834161)) (node (lf 48934106603545) (lf 1107986671322202139) (lf 48934106603545) (lf 48934106603545)) (node (lf 139654554501334) (lf 129755526299716) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 117110136283269) (lf 16107462768) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532881064) (lf 131953475846196) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101321431) (lf 1152996279987863560) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 1099005860212703268) (lf 3195157) (lf 3195157))) (node (node (lf 1269899) (lf 123155503644696) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9445480641351349747726) (lf 7047274567) (lf 7047274567)) (node (lf 3260741) (lf 7969885260326791331908) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 1144001175226859550) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102762974726248130400632900) (lf 15973179502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 8781623039076013375510) (lf 7584194665) (lf 7584194665))) (node (node (lf 1433743) (lf 1335350) (lf 1433743) (lf 1433743)) (node (lf 64324987412517) (lf 7822284274044454305838) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008925627905638552) (lf 1098987171132375110) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304358887615) (lf 140751984918616) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84023517546404981246148614) (lf 6198817661073102192664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 1080981565829988406) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 9445705818034183798792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 8560172046994641551398) (lf 3440927) (lf 3440927))) (node (node (lf 10551960982613777399822) (lf 783712100693688348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12027736542807803314182) (lf 882790748243132424) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 127553281785876) (lf 16577781927) (lf 16577781927)) (node (lf 3342673) (lf 9445705852119044259910) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11208302727) (lf 85766739353628) (lf 11208302727) (lf 11208302727)) (node (lf 7315267597) (lf 8855392005370522796062) (lf 7315267597) (lf 7315267597)) (node (lf 9002984002601856041108) (lf 138003205521444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 11140464678) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 13086851144) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 8855392014166615818286) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810587) (lf 7305577260705321746440) (lf 1810587) (lf 1810587)) (node (lf 141304358904001) (lf 828753594659684388) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 135249326424076) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 891820483057057840) (lf 3359023) (lf 3359023))) (node (node (lf 6778331173) (lf 7896071240443822080028) (lf 6778331173) (lf 6778331173)) (node (lf 5973286981) (lf 698140415144149006) (lf 5973286981) (lf 5973286981)) (node (lf 131957033566376) (lf 9002893894868871446548) (lf 131957033566376) (lf 131957033566376)) (lf 3440987))) (node (node (node (lf 11342520455) (lf 954849988058832926) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 7084360464600666636328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122610110881991) (lf 138001863180336) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706416484532) (lf 15972810800) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 83418980840616371656237060) (lf 139646433067075) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 105565196386356) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 882780298319003656) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 882806686598234148) (lf 3416479) (lf 3416479))) (node (node (lf 101715094446217) (lf 9371810764144247308312) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705568816) (lf 17046683720) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047258149) (lf 101164599672846) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 1153049056546455600) (lf 3359035) (lf 3359035))) (node (node (lf 8486285992611741450374) (lf 8855392004271011168284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167947789) (lf 1071941933398343700) (lf 5167947789) (lf 5167947789)) (node (lf 16108069098) (lf 129752439291926) (lf 16108069098) (lf 16108069098)) (lf 3228009))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 8855446047466539712540) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040681615) (lf 747682760361295894) (lf 16040681615) (lf 16040681615)) (node (lf 62129856897071) (lf 747680004066017302) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 7822284270745919422504) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 138004279394352) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 108863999754296) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108525670547) (lf 14227767363) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 954862082686812212) (lf 35737953558553) (lf 35737953558553)) (node (lf 761885) (lf 7969741112153366380552) (lf 761885) (lf 761885)) (node (lf 3178761) (lf 891820483057057828) (lf 3178761) (lf 3178761))) (node (node (lf 972861642219094152) (lf 1008889885857775640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197728441) (lf 14362001484) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 140747018862606) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1153055653616320560) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 95668115193886) (lf 57728186064937) (lf 57728186064937)) (node (lf 14430150867) (lf 16845930564) (lf 14430150867) (lf 14430150867)) (node (lf 17114718439) (lf 1107967979624464406) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603750407) (lf 98961147322420) (lf 25840603750407) (lf 25840603750407)) (node (lf 7717953587) (lf 131952670539816) (lf 7717953587) (lf 7717953587)) (node (lf 53332287332377) (lf 1130533261996294212) (lf 53332287332377) (lf 53332287332377)) (node (lf 208915800162412) (lf 118760544075846) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 7822230220957683957892) (lf 17047249022) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 12885426230) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 8560172030501967134728) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 828753594659766310) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 6641539521041959993372) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 9372026971011221946454) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 675621310382129172) (lf 7986798663) (lf 7986798663)) (node (lf 3227975) (lf 8560262135479863541828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 83567716098072) (lf 1543577607) (lf 1543577607)) (node (lf 876587) (lf 105563719991326) (lf 876587) (lf 876587)) (node (lf 134704738771155) (lf 16846340214) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584161841) (lf 393252) (lf 7584161841) (lf 7584161841))) (node (node (lf 11745353871) (lf 105558217089088) (lf 11745353871) (lf 11745353871)) (node (lf 11363446580124630417428) (lf 9371810776238875213870) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 761931) (lf 1130531064315183192) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 130857722298476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171548823) (lf 711652309108768792) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 16107044918) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 9003074032256896827400) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260709) (lf 8707908129171172032550) (lf 3260709) (lf 3260709))) (node (node (lf 999903581552459918) (lf 810733699934355484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 1130534357481406472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 140747421515796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490133) (lf 9076843038133824847960) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208417415) (lf 10469269532) (lf 11208417415) (lf 11208417415)) (node (lf 1351139264657915916) (lf 9371909846634584522782) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 65426915254343) (lf 138004682096676) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 1597512) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 9127198728) (lf 1728715) (lf 1728715)) (node (lf 141304291655872) (lf 1062940778772611108) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 31337759285257) (lf 9371756720948718764056) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 8707691942095406694412) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 1098986069003108400) (lf 3195187) (lf 3195187))) (node (node (lf 30239724216359) (lf 963856087936204828) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 972862741193359374) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 9003056024455457079316) (lf 16040943787) (lf 16040943787)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 139648446742556) (lf 26940786663433) (lf 26940786663433)) (node (lf 122059348295822) (lf 1130537656955863062) (lf 122059348295822) (lf 122059348295822)) (node (lf 13503521126143666995246) (lf 891795194289356822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11476787339) (lf 11275624488) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 92364077596712) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571222) (lf 1130511270958104632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 130854232637496) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525703317) (lf 14362632278) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638497305) (lf 12080218164) (lf 31339638497305) (lf 31339638497305)) (node (lf 123160135106716) (lf 828737101985349640) (lf 123160135106716) (lf 123160135106716)) (node (lf 3293449) (lf 1044943972181000228) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850651272) (lf 8855392002071987912728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140750441922748) (lf 1144037459110920268) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 882783596853886990) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 8707746009480191049784) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 864777994169139230) (lf 128105521160359) (lf 128105521160359)) (node (lf 16309182611) (lf 14496235547) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 8707745990788493377558) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 13087703092) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 95662343897134) (lf 12148170899) (lf 12148170899)) (node (lf 12691760790363645214744) (lf 1130537660042870852) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 135253218738246) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 702645108377616408) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371210584090) (lf 116553870311478) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 17114587295) (lf 9445615746041636225032) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 1098969576328527910) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873428) (lf 86871887822876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125358554259650) (lf 139654083887216) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577798375) (lf 9932406804) (lf 16577798375) (lf 16577798375)) (node (lf 3440973) (lf 9445705851019532632132) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2617368583) (lf 1080947480969109528) (lf 2617368583) (lf 2617368583)) (node (lf 1053937981793255562) (lf 10603790366) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134704738771141) (lf 10402267172) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 14496235556) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9530605704) (lf 1080969474624847936) (lf 9530605704) (lf 9530605704)) (node (lf 11363716797751741415444) (lf 954858784151928878) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 680011) (lf 1130533264412213352) (lf 680011) (lf 680011)) (node (lf 8658083905) (lf 134156391448686) (lf 8658083905) (lf 8658083905))) (node (node (lf 711652314142883974) (lf 86871619387416) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685058205) (lf 1008911876090298432) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 675616912335618060) (lf 843843) (lf 843843)) (node (lf 3227943) (lf 882806686598234160) (lf 3227943) (lf 3227943))) (node (node (lf 352291) (lf 9371756723147742019612) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 137998104821772) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404841) (lf 9002758786880050085908) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424599) (lf 9445795942803289505896) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740061028098481635332) (lf 864780749256523806) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026184060967) (lf 131951999451166) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151174) (lf 972868789379727398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679253) (lf 140748629475366) (lf 7852679253) (lf 7852679253))) (node (node (lf 29139004497941) (lf 123151745384515) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258007) (lf 98961147215924) (lf 65424633258007) (lf 65424633258007)) (node (lf 1663131) (lf 118756383326216) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 108856349163556) (lf 3187075) (lf 3187075))) (node (node (lf 84628054252196339615170568) (lf 10200989720) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819226783) (lf 131948912148552) (lf 12819226783) (lf 12819226783)) (node (lf 1990851) (lf 8707836057283482812428) (lf 1990851) (lf 1990851)) (node (lf 3506485) (lf 1071965570347876400) (lf 3506485) (lf 3506485))) (node (node (lf 88859811120682653817520134) (lf 963856087936237596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 137998641692692) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 91269531746326) (lf 7584194637) (lf 7584194637)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3162487) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 756691603649003550) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770662473870) (lf 11141341222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192090799) (lf 1098960780235407382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1946263557) (lf 95668450951214) (lf 1946263557) (lf 1946263557)) (node (lf 62126769446959) (lf 1008898681950797864) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 1071957876786708536) (lf 1777753) (lf 1777753)) (node (lf 139654554599654) (lf 108864805060676) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 117659824472116) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523604055) (lf 1062924286098276360) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 1098997064119549988) (lf 3244303) (lf 3244303))) (node (node (lf 1286299) (lf 8855401009271242670104) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 117661971955796) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1071934784022020110) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 8707908139066776682552) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 1008893184392478750) (lf 127555698237606) (lf 127555698237606)) (node (lf 48933972254741) (lf 16846225512) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 8707754997987748134934) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171591) (lf 5100822582) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 1080959575597170734) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 1130522267014070342) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093889002892771967038) (lf 130856380121176) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 30238650327047) (lf 8855139800492854706200) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056381) (lf 14227767350) (lf 2056381) (lf 2056381)) (node (lf 12987084341976450695256) (lf 9445624753240890982408) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522845) (lf 7305739406784581795878) (lf 3522845) (lf 3522845))) (node (node (lf 10551816850382935736334) (lf 7822176177757792567324) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276495052932) (lf 1130494775062216712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 107762072190996) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 9445840959008353992772) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 4765048839) (lf 4765048839)) (node (lf 7315218445) (lf 10603823134) (lf 7315218445) (lf 7315218445)) (node (lf 9003002018649834406084) (lf 138001863180324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541484) (lf 16375513124) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 1144019869408149568) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163571348) (lf 11677564974) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1810643) (lf 1108016360619688046) (lf 1810643) (lf 1810643)) (node (lf 8657838145) (lf 140753863966836) (lf 8657838145) (lf 8657838145))) (node (node (lf 963857191877664902) (lf 9371702677753190219800) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362592303) (lf 1080969471202000960) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 107761535320076) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1098979471933243440) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 1008892084880850972) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 1130533258238197772) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461608) (lf 8707691946493453205524) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277145) (lf 9445804952201567518828) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9740205152083657170950) (lf 89620801486878) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 61026049777679) (lf 783718699239850024) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038389123694614) (lf 1098969578946330662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705544077493) (lf 14496235568) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 1335372) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 12080037940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 134149546344456) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 130849266073636) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 8265006119719660945432) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 14362001480) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 9529753614) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 1062977062656868400) (lf 3424567) (lf 3424567))) (node (node (lf 127005338427527) (lf 1144000075715411996) (lf 127005338427527) (lf 127005338427527)) (node (lf 5167996997) (lf 882790749048438804) (lf 5167996997) (lf 5167996997)) (node (lf 131957302051044) (lf 108861718052886) (lf 131957302051044) (lf 131957302051044)) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 783713201413275678) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096329) (lf 12349300792) (lf 7584096329) (lf 7584096329)) (node (lf 140203907735727) (lf 882787994900496406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537246853) (lf 11678277678) (lf 10537246853) (lf 10537246853)) (node (lf 11216124835161333678120) (lf 117659019165736) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332287348809) (lf 891820488761327684) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089211) (lf 130855037943876) (lf 2089211) (lf 2089211))) (node (node (lf 6641530511650192507012) (lf 16107044931) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105565532881048) (lf 139650057355316) (lf 105565532881048) (lf 105565532881048)) (node (lf 1843423) (lf 7231952413996934955016) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 1108013059601661988) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 9371954879332323426328) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 131955623329876) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1152999578522746894) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 8707755023276515573828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 810737553325326360) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237576) (lf 864777994706092062) (lf 127555698237576) (lf 127555698237576)) (node (lf 102762089264516544363790356) (lf 16846274670) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8657969261) (lf 8707908120375079010326) (lf 8657969261) (lf 8657969261))) (node (node (lf 10671480971) (lf 548918) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 7896071250339426730030) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311374647448) (lf 1130537660177088582) (lf 119311374647448) (lf 119311374647448)) (node (lf 9445881521099734106334) (lf 129757942218856) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84023517546408279848181766) (lf 6420178589958019465240) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2056383) (lf 14362001462) (lf 2056383) (lf 2056383)) (node (lf 123709958095064) (lf 8707908112678497615880) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490079) (lf 9002893904764476096550) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572064459407374) (lf 7895990175650529263644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 1130512367248523272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 129752305074196) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 8707908146763358076998) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355786375) (lf 954848888547205148) (lf 13355786375) (lf 13355786375)) (node (lf 7315169293) (lf 116558836432926) (lf 7315169293) (lf 7315169293)) (node (lf 9003002017000365523092) (lf 127553751547940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 101166210285606) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 116553870278723) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319574676) (lf 116559910174766) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827027) (lf 8707529810309797806088) (lf 1827027) (lf 1827027)) (node (lf 141304358772929) (lf 882796790993436708) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31337759301653) (lf 9371729699350954491928) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309023) (lf 116561118134336) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 140746884644876) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 972885277557686320) (lf 3457327) (lf 3457327))) (node (node (lf 3557072901) (lf 8265006121918684200988) (lf 3557072901) (lf 3557072901)) (node (lf 7047028805) (lf 10403037198) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 8560181044298291658772) (lf 1925227) (lf 1925227)) (lf 3490139))) (node (node (node (lf 10268778629) (lf 963857187447791646) (lf 10268778629) (lf 10268778629)) (node (lf 131403384971407) (lf 810740296735686696) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 138001997414448) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 16375513136) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86321931657363) (lf 1008922871206674499) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558581) (lf 98961147363380) (lf 35737953558581) (lf 35737953558581)) (node (lf 761941) (lf 972852292208590856) (lf 761941) (lf 761941)) (node (lf 3449251) (lf 891813885987192868) (lf 3449251) (lf 3449251))) (node (node (lf 119307280490633) (lf 963853888912949272) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441222253865320504) (lf 963886874261880908) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852630117) (lf 118756785979406) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 1099008059235991600) (lf 3391803) (lf 3391803))) (node (node (lf 1035920284480454790) (lf 116558702215196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7315496973) (lf 1130537656821645332) (lf 7315496973) (lf 7315496973)) (node (lf 15906717924) (lf 130851950936086) (lf 15906717924) (lf 15906717924)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 123155772080156) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966907023) (lf 85222217875478) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 82466593603606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722763) (lf 13087522846) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 8265006128515753967656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 138004547862576) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162423) (lf 118759604551736) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772715033) (lf 963869282075770932) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101305045) (lf 8707610875103090622472) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 1044942872669356068) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667668) (lf 10201169944) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115624304824) (lf 1144031961552699468) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 747675606019506190) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 1153056753127964720) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 810734799445983262) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 13288128539) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 7231952421693516349462) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215988393071165446) (lf 1008905279020490804) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3691405331) (lf 139649252048936) (lf 3691405331) (lf 3691405331)) (node (lf 48933972287513) (lf 1071964473856475204) (lf 48933972287513) (lf 48933972287513)) (node (lf 208915800162396) (lf 127556637229126) (lf 208915800162396) (lf 208915800162396))) (node (node (lf 7822230220957885309060) (lf 5829873772398985314328) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516139) (lf 1144019866924613686) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 8707745983091911983112) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 882796790993518630) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 711654507863588892) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 139652339056726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 6124994653782087483412) (lf 7986798631) (lf 7986798631)) (node (lf 3293511) (lf 8707836088069808390212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 89620398833688) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 86866519457822) (lf 11745452171) (lf 11745452171)) (node (lf 119311307530389) (lf 17181925504) (lf 119311307530389) (lf 119311307530389)) (node (lf 8657969201) (lf 12348489764) (lf 8657969201) (lf 8657969201))) (node (node (lf 9597722761) (lf 954868679756505152) (lf 9597722761) (lf 9597722761)) (node (lf 11363716797751741530148) (lf 954858784151896110) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 761883) (lf 1130533263338471512) (lf 761883) (lf 761883)) (node (lf 2105473) (lf 134156257230956) (lf 2105473) (lf 2105473))) (node (node (lf 118207768879239) (lf 7895918115857467949080) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 1144046255204073526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 9445795890026731372552) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 8781713119864653971494) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140077751713934) (lf 7896017197248293535772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899528773) (lf 1130537656016338952) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 81367081975828) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539285) (lf 9445777919608686968920) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265060569100) (lf 8855446048566051340318) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 48934106488855) (lf 138005084799012) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 130853024677926) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465171) (lf 139646433034307) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 9371954891426951331886) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 101164197019656) (lf 2056403) (lf 2056403)) (node (lf 1157564758318907584) (lf 1098969576328445988) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 48929945329673) (lf 83567984427032) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 131954281152576) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 7305793435686459179020) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 972886377069330480) (lf 3326259) (lf 3326259))) (node (node (lf 30239724199943) (lf 10469572636) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159881) (lf 698140415546802196) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023324234301610) (lf 9445777882225291624468) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 6420223629252828135454) (lf 57727649128487) (lf 57727649128487)) (node (lf 130855441318030) (lf 294939) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503584177088541573166) (lf 972859988789985302) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 7453250302387237781643) (lf 810743601377476654) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 963862685005971496) (lf 7583703087) (lf 7583703087)) (node (lf 9076770979996205891734) (lf 1130522266074546232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 134152767569976) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953443865) (lf 8265096207105371308084) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338135) (lf 882780298319101960) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 1062958370958917668) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 16107044940) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 891790796242845710) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 9002893914660080746552) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 86866250874910) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929188018558074372242) (lf 14496784472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211053) (lf 9002893895968383074326) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171595) (lf 105564055535670) (lf 1171595) (lf 1171595)) (node (lf 16308936883) (lf 95662612332590) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509781) (lf 1107993268392067099) (lf 123709622509781) (lf 123709622509781)) (node (lf 70927023792239) (lf 140750776959046) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 47832447000599) (lf 7084252369413516525592) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 117653516156982) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 1107976775717486630) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873420) (lf 6641584557038233780252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 116561454579844) (lf 10402988040) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257863) (lf 91269397528596) (lf 15638257863) (lf 15638257863)) (node (lf 3457357) (lf 8707908145663846449220) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 10939990040) (lf 4764852231) (lf 4764852231)) (node (lf 3288686629) (lf 954849988058906654) (lf 3288686629) (lf 3288686629)) (node (lf 119311307415701) (lf 16844718116) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 15570108452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1163404) (lf 12886237248) (lf 1163404) (lf 1163404)) (node (lf 101716973740181) (lf 963865983540887598) (lf 101716973740181) (lf 101716973740181)) (node (lf 679963) (lf 1130534364192292972) (lf 679963) (lf 679963)) (node (lf 70927023611969) (lf 135255903092846) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7895918115861830975622) (lf 9371657641756916432920) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565801316508) (lf 12885491776) (lf 105565801316508) (lf 105565801316508)) (node (lf 942187) (lf 9395535884) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 891813885987192880) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 864776894657511452) (lf 417827) (lf 417827)) (node (lf 5973286983) (lf 1130494775330652172) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 1098959680723877908) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490135) (lf 9445831971600308535400) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143286557491204) (lf 864777994370547742) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 139648580960286) (lf 61026184060943) (lf 61026184060943)) (node (lf 103366625961301253300994070) (lf 1044926383417786406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852433461) (lf 12348489776) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 131952334995532) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 954862082686631988) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 127552476479496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 118753161773092) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560971784) (lf 1143997876691976216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325167) (lf 622664) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 5534689832924518449166) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 1044953867785797680) (lf 3522869) (lf 3522869))) (node (node (lf 88859811120685952352403462) (lf 1008892084881031196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1925323) (lf 747682760227078164) (lf 1925323) (lf 1925323)) (node (lf 925805) (lf 10066722838) (lf 925805) (lf 925805)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 92369580261406) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510190665) (lf 16845684774) (lf 6510190665) (lf 6510190665)) (node (lf 16175194343) (lf 1107967979624366102) (lf 16175194343) (lf 16175194343))) (node (node (lf 5167489029) (lf 1008901984982138926) (lf 5167489029) (lf 5167489029)) (node (lf 4362477609) (lf 11274911784) (lf 4362477609) (lf 4362477609)) (node (lf 53332287348821) (lf 1130534360702631992) (lf 53332287348821) (lf 53332287348821)) (node (lf 139654554599638) (lf 118760409858116) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973658265) (lf 123157382692916) (lf 101716973658265) (lf 101716973658265)) (node (lf 6376054815) (lf 1071931485487235080) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 1062977062656868388) (lf 3326223) (lf 3326223))) (node (node (lf 1302683) (lf 117657945423896) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 9371909876321398472788) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1098956382188896270) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 9445777902016500924472) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 1080950779504148510) (lf 127554691580040) (lf 127554691580040)) (node (lf 64327403610133) (lf 15838961772) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202545) (lf 8560262110191096102934) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 11745353871) (lf 116553870237750) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579237) (lf 11677384750) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159866687700) (lf 1044943975603830854) (lf 123159866687700) (lf 123159866687700)) (node (lf 14093884494345342271550) (lf 134154915053656) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 47832447049751) (lf 85772107743256) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 1144030862041055286) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 8560262102494514708488) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007))) (node (node (lf 10551960965571011592206) (lf 8264898035527627112476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 137997836484616) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 108861583835156) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 8560262136579375169606) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 85766403702812) (lf 9597689991) (lf 9597689991)) (node (lf 3288637453) (lf 1144001175227039774) (lf 3288637453) (lf 3288637453)) (node (lf 8117540287063797563540) (lf 108862053597220) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663541480) (lf 16509747236) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422724115) (lf 1144019866924638272) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520925874) (lf 1144009971320061998) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1810635) (lf 8707502788712033533960) (lf 1810635) (lf 1810635)) (node (lf 70926084087873) (lf 140753998184566) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 963857191810515078) (lf 7822203197156533583896) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 12885524544) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 118756651761676) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 1107986671322202160) (lf 3457325) (lf 3457325))) (node (node (lf 3557105701) (lf 10469425180) (lf 3557105701) (lf 3557105701)) (node (lf 48933166964745) (lf 1130534357749841932) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542568) (lf 7305793440084505690132) (lf 128108541542568) (lf 128108541542568)) (lf 3359067))) (node (node (node (lf 9740205152083657170948) (lf 86866519416862) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 91276186993368266130636814) (lf 8264925063722461151272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441748167) (lf 1107976778201088038) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615636) (lf 15570108464) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 83418980840616371656237074) (lf 622659) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104703966975552176150) (lf 864790089602433076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794717) (lf 135249057988616) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 134148203610148) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 8855301930079440338968) (lf 119307280507017) (lf 119307280507017)) (node (lf 70922862534705) (lf 15033172040) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852597349) (lf 91268994875406) (lf 7852597349) (lf 7852597349)) (node (lf 3178809) (lf 1071984262045827120) (lf 3178809) (lf 3178809))) (node (node (lf 783718705347707014) (lf 7896161312436369653788) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6241755205) (lf 891797948303196180) (lf 6241755205) (lf 6241755205)) (node (lf 131957302051044) (lf 118757322850326) (lf 131957302051044) (lf 131957302051044)) (lf 3178857)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 783713201681711134) (lf 57728185999397) (lf 57728185999397)) (node (lf 184725470281800) (lf 16845832248) (lf 184725470281800) (lf 184725470281800)) (node (lf 16175194287) (lf 972859988790083606) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771370446980) (lf 98966985687092) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 9371909852132142661672) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 972885282054144068) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056435) (lf 134153572876356) (lf 2056435) (lf 2056435))) (node (node (lf 7822122132367603810436) (lf 16107724912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716906541208) (lf 105558217064502) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114603743) (lf 8707691939896383438856) (lf 17114603743) (lf 17114603743)) (node (lf 3211543) (lf 1071986461069115428) (lf 3211543) (lf 3211543))) (node (node (lf 1279072873654468628) (lf 131951596797976) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 139652204838996) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 8707908115977032499214) (lf 7986864231) (lf 7986864231)) (node (lf 3342661) (lf 9002902928456405270596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 89620398653464) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7896071241543333707806) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 16375513115) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194609) (lf 9076843001849941131286) (lf 7584194609) (lf 7584194609))) (node (node (lf 11745222795) (lf 1597494) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 8265006131814288850990) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159866687640) (lf 1107994370387132486) (lf 123159866687640) (lf 123159866687640)) (node (lf 9445881521099734106302) (lf 134155988795496) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87421443301523) (lf 711652307632373784) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 1080987063388209206) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 9076842994153359736840) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522847) (lf 8560181054193896308774) (lf 3522847) (lf 3522847))) (node (node (lf 855771350710796430) (lf 8264925057125391384604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504384708614) (lf 1130522262853320712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 130851816718356) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 9076843028238220197958) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10134610055) (lf 954870333855924252) (lf 10134610055) (lf 10134610055)) (node (lf 1351106279309082636) (lf 8265105202209998159902) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 9003002018649834291348) (lf 138004279394340) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 131954482479176) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520925844) (lf 117659421818926) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1827019) (lf 82472499068936) (lf 1827019) (lf 1827019)) (node (lf 141303419248833) (lf 891803990382395428) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 48929945346069) (lf 8264952076524132401176) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341879) (lf 9371900858127027437632) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 972854491231846412) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 1044942872669356080) (lf 3506479) (lf 3506479))) (node (node (lf 6778429477) (lf 8855301932278463594524) (lf 6778429477) (lf 6778429477)) (node (lf 4899512329) (lf 16845488142) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 9445624759837960749076) (lf 7449976939) (lf 7449976939)) (lf 3539291))) (node (node (node (lf 11342520453) (lf 1008893184392585246) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 98967321215016) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 118757658394672) (lf 119311441649815) (lf 119311441649815)) (node (lf 1103514964915290292) (lf 16509747248) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516071190675) (lf 1080980466318344259) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813353) (lf 954862082686779444) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 1062924286098178056) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 972878680487821348) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 10201137176) (lf 119309428007061) (lf 119309428007061)) (node (lf 1441222253865320496) (lf 14227767372) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 7315693637) (lf 129751902421006) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 1153051255569743920) (lf 3440955) (lf 3440955))) (node (node (lf 1035923583015338118) (lf 9371900838335818137628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 10403102742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16108069092) (lf 134150485868566) (lf 16108069092) (lf 16108069092)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p27369 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e407c47d38a8e0eea3d0c36b1fc912b63d0881d0fa612b2881c0552206441a818c1d12061415e0b8808288bf074482b445b88b6135422f5103a2061d421d9c39b07651d8628581aa8e9707ac14e87610e95446e1cd911a80ef072c03b51218d5e182a88fc0d5027543762d7839d21b944762b185650045446e01f83b0a233162c2e85059873a16b482c51178f0a206288ac1d103f920463468811102b207440a51138b5e44462c585d6a157006c04f40778b4e42aa03ac075000201da884c39b2211443e2d49094a21b02ec068510b8e5a1ce284ec40901a11e5e84e8796824b0694092510980820eca883c1cb0b5207b282ec5b120b9441613581eaa2071e143d490a48b4b0e542d2846507791e561b8852d0385170e2e187508eef0b94160877721ad1bb63768794a203171c87fd0870fed43f613681eaa1f717dc87cc5670ced12461c9858108660ea2247c48f09ba124287bc23d152543d625890f3884a1232878c435075143be05780ce9ff71644226908a8fff0e6c7fd45c38f0a1ffc2e150eda18601243fe80730e1b1f8438650eb82ee016404150e98b7201741e250e78b12175a83dc1c920f5439633b82af0bfd435e0e590d6a1c70dac7f150e183960b9c10981ed2132172286fc74d0e2b205c38a456d8ada158486ec47f0789436e007800b02994366005814ea1af167402881ec85bf201c39042db85be0cc416d50d5832614441b286b31fce06e2869c5070a3614f2818c06920614346086850b08b1433e28e8540a07b14a430d86bc95470dbc81e41558daa1b34551415182aa005c0a850cd9daa39641618dc4a197336467a82c319c143261ab851320dd368e4b1830f15f51a063408db91d0e05746fb46818d0236cc0b18da28d0305a40af8df08cf719bc4fe45ff8d02156433d45fb8bfe155c2fd50c784c643164148757901e1d5a861c59b0b8d430632f85910cf102f605e8022a17f1e143ff50bd8b3a01542e386ed0fed42ee29184ee8d371a7437246978d2e158434d5089865a422441050b9820a42ca0ffc1d10b7607fa2a2c4d30a8942de28e853d0a8b135c20545438a8a134c2a150b585ea20d43bac81b0ee90ed61cd8591076a142c2298fdea167142c7ef50b18c361b920e2c36d038906be0ca81aea15f148429e50938b4a01241dd909300e942560249094a15b3f9418c811ca1570b9c0f650a986ce0e1a853c0b501a11bb637687a1077542962d483bb872a0eea3a2c7451027201c40950a383a216dc2b850a19fee1c1223cc0e108f210ba84fc51d08191d0e3a1909d903e1c1a3b1c8170ec5426e0f590999fee1fda3dcc7e10f711d8640e8760a12f421c3d95095872a0eec03890938f422074382509187d60f445de4c9999320af45fe508f8876423641387c190361f02845c39b00760eca844c8310ef5208e1aa837a8df7208c37d87e50a690e9e1c983a687730e541dc5087903a1e82842d085210e398c1018e4ea10f086c1078e42a10b391473b82091cb5420e02b908180ba103283fc3930af20f741d3507d8a3a14f283dc2bd0af600c40f0477786221d2c40e8776a0f3036c08f50778a5a0dc4361506fa0de14d283ac19306ba04ac0dc507386aa0dfa838c5f30d5141be1bf906d8fd21fac3c741c3832e070a835c36b0d8541a623886fd0e75419e5d483918d922eaa093c1910a6a10dc0cf41218242003c093438f87220cbc1c746f180820eba377c0090de21bba832c6b520c720bc3f1472790361c9a830c36f0d89417e2c583aca0bb074411681fca0b718d42cb85c8a0b311f41e250578b6207f282ac0410245414e06d81528d8b1a7436250518b1e0eb2827d04f0b8d1c6e40f871a90032074400504f8ff2413640f87428fab197c34c4749856a0c7237cc6f90e91023e0cd808e8f9f201c3ea47378f9e1cda820d0410e6d412e34e81ff0b6e16ec36250498b7607f2823c1d103fd411606d814ca0870314143504190621f8a08bc117020a008a088c1010222008a0d6c50b035940fe3488570838b14ac0cb80c5038940f634e85290c521b0a81dc1d10b7a07fa81cc34b071940de4d18319154d40ae0ca902aa06b1e6c38ec8070e391dbe32f86768e071c0c3b75033903e1e5a818c5bd03f91f2641887c88eab20943aa502f9fda1f92816c7c90f9f20c441047cd8fd61f3a37ec6fd0f9940ae1a581ae8f3b1e743f08746a0531dac40d872ea04f05140c546bf8d3a1afa812c797103e1fe2811c76b1036209a810c5ad0ba1407e2c486790ac217422edc5550d2917662ec85550bb52036380882a8dff1bfc406501d905e208280dc319070d3f8e18a8fe2a033074c0ea8346859f0614167818aa0030d4c8005017a0120df280ac7890e5b20943965013a0120dea808c42308e1403e072866b08b1403628285ef0d51402e0c88505033d40267f68788a00f0d34802c10b1fbd400e0f28e5aa0030a8417a4fff8a0a1a9a7fec11303193fee2c883b29ff31d047fbc81d0e953fd641d837b0f231c0c3c8475d901e1d723adc8310eb53fce06d80229fe3065c0e24fef884a11627f6c82510453fae3c38fe990621cda7f3c8390e7b1fac39e482f906220ba7f2c3131fc70d241c34fe1905e20c43c347018e021cca0d6c195021a06b27efc19503593f760c884f9033d3f6e0c9851306ae06e27ecc5e7068613ba7ebc3ef0815) (q (ReplayFast.packedGroup 6 0x3bd4026863304ea10840f587510f7546662da83c4a32b01648ca9186a32f364c1e88d8ea32b0f142aa83b12307393c1ee8e48a0a7364c1ee8d8c904b038402c9053104a437a8bbc59b0c8a0eec84bd0970841209641282011c8e08ac8c850df810605d4723505380b20f1440f85b5169a39146ba8e4f1c86394c78cc04d0fe52d3672783e71c9902ae026826b03d6437c055481b8c8a18e478c43b987f641fa070c2fb00b2038404190eb02e239341dc881d081e45948c290f1103616ac82985d51c8a193c72c838f0a660ddc5a650539b5a393417d858b0b12392422b82db1caa10d41608afe8773393472783e720a6392c8c191771c8a08941dc518387ce390c1098a92a0a7393c1f3905281c3016410080e1230608bc40e9190a32745d46c88eef22fe3b828c8cd751c96390c722918b809e45fa8a4d1492149460e070918b02ee460c8c6518f8b1e0ec28c6cd751c9e392c72287a5809e166c32287a4a317038402c808123150ee62cd86450b921fdc84383bb0772013c6c884651b31462e726815301b636b40b4897ea3070164829c3c5226e207c2da8d751fb3393c7218e571fb2394a070c059230605dc82980592316460c0bb80e0a1e31374272840c81c3207420785ab21da054c07090f0a317016417d82352313207c8c3ce4f07a2392a8c1c2fb00b2460c40e91859c9a0f3c7255183846a207c41251818136008a8bfd0a50b5209ac8a4517d8dbe0e3a8bdc5211fe1458e284834d035d3c2e28481aa904b209478583d11e21457685285a904d6082c8a4c7a90ea207aa894c64f0bb1446688c8ef104163b8a88cc213044a3b62775d07d0a3a45ba3d2c3bb0f4a1edc2108dc78a5e12fa3d1ceef1b8e3624778804f0c76166c1dd8ef30f4645848198eeb0af200cc89483a8a20b3bb43228f0c92c318fc1608960a1e3174425e84bf22321624283845ca1db193c870c4bd097e416e28390cea09706cc0a850018a560dc47f8471d8e3a00227ecc04d101f18cc40748318a563fc2412c3e7079e3c3240fc5bd078920762d783c4903741f428e9162824f13e409348058736201240bc5bb0d29104e0268412901f167487047f587b243b23f9c59d20b51fc62ce915c8fdf074482547eb8d423f623f4c04322911f860239104833f06440cf41b5832606d20ddc193037507860e481e0834306440d041a38322068a1d5c39307551f7e17e9000837b064c0de41b9832606e20dbc193036d07be0e581ee877b0e541de41eb839607aa1dfc395077d1e4e1f090f08e7f1e4c39f47358f261cd23c0c7eb0f011f163f587e88f631fac3e247858fd61ec2394c7eb0e511bd63c286f48e2f1e1438b470f8f0a1c3a37bc7e10ded1e9e3f087a68f5f203c3d7476b90361daa3bfc8250efd1d9641287648f0720c43c1477190621dc23dbc8170f6d0aae40f82aa8dd7207437545538fea154a3eec7f30aa51f6e3f885528fb31fbc2a944d18fbe13423ebc7db09a11e0e3eb84d08f031f74268477f8fb21342196c78306591df63bf832c8ecf1e0419647658efa0cb2155c76505551bd63b382aa80131bd400446f38de60022375c6eb00111bde37b8008a1f7163487d4761832a1d828bcc509215d434e25790d28adb019c2b6510780aa441a874c39d21d111e61d08478a07b1a7481e50a580aa429283dc21f20f51bc61cd86f0a0d71a7483550518736414282fc39b20bd038e0cc80e28cd31a7c334424d83a6093235ec69d0d791b0634e86c08d871a7436141fb83a207ea0fcc1d103f106a60ca81a8835706540d541b1832a06c20fbc1d103ed0ebe1cd83ae8bcf1a842f343c5873a0f12159c1d5056510be1d0842e8383065c0e041c7832e071a0dfc197037d0ec61cd83b0875b0e6c1d6517780ca412289fc529227d44de2dc9136a0bb019482e50778d3a41da81dc069207545d602780551b0d45ce18f8349064145c609f802285a30b441a3516f89ae10428b6c03b073a16441d8516b81ca061a878c03321e145a605d80cea2cf0e7423e90e8a2cb134c8b1c4d7081945862c7911a8e671ccc19687eb0f05457e02d81fd83a216dc0fe5117856a048a84dc05b045641223a8c7850ea1416e10781cb20b609b484d477784261dda391c68d222e1c8a8aec21300ee42642e3515ba1fe17128acc4e50925455e0e885bb03f141260e890488f7f20943df50f1872615e48785155a02a0de28a5c39522951f562dd87d4a2a7072c13a81ea87530e4c1d441ed839607b28a8c58d0edd453e2cd83baa29b009c0b38072817f02fc011514b88ce0ef287ec1cb21f945262ce9104a28f022c27751458af2165c31a85c4a28717842fa50bf8e1e42fc2e25141a17e1c3a89fc62920c144f606a815f027544c60bd9130a277428403650dd80ce437289cc44709dd101e20384eea26f0e7403384870789201602083b08e9b128c4c7441384d616a40e583950826201440588170f0a1e943a68717077e07bc09b80aa8827177c318860c881f103c26f84128e2320743885135902e2012897c5a900aa072c136912e8e97072c3a5513382fa44c601c8082a25f177c0f5912d8c1a1d443c2880a8ef7162c3bd51098db2201e28f85408ef7113c884472190621dec196470b8e42201c385512b86d61b6c1c6510583960834882453b8a3a14ea894c4310979449e2c391258bc2192c2fc51238582) (ReplayFast.packedGroup 6 0x3bb62cd83d900523ba62bd8edc8bcb17941264edda17e01c223dc47b08ee13ba229c44f0de10eee2cb83ba8083010422944078806101a729c5a321f9184615f8e528c1f16242e8454b8c1e152c3084edb8b0a0e9a729c58303c107ae85081ea9c9f16f40fd4e4b80660af40f04e13858629fa704c035079638240f04e1189a61232706c5af0bad382e0a080e288bf016c22f4e09a09a1fe48614e07884a42ea702c4dd0a7936660408a929b2f00d42c28d93057a1e7c37c81e09b2b08c40414d93886a0ea26c8c04d04d616743a54d898b563b6a6c3d07b0af6413a6bac035075207842189116882716742094b29965240ea6b9c59d042a07aa5b8c77305e909fe13f85b7208d2ca606281508f731ee41dc444b889644e23d9c053229500be01783fb0f651f4e13287570ecd1ed629a877f0fc91ece20f87b50f6640cc84387d2951f16ec0fd4a4b849215c2517c4dd09ca10424bec3b7081d25462af85f492870dac1c6483186d20e32407c99f093e2e8a3f9c36910611eee283907c8bab16ac2ea46ed87f241fa331c72d1fb915d6283845688271eec322857487770eec319915a83fb198c34c40e18b360eec2bc9100815714b47f840519aea104c02d805116e2104c02d805112c202ac02880e1082607f402d881f04561bb472547a9820e038a376c6ed231a391c0b18e4c8ddb25f4233918d1c990ee601783b883fb016c40f81fd010600ec01b86ec83fb016c40f8e0d009e08040fe44139aea390c2098051015603846f590a50f521d442d4804f0fe6363c2bb47ff8b020ea23f9c97d0fe604dc0f7826b1c89104e2098ef51c9515de2bb8a4b02562ca22bbc12f025a28ba209cd7501560384209880f00a21ffc84285768fff104c070820123211fce6c789428b872544547812d142915de4a88a8f025e2a02209c0ab01c201748cc87f281c3014420980e11b0e016c40f8d89232e00ec117808281c302ac2098d7301c201442bb8ef51dc636222bbd1971b26414c02e90e92332167401d8ffb1b3236540418d9705de18cc10085770b86435a209c05108261ffc02d8b71845e25860418037019d1ffe209805b23111bce37980a8882725845b887ff015636441e38e0508263bb476e4413819e3854722911122c216ac72884131ca538167718e0a9b231ffc725496196e208c472380ab0ffe2dc4118805101c2033c6f58e151c8a3fec3bd9161081e43b472a82db1b5a39440ae89609b17137c2a04b71a30e1ffe02e881d078a15548c1871580760ec22e5c5ad0bad03868c2805d103a2d32028c0e1030201442e580ab0ffe020403c87151c8e390c6c591908fff06043ff805b0102391c20785b71c9e07ec722861f1e1d1ffe0c087fe90370d2c7ef477786d206fa070cd7501c2014404080790eee1c562d881fb0e2a103a3bbc0ab0b96014404080e1103605ec7258deb1c9a119c20791650eee16ac5b890e71b5a10dc72a481b9c96206c77f8ee11dde082c8c9481b9c96206c2338a8f1c86391c6c5c20b1c89206e0278e091c0a457470341fd9c22381c2cd8645077643fc2a340e181c2014402d808103fa103a070cd7500a2172c06780ab0102206c070480f901e381240dce43101e206c7888eef041e464a40dc467210a2a3a070c81b01c1203e0268e0d1c22381c107917e80a3172c055805d21d2207440f91991b2206047098d731b1636646c98d871b2a01444074e139fb2391a6d2c2ad01c5364605585cb1b2201748cc881f103a1fce6d2804b1c9e390c72987f31c8936967088e051c263c647034d919b4a364238ac61f0bb1172e2e587149db7193c2e845cb9db6172c20785ab0102444276dc5cb230d1dde20790f10b56439c22c45cb81560174874881d103e172c0be8b4c8b9705645a681811ff6172c3bb4825a2323c0476d820f1dd11dde16d8e091c0a1ddc4128af48e2b1c5470ace4b078e3922705ce0d078e382a38ac05d103a460a379c7150de5353626f853c8ddb35347088e0d1c16166c027802f0dda0ee26d2cd7321d236642348b748eef369470482c11c29172e7278dad1c8e39543bb8e428b930ec41d7859108b1151e2e585470b913c3e11286451521385e29081c08fff390c72387ff1c2e440c72547ff85ca37aa229c4530ffd3c161e28efb8aaa0ec277ac05d10393bb620785ab22213b8e01d87a49dbf14b40e34ed994720bfc5154e178426393a6c7c52b0381209617282e71c2d1f4e3e983a6815702ac41245d58b0e192c2ea4d8d80b2054a055c07d015536266c783c71b19209602c80ab001e054a40dcf0d1dbe083c77647b9a04a3bc22bad0991de103867868d8f1dbe3bb4882859d0f763fdc3fb85c51de215d478291611e1d02ae070805921be0164055881d01c2080411782311db6362c7748efd009a45fc1e38efb0f4b162c1d847a387e21042055c0e100b220940bb90eb02a6036c8ca80cf0f7202ac1158d8b1e023ba43d28efc8157080424a84bf0a5e1e8c0558d931b1e361c3229097214902ae05584210f663fdc843881b1e1a4294771481b8f763b7c8ba914e8f770134135859d03d502ae88286451dc616a482580aa8f473b6477690a50f46425a3dcc201078a207c8cc85950aaa12fc29783b10f7636246c98d8d10363bc421087b90ff91eee29782010f76206c21087b70ff639247278ef18af217123ddcef11db2))) (q (q (ReplayFast.packedGroup 6 0x32aa2d2d04d206612b461b8579075210c42d28bf718ae09cc0f08cbb056a03c42c680750cfa17e4386865f0c5a1ff465f85991de1169625685a4982331bc639914518d512b661b8c5d182212b264ec5870bad31761009240983b161c92c44ad895a2eba608cc11044230ca256c4ad183a3062256c20109c613a4841815902f606040ba926f18ba0744824925b091a494440f8c9d17fe30a46178beb1846310c02984aca4a30604271817509d2412424684ed1dea495262ed08302ea060410084e309d2495c62e858724a23bd292bd25718b949c60638bc8a4df080402b805b00ba317427184ed0baa1052841d08324db00dc5e44e0d8b0e3832932c19903364992841c201010613b42719082a4d706640cd81d100d2008a934c03d013d499e10380709dd3081c1f5859d1dd1498e28c81baa2ef141435450819fd60df2727c0691c9d32de3c483788f1b1d5c3c64cb387a245da651c4ed09c6420262ecc5d18311c7638e80f8993b327465b83cb07c232ca64ecc9d19460f5464f4cb7a4c632da932c55b0aba008a931c3c9198548ce9198022a4c302ec143525f873a102a92cc6510ba5482e078920a983b304410b8c1c97932f2460c52418b0e49042eb4bc9a4b22f2292ecc1504da30ea92dc19903360e6c01d8022a4b3095c60847158b1e1c52887c20d221d44962c39125248d495e10084ed09c649562ea840aa4a70fa41ef8c9ea4a3172c246524f882202ec81d524d856a17fa89dc0472276394a256c435095942562d09094a497157c2e84bbb87d60f745dd52499992451464f4c09a4863022776cc9d1dda314a1dcc7f920660ee2776c0491dd9491e27684e308151f5623e87d4877b01241de52458ff23c3a851c5e12145490e0cc819708fe053a2e3c5990b8d44760cc819b2239490627684e30b5616bc205523f8abe17f2883c6cd16391e9e2c3864b0ba11d3e88383bf8e9e1e9c1df523d808a056c0364797874e1e5c03848098f4e202291dd0db1811300e0cc819702b2056c0a68c02a473144c90b511f808a056c88f52378b6207ea91ac39d082948ce1ce840ca4630d5c1be4c5d98ba086c1078c4898bb31741018c6e8b4b166c84a44ad88ca12b42d2522f81320682916c113062e0622915c58f0b1a1152914c6d509ee405c354522783a60744140522589f24442911c1490296008a910c247050d487e287851116c548762b085550cf9486e29381450381486629381450385137e27284df0919485e0dd9041a08214d28fdc4b123f5456629191590829485605a83c3081d484e2aa855f242317f4329520f81220284067520b89fa19bc355908d2415483603d80d0a417108c24d843ea413134c26b91b4a4070a349014ee599fe3c5c10a8ee4859b408c16644cd8102034a165c32b05950fd626683f508790a26314828585120ce41425207821a1d828ecc34d23b1481605d861f050d480e1208262a4031b648ffc61d23e947f62ff8f84a3f7043422b51f98d8e433a8fbc79109a147d61b786c2a3e7142480351f1906a1aca8f7cfe10d6547b636f8542a3d719bc16451e98856038a80dc36720351ade28c83650d121ada8f3c349062a0e2a8f2c06103ed478e818840ea35f46bc41351e18c0e477e1b285190d6947763b582c6a3b70fc404751d9821606a28bac0e522e9475e1b38fe2a3ab42ec3378735105a46e28e9c5010d514746284907ca39f07c418f51cd8a1247228e5c34921f91ade09b86b71fce06f28e4c6dd100d471e390875304c1471603281f6a387079413b42b98572068a8e0d023058d46fe28490cea09f141c82750b3869642ca8dec241104220a43ad87570dfe09e413082090c911db624a8542899f0b243b4876d0e421ec4267843ea37709041478262a37317cc28086aaa0e31404838424f8656093c16351b78cde46528dac61f017610428d9c081062e06328d8c51b0a8146be3e0843ea3430fc48d051ad8dee1f728d5c3590d6546a633786a688e31f3423851a78c3619528d2c6c70a85468e30386b4a34302bc047519f8b1e0eca8cec37b2337402435451978db2150a179c1e305e5465688286a6a3271dd439d51918b220ec2312c1f920761894207518d8b6e07e28c4c61d06de0a0c0308286a30f109c07151858e6a1f1a8c1c425091545fe1e08570a2eb19ac16c515d8a3612cc29f515b896641f28a7c507229712d483e51398a121d9e36f90ce8ebb0a840f287670eba09e284bc36d212d44661b286b31fce06ea88bc68917454446076819ea20b408c164510386d61b741c6510182323f7a87fc7c1087543f61b3838ca1db0d9c1434445888a13ba875c5091035437e34486b2a1af0a8439050bf85760992827c51b209d42ee27d8099213303d40d15097816e45ea83fc5070a7d414e18c838ea09f12bc29f48398b6207e23e6c7cd10711c963968724a09711442ff4e4b8a1206ba3cec21709211d0e0b28e4b0e8601d2248c0350c221e742484ff380be3fca13fc06104fd07b62ce80471ae607b4150835b04f61d743b347ff8b3a15ec32285c48fd3147c360427388721ffa138c57b0052167402187070e0a41347fb81e10fd235cc0f682a104e209cc390875304c5364e01383e31b25409610c8583058601b43a181e09aeb16146ba4fd98a4e3fc2092c03d02493c6603291149e1f19142a34f018f9611b277fc03f075d) (ReplayFast.packedGroup 6 0x1b0a8b6d16d08ad4346258842521a1030e7f686a8817f030c05f51a98a0a44ec0cf51a3892a062a8bdc10f05b545d636390708c4b4794312514d9af6479472e514983ca397289dc80d1ffd4496901911d8eae1cc288ccaa106062d02880c66b0d4d43ee24d8b9aa1bf040c08a8022a15719dc16d50a396820c144cd4a4ba02a0dfa510c35506ae28824c9d223038502ae3f7806101550d0e19f83330686292a4a4c993026e2522841c0ff004528d61cf923492d725ac59c812d14690abe15786688e531ca43c750698a0214144f7506387de179a812c2ad004540462cb87b89ddb0a0c76f82869497406452583469dd30d5c1a98a349dbf018488a4edb855e0d1a704c5590aaa1a626c9c39f24bd364684090749aeb3fac1bc4d73807e0eca66ac01b02a5334e29486bc999307946728e5b1987016c0fb4cbf8d8e2a8a65dc08d049932c63698ba8995714b41b886c4836304640d84bf58a162fd2653c353202d328e3c8837c993f145c0dd4c9586ae06ea63fc12b036931de3ab920298eb04a40c34c73869a302a637c1370a2e06e2636c5ed23a51e162f98d588eb31e143ac4c6b869a3f7a634c5230821185630a86190ae100be1e3802e85ef0f2c17b41ed87a207b2262c20d22750fd626283f498c716147044c5d841e36423dcc3dd0f71104e1ee841281c30f2c0704c578b220eb2629c36323451d0e28787428777160c1dd4c4d884a47ea624c0b3241930ce013923c985f146488c46f5839e1bd2155c1cf05552f9e28c8be697bb0d7c5ee4c29806a3b6a611c0672485304627e91a89817142c8804c0986d245ea603d0130d49207e1a581ac838f14ac0e3406980d2207a602c3651fd220bc28c8be703721a0c094848c9807140c9174bfb8a064554917453f8a4212d429f4bf78a060df480a922e97eb3f7c0d78087022d2fbe28c8821105a3fa441787910376477c137907297cf0d943594be58a0a1cb47f6819f22ea3ffa5f1c4fd01de067a5eec51521bd2f6e28c8fe9105e06e417486b2838f0db406281c6977716e424183c4955b1b3c288853491671ba455148978a1e13e429a488ba0d206e2175c82f0d6a1ac426582eb0e411ffe1a681ac8e3b0214016871c8feb145c09681b88fc302e406547d5814206ea3cfc5210dbe15023ccc52b0f2702e47f847498a6a418c3594743892e4042387c52d06e21b0237cc61b20ed17e628281a08b8701840ff43bd8bd21952196c36f0c3a1afa170c3711dbd09de1a9828d04820de419682e104ed0be62c690a285ef00ac2bc87f50b3615e4861802b0ff21fdc81990870752126c1de41a585f20c9417b4125807a0694855812489db40cc8268d7489c700d42c283a887770b0c0f041ed80aa0eea0c7c18f03da2eba256c319046507b69388c3703da12b4651926d09da066427184db03362f248b0853d0b860e7493580230822308c19d834305020f741ed8cc318fe2f94636864b04d6225c20e889a8b87308c61783c9185112b693681ed095a13b40cc84e30336170c9198c1917ba0cec0e89227112a09ac60a45c38686138c19d84e9032e017402d805900f601e4140848b14e6170c6038c0504d62f6a0f6c4ad03da17e402e839d24da066c0cc8023179230dc8b0911d078a11fc37c84ed09c6031c208912718651be661181970df202041ee88711166210c0958bfe8df30f7444545f983da17e45e4427180aa09c22fcc4ed09c6031c20641ed975e063e2fc8c1903da30dc892818e84e316a48a441ed80162f2401f818f186e0d0c19d85af04e2078c0f6905921ba1e9c14186f907be308a37cc1e324ba310c5ff82ef155907b602385af007a00fc01280110016004c61b8587095a494c0f686f900e21c147fb8e53224e2fea37cc03f24a6011c01284ad186e01c4383870520663fdc72986f91b26449c66446f9986e16148938c6283db494c02384ad186e2fd46298c9f03da453489d90250e0a329c6558ff70bc215c432f8cb10b4e1f842048be284e330dc0c78271182919f632890fa8b4b16143a142738f3e1c3c03a42718b5e13b427187a7249d07b60b381ed193d063e0358c371792063c8b08bbb186507b60ac815b1811063e61985a5179212b433e85f9001600fc01e818f1832191413884090ffe15e40f691451de2318c5fd85990e86335464a81ff04d209cc3cc879f0ec61c3c37c829d00ea07841ba81590e9109ce8a282730f26334c3ea924883db002c0cb87f90ffa40cc826870d075201c403a804502b207b486d8be683db07b460147ff832e314c5fa857b194e165c2e287fd0e1a01d491e8159247509c603580d083db03c40f0418f979217e401e800b0cfa1694256818f00e201d4023804502b22fbc602924302ce31b20c7cbc90bf200f401f80110cfa169404884ad0e1a1ff45fb81ed008e063a0f6c70d0ffa1c1c819839d095a30dc6348c6b18222fbc32285e10b6a09cc7788c750b32163463b865f0ae1063e2bd84ad0e0e41340f0870d0ffa1c147fb818f0ffe3ba46b98633048209c40f64bf798a6313462485790c8a16742e245f98bf22f2233ecbc9032a066c012809e8b4b2f2461b92470b4a00ac014916118a516962d285f9832a066c04f45a5986e178401e803f095a065c2d2870700e201d4024804502b2436c60545a5895a30dc82685a517ea3bb4629862d0af607842fc82c30b1a)) (q (ReplayFast.packedGroup 6 0x2d40578d9321be31ac0d484d509ae02742058023226e369298dcb5d09462d3a97fc3810f0e1e247f48fed25fe4c668388a54a62f0c0c51c44cb86aa09041bf84cb20dd4c564bc84a516b94c4e289931186ae4c3e84081baa61b0d4c50c44cb8f0e132c390530b892e2d72984c5890ca54c1e30d852900ae364c011530589aa038a981d2e325f14c0626b8c6aa5ff144c64a52fda42e4bee14b828d141d485e2898357242d10562728414a5f3265c24e897ea5c7127c2528b94a0d7143c2365067893e2d8266ac01519a92b8e05c921a94d7292c60149d58102034241bc35906ae29aa3aec0b920010cae04c85f1065504e658b89d506d640e44ea8aa315ca04e45d48aa1052604e44ea852920d618043c989ab154229a41b0875c8c93192441b49d593aa2c5a533c31f071d27564ea8ba920ce299a3aec2410eba2d02533c1d705323be24eac1391541099e2f8809904cd0b1607a82c525ad04e6971836b20722c5c3c9905325c614a41b586c1154629a4341813913562b941b08a671266275493782a125ca1dca533d2f9168104e65028a6713322b8c1b08b3f24de1dcc3968138a5f30a3c120819306b60a8428285ef0e42471c39588210d560b0c80552f798a6407463652e3a0ce4b8a3c9c52b06d21e4a974d01d0d5125ae15092e492870d2c4a14949929225aa8fac35d25d131362858c4c9cbb142c0d740df81be0d1a52fce5d05de37c24a4ca5f1291464e08481a8a1330c7474946658a4a47d206fc0df0cca0aca661c35d232507de27f909880cb07dc6618065030526ae0c8819313553fd67fa8bdc9047402441152f5826e42d24c9c52713254bce26f8c68a5e319bc5cd49f981da27e26e2c0ef1b894bbe0eb8e4484eb09d479852ed8a463012358c5a30b4e1ac2975c3f916d9441688286aaa52702f49498022a5d31cec3ba926ea5cf0d741b28b42a5cb09043b2526f85420c0493752a18aaa4a8215dc7550eca0aec1304831869620c2971c5fb1d962e262f78b88a587173c93f52bb8c3632aa8eec35b21ad40a696b902923d5199e333842b056546ee5b291bb168145be1b292ba858f0a84163466989a645ba07bc35901ed10b62168668a32b4b0c5a0413d8cde13f40789194827347744cc4007827a001c09c49f981e227e2970d2d7101a304296fc30b252a444296ec1d104694776076900aa3770bf458b511d86a60d645a1477da3ba1df22f2c5af0ae10cae8dd911d18050ade36d838e84fb09f42f2425f86560adc12f42f38d060bca85ac35f0d1242d45ee52db8e5a3fb480582c11ffd47ae07a91eaa5b316c476f52d789fe03d40cf51b78a0a03d48db52d586a60df2637c35d18dd4b4e2aa8678a5a31cb40cf42c58e5e1dac1625193826e145c17a919303714b3e2c48678a59b08fc39052cb86ce0e22943c505250e17e2964c03d05b94b1e01e82d4a58b2d045d592c38d122e825edc35f17b61caa960c51906ca06e295fc36517b5498e1b29262a57b042c16a526ba4d6266a851d0a316c94aee1be8feb24bd2e262f98b88a517162416d40c5818a4a2a52fc12f0256297a8f1c60101420a1237fd1e30509159e2b3855f0d3103de07b86b48c931bfc32452b98a4a1b1295bc34d02320b52862d19305e10996862826483e707cc14246278c46189c2b852b5905e4ad430091dea56b0d740c98fe9105e498c17680a10e4208fc14352b3a522019414042ed86be14645f382ed03713b6e34f8edaa56300f416d5291a5220a1a658ccb116c9179604685e48f1b1e341bf52af97561b345b252ad8cbe176c33b52a5a54a103a955c42b09dd05ae39d872702d545fe208840f07de45fa954c8210d514a9e2fd8e78a54b019c0a952a3a18a1aaa445c5170936222a950c235047a016c823529f8c0219528d6d11d04c507a61ac86cd06fd079e0f481e723594a5e1b59296a53b090412f529b86d61b6c8f3529987f230a2795c21f1e554a1e39a9286a52f1b6c8e94e639cc6339c72e82151d1149f62d5927ca52b40541be47258e4a05ba949c1431b1d4a46313911505014a3e1b4838aa51b16dc315528b8c3e0a12105c20b1a054a26363838e9117108c44547d58a2e1f52943c82d0d554a160e1805f1fe14a0e410882f17b935e672d8d7904ea39ea5e0c229177208945e04229976e31e41148c84a50319dc16b5257a4ae01640a6527f8b9a15c293ec5ad0d8949ee33b82dca4f320cc5ee527781ca0b527f3c51706ca2f7409b8fe69cc7398c109821119dd398e731822919c549d60728188a2bf0a1c8af8280a4e7016c88a41ff80b607fa925c587249617d2821c36d208549be09582f4a4db186c32b526b96ee129c5cd41b18a1606c292ed18d24b9497e28c9074a3cb14041fe86a8a2af455c8c6903b03ee47940329158a4bb40ec8f2840ea4b30d4c182837c8e8b1d1433840ab8a5a0dc40555257855a036c16a52558c361b12821c61f208549462918068a49f0924831524989ca122a3c6c78d2405474e30d91d2a48f043c16a5243807e115a920c1790385328e19f8eec81f71ba474040f7994620ea001c0fb000603da7f3cfe7037148f63c4837ea477075481252358c3a41da913c359244d48ce0a281c6a45f13c48035227904220b45ed8ca2a2e3050c8b851fb8bde090413047378e6e1aaa060c13f230d02f606080bca2930c0c8a451d38a52) (ReplayFast.packedGroup 6 0x1224241865120a215dc18b823c8aef4c0c0a88ea51d2e3ac46fb8eb919da0f2c2bb9092890718b4329905f0b9a411c24141ff867602d405d850d080e40ec0ff8651046d07fe19c832f066e194c83185cd0b9e207421584290ae200440da93270a9d01be01380b5017614a429786b900de130404083170fde08ca037c6b9004e02d405d80b90142000c29486db0d8e01bc32891010102031c0ff8c0b046a4c6c93d82fb262501be297850d0c3614a434e862d0ca6417c2e7876f00de0204063822f046201fc98c802f05b6102c9819079249101be30d86530b9e173482f80b5017602e4297850d0a52364c31687ef00de102c7eb84e50fd61a3c2458571004208cc18b814c8fd714a405d80b50fde1ab4241c4830465182e20b8a3c89070c5c9818eb30c1501be30d8653016a02ec2948d930806207403784830d1e30ec60a8baf0fd630641369253112a15c2242c1d104650b3e438841710e907f6201848480df1a740fe40278a52186c00186db0d8e14bc852865300de102c2728027059e130425b818102ee05f4249915105b50b3e01380c70c361b1c36d8003214a01bc3299051017618b4312802f210a4c7498d828d14f1009e85280bb0172028427b86db0d8e009c24a86250d16421450b40278c36429432980d30a521b1c36d800300de3f5c05780b5017602e405084f7059e0cbc362809f0bfa2a3c8a892b10ae6421417d9315004e0c82167c61b214a194c06985290d8e1b6c001806f1fae02bc05d80b9014213dc04f85fd21ca15cc17d83210c4a421498a8027804e4c6c97e406f8c36194c2f4818f01720284297850d09ee14a434e840303fa1b141a8848500de031c605931b2652030e28981bb01861ce2037c52f0d3a143430d86530bd2063c20184850a5202d40fe86c5065e02bc05d80b901a60b3c037448588f612da167c32f066e1634964809e83fb101c2dc930d03f901be81890850a5e143430d86530bd2063c34e840700de15841e08677085e0ab406e82dc80df13dc0508a150a5e143430d86530bd2063c34e84072062414429483c5261a121436282cf06a201ba50ac321264a3a1c345931680df13dc1e284290cee0b5c17d806f26364bfc97d8513261d01be34588091ede3ca4688806f042a28526b9c58f1ae54ca698b9228a14b02bc05a80bb01720284294861b1b26000c36d86ad0d8e18b4328905f26524294063932b0ac215942aa927d0cee4cbc998c337065e0b72995c52f03f6175c2ae932f25160bec995802f03021302995d31b26564c4c97d532f8072420c04150a58c3602e482f93290176028427b86ad0c5a4cbc2b085550b6219dc852532f8c3602e405a905f265202ec05084f70d5a18b40fd85d70b124296852849525fa182e3058e7107be3392996c14109254cae73983cf0c154ca630d905f016a14bc28685291b261a7420190310b5e20742eb855d0b124ca4852905908f60cec3625329815e02d4294869d018e49c498c84070d8a10ac19b832f004600e416e50a5815e02ec05c80a101a6429498d932926560bec1908027813e4bec01e8357030a04a4013532ba562027a994ce791cb639147388ce507b60fe41038a8ca14b3acc73a460b9cf239ec7398e5b0bbe168c30590a4a62f291498b8a169aaf39e473883f914a900be74b8e611d4a355c02a802ea5fb1a2c97e4a1ba5f6286a759ceb304b23932404d23925f9182e404860aa083144c82081b8a64f0c5c08f52ffa5fe4c6a992c95309522a4a991ceb11d2e1ee46ab531f867e0ccc16e531d9cb639c48428d511cee16743dc530ba6162d82217c3c50ac210ba98cc0630b722f2498683c4a62b396c73d8e7303da39da05fc0ff021e02fa980c2ad26014c362418406a61312942548b72a60303fc0714c0b9cea355c12b8e4c946b163c2fe4003869a302c30d80030a5e103c294841109ae401c26083f107de28d43ae834d032a1a7498093090032157480c90450bfa1ae432984df10394c0630d852900064c042085025869a065480c9025068d1c16382893ca613437c02e80d09ccf09bc1358e66a1cb4b1c95890e50b1a4c22940c5610aaa19da2a7c1d50a9d49ee4a684a514b944063f782368d171a2c91c500594c6125c52e471b86ae1c161aa930c8d17485c1b0835d1555000e3ae86db0c3614a435686c7263a0cdc1a8836f0d72000a2a7c56f0aba4a020dac56f0aba49ea037cd1107be3d72001c4f71b2602bc05a80a1069a067431682b52202056408591d9200a031c04e84d509ae102c81d9319257a4c5417d8495263e04a4001931b004f4bec84081b4800739fc73d8db11cb633942cf802707d2011c03787070e0a1c6c40088150006182c24b854f0d154c562979239262a4bf697e8a1b94260a2c50d5319862e063411d90dd03054c5673a8ce5075e12dc738847f07be038c4388022a203364c05780b501420d3498c93152202437c2b7855d110619dc28982d703760bec840510189ee0d34880531989ee364c29792391106437c63584d7081640ec2608eb51cea398449e826d1435440698c893d0a2606ec39c8fe91fda1e1c1be82fb05b3440416c5319a6320dfa49ec28d127a287c50c85f3060a48a2990cfed20e14c663c387891fd23fb498c8513037535866b0825d1ddd4c761a681950c3614a434e9019263a1b1298fc10b23b2031c0c2531d869a)))) (q (q (q (ReplayFast.packedGroup 6 0xa4e14991bc85d70d7c1754d378aba15942eb4d1d8ab6175a682c35f1555041e2888a6e804f009c0834cfd817203425f7c35517dd324628890650a69201623f880497832f0404f4c3b86b20d541a98ab8982b348c1ee8d369783006c08f4a8fa44e41c2538c0150016027a532cc03135928f6595868916e91a0694a81a081ff03fc3404a1b89ee14d2105c20b1e66083468e420b8446082a108cd0f1e4e08447a64a15870e0cdc08982d494271444289850f14c9283e1ab87f492c301a4207493d890a175a423c4e109d61042421c64f081d2026291848a882b137420a480580ce0f123f7c5bd0ae11ec64d184a916f5179e63483c48497092c2f3478d8f120dea382c555078908a638282288e971384275840a83630d340d84749884e1e32382cbc10446089c648468ba1be3f7a19dc26d0675012602480e08d0310ac60a46739806189639a882d20e115de83889f28a63414432944498b1a43e42fe44458b120b5a19dc5a30e950b6608d83ae859f1a245b042ad8f621e3a11dc3130dc907fe5d38497173d07f6288874882370d3408a803f0351041e7778f29040e3442061c34d24760b5a013c0271a0a080c67e40278432083477040038a52186c0018449004e10441f88576805f04a482040278a52186c6c980af016a02ec0508449004e1b6c363852f09ee00bc24a811b010201fc25f842501861a2c2058fd709ae07f405c844900fe14a430d8d93015e009c2e685cf1dc607fc22e8107059e4c1a0ffc673059e15c208dc003004e112401785290c36364c05780b50176046c18b84b103fe3f5c11d809f01a508ee18b848522f608f433a867324fd07fe81d881d0475046e2978003004e00bc294861b1b2602bc05c84bf01a6030c2058fd709ae027c2128011023600fc86d845d092619d4339903e818714a434e840308fa1b1419b832f0676112c22282dc805f02e422480b5015e1fbc040807f018e009c294861b1b26030c2058fd709ca135c01781fd8ca6463c382402f8c3614a420584d709ca18b41178ee3005e115c43a8107029a460a061c6db000602e422480a1017602d405787ef010201fc06380270a52186c6c982010d8e18b434086530bd221c48c78c19078a07fc3128023084a041c3c68129226e1b141978351055a13dc29881fd01860bec16c8a45036e2f9439c42d985f624f47ed87391fda0b62061c4f72452030c5224681816a1b6c0018027089202e405780a10fde020403f84f70c3614a4118881d084a20143c693070d020394167851303fa067c3958fe903760d5c1ae88ae8d0302bc3404805a26e120c92b46818f1a1a049838843082e211a3f7c003004e1b1c0698091013e046c01f845b0cd607f489d85f88f530ec400885708c4b39dc6a88e7b202239c2286c5671c1217f2265d2c7013d112630d85290892103c26580d100ba459c4b09133151e1b12265c61b0a52112420884d709ca103c01390310fde194c91584cb0226201484293250a19132e51e845722c20332224c61b0f52194c2248495017602d405c80a10a52009c36d86c709ee202408984b1099601f48c78a0e8997112436386db014202e405d84950f5213dc31280d30c36194c84284ca941f21c41e2840b1fae139426b85fd0cea1172404c3210d164c5c7448e8d229a39bc136820f141d1ea62248495017602e405080030db61b1c32884f710123b8c3d44809817602bc05c80a101a613dc24a809f007e1ea634592fd1aad1e3615687a88e0b30642fe80230cea041c22e44cb8bd2024438283250996485c1b08a708997286c50984cb141d1c1691c880914261e3450744498c3614a461d840b09ee009c27284d7089202ec31280b901421b6c36386530e0a2854089807d231e115a382c65309ee028436d86c701a628548b087049877112405d86250172028401386db0d8e30ec06390850c36194c2f4852909ee285408981851ffa44dc17d86c506a248a45444c3b8c36112432980270db61b1c05d8625015e02d405c80a10a52364c27b8871078a10940698c19142a01f4011932f182928568428a14983315742b585fc982b0ab470548718aaa48fa224c61b015e02d42948d93004e000c438840b09ca135c22485d70aca3054069809f0236490a60acee3265e115a438c5af2226175c2ae867508b6046c4384c0b8d2244fa547c337065e060416a4a3da2da11623f7c5af0fdd21d697c849f09522dd2438c10700451fbe2eb844989ae139433a858b08a9111622484448fd714a46558371226e070a382c11308ad0b6615680e3226e1b1419782d883ff3ac499185971d69009e294861b0006009c20883f103fe15de06880cf00fe027a286ce751cc23ac46be84131d2d120e19786c483ff186c294802708220fc4207800303fe01744b0807d013e033a0ffc02701a107f64f381b5882e27ca037c03d2105009e01380af016a14bc001850d0a52186c6c9869d00de1b1419b832f067606d426084b703fa0c5c923840b0a9e13949968022836b186c294806f0d8a0d4401380bb0172028427b86db0d8e07fc04081b5081613942449303247239d43828a44836b000c057861b0a5201bc36281ff004e020403f81b5018e0cec297850d0d3a101c2159303181506d61978337260e047c0da41ff8c3614a403786c5004e080405a80bb0172364c001869d0d5a14bc0ff840b09ca) (ReplayFast.packedGroup 6 0x4a48ac48bf910e22fc1cf48259a5e004c492856312321b3c41248ad910e0e7c45688bf89623852456c9250ac6246400988bf120e22b427982fd20c9221e96488e5110d20964128c2e91cb24442b189190026249436788e5093a209427b92169b3b0aac39047ad8f821eb26c9c3590a2213dc8374d2fa592221a469c4f9155a41b495840138026234a331c6630fc9348e185837c9a3b485c864826f192123c62938d9291b714248fc48798a3e1af2429c4d909c215023b3c0a10ecd09d66ce82751f0120960508211073a103a3b3ce671af10e7e2b1839f1a5e23921cfc563123213dc9948211073a0e7c42988bf1e4e221c295840a8beb1b2c83845df86ca1fd22b4cf671cb1156e412855b042e086c1018f368ab721e41028f2a873702ec142401f8df61aa2009c563123215a42ad839f04220e7420585230026007c68e88e5073612fc25b84cd103e027a2b4c8f11f35156e10885690ab648422d0cc5b18aa10cc63345638bbe08462fa82111232158c28487670b41158e2d085690ab6004c00f809f0bfa17d410889190dbe158c2ad80d3071e348c32c45a191a6236c74e85a091b7186c2fa48799e4a08247a84211a5924ca41088601265e236c43c839b06ca1254996532f882e2392996c4f7192135d66ba8a0ea657134c2494d93816e364a994c6cb042317d41088924a5d34ba48ef53278122033a46fc3fb07f235622fac8df0bea168431e930f8c8e39e246fc5630ab6237c2e8930e8beb15a42ad85f4a64b0d5c743532386324c5a478c41d082e23c298ec6e121f94c6612d81a0a62f0d2c1c35315816e40027f5ca0f1fd648c242fc4f909e6217a989cbe301de1c92986c6d50d4d44b61b7912ca60f41b41be51858006474a746c3611d1908461ce839f0a5208420b6c12902d910fe96b9185087d44be1d28db49b7310d46dc512d8c3a0a1a841c313071d40561b892189f270bbc7c94ee7879a33ba680cef71dce08346805013862a0e3a7ecd01318213ea68048c109f4740540cf4f9b91b6106c46f4f8b86c632427b3ccf9040e39b27a1c7e51fda304279cc51121053a7636689249ce7086c1018f429c3f387c7b34e5f8a36122a70ac39b11c934be48c84a910a5202e1b48fd88e2f202c38b80a89a4708c42eb4d219d060ddc738439b9a420f6c1ce839b1a420f3c74a4d219a420e741cd8e5f04023a74697822f046239cc7c58f9b1e7238546918fa306ee3ea2691c62d1a5e193c3288d23225e3e9a7d4c8d31cbe34841cd8e9d1a5e08c41c74f9b878e3a727c5c3c71f15385670a93071d61385674e839b1c293a761ce8ea49cbf0e7472f8ea49ce70f1c7ae4e5f8ac6156c2eb839b1a5d38561e58e969adb095c6b64d2f87a20f1c7d24d1d8ac63472691c3c71f513486690839d0736385469183c71a5d38561ce839b07a60f7c7cd4d9386da3fc22efc51d1b25168647285630ab64c3c2eb88e5261e4c341ce839b260e18b432786510b420f1c7548e7304b238522d0c201261e0e741cd8e951ce23a7474d83d30b42177c674822f1cbe0154136912d1ca54c3e1ce839b261e3a541e88e98a61f0f1c1ee8ea6a61b0e741cd8ea3078e3aba983c5630ab61742690c3e9073a0e6c1ed83cf1a412036406900aa5ff07340e78764a5fb0a5483952fb81ca402a964c39d073e14ac96452f98e5e1f0421e52c981721032963c34907194ac61ac837c923f0ff474d48f9873a0e7c47c841b0a52084448f528f8e5a3fb47b9d1e50bf1203640691768423186c205420b841608421d5c4390755387e7b9846b1c3d44c602d9130a4ff010c1f5807080e7011403941618af61712039c02902c20874039527b869643f2933c5ef24af13dc3544bf586962fd221bc4371bea11a4756443788ce11947004435886a36d42198dc0886b10dc21a8e9ea4a7115c8c88458a49f086c10f8f4ea493170453652478a0e14f2921c7c50a6948fe5508ba90b822dda91dc03507513ff680b917695b709b456d4215842a16743228ffc951b0fe4546523988662dfa91bc64f0e952a2e54e8aa70d122a0a109cc170426307a0aac155151548ae34f869d102d2a2e54586cb150d47be1368a72a37b2ec41e68c24998b32d41e88cc48fdf1a8434f839d0fdd450634f869d228146be3fc8546a2f70f9c5df51418b7211f43494ffd8b8a45047fe516d8d3e1a7434a45e58d421a7c1ce85e483d31b340f4514d8d9a2d2289dc335067a1a7489bc3870dc530c61f38c30a2030c145b350f987ce0f7465050e595d20a345b350a584da2ada6afc2591abd424e2c88eb4a1071b3c8d550798af20f2c8615069869606a22dbc5ab0b6e08da832c6cf155a41b496a50638f121e3c3968fed0f8a049e0938ffea0af14841b481c2a07f04ac83a830102d53eb602c803920ad3e8e7d68fa307b63eea7d6c3cf078e3eb2808c02924cd3ff6023820d00e13fbe5258fdc83d30d6428a91ef03d139761a58e5c93270da44c94c07853617bc6034f2782560d748204eb58a0e12bc7f74eb3a016442c0dc4e8da222442c3fa4e8785360dfa73dc29b0bde39868cd837e8d7f0dbc35f4e0b982219bc8d74d7d80c248da659c3650379179e2f3840e809f013c6594413841e104a6abc31722f51d7e1a5928e81830404060453f89ee41a2216c5070a7d0eee01883ba85630ac421646238c46493a13bc75f04ed)) (q (ReplayFast.packedGroup 6 0x2b2464b826f04ae2f840638bd2895731e419a833d09b21a7412b8bd311ca187c373445798f216fc27584e1047a393c32291b515210ea647c82230b7e058410f90f70446087c13881d10fde15cc47c8161188e0cd419e869d1222115c01a83a903c241343fc84ab0a8d0ea611188f902c209c40e887ef0b7e244422b8069188e0ad41d4859319161e6c5bc864d108e095c0638bd88f370cd419e869d095718b489b43a9806a087c23085730d3a17fc21883a90f3640cc3e787f90956151c297862d0dc124f65fc825917e1115e6568c7b04b2115a488c335068219ac15f82d7160523e611190f9044609c40e883e718b623e43f7858f198e096464048f98b7e331222bc5910b1a3292138c22308ae09c411185bf02c2115c11c889584262a4a412d01d17cd115e1118c3102c2088c2df82350426115c7d68a811802305c1728c1e88af058419a834105aa29f422b8a348e970bf496a46e7870e41f437344578d3e136427386790bfe164422b44558bfe430422b4445991e0afc66541238246307a219c5f30bde2c2a111cc3502c2311c350869f104a11149678433227619443a584550446225447c8a350ef6244454983df191a0afc656491198aa31841ef8a8c91f329f41ef83d311f2096462a911318b123e665291131971115663c8c4f14922edc10e84548e97004c24292c288ab29f41ef83d318f6444c63e422384462ee410b8bb2844708641118c508867311c0b08335067a1a7448884330b9e44da219c4e70d3e111496784d91222162c22a85870bb2193c3a58c811916292463d8bb708660fa457f474b8e9640c447c491180261a8434f8910888b004c350869f066a0d042228911927a17942b885b1122208cc2ec49118b9a244249ec5651279209661a8c4702c20cf419a8387104a13ac32784e10816311c41286510c9e13ac2d7805d0bce1676063859c94e70c148b74123857e310202cc03900b2036c0a990d30245292663c8c4f057e322a51aca3518a2319c1608bec946b326415f82c317e5241e2c389068b3b16746278bd104ba321a492d2e1149124662d8822f24e5241e32885f6808301042c882d50cf11ee602390108b6716cc61e45c9a5ca1e22138c3eb22f505860b08c1a83d74c843c4416182c207ac01d918f04e116862828680883f136427385c884e3304c12c8c3883d705840f58271112a107c62f82591999107e0b0827118720fac11386450a8e1fec3db85f3083d16762ce85a118c1167612c825717a909c63508a3482c307ac61a8271188e30942ce81610c9a17ea0b0cc3d1826165c1ee86450d42086c12b81610ff217f42c687b911cb031c42347b98af223922cecc4704e230941ee85790c8a1a842ce85fd0bf616343268907044e24642cb91450f721fe45e688e591ca2f6248ccc6504ae2f5a483c919178916760098c4703d609c461283dd0af2191434f859d120e2ecc10d8919178a0be45e388e5235d24665d9821b0af21a848a287f90bfa16344728bc6920f09c46128c13188e07ac2ce83dd0c8a2de4113802b07ba15e4350864d187a45143fc87fd20664134386923b03c201d403880f1008a17f42c6801303a213ac2708411010e23945fe8c0d007a3fca2cec237182e0f742bc8645068a0cf41078a910c9a0a0c539826d18ca2f1401a82148b3308ac1404271984a07ac138859907f20f745b7459984b2317a2cac4310bfd09c66308ccd0c8a00d42c2821b07ba09c42ca8ef10ff240cc826923b03c210c492645958b321674764922b18e109c60098ccd0d421a7c2c98cd104e216542ce857103a231c2138cc610b0a3bc447287f883d707ac11685d904e235f427584e12369168612d8bcc84e3311c0f5822d0bb2193c42341eb988e1a841a2833d0d3a09c40f585af0812193c140862a83d716bc26c84e7185e07ac8898c1d21ce11542d08c81190e31ec64583f9247116861a2833d050616bc275911311f201742f380c7120e139c26c8455124a09b448c85a118c231541fc8acc924b31c412d8bce9233080c1368a7891f30d1419e8283124a241c47c83db07be2efa47cc8f904b224648f78c7091f3139c26c8455189616841368ac683d730bc1a284e1067a136434e823111f20a0c5da890703d6316c12c8cc683d707ac44acbb304b22f0a0f5c20107d222546388c6104da168c02381eb2021225631c88950bca162c2e792eb1249225644a825904da312a5dac231190232245db8c8707d218bc4708bb516f130be1a2833d22820a0c60d8c17199e30bc6224ccfa1ba3002617cc3d05de42925dac5cf0bc92496652825918a909c66238271122124661018219176909c691b8231040230ac35084eb09c21a742058d890b56162c31591bd04d209c460b4911a46e1762483cc6504b2333a47cc6510a7a1b823a7c5a900aa1d3a472c0352066413491d866f03c122fe1738af48d27155434942e185c2121c20748ad86163faa443c425095e115242fc36b2571209634e86e28ac7004c04e9180874337c4673815b1b650e7e4a98a7f06162a221cec00f21b10e065c886cf16ad084618482970701004e2b1891911f2004c24a8e148027084441288ad117e1a0c6978887002624941ac856312321b3c1cf839d0742241c279904102524cac8034211904a22fc3418d2f110e004c49283590ac624643678211073a217c90b90410142) (ReplayFast.packedGroup 6 0x15ca41ec6d312351dce2e882368b671a741b890188b3b1b5448a44ad87763742228c481097d0bc641e889f115e0c2c41f42bf857e224c14d889a857f0a3414788cc837b0afc45d81bd06ce0da400c802105e20c4c18a814d08a207444468883113a213c0f2812b1c31124624884ad0b3a386a256c2ef0b663c92248cf570b663892228c89d05162232178c2bf065e06f40ea82d501ca0b5c335836b0aba15bc33b811908a20bc4363854314f22452178d1a910cd06f615f83670aba15bc24881bd0cf20bc444f889111120a2c0eb8ef685e30afc0de849106ce22742ae856f0cf222340e881e505163cb20dec8bb057e0d9c44e8a8d15fe146456682bf06a222a4150819325ca12b439c8773109e04ac18082f104d606f257fc2bf06d62482566c491057e0dac1b485650aba15bc34a86791f060744796801900420bbc1738e231eaa0c640a64ac78d92314a546c2bf06d2220a256c08109592a06300827504de09b46cd4a7d84824222399c7332175124615f8c1906d629f4470833b0cd615ac2b2855d0ade12445408915110e15bc2b2869511ea17cc764892111761a244864a81882e23d253ec33b0a0e142c48a88f514f241c441587011806219a15fcc19057e23d42f98c3894f31b2c4904437886e387a15fc2bf0be623d2477c5f30bde23ba524c2591ca90cee19d88a8920734045248f2d040e3462447c0b705010afe0c782bf2031083e6e68dcf041e37922e9cee1041e3c4215fc349057e22a42b282010aba074484285d303a6075c7288e450c960a2c141889c867719bc48142bf867622341a58349057e29f443342bf8ad607440e9856f25ba0e3c53c92cf120e031c73c8e8b1ca2399476382811afe0afc135888e94fb0d2c1a48375002200841c28231063242b4454855d0ade19e486681d1109e03b46d88daf1b5a36ec12b86431a9631740638d7086770d2c1a4855d03a20044010856f111a08cc11b84ad215a19e44338375109e22a42b5855d03a2432c0768db11b5e36f402385f70c9618b419d8dbe895b07442564a798ad60e3c48388f91ab1292610c82031a1128d6414882d0eae1e44131832706f5264e0eb8f22890b0204242493d854240a2450cc112012348a420c765196d20f641e830105fa210241ec83d060a2282488c2591aa123e64728e5104ae39e2472c25d04b6391245fc6d5119d2256348864c91171874362484780be019c8b24817a10206e240ac4fd0efd1fc61aa828d14d51fbe1ac8355168e4c5455a47cf825a127c82047b38172363a3d4c4f506ae1b543cdc5f31cc11dbe2c4876e8f2f0d9c7f24729893e14d238fc5f3003d1a861a585091c961a847ef471d8a1e15ca38bc42b02921232376c6910d1e07b2373c4f915591a8682b858d1811188636786208d3f147c36e836b0d811a6e38b860c8d173e8c958416f82de1ca41be467f9fd23f6a326c5250d7905ae0b581b88c4f1cb47f6900b201e1a9a310c35903f910fe27f80f5087d1856096888a8b8f184432d8741102a1a322d9c2e905ca3cba2cece2505ce38622cac20d1ca50e9e01583df008e1e5a139c57f07be09cc1d3458d810e00f400942ab9fe201c619781ae8087010c03840d981b20b8c155871f027515ce27985348ae3402c38e85f889db108c287846e89d714a41f786210821004e0098ff289c3004c5fa44ab8026264a248c0130f511116009868a8187004c06140bf802602fa1a1c013204901be009806e8683004c86f433580264a4a17cc01322e109c600986268473004c8bf40bd802602f211ac013068508a600982f88447004c30a42138026488a088c0130221045e009811683db004c2b840238026008a0b0c3df2531048e2279054808307b411480410446058419a8341182e304c60f844507d60f745d88c251ff6459c16b8123117e31120f6c2290082088c2df8161046a09c411c8213182e304c60f8bdf0af601343f88c4522ce30ac0f685b322d908d60b082230452084c2df823504722a4a00fc4f70a22007a11ac161044608a410980410b7e1a7c19a834100ae08d489982d514fa28d433c858d0b3909c60b08223112a08a66238161044609c424890910922088c2df8161047a08a45494491988e05841118271066a0cf41c3869b0a5e306c6158c1304ae013c5e580c717bd11161e88c2a85ef13f4705427184e20bda1d4c03b075d0bde19e903b068a4982138d03b0c3e44ea020c27102c21a7c19a83410082058447c8341066a0b5c5818123182509c647c827103a2088c0b082f718b6323c650821f09221fbc1d487f91e1e32021d4cc5b006a323c10f857b206641340f083a90889124662d8035191e087c2bd869f196a318c86182b5088a1fe4819923b086219fc1d4c58d0dda331a17bc8f904e2088c0b083a91826309460f857b0d3e1a7410f8491095613ac17b8cbd09c200d42bd869f2066413491d81e108620ad433f858d0dda32e2275c57b177a2f1c63190c3056a1fe48198595247512ae2558c2a89c31fe42e38817198112ae10f8d97092215ec34f859b18c6430c15a87f90fee40cc843923b0f6610c42558bfd0cfe163449e44ab9802115e06d8171007213b21d4cc1304e223e41118161188e1a8434e83a918f2086c22b84ab09c218b431a928d192d138663c84e109d6239412b8bd289d731e4326825919251386350869d251a))) (q (q (ReplayFast.packedGroup 6 0xec430d829d0bfa195214ec1d10ca20a7412c8e4919c2390c1fc857f074d0a760e88e511cca33c474d85971d8908a60de856b0aba17dc41e822884e7074c34e81bd0022006400e850922120afc1b78343063a2bfa114c6e902ad0886010888d0f0a15942ae81d1002215bc110877300e619e4114850b035a0434868832f010208dc34c864f07621b1426e845c845322343c2802104421dcc039833b0aba15bc33c815903a2004404082370c9e19441d982291dee3df468c8f6500520fe4139422983a229247a48f211a8a3f4c01484c4844315742b780730cf208a4868891b0aba06f42b585f7044108a6039833b0aba15bc33c81bd237e011476a4221907a055e7658e8104b23962010c88d0f0a06f4010807311060384467884f117629cc49040218f0a06f445d85650ade1a54015855d0cf203840e880190042088414e8ed504521b945da8156853b15742b786790676220c86889211fce2432114ce6905de37fa110c1d100320084178814d063a297a10ec5650ade405434c92ba842b141c25e41d5918223541b2836310da222444941a79dca069c7a282071a79069e11082091a0d059e46f8d5482c302648928c02823f237c48f41179126230c12085f3218e41c2070c867119d030e2ae8011003215bc00e86770186047a042c5070a4212d429e4073869a0752029c4f70daa3982024c425095e1232022c8bf0b3a2322021c6570bc2196201ac04b010a1bca015c0431d8215ec75083dd006a33dc01580430b2a3b02015c0431d8200ac3d3854680570124756857b1d4200d467b802b00863b042bc87fd0e1a014c6ad927f1b0610247678e7f042a0114735405380863b042bd83b91d4101262bd8ea1006a33dc02180491d8100d601a8073152500d603980431d8200d4756859b02ce39ac2bd8ea10456395c748805320f2361c5e640539c02014c0218ec10af60384750407380863b0472b821b1cfd00d60218ec11cfe00d410d8e56806b059c735903100e6125473f81671cd601a40218ec1188631141158e571d22095c6ad8645022e3b3c200847b235e15ec750803500863b042bc9033209a138c83d81e10862370c15a817d034e048208bc0431d8219142bd8ea1228a1fe406387f70ff60fdc6c188010ec61edc137854b053a188421040739cfe395c2e28eb90af63a8408b820102ce39ac72b822b1d22365c6e180431d8239fc928806900e6115c92240738af63a8475c8e5704563a443ce8ed300e6016c0e884df091a10ac2148023010e0964764822918d1045e0b390311cd501ce01b8d5b04ae395a021c4130af63a8422f822f19ee0f7c2bd8ea108be08bc67b802b045a3a4473f8e570402010c3838709206641343b184e304b218442188ec91da619f48938ed71d9e18dc1bb845f1cfe395c10082571ab605846e1822f19ee045c137829c808705846e1857b1d42117c1178cf7005608b47488e7f1cae08040e8804300e6360c700858d0b8905862bd8ea108be08bc67b822d1d22395c1ef821c822f15ec75081611d92449c767803d1b06021c73f8117013d117e22f92d901a11e9e3228e7e8b2b089c73f457b9cfe1ee472b44139cd6059e72b8e7f02ce1ee475041678826360c0b3859519ed104e2098ec1165215ec75685af04b21e9c7644b298af63ab40b38cf700ba16bc05085e707de096476485870bf9059e3dc8ea107be2ca476087b91d4216141018167074e3b3c1fc91271d912ca63dc8ea10b0a00a41f282148f73096476491610b8b095c6ad459787be059a2bdc5970af60f4c67b457b8b2e15ec1e38ea08af73b8c2bd45978b8a165c67b45c58052443a2bdcec10af60f44760457b8af6080c85e45978406462c6c1859584ae031c6ad4117843200a40d38d83010e310c62281d100c2008c08b80dd1ae63a841ef9095080e3ab20b3c7b921421652022c6350b2e07441f590951dba171475680450ffa3804386858d00ea370c0ac8167165211fc75c47f98b2e18cc10083dd1de21fe48198c291cad2f366e184570ff101c60e081bf09a601c20a9c00f0016054a0afc7870f123fa43968fdb02be067a276c49709d90eae01983aa97970a3c8fd4595808e165238bc5270e2d222e1b7888a910f141c4434bc7845644c25e2c519196508d619c8234977f1b4493341e78396079a13bc78f04ed08e62918238888b0d342224bbd866e328a5dcc587254116963668bee843b08742d242d998e60b621a2c35d24dd08d61a28234976f4c1c29a4a81865e1e62135ca811b4209ac7a541d5862e07525dac50922b52ece931826f23bd20f641e88ce97630a8497a47678ece35e46c0826d1aed1dce2b2855d03a202043b94b478a061a0257fc5650aba174496e42c985fa0a84164417f82fe42ba566c17503021232546c503033d192632491de94f3127444b411f8aba0044010856f023e42aa460c35306b22302433c6cd12411e163c2886683ef02440fb491b8aca15bc34c903c8f0b004400e88f51832027c04c878492231b4c73d4907884610fa2a7c0b91dd507560ea854e919b147c900454f85aa044c2a7432591f20c946ac48af9cde391c12c856b25ba3a4c4838e8a864b23944888d4e827b2284192813c91530a8409e489f89ee4c3244dc28d06f116ce0cb85b291234a545f1488fa4c6478c8ef488983a2074c1b6888e907f144435a4573894a) (ReplayFast.packedGroup 6 0x1a7c1b592970d061e644408517057d10b62b98445122623ac20c9297121510861dc8431088a11b21fbc399072e14543c143b9855a23441dc890512461b742838806857f0e641ca82be87731114487857308ae10b41fb8421120a207c471855d110a0ee4428445787ee21a2216c3f7095615ca210c4450a2a146443081ed10f90fde216857307ee1ab448284570a0e12d429d819107320e5c36386df0a0a1082216c3f70ae6111482b8129120a243c45e842d0a2a11d436386fd106a2f721fbc57303221114471890f10a2158c28a83f7110a415c094850509bd11162b9879309f611142598579095a13ec2628503088a12cc257884b10f615fc484851906ca117c09588b68af313ec2628503032211142578399072e15e443d857f121214643c1872b201515fe22284af0966212c2b983950d3e120423e88b7025637d22bcc4fb098a140c22284b3092a0e4c1cc843d0f8e1cd44288be309f513fe3c98876898b13ec22284af11d213fc1c98495073212cc262884889f723dc2b98445095e125428d88690a12206c2a080e50d8e1b7c27d88dd083223fa27dc393073213ec21e87c1104e41c2222c57323a2469447b854321a61b7c36e857908321e4c42d819111ba239c43985190889115e22b88848af71b742a145798a861b7c48e4573855a23422b7c191032621643c9885489bf0e641ca84de8a8f400420487ea8093146c02442ad855a23da242c46917cd0ab62a3891d090a0ab48cb4485890a141c156907c8ac7243c2aec4a110a11216482856309f612142ae892315c611b22b5c39307323044337908e8ac715742b18485055a45e22aec485120a238c2b78ae30ae51216491856b120a157424245738932243a2b7c8e3094e21422aec50911c6129c24c885122b6243a242c2ad0a861b1c4428869032213ec1ac82ad07320e5c28c878308be12142ae872b0252214417d916b151915ae49182ad0ad621ec2b791d110b915be28c819307320e5c28187830e5620840d086cd23c915ae27d892307260e641cb8885032614643c1872b0f7a208421e80e50ad614243668c1118d622aa2b5cc0310d10ab615689230ade21a42b585790df2140c2b9888506ae243c28b845f026e22f215fc2bf1e0115e62a386d9123915ce1568923095e12cc24a85630adf00742b5c5471239159609487b288db241448785150d5a0e4c1cc8395072e1a5c45e868908da1f2c3df877f087a064465780e510d23bfc78542ad8aca0ab4257890f117a138635684e08acb1ab425986970056243c34488bc89c70ebc1d6800b0e090ab63668359092a140448283930732138c4288869114214244558c6b01ca22f421e82ad24b1158e27188688abb064c1cc83970a0247dc918454b8bda1b4c2808e608a8f1064471453d8dc6150a271c90510a20e4c1cc84ff0989138634b86890055137e15f87cb08dd137683885f3099320a43d783fe898b03bc97c8be2895b03bc42844ab83da21a21bdc51703260e641cb849b102a0dea23ac399072a1a2423a448587320e5c3c1872b17c621a222fc19307320e5c268873f0371115e28c892286f71f2c1bd44518a1214f2222c399072e13f4210c7831042247463688f68827140447b43f78a2e0ee61bd87d10e7e177a1d3d0ff0fad0dee1cc8395025a11ba1a0c52924a90cd695786d5066a4aba19dce730ba50cd63658b6885f30d64120884085ef3fa44178bb285e31b4c97e42bf872e0e643bf429d894a304417b882b09921f142b94273994e1a9a138c27106020c1457d427192c60bf44bc425596ea128c5ca416780c6207208fc11f02cd08e607e81d484534bc458b4077840a01da111c32704aa094c110ca4b03410876161874503c10046008858c8427004437641ed80221a820eac0110ac5004e008801283a7004427041d1802212aa0dec0110bc906ae0088444817f004405f406f802201ba0bfc011068105b60088334822f004417c4111802209c2070c011047102f600880bc8187004411140738022496a036c011042501660088110808f00440f640238022008a022c62f0c763dda014c1a903560cbc010c4d30385007628491088023007400881d12109007600882011a6d00460088021003a14bc008888d0f0a06f406180590aba15bc44687850022007406180730cf202040ac852f037a01140e88ef91e62346c7c28029008e01b419d8707021a413425640c38a5e06f40228e810dca1ba42d983710a5a1e541a6884f11c212a473a84510d8a193c18e92dc80b31b9410e86e8803b00740088021837a2224467828d1139007648a8011150222343c280110a1200840e881af1fbe007411980c300b2031c70b401d911a1e140de8011003a142488480e103aa22240d78091022e0bec1bd878b0e4e3f7c0729179092a00840bf806b018e385c0b6884e82ff33f400840218a421424242817f1fbe0cbc9209178803b1e1400881bd0a42142400cc5410eba1b8a008c56b0aba17f400c8e790aba00441d88e7107f223d200cc221111a1e140de802103a615ac2ae81d1045208dc00c85f7057e0dbc14088f9018e23bc6ac4019a4da4b740e9869d037a15ac2ae80110032007418e83430d764842114c221111a1e140de8021045208c413986c7115e0bc4061cc73018509ce0de8273183201140ab4229844222343c2802104e615ac2ae80110452)) (q (ReplayFast.packedGroup 6 0x1b345d34005800a00d226ec0050ae1079e00281e68013001400444d1800a1baa264c0050fb1131e00287dc898b00142a944b9800a1f6a256c0050ded12ae00286ee88eb0c1459e446f82ce3f5a236c35d025603bc75942bb9fda1aa435284c70575117e76d869888af1b2c5d3443d860a364221dc0e5216510b61a5931c885319cc5c244218da22e8a209c5f302c10ee68fa9074874f1e2492c426f84d2186c81e8ed104de09b46c285c31cd90bb61b281931fd220bc1768720873314143958821072f4c648bb43938a060d945a38bdb03410b660ea9192800b0b643ae800486f71cac4108f72800b0014442432981020332002c005077213e42898397073206441948781105645dc00283b909f2144c1cb83990322134439a81a107fa23da16cc2d912450cf624a92f285b30ee42888329000a13e41cc839703221e0441582d90e6a17e48f288f686530ca41dc86d112390ca619483b90d964a5c491432987721b5446842d9800a0ee427c819107320e5c28884d0855f109497642ad826e145c40b427388520aba002c2ad000a245a084c529074d00a68cd8d22800b21a4002802904e623dc482881f240e024446884f70daa17cc084427384e60012161ca81035909ce25188e283a30bf4139411b821603fc8ec81d5028e01e40c2402990a212a447140218a4e1094285819503823fc4155806d067a451a002c02110d2046c1dc890f000a07440148849082e2112014c029058613dc1cb83990a22064c3c188210bea23da161c6cb0e3e21da014c1452432486c0148337065e02c47ef930503a9074627b86cb0a220e4c1cc83970f6a30842298c2c800b243c27b86cb0a220e4c1cc839706f600143da85350fca3fb43538c21185a0b64607845303a22fa4161886a800b104c46884f707320e4c28886cb0a6a1f943df843b0fda1e441cb87b5065207f4002854d08da496418785c7181d104e365801f082617cc462441389ee0e641cb86cb0a221ed429a87e51fda1a9c3f68791065207f42a8854d0a9211d492c88110ce10e560948bc483a3149c1c9839510160da483480870386074401f8e9708fe3a5208dc9230772108428984f70326046c1cc83970f6a1b4448e929711a10fde1b586db20710e9e36086c50c361ba21bdc399072e064c28987b4857f41c41468822837f10ac0a481031b49046e28984f706f50086010886882130e4c1cb80c189921aa2010c11b0042207c0d6920706620cbc04e809b0182104c04882ad07260e641cb810911da21fc0c985170be61e0c3d583fe821302441cc83970a1e12e40c9837b0f061eac25640c1818202f408b81be8043046c1d3802109e2130c26384f7200e117a010c02101fa0424072839307320e5c15f843d0f7a1f0c3e387c90f5e1c0c1fb809108ae10b443b44578136024415680bd022e1ddc25c84ad098a23b21fbc10b01fa042407282ad07ee21fc453807108ae19bc45c81730d8e0b243af88ca87ef03f4084839509da04a44428071817a01c215fc2ad11fa21ec05e9001116e0fdc4848689057d00861568399072a12ac47e887b11d2143c01090690052231c09486d508de40b48384021813a026c01084b889570ab425588ed10fe137404e809b098a008446544dd855a0e4c1cc91d9114e1366337843b211a46e2262c2ad07260e5c048809d0136045c0e385f311320ffc3ac9202895712ac2878399072a12e48ec84c50f9611bc094802910de21ac36a8456898b0e4c1cc87bf1fda10ec33788a511461b5483844b98122027404d84b9022e1eca25cc393072e21bc43b86d509b912ae834809d01362214010c11700410e9e08d851703260ab41c98399072e0e9c80391d909e202443c184df0f56208409b84ab095a0dec21688ec895b0e4c1cb842d118912ae809917511690e9e28b819308be13dc26f8137116e0e9c455445f855a23f41d388a686f71b541bd445789fa15aa1d3c39307320e5c27e866f074d046e08d885086f70e641cb81930f690afe2878399072a41ac15f86fd065247c208dc37b023604bc42b411b86f604bc1dc850f0236118422f88b107260e641cb84f70daa1ed42368457184230b40ae844f17d111d6185846d87320e5c5db83290f69117e1a5812d0252117c7ef850b004221ea22fc12d110a04a4097877708be074c482445f80c622dc1c983951d2a113c75243f78d9624221bdc3b907ee117c434837b110a1b1c418445f87ee0ee41bd83950732143c23786fd0fce0ed4287839510de13dc36584df11ae151c613442d8be60ffa1fbc3b9072a0e64287846f0dfa1f9c50d43b589ee1b5429a437b8a1e064c27b84de82370ab41bd842d08be218c43f846d055a23b427e847509a6136408d88a70be6482a08dc43107260e641a6811b076a0fdc3de843d01ca0b740d48337067e026c942834287ef11841fb447589fa0ab41c98399072e17cc90588a7069a31ac0d780e5012210f43d683fe88db10c423082ad072612ec74b445f885a117c279851507320e5c36587b487ef115c1fb445f8862118422bc2ad097230b2010c3690042206a222c6cf06f910b61bd892308431d7444243b9922e0ab61dc84fd055a15cc36f88e3123a106447b42ad91c6433c2a18495084210b415685090ade150c24a8573088a23ec34f8683057e145c27f4445885a0ab4284856f0a86125420c89230ae6) (ReplayFast.packedGroup 6 0x48c439581630cfd188e7ee815f02d248c21dcc3b90f4d10563128a648773052c05d8523236a069606780d107e206921cfc03701050c361cf830d1b4503261dc880b02960d9c98b90390a5e1b8440080c9062602ec89f862905121a448188f1909821052064c14b0772202c297836720721b8440085fb262e0c7c2ff80bb227e0a243118213045a08ac2c98eff0191202e0a5836707724c5c05d861f0cd203441428bc7103520260eb8a16900f0d2c72e90b903a920061b393170ffb0d2c6398e5d21720c7c62481d48d8b02ec362470d8176187c3868285045a195a386c0bb0c3e1c323d8c4f50f6214d23afc12b06ba1d7a2a3c5250a8d0ee60a5836710021b1c36590fd06921ff43fc85730a4a1b0434183b89003052c4008367017644fc3148289050e0ccc854909b01a1200629788010dc217ec267480182961ff61b380bb0c3e48843d0c0cf01a2069601b809e8297052c3fe87a1034a4a5c38247fd8f42069439347b9a52e1ee23dbd10b20e906963d081a50f6e1ee63688b8e8f6f06943dc87b702951fee601809923591f9e2f98c0301321cac39892870e421d5c85f473b85164bba0d2c7a102961f9c0d283898f2615ca0d2c14b0f421ee43f387f90a4a1b1c1b586c10d061c241dc83490a261b1c3688b4520ea04ac39d83890eea0bec18981a503ca2a921dcc5130da22d141dc8b1a8ff31b445d647f780fe08da3f7c34922551fae94b82748fcf052c3d092970e0d1f7617d81a48e0f105c38347db8516400a1b1c36312d51ee636587a08f6f4a5c5c847a182961e844c3879314aa13dc3ed8f2716611e863d3814b082e1e840a587930c1b13d483885f31fda007c19e860c8f434a5c5bd477fa52e2832306ca4d0952253221ec7a10dc10e9e53880c8868326041d2899084bb4c241a0414b8ee61b540a58773074e10f20a5c60d04ba14bc372814a8c1b1dcc1d3875d087b1edc21e84f70fb61832331ca53083a291a306c78b0c1a2eda12ec7730daa09720aec15d0cc5097621e8773074e1e2c21e84f70ee60e9c3dc877f13e61a0412e87d90fb712a45b7425d8a5e1b943bf8ad724520a3412e8ef88f7310f43ed8773074e13dc17087b913e61e2c1be92df0fba144c0af8bb68fbb186c513922900060ef23edc3a70f79111636492f686170d6422242ad86ba0ab216cc00f05b1057e27c815e827b0c2c09e40338066448a2fac6d30be91c7624b871c89c3118427047d98d9e234a3ebc6ed19610eae2c083aa8fa30c4c2ff47cb86ae205a3e3c6d3180d007e365801e8f871b546c947bf8b3e44823decb6f083a2e3a3dcc35506a62aba3dbc35506ae287a3dac6d7171d1e2e1828b30887b261c1d3c7730daa105c3b9878b074e293438d8513087a2caa3d6c78724b11eae1aa835714450e9e3c584170ee614bc3d382e10dca052c4f383a716551e9e20d841716f11e761a987ee8f17105c4bf47858836267a1d3d28f074d1e0627b8bb68eff0d541ac8ad68eef13e45db433d8a2620cc39c87e517ce477c96092630a6a1a0c300812901420cf23b9cb570ec7105c5a7475f81da3aca3acd28f0fc91d365b3873388362d5a2fac5ed0d51149e3f18fe920ea2d221a0c74d12fd06fe1aa81be80a717b402942e186e202e430d82e10681133e2f98eca87e709041f941bf851a17cc02941a986aa0a341bf414b80e217d20a4c0b90f321ecc19783390292052c0ea91db035201b401c80ca8043142c2938021013a0aaa038c527037e01c404e809b017a01b40e041158cde0c0415080f1099d01c629381bf022a01c403680bd011d0fce0c882a10e6504561a681150351023e7f88339011e0aaa125c3f304951d1681d90470c2e103a39fc6071f1509d636589a284d709ac13a47278d962baa38fc6cb154d1c3632b8655081e161c1e085d6808f173c02347098da2267a383c6cb16f512962528b7e8e0b1b4457447038da22e7237fc6d11549176e2ac85da8dfb2ee48a145b7846e16dc823433b88aa1162104c33b1dde3ca41048f6e8def15544a844e789d2139a093c7391fd21cb47f687e3024d10e66dc8eb708723a5a333c47f22c9139e2738667068d1bce5548add01ea2702377d1c10d551bb636a86d116cd1bae29291fe8d8b187c37f46bb84261932352c52f116503ee29780fa8d43279c25189fc8cfb2c745cf92d7141919e6200847a87b30f6433c83cb1dcd19e675383e519d50f6674a8e9907b233a2338c199255518de17e893c8c43017c82245f5a13209c62fa8271164918462bf8a5c8c1b144c52a45f7863a3a3a2fac27112da0c2c57a429d961a261c14e8b7e8bcb2bec3378b5c8bc30d643f187ed257e1e4422245d38ba631322efc4d51c21174e8c890d08b8b0d641b18d04853b03c414e408f89ae023a2d9c4c125e516762038492882b10544044579828e15e22cac4f30b29166e5a88c1115ed165e27984f5149d165627a8b808b1b19bc527457f8cde28aa2bcc141004515ce3688a6c8ae31b2c537456f8cde263a2b5c3011151158e9818ba083bf13ec4cb41dd83ba077c26342df8276002616f80088abb2e9488b8b3a8aa74b6c9184551896a491a2a6c4fd0a022df22a4cb150cde2e522a3c6db23fd14ee2898a62898f12b4263451786de461227fd02f20e1132632d860d226a132227dc30b162912e633888130971137e0718022806b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25d41a1c5010be903de1a1829d01ee127e36a8b56868703dc1c587b9053b0a741c5869d01ee031424f87a7170a1ca41b8852d0f2a400498a928519aa054c1a184ff0499127e07b80c50f4e2e143d6849f0f162d5a24fc49f0a1e1c4a3d6c0f716611e9e3c984f7018a03dc5c2849f16623c9c52a471396ae0d4c3bb89f2853b0a743ae838a843b160c10e4473825e04b4518429d8e2603140a8838b01ee2e14287849f14aa04b42398b57053a142c1fb881b0bf603946fd8433207e2cc2389c0f7018a13dc389849f03be1f9439687b11e4e1fe2389cb2f13da29443898b06876b1f141da429d81ee0a72394c4f70e511d663ac89c501e227aa3acc0ed01de2c12394c1df0fc63fa45ab8a0f14a911ce4568b0c88e32f740978470871713dc1c5443b89c22cc21c5c43b01ee11cc1c54615848e008a239c1df0fc620bc5c88bdd166110ee07b86cb17210e2e06280f717090c2e01e8bc082d70d5444d40f781ee1b540b5830b0dda03da0b5c79301ee0c2c23987290dda03dc2b980f7018a1084096849f0a260d2c1b586c70a522a8c360870507161a0c1b082fb0c2a05ac21d87028e5311cc18580c501ee1084363857308362a8c38283610fea1ce43968c03141511ce18581b101ed0c2e07b86c708e61be4062847306161d6424f83f70e511d661fb8b60861711cc062830b0fde1eb424f87298e5205446e38df6861703140a8847309ea4a5c185872904e20c746f84729825e04b4516430b947e2c8c18585130f6d1c4e289875e82ff02e43d98669081e3354635806702fd1c1e05c866888eb1b2c50644738e0e03da0efc50f0e5103de07b875d09ea1e9c239837501ee031429781df0dd22a8c23a41df818a03dc2398a6308ea17cc1ab836f245246140ef4475837e2b7a17ac35b05e911ce07b875d08e6031407b8801147e144c838841b08e911ce3c9847289ff09f43fd4473900211cc07b84f5018a13fc6398a63260614ee289875889ff4a5c3e7447381ee1d742398811101614ec07b852f11661c4a239c4f51022202c29d80f70c36143c24f85350fc61f2427f8a45017644fc096840f0d060edc2394811901614ec0628b6088eb20ac3e284748a7703dc3ae853b100313d43d3453b818a03dc29d83f7100213d43ac480b818a202c27a88110f4f143c3d348118ce6276a405c4f5018a03dc94b87cf093e143c29a87e51fda1cb4405841b1415202e888843322ed1f3e20d87ce88eb13d423a85348ff7159c65547ad882e2d2a389c4f50a1e127c29a87e51fda1c4c111841b15811c4e6368a4289ff29141118ac288eb419c94b880e8617276c8888af881ef03dc3d684f5018a2e9c287849f0a6a1f8c3f68fe90f22283c18581c524b228ea185c50f093e14d43f6879118760ef4182830a877b06a455c430b8a1e127c5db40f78f5a13d41de80f70f5a031423a834d06b2144427a852f06161e1c3c78fe9105e1f1435a8aad0c022cf42b1907509fe298a23ac30b0f121cb43fd430b88ea0c2a27fc0b91b1e42e495240f78f5a13d406280f7077b127c27f8aac81ef0d6427a80f708362c4c2f9802881ef0dd429786e503be2c541ac851109ea03dc30083bd005111c63448470895712ac38948018836203a3fdcc0314051f3e3398a00859f0b3c59247bd8c2e195a3dac0b72566071a3d6c0c50f5a419c27a921f0eb11eb60628793142613fc27a88750a691e9e24f875989fe14d2312cbdd147116ce3c98b608a8f1e4c4f043998f262da21c0c7590a69088e1b087ce82bf0d640a5922705da088c8bb414b8f0e0e641bf40c58192261c06280c902960e040af41f589ee24420afc62502be032452a81f51661057e06280c916ad057627c851306ae057c29a8bb702ba41021c0c6c7070214948ff87b516ad12e67f68bbe818b031406487bc894b0a6497740c58192261c06287ad029503160a581c50a2203140a58367019214bc81c86c7100213dc2528a550a6a16cc3f140c5819203140a58547172103160a587a70972071c30f9043018a195c199905d259512e636584b88f4f052c47886c70973052c06484f706ce29543fd87a7056a23cc4f98b3117c64ad4095882121aa45dc35386870d0a15f42f584b88ff71cb419e47ad8a8e1eb23fccaed244a27423d8c9a92222289a3d6c0c917211e9e27b89f322222c32348c6d7133d0c9e2f8829b064d18960e2814a8193052c0e280c88c1b173c2fe432794d60c9c3fd40c981922534064860d0f090bce83082f30509186639686188c1b18340a5854706de032420b85f30c4a0d5c914918504e118960a5854712e1183630680c904e9186660189368c1b032430689a283e718640f941b18d961fe2064c14b0a5e03240d886c70c4a1bac3eb462583620324311c52f066906c60d88527882e2932254c29b16890ee605680b3004506c606481b108362d145b381f58a2607c683a8fe90f5906c625480c9029606c41b791850be607c20d8c5130362149c3d841b1829603241dc84a90a5e1b9428984f5036214d40fa8c73261107d6289827103e203dc2f4929e83e30d5c1389228836314bc1ab85130fc61fb47f4882f0f2241d47ed91df111e348c094860115ea16cc0d8874903aa07c40fa8321177a4ada254c0c909fe144c27a853509522d3a2d9c82f17ce1a0c8ef86011fd24b040949263014216ca0afc62302be) (ReplayFast.packedGroup 6 0x1c74864878120821f8c3f28297026e04cc7f68311113e495c3bc866d04a636723f0cfe3066e0c541a492bc8fb31b1c80947ad8e1e06ea3c5cacb082e2b52387c04b0f16067a0b4c5131fd24afc7ed81bb0d021a2c098870e81d30684049819f005a03a20b1c16902c63aca387c02d00091b3e27b90c88a572b7c34b802b15d61a2455b44e18ac24b4a231c68915e90b663658b1c80df1d7403741b381ee25e2037c06f03661e4c16c8b6886732d8424e8b4e85b32b8c34b82cf005509ee8388b1e83d30a744bc41b380de0e2c3c9897882db0e2c13a406f80de2aa43ae81b2811f02e429587990f660cbc09f814303aa0b64047816c836701bc0d981e900de09ec05c8ae30f6604fc0a1822113aa07544d789cd138e1c3c4e1427b83d213e4110809103421cb43c481a884431e6419c87b30fc246843d641e98eba01bc1c5896283671b3c58e40b18e5a3fb4400406f80de02c456f8ab709c21d7457540b180e203140589015028a06cc03e810f092a2bac4e0818305f61f62037c75d00dd0696146929c814f13e411083fd1cc101be1ba852f066a029c0d2900723b2027404d806e836702c408780b1028a01f40c241a586aa06a43c3882f034a06cc0df89f483671fc45c841a5817214ac41f817f8c02069420840a7814e06cc300807102fd06ce07b835503521e1c417883f0a5a2622053c0a701ee14b449840a7817214ac27c819106aa06cc14682410fe206a47f787870f121d6c39681a1005a024c40580a70c02104406280f713060fb44c487c303d2143c2318782814f09e413d81cb014d202e0c880d70e41200698c92568ff741c458647cd8d9e0a7449b47438d122f743e687428e1f0a441818746857313e4837425186ae35d20cbc19306ba31bc39c872d0eca09442fc40df832e1a741b890770e1e400406f879484cb141404c826520e2208441587210e020ae23fcc2a106b64b945b847f58c3a195a132c5f30132099483846bf8db6187435f836f22560ccc8c490490505137e03e817b09bd09869518260859b304433780f505991f3e3ab882920191ee615081e518de04dc86247b786ae141448847b18a0630523d7c061081d09f61a7834681bf09f406f450387b60f9c1f48d2485bf0b7c5d044ab82b2140a088c0bb02220a12053c04d0956029a2b1c5af081d140e87d85628383140c96f4117896e061a058d21b01fe02f2037c11709aa134c0e181c1066e02c405e806f01c51eb603e81168737187c1cd47a7815a4882263c0a50146131a3cdc297051a29da3c6cbe7106a1dd41a244a197561a5c8ca802a85bf12845bb40e981d20b7a15dc2fd05761e323a3c3591fe90ca605d83288443140c110473d847e0a0a398c22923f91ca603c80228e2704a493a4619839a073c390456f8d1225b2267c7b30172211c1b4c66923324592155c61b207a19a42a28657016a416206dc5f306d241c2036c5090a421e643d980b9065e0aac7ef809d0136036c0368d8d19f910fe941907086d331dc41442f18c0e4ba20f6c28f051a25da0d7c0a101a1016e05a920c801b261c02d899b05e207b40d7800d038a25320d7c05b13360bc40d781ed930e1b7c8be856f03da45cc1c68369129907b621f856f0dbe07b48be83130dbe133a0f6c50903da150449f851b09c2251a2b7c43f001b15bc89c83650a32003405081bb0c321ce2006c0cf0f420344538800d010515be8be86df062644e426744ff84821f9a21fd17d09fe10fc38989a322fa0c4c8e485070fa204843948963032215bc6e080f512ae25a4120835b0fcd1ca6494892b125a19ec120835b054230fc84491b88e2700740f6894e89ff45cc881895d12aa25bc14584fe887f45f418987130e524a5c21f4729a52e24e2389c01d1345133e82d84ce8beb21c464e44cf8bfe048449b89630ade370407a898e895b195432b8e0d0a8910fe0c9895d12ca09041b087e687ff19bc21f43418b5a38242eb42f7860625b20b5c3590e561cb417b923c80b7266c178816b130e016c4bc4277a0a2417c32c405ba12e016c13b86cd0ce6249c2e4892c84ef233449c85031806026439887350f5e20b48ba88cd0a3a187c05d91b50caa103c14283ed0bd201a41ff904f0681016e84b85090a0217cc0d783590d9a41c47308821105a0a5c7f4882f0f220df402d810304e1016e0598c4901a224ec02d888e835f23344d14103869a31ac08181d5035d05ae4c382f1133605ac4ad89790a5a098e36689a282d7261c00e85f4812f064c26785f3051a09041aa87391fd21cf43aa8fed0eca1e1c13b826304c246e4153816b014a028c04b8583095a0c0c3a381e08beb256c4bc85f302c224da2e4c6cd151d14b62808728899f0d5417e82a10b9205aa17cc28d05fa0a8417c42f19336261c17885fb099e267c2fd86c70dba14b44d181ed0bda41c4410882f129a39e431c91de8a5b14b43399071104220bc389892923c217d2389c367212e249c95a892c899f267c26785ed261d17d63c9892689ff079492e8e5a85e30bc44bc86d3133d0bc62fa89790e2626644c284ff105a1e4417888b312b11c4e38989868f17035426e4729851a0d543cd471392f2267c636882d0f220bc4389895b212e24fc1a98e868e2720b43c893248beb267c2fa85fb0bde1b8c76545f58bea25ec36989a08beb1b2436689768a5b19cc49c44ff9332)) (q (ReplayFast.packedGroup 6 0x77c08d80d882d3077c06c85a5039e05a491781cc82d316540b441cf8a2613dc29a87e51fda2efc5b341cd8a2614d486485e1095105a6864829b1759057e3968c0314a903e627c835702d2073417640a989f20d5c289829b1d0e3fbc3c387891fd21cb47ed81bb0342012c06a8095012603e405487110e31041e28985350fc63fa482092c106ba2cda06cc1c502be26b40af80d909ee071408381cf0ce60b8c3f283aa85c71cb47f681a10d52096c3e18a6e839f077c8eb815f038a2912083c51703be071406c815f23ae14bc3748aa3020e04ce27b81330a69057e06c84f703be057c8eb89e10a2614d43f28fed0d521f8c7f4819306ae43243c08fdb04a61c8417189d682bf03640ef91d709ee144c29a87e50e5a3fb435493192192300c5ab40d9838a03644d681c50c1e036606c86a0824f282c07dc41b13e503660e784f70ce603642d28b5109a2057c59a40d98ce6144c0c98495056a077c0ac84970946049c83185a516ae0d5c0a58fdb06fe0df40dd804b052e0bec06c8d9901f5073e28b869081d3144c831812703260d5c0a58fdb06fe0df40dd804b01b20284415912d0e0208fc39081cf05c603a206ccfff22ee19b412980d88d2319cc2d2931b0f6e2e3a0a1d1d7028518564d6860f8ce629522ddd2c1000a498a2d2d1d703bd13260e281df23ae291220ac66b05b50eae5568a5685e304dc3e542d383fe40140fac4971fce2cd20e3d031082a44520a1c52f0a2e22ca09fc1c7028604fc05b836d00fa02040fa42d1893a125c5b941fd85a60b42019c0d5075640d401941eda0e227420efc2b50006077c28b816d03da03dc4c3867318e624da0f6c1df056a000c28b81df01ee0ad4001826903da18b4062930309ee253450981930a6a268c3f283651fda32440fe859f003e1a9c97f85eb0afa13220efc0f70e1213dc0f682f103be1f947f687e31fd21694637907112cd1696838894485e303dc062898308360bc20efc50f018a077a111c223132d15be3688a0a89bb1b445a244158b76123a1f2d15f01a109be96887e4844f0f9474b422388c21a5c015856f134507d630a929083db0ad40e28003800603dc0f68275252e1c220efc1df0a6907b6037802d01ee07b44a6896d1fce268a0f6c003252e03dc01684610f1601bc27b894d06c225b409b904103bf203c20d898683672efc52d41338fca3fb45df8a6c800706cc36a80028193186c2074003836603dc016878b00de253400180c9134613dc2d2816b18e61aa43e6898707fa0682064c35508c24c0c27b8d1d1345000e037878b005a032407b81b306aa04cc63989370006261a099c94d08c24c0c14686ce819300b4287878b00de03240ef81ed03ea088c1aa837f0f0e1e243c78fe90e5a3fb43e2871d044e327c0dc80a5026609bc42684dd1269089e113894a844707d4497867312e5077e37684f70446077a064c0f7019207d634886d112ed03260f680c906c210543078c7303e9025e04b8c6e8c1f125c36741f583ea263220ac977083625ca064c0c91282252c137c35503e9032606481df18e6165a0efc77903be1f943f68fed0f2241cc5df8a42819329b436b8a44805b0324016826f20261b1c3f08429140509be06480f7132d0326016860f0f1601bc389826f01920c5480986c701fe090420a867320e2208417689d6882b19cc3bf426f84de032418a80c901fe10523d6cfed0679183e062802d0fb200b406283150c1e0d24389929b01fe3f8c19b84f713e62e445f2833c8e2700b406290e30a5e1c4a07fc0ff0216476404d809d03aa15e403c81828d971b2c5a447738d962e7a394c07d0e511c4e37090128ceb00440c5426fa52e15c2053c6d50a260d540d4814b0f12418c7f4872d0f5a3f6a016c78b0cea06fc0164003814e000c137402d805a2d8233acb85005b1dcc36a87730f1614b4016437b882e2dea016c7130ee600b4062881109621e2c1b0851306f63fa40dd8fdb014204a433a82af172119d608984b1084a149433a48118f1613dc3aa876396fe128c5b74755851a432233ad0f50c361a3c33480e10cea11623a6c763093d1c4e03785270c1f01bc52a460784820a2c8e144d1973e128c5bd437b8f0e06a2178c29d13290a5663a8fda81b303643904227a01a249a0aec6070c9103ee410882b1fd21c040dc87132015028e2f782f0805b1bb40164053a502183a016c05317461e2c037822701f6014c5b083610a260a541bf87870f123fa4396875503763f6c05180a5140613e40ae8fef03420354016906301f21c6426881c91795014e3c580fb00de089c3a6805310221254505881306f6105c5c7437b86c203145b680a706f60a447f48a911fb60204094922c90272e742518b789023144c50584f9242e14d405087e50e5a4c9c0d0405386c2144c14a805309f205747f7837f083610743c387891fd21cb40dd8fdb0342028c05280d5005a418c07c871911b21342029c29506c2014c4f9440d815e103207dc06f01f61e2a405c9ad0fe22952400c29d132d089e07d852f044e1ba45b085fb1d9617bc0df8b82844f144c11380c501fe042c8ec811b09ee027404d81d5092a15e403c853503061fb417d87912461089e29786e9018a03fc08591d9013a026c0ea857900f2060c67c83171512176474082271d8503ee07d8779851a0a3c521431186ae144c0c984f7092e) (ReplayFast.packedGroup 6 0x28da07cc13300de0c9c33140cd83522892065c0cb012e033415c8735105a067a074cfe9105e121496040cd93c2032e09f80cd019603a4052d2e10ce62dfa004c0f909f20d5c289819303520a340b587871fde06847f4882f0c3203cc07380931fb606ec3598469014a002489e40f983260be43a580f90f0d03a6065809701d219cc58240e9812e0624251849701d213e457e8c0301321cb41c9833d15e103a604b80e90f161fc458640e982b2025c58e84f901d1062627c83570a26073a065c0cb13f904ee17e82f08197032c09d8fa9035104ee09d8fe90f0e48c40e680ca827713dc289813b0fc614d425189e6827727043b88fdb0a260d5c0dd80cb09ee18b40ac81890a6a1c74251804b13d218744eb82a105fa14a4179404b905e012c0c986b50d66167c0d2872102760bb41528722834b090c122869a83131f943f68fed0f221d2c0f6413b83260bb439082a3027503360d2813f024e0b4c5ce84f7024e0b0c1ab851325ae03d43968fef0fca0a3429a84a315920d5c09384f7058603d47f7829725ae1cb43c4874b0fca1cac7f48fdb02521c7491882fb05c62eb4314836f0f4e2a9404080cd24d20622171c33d16750b4e1618357064e0a6c7f7841d01ea2daa161c09716360c9c20e8afc84f728a45138327134906960378097092a13dc0d2827b148a144c29a87e50e5a0ae66018fdd16a203d457b427b93c2069627b8495027e144c29a87e50fda3fb43c881a50e96154c0f64221835227020d2c49509ee144c29a87e51fda0d5c0d281cf857214d43f28fed0e5a0e5a0d2c09720e2271209fc06f027e04cc9708673149d051620b89a6827f025c5138673134904ce03789ac81b30a8417e90b48197025c4e5406f8eba01ba05bc355044101be05b81c5019604cc09f814500de1e4c06c4145816e2cc209fc793164d04ce06581c5016e04fc59840d9832217140a28aaa819704cc05bc0d915c60b0c06581c500de073c05b8191170e069457041cf93da26f43c981cf13b509961208ad4828b0904132413f95c61fc4295413381b20b0c4eb40b78b662b8c04b80b71629032e065813306be2f74419813f0322071403782a10eca1e4c1208ac2827f032c06c82c30a8d04ce1cc80cb81961a245ee88350eea071403785650fbd032e1a9809701962e440998b1c819703641618a0c816f13e40c8835f05fa051417c868117ee024456780b7027e032a110c28d0571073e17e82be833f41c42cd40d9811e036208bcf430e3903663ae819f038a03643c98ae3022d0516288921906a20cdc0a2921b09f21a2c3bb80e5092a47a41108184822f06440378117172e2ccc56c82f916b1045e0c881cf022e2d7a0e7c1cf04f62ac43f88b2c84f72f747f0874a833f071403780d913fe274c0cf8ae313ed067e5ee883b0f221d2c0cf41cf966e2e041a9813385fa2fda06cc4f3038a01bc09992d70e561cb441787890fca036438e806f09e6073c90c8351028a486c037874b06fa0ef417d851123562ab434184950e2e062c110c07d0179073e3a581a9156504ce3c981c515c604cc50141cd85fa275a0d2c24106b6099208bc1c515762c8408b9278833f1e4c4ec414b851a0bf43a340d98f26025c06c814b038a1e64571835116a62af41f98b22829701bc9198af881b30644287849708462da406c80f50f6604a43a18b1f21761cac39787830f820fd2099c0d901721e643d98351025228340998753044202443a189bb139e27544d881d7034904ce41787c9107e13b4300897c822f0d8c59040d9838a01ba053c50d0ca9025e04b8117014e0ad406c806f0c29029e09984f7014d04ce04b81178ffe077a053c2b501b2045c3c583610326077c0ac8169035206fc3c38619014e27ca08bc1df062a0d2450a8097856a0364016850f08c201bc3c58097200a165c29a87ed0f22045c0d48a44822f0ad406c806f005a143c04b859708c2401429a87e3105e077c31290e314dd025e15a80d9005a11843c5811709ee04cc24b930b12022dfc04b8b348267045c15a80d90f160d84016850f0a6a41043f287ed026e3fb43c881a904f5045e15a80d9005a0b4415a81df09ee03643c58361026600b4230852f208204a409b81170216275a099c2b501b200b4230806f0f16052c80288970fda1e440d48a45056a077c06c802d08c201bc0a59005112e1f8c417850f0c4a404c53786db0265052e15a80d9005a0b4415a80d90f160d8427c802d08c2077c297889720821f943f68129026e1cb43c8819f035203945928117862a045a06cc14b03be03640e287ff135a052c0e2860e829707340a581cf03be03643ff89b9052e1ea44f941cd839e052c0ef80d90ffe073450189d705a631ba0e6c1df0ffe12c40e681291fb60b4e39c8fed0aed052e0e782b503be0364218815902950736040922c829707340a541cf83be03643ff91d702d327843398b56829713dc1ab8513029605a433f41cd83be044c39687350f1220b4918889f05f610520b4cfe9032606ec30c870e828712744f340d981b2077c80384d309ae46d40b483750286071429786e9039e3a040e684a8839f1e247f690710cc507361a98e8714d905a60a184c8805f06340c18495005d050e0ef80d902864824803414383be050c06c81c503be05a42688365039a1694985900709e20b4c34b802b122215720e6c169092a))) (q (q (ReplayFast.packedGroup 6 0x12540378097162203cc3b184d104aa13d452e836503262cd483885f3054220849748fe90e42180411f824115ba0d9c80d90ed050602840598395038d01d60038497094613cc0178005003e0fdc037809709a2293458180cd04a9007e0028007003e125404b8075063202a604084cd13aa025633a818c80eb2dcc58884951536075c1ed83e9169a39247718ce0805f001c409841b0ec5007e00f800709464b844f3401f800e025c58884a31605001e0038005252e025c00280070bfe0dac00f93230bf600bc04a8b8f173a2a942f98074812b17bc20d8a9716fe01d60eb866f1e41007e002806f00ea0c64040802f09ee025405489fd166a03e41ae801e81533044415870125ae049a04aca6d083a0252017c4f700de025c0174075812e01bc05b84f70152144c06584f700e902a627b8a6d135a20240548a5d142e17bc07a88270cde0a643b582cb04c102de27b802f816e28aa00fc0e5005d001e002800701d2045c0838193069604c41b2801f16622dfc1508c1110421c84132901b0d89007e2f9801e82630dec5c84117812e2c3420b8b02820f01bc2938a5481f3144c137853481d304fc28980f90102001418c84f701d2045c29a92e1020e1f94094872d25f6060a08bc13f01d203e427b89d5014219ec35388270ed620847f4819313ae045c4328a0d06ba0a843438685178a1c8409a813105d2090c12281dd058d03a6074813f81f201bc04b8a2b00de26b452e8c1110561c040fb84cc822f19ec50688250d4d03e6002806f022e03e427b813f0a26064c03a853525c21f9459a8add06c62e7a09fc3670a2601d429a92e10fc62cd495a8b9e80eb19ec4eb89b900ea408c35340f980de045c074c097139603a45864007800a01bc04b852f000e10b42fd86e120a603e42898143028a04fc552414583ae3c8c099c5f30265050e29786e10bf6025c2198eca81f314bc37080f914aa17cc4c98a16827f2efc20d8821153229d44178ac6800f025c29786e1027e050c2ff8ed5000e19ea0a1c4f7016d04fe002852f0dc2414c0378117812e26b45158a1703ae3b641668a5c81f328a420d8a2681d3144c27a838081cf025c58640cb8a6a4b843f284b9173902de2898b1b0df62efa04ac925134d001e28984f70a6a1f94396867d25ae02545ce4005800e001405b80cb021a1d8404e85d30671032e05b8007263502de003806f09ee02dc29d860a816f001c5ab407583ae02da003c0e7000a001c289835720e203a44108fe90376028406880cf00f208e2003c00501ce032c230806f02b2025c5159071037e20b43c882110e96045c07c85ff142e0204519857f082e37fc67a80750e16001a08bc141028e284450c81d5065103e608684b1084a06b43b08187030a0cc404d807909bd039e065800501aa025c27b8b0d16fe19bc0e88b3081ab04346268761007e174a065c00500de032c08680e701aa298c28980e881ab039c065800501aa143c08680e986ae41c408b882b092a0ed206ac005019604343b0809101ce01bc06a80e881cf2e14287806f012e2954586813b1661035600280cb01ce0dbc0d68333240a1a9407340cb81aa13dc06582550a26432407c829701022a72065c4f701aa056406582d10a7503ce24e8b728197032c5bf40d580de298c04b806f200a165c28780d481d3036c51240e780de0014079810d035a1d84197833301ce0d5c09f8b8501d217cc08b8495003d04fe0378005021a1d840d6832f0666039c50984f706ae043409f9071022e20ac24a9242827f10ec5c841338bde2e3a073c09101ce14bc37285fb1d9617cc52a4117a0e217cc41092291fd20bec14a40f3812e14bc07986e50bfe152476a40f3812e01bc079852f0dca045c0fa81fe822f14bc25b8eba81f30d5c2979041176e04a417d84b7031503ce5098597200a035606a853481d306fc3d48ae1052e02ec4ea8a9e8013002483840e794aa036c9028a2481ab1f947f69071113e163451340cd8f5a3042065c117062102de17f82c6816319bc608908d088102a604b8bbf0d4e06cc3378a28800b00140b4401586ca0d845624005802a0014058851301420d5c0dd87391fd21e1c1ab80a906fd02c60378015000a02ec066815f0f1102a627c80b0802b0014099851301420d5c0dd8fe90f0e02ec1104005800a05a2004c5f3104203a400f4005800a032c00a800901aa02a43398ad50c3619a451784f90a2602dc0d484950c4e1e22054c01513e614b44e04009802a032c06a800901ce1fc457584f518061cac3968fe9105e1f9419e8fdb0dce02a456f40e789ea270414681a921921e1c0a18417092a283415789e48013025c4f984f915aa1d5458680091721035600a806f01aa05143f8841714390356037813e802b00141cd861f0f42103c00a83f10b7a179a054ca7908d23ce45bd4005800a2d9c0028732812b144c27c85350e7e1f8c7f492c10fca1cb427c8fdd0342025406a8fe903260d9430c85ba800b03e400280a914160d5c07380f30fe22e3a079cad317ee0bf455a40a981f60c9c20e8b6e800b03e400280a901ce2d141ab82fd17ee2e3a073c0971616105c58040a99416001607c80cb01f610c427c826906ae144c0c9815901520a6c9928fef0f0e1e2407980e71fd21cb47ed81bb03424bfc002413f9016287a07cc06f012e09ec09980f914a6300c39687890e96) (ReplayFast.packedGroup 6 0x27ba0fbc003139107d600189b683db000c54a41e980062b420efc003137d07760018abe83a3000c50241cf80062e620e6c003167d06fe0018ba88377000c5c641b980062b9a0dbc6cd141906d637190eb0dc106ce28f8543042a15020d1c6d31415052e1ac86cd0b4104fe28d87b30172199c2a041398cae19541f7860c8033148426780188187030c11a8286825345545f1412786de1fa206fc05d078903660018a06814b01a404cc40308f502162848c6a80eb001401ac0030012281c5d0834f006a01d45d4875d0f6e29a203ac003174200d403a8a69262a037c57291bb0d8e0afc5c5407580062e8401a8b171716000c1ab81910be6300c3f381610e5608fc572912d1fd21f5201ac00317560cd45c58003087e2d02004c0350eba00245318a03162a064c1ab87b71746233456f84ff170900263ae851f001201d404280a514da141436985ef201a2954415870110521d5c14d809904ce068c15e8a34814b1edc0d940858a3e18b446691970aa21c6c24a8191027e13fc0938b7e80eb28ac03a87b7163501d64668aa908262c32004c51f1396002450580751382425c4d68357039a1f1c2a8867a80eb17bc3698355051a090415d89d68013147c8cb8551092a27cc4fe800913cd00d603a8a03006a10a203ac075212e0214052819101b22c745758b49173e090417e82a123ba06d206cc075212e029404281390a42036436384cf0a8103663d9812901b22cc48ea8b348273441c57a843f1619029650689cb13ae2704366814a80eb01d40db914f014a1b1c2a18495024e04e20dbd1070ce62c3203aca0d135a1b3403a8a0b0dc60a6c2f785fb1efd01d64e58075022e270203ac1930d9a0d6414682410a3a15444fe8fd918220c24410882913721c843ab8075099906d63b491ea836715445ce866f25c2241c363876c827f2ba456e91970cde04fa0d8c0030bfe08a48dd8e8e834b14941b7888b05060924109419f8f62140c11383df1f49065e0018b76831340ec3d79046830f000c398416d8dc646fa004c42309fa00220b5c16b0da61b345d6416b96ce1b245b44169800612820afc0031541051e0018b40828b000c534414380062c5a09cc6cd173d04d600192c4826317cc5aa410780062b92062c0031735025e00181388097000c5d5400596ca000e0018004805b47744104009874a1362001c6c70006041c01680970286025c0d8810700121b1c1b5903920a6025c02587090ade149426e92250d820a84180872b0d061dc41a2857311e21e54382812905e9025e09886c7020e025c829816c812f002408380030d8e00b409882d8805b472c016400980124a240834009856a0c7c083800905f61b1c0d886ff09ba0dac15090390ade075c02582c5012e1c0a025c0030841002600480c5001204c417d86cb009611d4150871f03ae0b143b98097896214cc726404b820e1b1c38f927b0e761c9a004c0030262115a001c009036232fc02581350006002404b87090ade1c140a184f91d1a0e220a1c6d1163504ee145813a826b1b4400481b10012012c3c98ae90d8e0dac8f3905300122c6c37f8573026a137209dc1d704820d6c15082ff238e1a8c3be413585fe04d2025c6ed0013012c04b810702760d9c363800908ea09d43659053202643f438f82d90666075c15087b50ae2065c7224009812e041c09d84610d8e1fd491a832d0d0616b434c865f0286054449b894d0012143c4b682a106ba04dc6618eb3032e0b047114143a0a61afa09dc6c7020e050c025813a8287404c001413b820e1fac09886c7020e0e3c17d905308c20b64365871f027615c409a852a827f1254483413b8f26041a09ac3610f7104c694b810681d303a45b4412788460ffa083c49f082e04c204bc09703621b1c4a186ed012f041c363852f024e0cd44188097071e15c413a831506321b2c40f82d90e3e04dc3b981d7092e04d40bc8dea826b383c8e28175004d04c636a8b4e824f1b541fb874c820f1b1c5518106822f0e6c05d861f12c1041e363927b0c4501d6048825e8013077c4b1400580ea00144c3800500ea1e140049297022d00260028127000a01d408389870012268a08bc005022e07a2093c0c51001045e00280c500ea265c00281df00ea258c0838513027601d4002896c820f0014083800500ea03143ae8222820f01d44a640fb8b8a2b141ad8b2681f315e424640b189fa02c2051c6c9014503de1ab837881e7145423840e988c20b3a073c6d1072103361ad860681974b8c25540b784ba49aa00ac3570029000e15a8002805b0ad4016409782b20e2a03ac1590539012e0ac80f68063148c2ce400780620872002c1070a26001400384f900960c6404084cd016e2752025c007009619cc5b7404b820e001c27c800500ea144c33980cb0e721f9453c8097252e18b40ac86c51662064c1ae82a1037606e405080cf0122068439587210482012c57540cb8e5a3fb40d088e50d51025e003867301cd001e0028007103e279c0028007103e06d203ac005020e144c04b8319010201d427c80d301a202de04880a103421cac3968fe90fca06dc29a81292345025e04b80750ce62e3a04bc0970836107457e84a5152501d60028007103e282c0028007103e03ea037d249149900be0178d6104b6357a017cf131ada3dc200fc1410565001e03a8005005e007c1fb834b000e)) (q (ReplayFast.packedGroup 6 0x1b6124822900da096c89c89cb0452092403686df162209a44b1406d8452179412481a10a42091c047824300da272a0d0c5e5049218440d089cb0ff620b43c8826b03522aa2135c2290492007458e850904d6258c8ad811684d729cc57a42698242371212dc22904b61b7c124425b8452096c58e808f0c222c442a18b0d0966152458183a5083208ec8be827702f21a5c57a8463026e38c212dd29704932c6c58184191619023e3c98249011e272a124c19d05a61792121cb1104861792123c35906aa2c749008aa8834317941ab8b1104520684121c96304e222420d0c19d09fa002428d84b307ea465c58e8b0d0a3230141b8872b23ca068211dcb1b0cde2e72055d315015508560268ff7037100860108168815b08548a78367015a0ccc3fe8386842b08540564211846217620b2c07905c502b6283914b015a43ac0b2801b0421059686980ad06ce091436f823b0f2e090c84b8151001a17ec1238165074210cc1808b450bda2cc2123cc4900fe0ee40118281019e022c034909e83a32eb488b8b44823b074455240ada2d2141c1b3803d048e201c04f801b015a4a443cb914b0239091e1b380b314e20a04639834b262e06b48e74245871e0d9c1c6824506660c6411d424586ce0d441b3838d06660e3c121c0bb0b32443211dc36701760f92112c38b08e62cba10fc121089641fa10dc5590d250856123821181761e820ffcfed03eb41c414141e9953619bc53f41e798da30445bf41df89c2439a0e8c1d71635073e2f98b8e839b07340e78ef3044a3c5a0e7c21f042e3dd20e6cf531f2a086c78141cb83ea19cc0f641c18b5e484a0ddd05f0a6106e62d19152829703b407889fc822b2c6c076811482930c4c16a40eb8a0e381a06bcb4f0d9a2dea049c5c3046d00062d38000808f173402340778a8a433a038c0ef049100860a4802100ee1e4c002807115c6096c04986c70fae1b3437c804a812700341b181fe80ef1e4c002841b0f3a0b8415240218f26001405c807115c6003401082e1054a01dc1228275060a107203bc07101721e4c0028ae3001a0084170833515c600343c98005017201c401082e1054a07040a480d88043106c58d81cd0fae1e742b581c1039e00840e840718eba2b8c006879306121e4c00282a500e2106c03b87d703a20ae47fe407780ee1e4c00282a500e2024c36281b903be07a436682cb14d5024e05c80cf00ee1e4c002807101720244049836d240a187c910833f0666132c11d870c812706e40a581de80ef09a40388793000a0a9415a8ae300ee06ec120826b001a1b34134879303521e1c3c4882f0e421cb47f686b1042a072c80585f922ee3ffc06b80eb0afa197404986f50bd61312049c2eb0c12024c0f341bb854a0844121826f060a0a345fd81ba84d71e4c00286cd00e202e40d487891fda14fc35482b90d9a06a43c3875b04d20a9413c8601242a1d14372826a84f30a3413c40778f26064403b8215842a07fa20ec6cd03d707ac1be431181e20c4220dc7930c5a071420bc2cf05724a9a20ace411a82056c6f343ff861e2d9a1fac4d51c090ece86983b287e711942338e3e876b37ec1da8cf0877b308c19343b582b636f21d5cdf902b636ea1cccdfd02b636fa1cbc3971caa160472443978b0a160c74f43958a3211121c4c38915110c1e187830716490e4e7c683fb1ac90e4623d842e871711cc0958a5087130c3c1828a82870317640cf437f89ae362a1bdc4d71a990de62ef915a86e320844158fe90e02325490781a0863b12d48e8412fa3e60032079c1bf01e6282c53688db141e1ce47f69071171d045658d80f113f503ce0df80f3168a282c097830502b21d7484b837508c21a5c5748b9d175a31cc3448b1b063a326c3fc40f3837e03cc24d8b450f3a148484b8bad14162ba41b88509250a040c12084fd022a2c6a079c49b0846282c0df8b4511b603ca1b1c50525bd0d6e2f7880c859f0a3c14d81dc82833dfc31d8f7a81d30b3c0748b6280331d740cb87930c5a1b8c0a0801886a34b1c5334141827e150a080c141020247a21a7c1d702850d1653685ed14a90cf653d8a8525c226ca19cc5f313e104b6096812f146d0ca61808b44864f2fac5d7815b17fd0c4618082a10cde44120b2ce8b19e205946de430982b20a7210ac1df0a5a085217fc58b0b1e196217ec2830ce6036217cc005028e041c8a4815e85eb30cc385911e858f1f5c37482c685e743c48cc8a2e855b097c156814685e34a0487342ed8c7e18e43228fc885cf194c8588658858f17641638ec285c705d426f42df800646720fdc079010207ea03bc2150d9a0842000c2e70cb6171c346800110321d4403b42d9842e3922103ce5b19ca081c72242d395c600d2001c00314410b4600189f8859b000c16f42cb80061e6a006c003001908a60018228858f000c91f42c580062522161c003106d0b0600189aa8577000c97342b980062e22152c00322390a8e00191ba853b000c851429780063ba214ac0032231013e001804e850f000c59c428380062e2a13dc003172509d60018af284df000c5a1426780062962132c003131509860018b5a84bf000c5d0425d8006290212dc00316110956001895e8493000c587424580062c62121c0031339089e00189328447000c4cd4221800629da10ec003150d085600189dc8423000c50441ff8006) (ReplayFast.packedGroup 6 0xefc54e41b98af61a5a071c5d90aba2a7414c8e76817b00d4044818123d900d60dc81810112038c3dd919702f6060401a80bd011205d452e81c305e24ab494082b3061a037a037c06f142d070e21a843881c700d4071808902ea060417d85430d8e14f43ca89ad148a28e41a283531ff900d601a81b9811214742a883a8806b06e401a85d883730d3c01a80e3011205d40c082b300ba01a487491990a3a0da40e181b90aa20d1c19e43698d8e21e40b542b385663a9c75883591d310d3e0bd80890302059401a85d903aa05ec044818102ca0b1e1cc82051d2d075675883071d31059601d8242806b02240ba818120fa135426b8165006a01e439481c703a900d6044818102ea41f426a8165006a038c2a186d90d8e147483e84d50e5202bc067809113c217e43958c0516d100d6071808902ea060417d83570a3a41f426a84f10a86059436386d9006a1ca4057837d019e1e1c0488c050d02283201ac0890302038c0ba81c300690ace1598387074a3a52159cea506c63a5a0efc03b03be0eba104c20906e20d547d542099f720c1c7cf41df8a0e494a0eac51d0819071e8cc80af1dd5070e03c907d07ea4c0439480af06d10596980831a81c702240bd85091fbe0cc4785818101360fd40b240bd811205d40c0817b0a42070c19b8e1700fa02f41fa80e281af07543b040898302057c16383150112035c2ff8229069e097c062838b1e29035e044815f030205ec06b845b03be082477181c6841305ec0c0845b00f201f478241df82f6060422d807d1df649ca0e3c209040a0dc47b48f3f04063c3206bc15f058e0c54270927303be4212044c0d70e5243bc06b87290336060403c8175038e0b1c18a807d02be05ec04482b3068e0f241e3848f079616bc21290e704520c1c75b43c98302057c163831500f205d40e3817b00fa035c394819b01120acc1a383c70302057c163831500f205d40e3817b00fa035c394819b01120acc1a3848f079616bc21290e704523c247b282031e790f1e2ec85cb252e176a1a3c209040a0c1c1e342b3883e3bfc1d88591084a11642ac85550bbe0acc34a836b068e4a5c1c2809681af0b1c0ba817b23d210ac1988337071a0f242ec86db01ae0f2e2918acc879305d40c08079038e42140af43c79e763d7c1018f06858f0f1c36282c6878f00140af806b020e051c1658cc880330f8c00c43bf8b8200621d2c3e100310e861ef801887330f7400c439587d200621c5c49900310e261eb8018870f0f5400c438187a600621bcc3d100310dc61e7801886db0f3400c4363879600621acc3c900310d561e3801886030fac00c420587ce0062004c37500110466180811880030814000430d89660de20d2c61d034901562d4805482930d240a441ef82b20c320dcc3750069013602681b881f730ec07d405580aa0efc0f7434b8db221e219fc6cd17210cae1878a9686331b34575430787b600620f8ca7d2019073e2538018825306fc1ae8b67060a073c36381f114160c1c872812920b62e72183cb67060e32fc0e741f196ce073c36391bf037d073e92c81f10f12130c7f681cf0d510c1e5b3816b14e62eb2073c0e7037d0c061f98e3708d63f1208cce331f6e11a47df40a391b646fc8e686970f2605640a8812b21d61b7c2fd83190656046418383010d1215340518ade860f1b7c8e68797060d0cae5c7843f17450c662fd869706321e342198ec886331a2488b8b85162a15ac1ca8b95015a2b7a183c5fb0d2e0c1c3448a9d170a0a642f88e20860f17ec180c5ef1d910bde3e78bca85e7065c204865685db16bc175c09907890b8e03f807b00450b861cc8cf281df03bc4f142d58c7e18e47cc42d38b7a16c40cb4095812a034a0cfc19f00310b461c08018856b106400c42a58c82191c7a840ef81de2d7a140c3ff154909d608f8b8f04ea39e43228ebc84eb18ec13a404585da011473c427985e6038a13ace991cee18fc1fc8b8e809f3a247428d7b009e39ba137c40701a109ae6c485630ba109a603c90a684b7163c84540e78c5a1f5c31686c7012e1b1c073836b258d05be1ab816e84ab2e7c3378b1c844f4444076872483ef07dc18382f712f107de1c48952800f196c00341f3859a088a0d0c39307f2358a0cbc3d9003105861d2801881af176c2e5401981ae29340b08b7b00322d3c0fb8b6e81af05845bd8019169e035c0cb9097159614b45b7401982c22dec0cb81f3003229340d086c7044e2b2c1b380ad16e62cac2f784fd256a4aa2113c1a10d8e07cc00c8a4d02c22dec8f088331fda41c45b741a183e609145658019149a05845bd8197237e06844f341f3832e05845bd8b790dbe150c3c98a4d0a322cac0f984b3209e46c44bf8b730a1211b44f341618eba089c0b08b4e844f096c0cb91cd13ce089c12a416196de17cc2808a4d032e0d5c4888b79119a0074565816113cd096e5b78a4d032e1b6436e8b79169e0a6c1ab854a84ab4a5c5bc422796de0cac5518aca83ef1724595407180e2089c12a80f504c901c6168807103ed035e1ba86ad01ad09263228fcc848f0d6420e42438762424c1d741f38d2e00ac51e8b7a83533d643228f96818707cc06141a18a0a028a047c6c722b901b603686c7045246fc114806d0d8e023c4b1825b0bca00d42598542811f056409089cb00da1a8c5868b1101de36f45819051225d)))) (q (q (q (ReplayFast.packedGroup 6 0xaaa05bc285057e041c0ac80b70982186c0dd811d051a3d7215fc24700090a1612380050a4a47fc36382470362093c06c875d052e07fc13cc2fb01fe0a720ffc37d03fe1e22127c2470a4a001414184130ce61b1c8ff8106848f1fbc0d8d29702860314123822303620c6c26684fd0452093c35585f30505093e0028229104e1dac12782c9028d093e3ae8247044606c418d8251013a026c2bc8eff000a0a5c0408201054617fc1148461023a209c3b58821195234a47b28e2f049e435c17a425181b2050c00280c50c6e051a123c2290bfe091a104c4c108120822123c30902b217da110c3a119d907b6894801d1b1105560f6822102aa0afa11cc1811b29074e06381c18812194c13a416d8ca601140df412382460e641aa8fbc82473ebc1bc8f9c8033094400c83891d29029674f8cf500323ada02dcb250da62d1200ec58b0b0e16242e7801d0082048c0df8b8f02da0c1c1fc83a106aa30dc75480a5046234e46a3853901a2016c17640a5837e0fe41aa8ea902c2029477a88871739029661b83a1060e010469c8d47046614e405280d0834702040ae416d8b0e162c74d8e7104b239220aecce907023a52094c3a119e1028e31f862f0145048e2f7801d0b16161c15a828302461e4c52a805b02520a3c56a80ad0f2e44345bf8b31161a02042b5800c825330dc15a8283008216fc7bf8f610dba0c1c1d0835517223dc468a8f6b0c92057429c822f0c022b54176828482470ad41d78b5681b70da431f862f1ec60e8468b40a39ec60d547b640578346277a00ec5cf0b12161c2c58057261e173c2c485870b16015c07386c7237e028c4cf801d2106416c0908115047637a200ec5cf0b0e162c36380e70b12015c051801d133e29b40948b4481470204134854306d212cc40e40578c7a2e3c1fc86a31d3d00763c9875d02d5005e00b91d123e631cc25e4017803a14248e8902b1036005c05a81d3047212f200bc50900ae18b400e91d1103603440be80a3002e016c02e81230705028e00e850910364744068817d100e12f200ec0570c5a00740b640579746015c00e850901b62d845d3879f14c6028c59e40dba37e1b1c02b81c109f60c3c8b18387153a2e140488c4901b62b7a0e0c01d174e091c5c2412f8812065a02bc997174604bc13c80fd021a15242ff805701361ca40e04279863a14247ef83311e16026c09785490bfe0704063872900f247440bb8278838f0ccc197915e8383034415981b900c610240e083c480af043407e80d3019e015c394817d038e08261598208803b0eac1df85ef003a17ec1d743bfa39a2d821d7c29b1cf10eae00e8ba286c70c041b1905f1f850e2e1c58ce9073233ba1c5c30107150e961d28ce6874f3a0c1fd8d52874b0e84741439387560e0423f8ea687170e8474c43878a12040a1c2cafb02b22a240f7832303ae3c0a1c1c5d905150da66788e9b06da3aa21b2ccf91d460db4757436387420e547d3435f9a3e0e847c641b983723e7c1c08d2883730e840dc41a187260ff40d043398bde0ce2098c5ef02610d66229824307890d4e1808fc6869f3a8c75d801919f10cfe19f8b56868f0e8467c4345860233e219ecea306aa3aba0dbc1b713c10b1e75183991d850ace77f83a901a504de09b8f5d074234420eac2c703a90a2e1458e9905530d54753428b87320de474a421d869a315c37882dc83bb0b2c0ee828b043905fe93191df014205fa153c28d020d0a667f5825e84f7104c14140718bfe01c40908de084cf018c17642658c7e0922131c26312f1098617f911a84a333ac1ac8ce8841f34ac1aa8d3283cf01a411b41df99de0de467541b986aa34c20c8ce09204105ee74f8eab06c63afa01ac317006905d62599026826f0e541838d0e823b03140b08282823316d420483a7078903d633490ce81c7146423640cd819a0a9c15484c6817b0994130826704a209ea047c295000901be0a2825f04a2088a024c1cf16b900262598008806b00d404480bd0bb201bc071808f077e0c540bd818102ea01242ff857b21d6047408c8a0d04aa2e7c07a8de4823b17fc0368ebe823306040ba831502f601242ff90eb20ae1b2408e89ad13fa275c33d819306ca146460882a11f9e04644108383070a4b3427340498a0e3ad421284550091047618a817b21a617fc08e8b3501ea19bc6f2411d82ea1b248698191062a415c17d835f054246dc52e8519023213548ae8383070a139c11f87211042079a08cc6c921a6146c56686830d6620cc7f681e6811f038c0c08175011200d4037857b0a360c540bd90eb05f6056481b8a7f13722a0c36482a1011e46dc08c90f31535046602e8a7f1776077c54b85750bfe07a408c8a9a811f146c8c18e5f011e2a6a071c035011201bc28d80bd0bb20c540bd90eb02ea060417d8b1b14162d1415080e3023a460c72f8b9d011f135404791b6823b2c6c02e8bbb03be2e3c2ba85ff04762e7408cc0f502c2376a071d0eb14162a9418a8b1b0a3643cc24785ff04762e7481880f5041d01be01a80bd0bb20c540448175030205640dc869f00de047408c80e3005504760ac818102ea022401a8315017a06e403780790bb246641e2851d0dee13842a880450476047478d406f8d3e415c17d806f053204dc58d8bad168a150c3638bb0826f0bec1df903714fe2a0c09b8bb10d12190c71242999746) (ReplayFast.packedGroup 6 0xb140a884bf03e638e43188e3a8137000c370838f011d016600180e7037e016404486e11efe18bc7c0408980061aec42f86e880b300840a884bf00b101d600185d880e30d2416e406f8006019604085d880b3124421b8286803f007c02c910d00ca00b6083815f0626000c0738021028a050c0a3828303260904016907080cb443402fc003082e06fa02cc233003e057a025c003087a0e3a00cc01919da3a941b68e96803f081c00f8ce30406338200fc219041a390a001c0030c36007c363808f00960164841815e80b3080400f86c7011e012c0a380032396041c8c687da8097007c01081450576064c0a3808f0006180436381430542017c06c850500e2088c829838f0112057c17d80d101a604ec0eb827f010e041c72290fd01660cc4032805900de19ac02580b704be12c4080845b007e0ee2037c77d04a61bba032c2290bfe240a02fc01f028600840a28193028e023c363927b020e017c829813b02bd017e047801f0d8e0e3c14185010286051c0018223063e017c32c85e900ca034403d880706220312032c27f046e031c72e82290bfe082202fc08f003e1b1c1c782830006192c11880d101a6102413085f306d1000e00f86c70042195c001808f028a051c0c982bb00be088c095806502be01bc0a182a100e2036493d838f020e08c406880a125ca1ce45e2804a80e306ec3af406f8d8e420a032c01f0006017c04786c70cae195410080652396041c41c876704021b1c0478351044601940a38021028a17a4050806f266219ac03880d90a0a1cdc064407198e61122037c14704460194363808f2396041c0f28021028a04ac3108dec80cb080404786c714cd017e001801f0042051415d8193028e023c36386550bd2195c8099053071e050c04480d101a60a8496c809102be04ec0eb81070fa60d9c39e401f803e4a5c025808f00be05a4291818700ca0d247f18315066e03fc06c8be510661ce40bf4065830e017c03280d902d2050c97080c509620abc41081f480cb023c40f82b3045217fc08e8e9e80bf061c11181470506497c99087388007000c03a401f800a000e02f800304021b12001c1350096017c30e80030dd6029c19640038006045c02f4003800601bc00f80d501b1007e02f836f0c3a4ae43478c0b000601bc25884250d8e1e9c34e8375033a072c040806500e20694061823500c2016419d84db003d01c62e7816d0b1e067a032c4b1022646ca02fc1350096041c02f827b01b1017e083828d00de000c903810d0ffe01944ea81ad065e0cc404e809b0a1602a402f918700e1017e001806f06ea05e402f81090046109c19d40a980de000c903810d0ffe019404089d506ea0a8c0d68331013602a405e8d0d0962017c1c0811b103a3d3a032c3750636019417c407184d2035a037c28300de0dd414e8021052e07aa037c375053a04d402580210d8e0514111807101ee01bc3c38fe9028e032430d903d24da469c050868f0b0e0382038c2a70446008436381350096187433280708273196406880d322c20bca09ac3750d5a023a05bc1af0d6d023e372808f026a06fc01082830a0205140478005053a0cd405b837d0f0e1e244178fed0d5217a432a860123be012a09ac283000a0a7419a80b7202e0d0a047c6e5066a023c0df85fb0572001414d8f7e811f04d419a86e502721b14047915703ba3d64044808f066a1b94002856902a9061e010814482731b9409a852302720cd40c380048273187c09c91b4830f02040c382e70cae010c2fe82ff032e0f0c2db41878102061c258834f043b032c3d241878102417c1b2903b043a0c5c083828d030d08760408232826b0cd437281350d2e3e1c10e824b03bb1b140ee424b810235241d0830107023ed47e88fc1048f207400587a4843b04d434b85fb05723b2205bc0b700431d7401040cb8076032a0ffc07f019506ee28c804a836317ec15c8ec683130e541838cfb0406340a0c2c65103a9060e0f686510496011a0b7c5d9003a4082065c03f01a503261ae8c7e803f016425881852366007c13e40bd8306461c39440b785760b0c12e407182a20b1425f82cd1bed000e05b85290c36000c2af84eb1fae02d41e24003817a02dc94b84b700060bec054829c8007000c05e875d016e01c40c4814500ea40f436381ff01920c5c14c8222819306240389297016e186c3298109066e087414181a1019217cc1af40c99dea031c06440bd8eba02dc0c4814500ea40f436382950559000e94b8071031240f43638529111601d405b875d0bd2000c165829503620b7c27884fd200e02f2001c189207a19442f4875d016e4a5c0388109065e0cdc03a85291116000c36380cb01b23ff440682fb24ed032e0a284b7043a11242fe819f177201ac04082dd05f6032c11180e502dd0626038861b016e06241238195069a06ec286816c8377186c294927d08be045c0dd846f09d5091e0c491d303ff1b1c17e41bb849a32ec3d141b181b20a5c14a8ffc831302dc35c85671c1217f48d34075a52e0012038c0b700e20fdc08b80050bfe08a4083828d1cf901c605b807504a21b6c829807080eb02dc03a8071845212ec065807080eb02dc0c482b700e9062694b831a8237186c08b82e710e2062411b408981020222065c0cb044502de05b81b1048e093c06c8279050a0afc3ae8003044607fc08d90070d8e)) (q (ReplayFast.packedGroup 6 0x101c099818e81bb0ef40064013802202bc05a80a901621b1c02084e91776099c07b85550026003c1d88039013e070201cc0e7015206d42418fde802702a4363804109d2099c05a8477080602e405780b100460e4406c800d073a004c06381330769004e06580b104e9004605a80e701521b1c020801109ca13a406e84470722102a008c453017202bc05a80e7015202c43638041002200e493880c702fa008c009840704ea00c6006816f0422124c25e87490062047c11280a31c6a0d547164031971e2c6c19481a08023114c05780b501a6004401e8023013e066408280fd080e12f40cb816f006103c607b83c1080e030621384bc817f407c0dc845d047502c62fd8009817e1944060800901ca414414540098ca2030414580b10012054c8c740c1817e00244388804816317a40c78651001202fc05486c7008203640bb9051032e15b423c826e805303c474f4009805200340d7800904d221c41e24009817e00a400680d90bf6023432880c3032e06040be80b102f6002416d85e4801302040be818101b2194405482db001207a407c8fdf0ab621c406381c703f502c606c8448805317ec06186c7017e02a432880c9011a03fc014828a81333d7c1bc8f5a805303942f4818f092a010423d83ed07e20f0c04c87b301a2033c01b80910bd2112404f81ab005203042f280f101610306586813d16fd00a628080c102c2297407885e504aa0d5c539802915dd03c61cc8ebe81632d4457b80f10161030628080c081ff1b1c02080bf015217ec328808d01fd042e1bc8e2a81ff0a2c07f887101bd03fe2f4818f01a221c407bc0b505d502fe05f80f701fe01bc2d7803481ff02fc0ea40f7830a02fe38a85fb0ca2067c0329050811b032c8c7407d9dea059c0684065819a008201ac07d0359009e07680d700c9006600c85af01ae01bc01381bd0bae0c5c01a8175021602dc0c6818b09b60324327810f090e15e407f8183011a02fc139837303f900d600c85af004e02042eb402781ae03b403280190b5e01bc01a85db028a0bec06b85890b16007481880f702fe042c05b816909e21b1c3278173263e4cc477680fb01a602440138a8903861a044da4027826e0624013414581ae02dc327809501fd00d606b80190b5e040403740198032032c0a4401981da035c0a28489016e00640b8928b0bb6007401a80c905a105c607b80ed01ae0514244876f0b5a00642eb831705b5006606b80ed021e05142458171003205262c58148836317fc2f280a4835f035c05b81af01ee06c406b825b03a906c607b905101ae02dc0cf81af8ca2492a0d6ce9706aa3a92001c3590005005e00b800283530e1c001416582ca000a004c009000503d607a800282eb05d400141a58696000a0c9d0b70005061e121800282ff2ed40014179843e000a0b6d09f000503ae0758002815b02b4001407780ee000a0b4c30d0005057e8d8800282ab114400141498766000a0a3c37f000505161fa800282870dec0014085810a000a09fc13f000505060d98002824f049c001413ba3da000a09ad05b000504762a7800282372334001411790a6000a089d2470005043687580028217456c0014109a2fa000a083d04f000504068cb800281ff3bac00140f99e16000a07bd0d3000503b628d800281cf14dc00140e5895e000a06cc4b50005035e259800281ab147400140cd8a0e000a064c6d90005031628f800281871b7c00140bd8dba000a05bc543000502ce2a08002815314e400140a78a12000a032c00300ca029c752855105660d5474b40a780ca000c2a882b300fb0dc41838e9480cb000c03e8081014e3bd42d7854307ea01948cb864f0bae3bac2ed80af01f1019603280a78006154415981d4813709940a0409783ee0c8415281a8811f39e431d8e76811302241d083991a7d02267d883011a5501d6065819680bf047c3ac40599baa06843ac404b8cf601b2016c00300821b1c4294021a0fa000a00fd0cf000500168df800380060ae400f800301ce06fc00286e10bf609247bf4005805a02ec1b78aa3227e0a240f180030dd21a0c001800501ce06fc01081450506051c3398c6d0256036441093170ee21f72016c1070042051400180e7005a03640df900d10421d6c02582f703b2076c0e485ef00420b041b081f10526180c30280cd028d012e010802d0582036402f8005028a01d40af80e501da012c0a1402d8112017c00182b90bf601640738f7f0dc20dac01693168113000c15c801f0bf601647ba80e7020e06fc010814505060d8463686330525016600181bf051e041a002c005003e000c07381bf00b20ae42fd86e91efe3f5431a8fcc80b3000c2fd82b9000a039c02c8003000a06fc1678629011d0016002800d000602247f1810b06d606d4809408980060014006881f0bfe08a40d8404b8006039c0df836103e20a7c0a440058446036401082c1000a000c15c8097062a475c025808902bd025e0108145028e0d7400180e7037e40344108143054207c43908107047e000c04b86e1017618a487640978006025a002c0d9000606fc01081450f6e0012044c01f000602240fc86f70399022600f855a80eb000c073835b037d01be03785d8803f007c00185b100ea01be00e85d080b31ba47bf401f803e000c0df802100de01d400e82310ba205bc2af85ab0b5e1bdc02c809b0112) (ReplayFast.packedGroup 6 0x1e62eb90e72516024a01ac0d7006a008202fc0d7004201f406c905f002e068c2ec402181b20acc010807901ae017c1458033a33200cc05f4067819249b202fc021002e035c02f8067018e022404c81230c7e2e3c1fe8d6906f2359a044c0d70042017c0e9806781ae008403c828b2332004407a405f8dee037c14540218002005c06c80d701a208f4010805f032e02240319199078a16e40088cd280bf035c06c80170002008411e80d10196467c1d680670aaa3b7c7318aa4804308f4068813901921a5c04480cb233e194c010840904fe398c545805f1e3a09647bc40898d2e065c044806904162a2a049c5e51bb63c247c78f65042e0af453d403580fa036482f801702b9000604980d90566060406880d7000217640cb80630812035400883c50dee16e403380890d7a0742000c0d90566060406b83170002079c0cb400181260364159818101ae01f402c819100de00d437b80950002334c0e8409381b20acc0c0801701ae024c03e815c81471a0c0d280e8812703440cb8139081200ce0588652802f035c06c80a3002e0e641aa8ea701760d5405180d701b2005c04981771bea06040be815901b616246db8eab00663a1206dc1810102175c2e585b11662036c17482e51e81036e7c98f348177035c06c80a3002e0d541fc8ea8802f0e6403e806904d246641e28653008a15842aa8b8f0222005c1fc81611e8a2b6c7e440a587420d5467540a387320d5406c80d70162028c15a83fb02c202ec03c8081173a02fc05281471ad6031c0b640bf9dea466432b40bb81620e8c06b80d1017601f403183c505e61bda05dc3a3032e492c1d180b1032e02ce3258076814702c41cc83a106aa0e8c06b80b301a2028c03e8cea816702c406b80b30176037c3de86f681770e6415440b38162020406b807d014b175403b40a39a260bcc6a08647171d028605380b2813712f4076809501360034010802d02be051c26d80a702f205741aa83a107f21d6466d409b812a16bc037909d0ca9025636380a90082034404a85af21ba059c06b80f7001a06540908326812b417c04a835502b9025682f815d01270e846754067804218ec31f80451a260e0484e8f6880030004033804501a21024159819680cf0004316805900de16bc82f80da80030ea40338c370002048c022805d2332024c04d86410121024e36380a9008219e2000c3a900ce18b4108816f00b201bc2ec822f1d9216bc90e8081097a11840008f6b06aa3d82000c63905aa3f4c78f80011e8d02467ba86470135019e1d48067008a18fc31e863b190a3d7c04d8c8306aa02a47b4808580ba19e48cc40678c5a016403785af014501366f7815b1b610086010838119e100867548129010a00846668ca50b1606f2010ce9b01aa00840428c37009a024407586f120be0e541b1839300cd024661b84e3048e0334277839508863f0a026c021010a100c200809100d2138c12381a7072a3f0c22684531e2e367c7e48f451f96378c0268ff90775024601080850782005440280e508a6019c82f8de302b638f2010c0851a4e34f42c583ad07620334005881d01ca0082042c3011a4e02141028d38810b021423f8453076a019a042c5bf00d2341c5e18c3708a6138c67f81a719ba0334226844301aa101c6a284ef19ae0eec2008741042a350a033c00d01b2035c271400380ba00ec001406580ca0de41cc8dd680cb37741aa8dd880bf0de41808d328093039c09a4035841e0e841c08fa0802b035400a81130565009e0138ee3002900be017839506e234d2017cd3b07023eea013c01501a6008400dc0cd1dfd00560ea8035002a00662d7806e802b075405b864f01861b1c080803500fa0194010801b09e2029c33480bb002a00340138019012a029406981b101f60bec04886810095005605b864f004219a405080bb0e0e029c03280c30d8e040401781cf14ba27f45cf8519009200540b19310805f02dc328802f04423a5a017c143016e193c0c9805d0b5e179c063802e803702dc032876f0b1203b40aa86c70162193c061867705e217fc3308019091a0034033811d010a08bc03f839b029a006c04f802f039e017c02440858c9e03b4032876f0b1219dc330848d023a030c2ff801902aa008433480d3015e436c04f405f96fe27f43f88adc80b316ac0374053832a29c4932403985fe0ec2018c06b0602105200bc3f907323dd2009c05d0515004600880d1019e103c02e80370006004c2ec801d04d5000e77d80028027004406880e70822033c0458037013e02c4008840f01a201740738411019e022c01b802322ce06a401c904b02fa041415884bd0b260382008c0e7015e02ec00880130816139407c8031051602c4022800d0196061c07f80c7013e06740868085002e00e4079809302620e12018c21d002205bc01c806f0b62176405d801301ce102c27280b9015202c436380310672014c04880c701b602fc5c7823305f60c4c09887ab168d014e08f80a3171d00c6008816f007201bc2d885d9015e004c073840b09ca03e400680b901620da476480c704220b8c018810f097a014c23082db00be01646e58dc9000237a2087c0e502a103fe058832481fb3af41bc8ea881f302c406c82b301f202042ec8133024503e606c82b3015202c4069819701b605bc2ec80bf00a600e46ab809e802702a436380410026))) (q (q (ReplayFast.packedGroup 6 0xa2c018c409004100be05b802f0402004c2ec8031048a0ea41458e4f210900c6056802f040200fc07680a1016e1764009800d0032010c0358097009d00be09a802f006202b400680b70032010c03584bd01da0284027c49500ae4c4c5ce402f806200bc056800d016e0e3c09a9083046212f407680a1024204543e8823b075237941cc8dda8063006415a8026805f00642ec80c51549006605b8001003202b423f8060803304d41d4833c8003000400c80c71d02357412b8e58803300c4017804f00320b1a027c2c701ea192c0ab4031867a00be000801d020e0ea200ec071002900061a280008017113462b4001805e380c0008d41001616c42d785ad1a160d9469a809920be11ac177801304021d3a005c0011a8201bc0058d35009e0d1c696400b876e007402d8364800300c400083a11d4500061c0802f0002380c3bd87a520be0034005810702b620746ef4031874200bc000808b001a114c018402f805e0d3c027805f040a0e546a0405f805e0d3c02783531a75016e083905e809f417c083824680871b1c09a80c30d8e005409f82fb0d8e0e3c02180150106010c36380ed01420bec1c7804f16d227845928b5d01c62912027c3052299010e15986c7016e1b1c07680430d7a049c05286c701b2003417d838f03ee016c88086fd00f1010e36382fb071e07dc076868f08fa12040278043008e184c7eb40438236010c32c8bb90425013e3ca82fb0d8e0e3c00680d900be013c1bb8b2502562912041c00104c501d6145803503fe0004006918f01fa023c0a8808300e9023e31f808e80e3000487040398cae00e430f800b0b6d00761db801d0092024a00ec01d00920e041aa8ce8803b02b40618015002600740ff83b0809302fc77180bf06f201240389161019d01c605680c3002a004c028844d089e080421886590ca6032430080cf2236086c0158071000e36ea05fc3b7015a030c06b80bf0515035e1db840f009302b406183b7018e04d4024828b016719441924049815a030c09a802d002a012493880cd088613bc04dc0091dc6101432940719d9a193c75f4061826a030a026c04d19c900fe00a8035800200d2007c38f001e0cc419b838c801f018400f80a7018e033405b80ad010e01c41a4812514e2027c007803f0136035c0a7409b81be091400f80cd014e02b400687590be60ed405980e105c101c6030801f014e031c06680ad001a021c04f830b048a00fc1c690db013602cc224807105c2037c070c0e11be60e8466f40e182b61bcc672826d19c5037e6da83a119b1026e05690db003e033405b80df0626026c3fb40df801a0ed400f80cd063e4cc409982f10cb1035e23f808880c3007c05380c7010e018404f8245007e0b4c82340b3a24e04ba013c065171e009c36380b3071e0844062c5fb00f102ce03286c7026a0acc06b4065804e1b1c06280df01da025408380e101ce031c5e48277015a003408482310626045c0a3817901661d64204806481cf038401386c701be041c13b8095018a18b4056800d06ea1fcc09d810904620c4c11581210eb2019423f80e71b56369c6b78c5d1b51038601380ad001a037c04a86c7020e031407083130eb2048413b80e9074236d2074c0ad02423362073c0ad001a29540958b3081bf1b1c05680df097a02da070d289004d037e3638134818b031405686c7026a030c0af80db8042102425640c58d8e04d413b80890d8e009c056813b026a09dc25e815f028e02d414584d502121e4c0768239018a436c24940c58d8e04d403b861704ee0a2c2eb85db252e009e36380df067e038401380e7020e09dc062861b0c9a11f404440c5867e037c36380e7020e031405080db01c2469c062869d001a17a48938587031e193436186bb112a175c8a88337065e178c11882d704e205e43ac8db281cf1b1c19f80db0281038619f80df0d8e49b206fcb8f0da62d5a06dc6c7000202da06cc16f00b2334a06bc08900320e2a060c42b0181030e25e8014817f193c09a40b5816a05b205ec4bd08fe3bfc0cb40bb93fa2d745bf841315b902ce0618656815b000400a40a5819240f2051c0b1016502667e083811a91025605380c302bd024e0ef838106023a9a048c25b0515022e69683011f65020e0968b3b02562982027c04f021638a203cc6410c7a024203acdf506f237e2027c39906aa38ca01bc0d5081500d600984bc80430344067805d073d004e09a802d00920364066807900261134221844f01960ec402984ef011600dc0278021006a1014008402181860082027cc73013d0086006832303de008201ac0d9001a04d400980cb076201e40298037081e1e9403a80350642013a03ac5570aaa02f4056862a806f110c01680cd000609ba009c079026a036401b8075018e020c02e801310861762009c013010501d609a80b101ca0344044807d0812020201bc07901ca027401b807500fa0226052815c80eb04d405880e500ea0464040c653002101e607f813480bf02641aa83991ed1015632b85f50ca900d614082b506562d5a010c0cb0f4a3a241bc8efd249e374c7098f90802f020c01b83248003035c06c80170002008482f807d00be042401a817d02ee020448c8341005601e4690805503da3a8a02ac1a5151602247a68e271f123ccc14882ef08d60152044c303167a0b647ad846b1c3901e603c85ab0145) (ReplayFast.packedGroup 5 0x6640568015018202c405480d509de0fbc003808522ce01ec08185ff00220ac402386528007000400b86c700820054054800701aa066c05783f1010a1042000c007002a02b40008195014e00b406980d1010e027403180f100450006004800701a2102400a8001003e02c4040400181a202e400480070812034c0018015015a033405484bd017a003c00082f308fa19340b54009800e0344069802d002a02e400582670152003c004400b800e01f400a80e501a602b418580dc801302b400380d1002a102486e800501a6000c0008043074a08b400640078012001c03786f700b2103c00580c706490026001828b0016002400d80b30013005c0054005800a17640048013002e006400dc0c71085006600285d9002602cc00b40138012002e0018088801300b400a80050bb200d406a80ad0b5e00842eb80630812161c05784030caa02a4338826700462f24938803d01b9001e001828a800b00540038005015200b401a8003015a0a2c010847724e2101a003c38b0007005400d8003000e006400a84530196061c1d8821b0055000e0018019002a114c10e80cb011a061c1d880450aaa155c31581c518920f1403a40078006006400a84530196061c0e84003803200540058453043a03540048005007605941d480030d8e02a41d88035009210c422180410436080403d802b00e613bc04d80511b6e001c7554009843a035400a80130d8e02a4004804101960acc06980d10ca60ec4221840500a613ba009c015043a09dc01c80128033087403380150032006e00982b28033006400a82b301ca0874001875d00e9006600a82b301ca087411b8069015601d2006c147006e02b400a8019026a12f407680a1010e027c012830b001a057c00d8147002e11fc23e8001009a334c0b5862d05e6195402a85870bfa112410091b50bba037c170802b072e052c3df86af100603bc826831903c209b4721401981a2005e00e8019015a051c00b805d016900660568019000a007402182311cde391c12c8e8a803b001401780ad0032010c325801d020e096c0a38065004e08c463480c7074d009e01780050b0e175c2d780a2800b02b4006802f0cb202dc002801304b60a2c056802f0062195a002c005005e04d40488658800b02dc8b3802f0cae01ec05280052332041c30f8027092a02b400c804300d606dc98980ba804f00bc05b8495015a0064021806b071e04d425e809502be00341d484f1004e420c11887d10052012c113806c804f02dc0568135097a057c0279165007e015c2ea81350032009c1d480c7023d015e03b804f816e02b409a84bd02be036c017403f826a02b401783a90cae)) (q (ReplayFast.packedGroup 1 0xb8c0cc8085001201f401980108013000400b86c70082001400182e3033202b400a80a9000e03c4067807f01ca027c00080170d8e0104002800305c6) (ReplayFast.packedGroup 0 0x15000a001c000801700f61b1c05480410006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27369 : (runProg 6 (evenMask 217) (s27369,get4 s27369 0) p27369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h40 h60 h62 h72 h80 h82 h88 h91 h100 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z5179,Z989,Z989⟩,⟨(R u103 Z2015 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2787,(R (R Z7305 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z184 72),Z4239,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1195 u88 88),(R (R Z5353 u91 91) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2225,(R Z6468 u88 88),Z2225,Z2225⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7433 u16 16) u80 80) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z489,(R (R Z4661 u60 60) u124 124),Z489,Z489⟩,⟨Z1416,(R Z5613 u100 100),Z1416,Z1416⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6803 u82 82),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3337,(R Z7516 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z611,(R Z5020 u100 100),Z611,Z611⟩,⟨(R (R Z1632 u16 16) u30 30),(R Z5801 u102 102),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨(R u49 Z2530 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3594,(R Z7684 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z5230,Z1005,Z1005⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R (R Z6309 u16 16) u80 80),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u103 Z2827 103),(R Z7338 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z300,Z4426,Z300,Z300⟩,⟨(R u29 Z1255 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2251,Z6544,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z508,(R (R Z4726 u60 60) u124 124),Z508,Z508⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5656 u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2412 109),Z6839,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,(R Z7558 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5053,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5854 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z7169,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3642,Z7739,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 (R u22 Z1044 22) 29),Z5263,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z2162,(R (R Z6340 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u40 Z2857 40),Z7387,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4510 u91 91),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,Z5538,Z1323,Z1323⟩,⟨(R (R Z2294 u100 100) u124 124),Z6596,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3260,(R (R Z7477 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z542,Z4926,Z542,Z542⟩,⟨(R u93 Z1495 93),(R (R (R Z5699 u60 60) u91 91) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6873,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3488,Z7603,Z3488,Z3488⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5112 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1808 103),Z6008,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,(R (R Z7199 u16 16) u80 80),Z2647,Z2647⟩,⟨Z3710,Z7796,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u22 Z1117 22) u30 30),Z5299,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2189,(R Z6384 u82 82),Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4578 u60 60) u100 100) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,Z5576,Z1362,Z1362⟩,⟨(R u109 Z2320 109),(R (R (R Z6779 u16 16) u80 80) u82 82),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7494 u82 82),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z573,Z4987,Z573,Z573⟩,⟨(R u29 Z1567 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z6975 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,(R Z7647 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z907,(R (R Z5145 u60 60) u124 124),Z907,Z907⟩,⟨Z1832,Z6128,Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z7275,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,Z5186,Z993,Z993⟩,⟨(R u103 Z2022 103),Z6254,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2802,(R Z7309 u82 82),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z226 65),(R Z4266 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1199 u88 88),(R (R Z5370 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,(R Z6480 u88 88),Z2236,Z2236⟩,⟨Z3018,(R (R Z7438 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z496,Z4671,Z496,Z496⟩,⟨Z1424,(R Z5620 u102 102),Z1424,Z1424⟩,⟨(R u109 Z2359 109),Z6815,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3353,(R Z7528 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z5028 u102 102),Z615,Z615⟩,⟨(R Z1654 u88 88),(R Z5807 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z7083 u82 82) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7688,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,Z5243,Z1009,Z1009⟩,⟨(R u109 Z2121 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2833 103),Z7353,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4458 u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1267 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2260,Z6557,Z2260,Z2260⟩,⟨(R u62 (R (R Z3182 u30 30) u61 61) 62),(R (R Z7456 u16 16) u80 80),(R u62 (R (R Z3182 u30 30) u61 61) 62),(R u62 (R (R Z3182 u30 30) u61 61) 62)⟩⟩,⟨⟨Z512,Z4907,Z512,Z512⟩,⟨(R u29 Z1475 29),(R (R Z5666 u91 91) u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6845,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3437,(R Z7571 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z718 u80 80),(R Z5064 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1736,(R (R Z5863 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R Z7176 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3651,Z7750,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4087 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R Z5270 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2174,(R Z6350 u82 82),Z2174,Z2174⟩,⟨Z2862,(R (R (R Z7401 u16 16) u80 80) u82 82),Z2862,Z2862⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4534,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1330 u30 30),(R Z5547 u100 100),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2302 45),Z6638,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u62 Z3266 62),(R (R Z7481 u16 16) u80 80),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z551,Z4932,Z551,Z551⟩,⟨(R u93 Z1527 93),(R (R (R Z5706 u60 60) u91 91) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),Z6883,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3496,Z7624,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5122,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,(R (R Z6042 u16 16) u80 80),Z1820,Z1820⟩,⟨(R Z2653 u60 60),(R Z7210 u82 82),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3716,Z7833,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4179 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z5304 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2199,(R Z6402 u88 88),Z2199,Z2199⟩,⟨Z2942,(R (R Z7420 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z466,(R Z4595 u102 102),Z466,Z466⟩,⟨Z1370,(R (R Z5581 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u109 Z2324 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7501 u82 82) u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z581,(R Z4995 u91 91),Z581,Z581⟩,⟨(R u93 Z1582 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6995,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R Z7654 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z954,(R Z5156 u100 100),Z954,Z954⟩,⟨(R u40 Z1836 40),(R (R Z6173 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2734,Z7284,Z2734,Z2734⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R Z5196 u91 91),Z997,Z997⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z6294 u16 16) u80 80) u82 82),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2812 u39 39),(R Z7314 u82 82),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z247,(R Z4374 u91 91),Z247,Z247⟩,⟨Z1206,(R Z5378 u100 100),Z1206,Z1206⟩,⟨Z2240,Z6512,Z2240,Z2240⟩,⟨Z3042,(R (R Z7442 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z500,(R (R Z4684 u60 60) u124 124),Z500,Z500⟩,⟨(R Z1437 u60 60),(R (R Z5635 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2385 45),(R Z6822 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,(R Z7546 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5041,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5815 u60 60) u102 102) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z7088 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,Z7702,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1035,(R (R Z5249 u91 91) u102 102),Z1035,Z1035⟩,⟨Z2136,(R (R Z6324 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2844,Z7360,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z331 72),(R Z4471 u91 91),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1299 93),(R Z5525 u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2272,Z6562,Z2272,Z2272⟩,⟨(R Z3233 u61 61),(R (R Z7468 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z524,(R Z4912 u102 102),Z524,Z524⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u40 Z2440 40),Z6853,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3455,(R Z7577 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z722,(R Z5076 u91 91),Z722,Z722⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5972 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2605 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3677,Z7757,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4111 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1098 22),(R Z5279 u102 102),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2178,(R Z6360 u82 82),Z2178,Z2178⟩,⟨Z2877,(R (R (R Z7406 u16 16) u80 80) u82 82),Z2877,Z2877⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R Z4543 u60 60) u124 124),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1343,(R Z5554 u102 102),Z1343,Z1343⟩,⟨(R (R u45 Z2312 45) u61 61),Z6680,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 Z3278 62),(R (R Z7485 u16 16) u80 80),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4942 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1553,(R Z5718 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2502 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3506,(R Z7637 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5129 u91 91) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1824 40),(R Z6056 u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7237 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3724,Z7842,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4214 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1160,Z5329,Z1160,Z1160⟩,⟨Z2212,Z6432,Z2212,Z2212⟩,⟨(R Z2970 u60 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z475,(R Z4608 u102 102),Z475,Z475⟩,⟨Z1381,(R Z5592 u91 91),Z1381,Z1381⟩,⟨Z2329,(R (R Z6788 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3320,(R (R Z7506 u82 82) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z593,(R Z5002 u100 100),Z593,Z593⟩,⟨(R u93 Z1595 93),(R Z5768 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2521 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,(R Z7668 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z968,(R Z5161 u102 102),Z968,Z968⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6188 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u22 Z2750 22),(R (R Z7296 u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R Z5223 u91 91),Z1001,Z1001⟩,⟨(R u40 Z2042 40),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2820,(R Z7320 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u22 Z267 22),Z4403,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1214 22),(R Z5389 u102 102),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2244,Z6524,Z2244,Z2244⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7447 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z504,(R (R Z4700 u60 60) u124 124),Z504,Z504⟩,⟨Z1456,Z5646,Z1456,Z1456⟩,⟨(R u45 Z2398 45),(R Z6826 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3412,(R Z7553 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5047,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5843,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z7093 u82 82),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,Z7723,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1039 u82 82),(R (R (R Z5255 u60 60) u91 91) u124 124),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2156,(R (R Z6332 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u40 Z2850 40),Z7378,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z4495 u91 91),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1315,(R Z5531 u91 91),Z1315,Z1315⟩,⟨(R Z2290 u100 100),Z6584,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3244,(R (R Z7472 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z535,Z4920,Z535,Z535⟩,⟨(R u93 Z1490 93),(R Z5693 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z6864,Z2473,Z2473⟩,⟨Z3462,Z7590,Z3462,Z3462⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5085 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1786 u39 39),Z5988,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3694,Z7779,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4147,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1108 22),Z5293,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2185,(R Z6368 u82 82),Z2185,Z2185⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7410 u16 16) u80 80) u82 82),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4553 u100 100) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,Z5566,Z1356,Z1356⟩,⟨(R u109 Z2316 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3298,(R (R Z7489 u82 82) u88 88),Z3298,Z3298⟩⟩,⟨⟨Z565,Z4974,Z565,Z565⟩,⟨(R u29 Z1557 29),Z5732,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,(R Z7642 u88 88),Z3533,Z3533⟩⟩,⟨⟨(R u22 Z895 22),Z5141,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1828,Z6092,Z1828,Z1828⟩,⟨(R (R Z2679 u100 100) u124 124),Z7251,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4220 u102 102),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1170,(R (R Z5337 u60 60) u124 124),Z1170,Z1170⟩,⟨Z2219,(R Z6452 u88 88),Z2219,Z2219⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z483,(R (R (R Z4612 u60 60) u102 102) u124 124),Z483,Z483⟩,⟨Z1385,Z5602,Z1385,Z1385⟩,⟨(R u45 Z2333 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,(R (R Z7511 u82 82) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z601,(R (R Z5009 u60 60) u124 124),Z601,Z601⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R (R Z5783 u60 60) u100 100) u124 124),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u49 Z2525 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3582,(R Z7676 u88 88),Z3582,Z3582⟩⟩,⟨⟨(R Z984 u91 91),Z5173,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u40 Z1936 40),Z6216,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R Z7301 u16 16) u80 80),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R (R Z5180 u60 60) u124 124),Z990,Z990⟩,⟨(R u103 Z2016 103),(R Z6238 u82 82),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2791,(R (R Z7306 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4242 u60 60) u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1196 u88 88),(R (R (R Z5360 u60 60) u91 91) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2229,(R Z6470 u88 88),Z2229,Z2229⟩,⟨Z2999,(R (R Z7434 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z491,(R (R Z4662 u60 60) u124 124),Z491,Z491⟩,⟨Z1418,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2338 45),Z6808,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R Z7517 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R Z612 u80 80),(R Z5023 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1639,(R Z5803 u102 102),Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,(R Z7685 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,Z5231,Z1006,Z1006⟩,⟨(R u45 Z2084 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),(R Z7340 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z314,Z4427,Z314,Z314⟩,⟨(R u29 Z1260 29),Z5411,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2253,Z6546,Z2253,Z2253⟩,⟨(R u62 Z3169 62),(R (R Z7452 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z509,(R (R Z4727 u60 60) u124 124),Z509,Z509⟩,⟨(R Z1465 u124 124),(R Z5657 u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6841,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3430,(R Z7560 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z5055 u60 60) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1712,(R (R Z5857 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3644,Z7740,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4082 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 (R u22 Z1050 22) 29),Z5264,(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z2164,(R (R Z6342 u16 16) u80 80),Z2164,Z2164⟩,⟨Z2858,(R (R (R Z7398 u16 16) u80 80) u82 82),Z2858,Z2858⟩⟩,⟨⟨(R u103 Z345 103),(R Z4518 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,(R (R Z5539 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2297 45),Z6630,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3261,(R (R Z7478 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z543,(R Z4927 u100 100),Z543,Z543⟩,⟨(R u93 Z1496 93),(R Z5701 u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6874,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩,⟨⟨(R Z773 u80 80),(R Z5115 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1809 103),Z6012,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2650 u60 60),(R (R Z7200 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3712,Z7818,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4171,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z5300 u60 60) u124 124),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2192,(R Z6386 u82 82),Z2192,Z2192⟩,⟨(R u113 Z2933 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,(R (R (R Z4579 u60 60) u100 100) u124 124),Z455,Z455⟩,⟨Z1363,Z5577,Z1363,Z1363⟩,⟨(R u109 Z2321 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7495 u82 82),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z575,(R (R Z4988 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1568 29),Z5742,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z6982,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3547,(R Z7648 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z936,Z5147,Z936,Z936⟩,⟨Z1833,Z6130,Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z7278,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z994,(R (R Z5187 u60 60) u124 124),Z994,Z994⟩,⟨(R (R u103 Z2024 103) u104 104),Z6258,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2808 u39 39),(R Z7310 u82 82),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4274 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1202 22),Z5372,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2237,(R Z6484 u88 88),Z2237,Z2237⟩,⟨(R Z3020 u60 60),(R (R Z7439 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z497,Z4679,Z497,Z497⟩,⟨Z1425,(R Z5621 u102 102),Z1425,Z1425⟩,⟨(R u109 Z2362 109),Z6817,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3355,(R Z7532 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z616 u80 80),Z5037,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1655 u80 80),(R (R (R Z5808 u60 60) u102 102) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),(R Z7084 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7690,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5244 u60 60) u124 124),Z1023,Z1023⟩,⟨(R u109 Z2122 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z7356,Z2835,Z2835⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4459 u60 60) u124 124),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1278,(R Z5521 u91 91),Z1278,Z1278⟩,⟨(R Z2263 u60 60),Z6558,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R (R Z7458 u16 16) u80 80),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z518,Z4908,Z518,Z518⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5669 u60 60) u91 91) u100 100) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6846,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3451,(R Z7572 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z719 u80 80),Z5068,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1737,(R (R Z5867 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z7182,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3671,Z7751,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4095,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),(R Z5271 u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2175,(R Z6352 u82 82),Z2175,Z2175⟩,⟨Z2867,(R (R (R Z7402 u16 16) u80 80) u82 82),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4535,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R Z1332 u30 30),(R (R (R Z5548 u60 60) u100 100) u124 124),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u45 Z2305 45),Z6644,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u62 Z3267 62),(R (R Z7482 u16 16) u80 80),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z556,Z4933,Z556,Z556⟩,⟨(R u93 Z1529 93),(R Z5711 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2495 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,Z7629,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5124 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R (R Z6044 u16 16) u80 80),Z1821,Z1821⟩,⟨(R Z2654 u60 60),Z7222,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3718,Z7834,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z4203,Z141,Z141⟩,⟨Z1154,Z5306,Z1154,Z1154⟩,⟨Z2209,Z6410,Z2209,Z2209⟩,⟨Z2946,(R (R Z7421 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z470,(R Z4599 u102 102),Z470,Z470⟩,⟨Z1375,(R (R Z5585 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u109 Z2325 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R (R Z7502 u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z588 u16 16),(R Z4997 u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5754 u100 100) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z7003,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7655 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z959,(R Z5158 u102 102),Z959,Z959⟩,⟨(R u40 Z1837 40),(R (R Z6174 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R (R Z7293 u16 16) u80 80) u82 82),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,Z5197,Z998,Z998⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z6296 u16 16) u80 80) u82 82),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2815,(R Z7316 u82 82),Z2815,Z2815⟩⟩,⟨⟨(R u22 Z255 22),Z4378,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1208,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1208,Z1208⟩,⟨Z2241,Z6516,Z2241,Z2241⟩,⟨(R Z3046 u124 124),(R (R Z7443 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z501,Z4691,Z501,Z501⟩,⟨Z1450,Z5639,Z1450,Z1450⟩,⟨(R u45 Z2386 45),(R Z6823 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3384,(R Z7547 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5042,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5838,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2574 u82 82),(R Z7089 u82 82),(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3620,Z7703,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1036 u82 82) u88 88),(R Z5251 u91 91),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z2150,(R (R Z6326 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u40 Z2846 40),Z7364,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4474 u91 91) u100 100),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1304 u91 91),(R Z5526 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2275,Z6574,Z2275,Z2275⟩,⟨(R Z3234 u61 61),(R (R Z7469 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z525,Z4916,Z525,Z525⟩,⟨(R u93 Z1486 93),(R Z5687 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u40 Z2452 40),Z6854,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3456,Z7578,Z3456,Z3456⟩⟩,⟨⟨Z724,Z5077,Z724,Z724⟩,⟨(R Z1762 u100 100),(R Z5976 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2612 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3689,Z7758,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4112 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1099 22),(R Z5281 u102 102),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2182,(R Z6362 u82 82),Z2182,Z2182⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7407 u16 16) u80 80) u82 82),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R Z4544 u60 60) u124 124),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1352,(R Z5555 u102 102),Z1352,Z1352⟩,⟨(R u109 Z2313 109),Z6690,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 Z3279 62),(R (R Z7486 u16 16) u80 80),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4949 u60 60) u124 124),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1554 29),(R Z5719 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,(R Z7638 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5131 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 Z1825 40),Z6060,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2676 u124 124),Z7239,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3725,Z7843,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z165,(R Z4215 u100 100),Z165,Z165⟩,⟨Z1165,(R Z5330 u100 100),Z1165,Z1165⟩,⟨Z2214,Z6434,Z2214,Z2214⟩,⟨Z2982,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z476,(R (R (R Z4609 u60 60) u102 102) u124 124),Z476,Z476⟩,⟨Z1382,(R Z5593 u91 91),Z1382,Z1382⟩,⟨(R u45 Z2330 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,(R (R Z7507 u82 82) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z5003 u102 102),Z594,Z594⟩,⟨(R Z1604 u91 91),(R (R (R Z5771 u60 60) u100 100) u124 124),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2522,(R Z7054 u82 82),Z2522,Z2522⟩,⟨Z3574,(R Z7671 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z969,(R (R (R Z5162 u60 60) u102 102) u124 124),Z969,Z969⟩,⟨(R u109 Z1917 109),Z6192,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R Z7297 u16 16) u80 80),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z5224,Z1002,Z1002⟩,⟨(R u40 Z2044 40),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u103 Z2821 103),(R Z7332 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z275 72),Z4406,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u22 Z1216 22),(R (R Z5400 u60 60) u124 124),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2246,Z6525,Z2246,Z2246⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7448 u16 16) u80 80),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z505,(R (R Z4710 u60 60) u124 124),Z505,Z505⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5647 u60 60) u124 124),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2409 109),(R Z6828 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,(R Z7554 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5048 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5844 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z7106,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3637,Z7734,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),(R Z5257 u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2157,(R (R Z6334 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u40 Z2852 40),Z7379,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R (R Z4502 u60 60) u91 91) u124 124),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1316,Z5535,Z1316,Z1316⟩,⟨(R Z2291 u124 124),Z6590,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3246,(R (R Z7473 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z536,Z4921,Z536,Z536⟩,⟨(R u93 Z1491 93),(R Z5694 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u104 104),Z6868,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3463,Z7591,Z3463,Z3463⟩⟩,⟨⟨(R Z748 u16 16),(R Z5103 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1788 u39 39),Z5990,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3696,Z7781,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4151 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1111 22),Z5294,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2186,(R Z6376 u82 82),Z2186,Z2186⟩,⟨(R u49 Z2895 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4556 u100 100) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1357 u82 82),Z5568,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u109 Z2317 109),Z6755,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3299,(R Z7490 u82 82),Z3299,Z3299⟩⟩,⟨⟨Z567,(R (R Z4976 u60 60) u124 124),Z567,Z567⟩,⟨(R u29 Z1564 29),Z5733,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,(R Z7643 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u22 Z896 22),Z5142,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u40 Z1829 40),Z6106,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2680 u100 100) u124 124),Z7254,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4227,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1172,Z5341,Z1172,Z1172⟩,⟨Z2220,(R Z6456 u88 88),Z2220,Z2220⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z485,(R Z4619 u102 102),Z485,Z485⟩,⟨Z1413,(R (R Z5605 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2334 45),(R Z6796 u82 82),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3331,(R Z7512 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z605,Z5011,Z605,Z605⟩,⟨(R Z1628 u30 30),(R (R (R Z5787 u60 60) u100 100) u124 124),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 Z2526 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R Z7677 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z985,Z5174,Z985,Z985⟩,⟨(R u40 Z1937 40),Z6218,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R Z7302 u16 16) u80 80),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z991,Z5183,Z991,Z991⟩,⟨(R u103 Z2019 103),Z6242,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2794,(R Z7307 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4243 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5366,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2230,(R Z6472 u88 88),Z2230,Z2230⟩,⟨Z3012,(R (R Z7435 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z492,(R (R Z4663 u60 60) u124 124),Z492,Z492⟩,⟨Z1419,(R Z5618 u102 102),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6811,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3351,(R Z7522 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R Z613 u80 80),(R Z5024 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1645,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R Z7686 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1007,(R (R Z5232 u60 60) u124 124),Z1007,Z1007⟩,⟨(R u109 Z2110 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2830 103),(R Z7341 u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z317,(R Z4435 u102 102),Z317,Z317⟩,⟨(R u29 Z1261 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2255,Z6552,Z2255,Z2255⟩,⟨(R u62 (R (R Z3180 u30 30) u61 61) 62),(R (R Z7454 u16 16) u80 80),(R u62 (R (R Z3180 u30 30) u61 61) 62),(R u62 (R (R Z3180 u30 30) u61 61) 62)⟩⟩,⟨⟨Z510,(R (R Z4728 u60 60) u124 124),Z510,Z510⟩,⟨(R u29 Z1473 29),(R (R (R Z5660 u60 60) u91 91) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),Z6842,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3433,(R Z7567 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z714,Z5060,Z714,Z714⟩,⟨Z1723,Z5859,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R Z7174 u82 82),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3645,Z7748,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4083 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 (R u22 Z1051 22) 29),(R (R Z5265 u60 60) u124 124),(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨Z2165,(R (R Z6344 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u40 Z2859 40),(R (R (R (R Z7399 u16 16) u80 80) u82 82) u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4519 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1328 u30 30),Z5541,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2299 45),Z6632,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R (R Z7479 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z545,(R Z4928 u102 102),Z545,Z545⟩,⟨(R u93 Z1497 93),(R (R (R Z5702 u60 60) u91 91) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6875,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3493,Z7618,Z3493,Z3493⟩⟩,⟨⟨(R Z774 u80 80),(R Z5118 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1815 u100 100),Z6016,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,(R (R Z7201 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3713,Z7821,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4177 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u22 Z1120 22) u30 30),Z5302,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z2197,(R Z6388 u82 82),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,(R (R (R Z4580 u60 60) u100 100) u124 124),Z459,Z459⟩,⟨Z1368,(R (R Z5578 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7496 u82 82),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z579,Z4990,Z579,Z579⟩,⟨(R u29 Z1569 29),(R (R Z5744 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z6987,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3555,(R Z7649 u88 88),Z3555,Z3555⟩⟩,⟨⟨Z941,(R Z5151 u100 100),Z941,Z941⟩,⟨Z1834,Z6142,Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z7280,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,(R (R Z5191 u60 60) u124 124),Z995,Z995⟩,⟨(R (R u103 Z2025 103) u104 104),Z6284,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z7311 u82 82),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4302 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1203 22),(R (R Z5373 u100 100) u102 102),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2238,Z6496,Z2238,Z2238⟩,⟨(R Z3023 u60 60),(R (R Z7440 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z498,(R (R Z4682 u60 60) u124 124),Z498,Z498⟩,⟨Z1427,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1427,Z1427⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6818 u88 88),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3357,(R Z7533 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z617 u80 80),Z5038,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5810 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z7085 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3617,Z7692,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R Z5247 u91 91),Z1024,Z1024⟩,⟨(R u109 Z2128 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z7357,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4460 u60 60) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1286 93),(R (R Z5522 u91 91) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2266 u60 60),Z6560,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3211,(R (R Z7459 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z519,(R Z4909 u91 91),Z519,Z519⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R Z5673 u91 91) u102 102),(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R u109 Z2424 109),Z6847,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,(R Z7575 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5070 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5870 u60 60) u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2603 113),(R (R (R Z7188 u16 16) u80 80) u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3674,Z7753,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4105,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1091 u86 86),(R (R (R Z5274 u60 60) u100 100) u124 124),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2176,(R (R Z6354 u82 82) u88 88),Z2176,Z2176⟩,⟨Z2868,(R (R (R Z7404 u16 16) u80 80) u82 82),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4538,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1333 u30 30),(R Z5552 u102 102),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2306 45),Z6656,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 Z3268 62),(R (R Z7483 u16 16) u80 80),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4934 u60 60) u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1532 93),(R Z5712 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),(R Z6918 u82 82),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3501,(R Z7633 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5126,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R Z6048 u82 82),Z1822,Z1822⟩,⟨Z2661,Z7224,Z2661,Z2661⟩,⟨Z3719,Z7836,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4210,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1155,(R (R Z5307 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2210,Z6422,Z2210,Z2210⟩,⟨(R u62 Z2952 62),(R (R Z7422 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z471,(R Z4603 u102 102),Z471,Z471⟩,⟨Z1376,(R (R Z5589 u91 91) u102 102),Z1376,Z1376⟩,⟨(R u109 Z2326 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R (R Z7503 u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z589,(R (R (R Z4999 u60 60) u91 91) u124 124),Z589,Z589⟩,⟨(R u93 Z1593 93),(R (R Z5757 u100 100) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2518 113),Z7017,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3569,(R Z7656 u88 88),Z3569,Z3569⟩⟩,⟨⟨Z960,(R Z5159 u102 102),Z960,Z960⟩,⟨Z1871,(R Z6180 u82 82),Z1871,Z1871⟩,⟨(R u62 Z2748 62),(R (R Z7294 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3850,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R Z5198 u100 100),Z999,Z999⟩,⟨(R u103 Z2029 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2817,(R Z7317 u82 82),Z2817,Z2817⟩⟩,⟨⟨(R u22 Z264 22),(R Z4382 u100 100),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1210,(R Z5385 u102 102),Z1210,Z1210⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7444 u16 16) u80 80),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z502,(R (R Z4698 u60 60) u124 124),Z502,Z502⟩,⟨Z1451,(R (R Z5640 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2394 45),(R Z6824 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,(R Z7549 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5043,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5840 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z7091 u82 82),Z2575,Z2575⟩,⟨Z3632,Z7718,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1037 u82 82) u88 88),(R Z5253 u91 91),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z2151,(R (R Z6328 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2847,Z7365,Z2847,Z2847⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4479 u91 91) u102 102),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1307,(R Z5528 u91 91),Z1307,Z1307⟩,⟨Z2281,Z6576,Z2281,Z2281⟩,⟨(R Z3235 u61 61),(R (R Z7470 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z529,Z4917,Z529,Z529⟩,⟨(R u93 Z1488 93),(R (R (R Z5690 u60 60) u91 91) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2458 u16 16),Z6855,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3458,Z7579,Z3458,Z3458⟩⟩,⟨⟨(R Z745 u16 16),Z5081,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1763 u102 102),Z5980,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2613 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3690,Z7768,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1105 22),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2183,(R Z6364 u82 82),Z2183,Z2183⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7408 u16 16) u80 80) u82 82),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4550,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1354 u82 82),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u109 Z2314 109),Z6694,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3280 62),(R (R Z7487 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z563 u91 91),Z4951,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1555 29),(R Z5721 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R Z7640 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5133 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,Z6084,Z1826,Z1826⟩,⟨(R Z2677 u100 100),Z7243,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3729,Z7845,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4218 u102 102),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1167,(R Z5331 u102 102),Z1167,Z1167⟩,⟨Z2215,Z6438,Z2215,Z2215⟩,⟨Z2992,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z478,(R (R (R Z4610 u60 60) u102 102) u124 124),Z478,Z478⟩,⟨Z1383,(R (R (R Z5595 u60 60) u91 91) u124 124),Z1383,Z1383⟩,⟨(R u45 Z2331 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,(R (R Z7508 u82 82) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨Z1606,(R (R (R Z5776 u60 60) u100 100) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R (R (R Z7068 u16 16) u80 80) u82 82),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,(R Z7673 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z981,(R Z5164 u102 102),Z981,Z981⟩,⟨(R u40 Z1925 40),Z6194,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7298 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R Z5225 u100 100),Z1003,Z1003⟩,⟨(R u40 Z2047 40),(R (R Z6306 u16 16) u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2822,(R Z7333 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4410 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1226 u8 8),(R (R Z5405 u60 60) u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2247,Z6534,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7449 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z506,(R (R Z4711 u60 60) u124 124),Z506,Z506⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5651 u60 60) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6829,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3417,(R Z7555 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z671,Z5050,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5847 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7117 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3639,Z7736,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4070,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1041 u82 82) u88 88),(R Z5258 u100 100),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z2158,(R (R Z6336 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u40 Z2854 40),Z7383,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4503 u60 60) u91 91) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,Z5536,Z1321,Z1321⟩,⟨(R (R Z2292 u100 100) u124 124),Z6592,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3258,(R (R Z7474 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z537,Z4923,Z537,Z537⟩,⟨(R u93 Z1492 93),(R (R (R Z5695 u60 60) u91 91) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6869,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3465,Z7594,Z3465,Z3465⟩⟩,⟨⟨Z750,Z5109,Z750,Z750⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3707,Z7782,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1114 22),(R (R Z5295 u60 60) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2187,(R Z6378 u82 82),Z2187,Z2187⟩,⟨(R u49 Z2902 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4563 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1358 u82 82),(R (R Z5569 u60 60) u124 124),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u109 Z2318 109),Z6759,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3300,(R Z7491 u82 82),Z3300,Z3300⟩⟩,⟨⟨Z568,Z4978,Z568,Z568⟩,⟨(R u29 Z1565 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,(R Z7645 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u22 Z900 22),Z5143,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R u40 Z1830 40),(R (R Z6110 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2681,Z7259,Z2681,Z2681⟩,Z3739⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4231,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1190,(R Z5342 u100 100),Z1190,Z1190⟩,⟨Z2223,(R Z6460 u88 88),Z2223,Z2223⟩,⟨(R Z2996 u124 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z486,Z4655,Z486,Z486⟩,⟨Z1414,(R (R Z5608 u100 100) u102 102),Z1414,Z1414⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6799 u82 82),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3333,(R Z7513 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z5015 u100 100),Z606,Z606⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z5796 u102 102),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u49 Z2527 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,(R Z7679 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z986 u91 91),(R (R Z5175 u60 60) u124 124),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u40 Z1940 40),Z6224,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R Z7303 u16 16) u80 80),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R (R Z5184 u60 60) u124 124),Z992,Z992⟩,⟨(R u103 Z2021 103),(R Z6246 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,(R (R Z7308 u82 82) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4244 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),Z5368,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,(R Z6476 u88 88),Z2235,Z2235⟩,⟨Z3017,(R (R Z7437 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z495,(R (R Z4664 u60 60) u124 124),Z495,Z495⟩,⟨Z1421,(R Z5619 u102 102),Z1421,Z1421⟩,⟨(R u109 Z2356 109),Z6813,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,(R Z7525 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5026 u60 60) u102 102) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5806 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R Z7082 u82 82),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R Z7687 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R Z5238 u102 102),Z1008,Z1008⟩,⟨(R u109 Z2116 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2832 103),Z7343,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4451,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1266 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2257,Z6554,Z2257,Z2257⟩,⟨(R u62 (R (R Z3181 u30 30) u61 61) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R (R Z3181 u30 30) u61 61) 62),(R u62 (R (R Z3181 u30 30) u61 61) 62)⟩⟩,⟨⟨Z511,Z4904,Z511,Z511⟩,⟨(R u29 Z1474 29),(R Z5662 u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z6843,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,(R Z7568 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z715,(R Z5063 u100 100),Z715,Z715⟩,⟨Z1735,(R (R Z5861 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z7175,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3649,Z7749,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4086 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z5268 u100 100) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2166,(R (R Z6348 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u40 Z2860 40),(R (R (R Z7400 u16 16) u80 80) u82 82),(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R u72 Z380 72),Z4527,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1329 u30 30),(R Z5544 u100 100),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2301 45),Z6636,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3264,(R (R Z7480 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z547,Z4931,Z547,Z547⟩,⟨(R u93 Z1499 93),(R Z5704 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6877,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,Z7623,Z3495,Z3495⟩⟩,⟨⟨Z776,Z5121,Z776,Z776⟩,⟨(R u40 Z1819 40),Z6020,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2652 u60 60),(R (R Z7203 u82 82) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3715,Z7822,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4178 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 Z1121 22) u30 30),Z5303,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2198,(R Z6392 u82 82),Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z465,(R Z4587 u100 100),Z465,Z465⟩,⟨Z1369,Z5580,Z1369,Z1369⟩,⟨(R u109 Z2323 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3314 u126 126),(R Z7498 u82 82),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z580,(R (R Z4993 u91 91) u102 102),Z580,Z580⟩,⟨(R u93 Z1581 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6992,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3561,(R Z7653 u88 88),Z3561,Z3561⟩⟩,⟨⟨Z953,(R (R (R Z5154 u60 60) u100 100) u124 124),Z953,Z953⟩,⟨(R u40 Z1835 40),Z6170,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2731,Z7282,Z2731,Z2731⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,Z5194,Z996,Z996⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z6293 u16 16) u80 80) u82 82),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2811 u39 39),(R Z7313 u82 82),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z244,Z4370,Z244,Z244⟩,⟨(R u22 Z1205 22),(R Z5376 u100 100),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2239,Z6508,Z2239,Z2239⟩,⟨Z3037,(R (R Z7441 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z499,(R (R Z4683 u60 60) u124 124),Z499,Z499⟩,⟨Z1430,Z5633,Z1430,Z1430⟩,⟨(R u45 Z2383 45),(R Z6819 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,(R Z7534 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z618,(R (R Z5039 u60 60) u124 124),Z618,Z618⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5811 u60 60) u102 102) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z7086 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3618,Z7694,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5248 u91 91) u100 100),Z1025,Z1025⟩,⟨Z2133,(R (R Z6322 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u40 Z2843 40),Z7359,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4470 u91 91),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1287 93),(R (R Z5523 u91 91) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2269,Z6561,Z2269,Z2269⟩,⟨Z3216,(R (R Z7460 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z522,Z4910,Z522,Z522⟩,⟨(R u93 Z1484 93),(R (R Z5674 u91 91) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6849,Z2435,Z2435⟩,⟨Z3454,(R Z7576 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z721 u80 80),Z5075,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5970 u16 16) u80 80),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3675,Z7754,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4110 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1096 22),(R Z5278 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2177,(R (R Z6356 u82 82) u88 88),Z2177,Z2177⟩,⟨Z2871,(R (R (R Z7405 u16 16) u80 80) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z4542 u60 60) u124 124),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1336,(R Z5553 u102 102),Z1336,Z1336⟩,⟨(R u45 Z2308 45),Z6676,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3274,(R (R Z7484 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z560,Z4936,Z560,Z560⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R (R Z5714 u60 60) u100 100) u124 124),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2499 49),(R (R (R Z6932 u16 16) u80 80) u82 82),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3505,(R Z7634 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5127 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z1823 40),Z6052,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2667,(R Z7235 u88 88),Z2667,Z2667⟩,⟨Z3722,Z7841,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4211,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,(R (R Z5311 u60 60) u124 124),Z1158,Z1158⟩,⟨Z2211,Z6426,Z2211,Z2211⟩,⟨(R u62 Z2965 62),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z472,(R Z4606 u102 102),Z472,Z472⟩,⟨Z1380,(R Z5591 u91 91),Z1380,Z1380⟩,⟨(R u109 Z2328 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R (R Z7505 u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z591 u16 16),(R Z5001 u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1594 93),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z7037,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,(R Z7667 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z962,(R Z5160 u102 102),Z962,Z962⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6182,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,(R (R Z5205 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u40 Z2041 40),(R (R Z6300 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u103 Z2819 103),(R Z7318 u82 82),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u22 Z266 22),Z4402,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u22 Z1212 22),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2243,Z6520,Z2243,Z2243⟩,⟨(R (R Z3048 u91 91) u124 124),(R (R Z7446 u16 16) u80 80),(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨Z503,(R (R Z4699 u60 60) u124 124),Z503,Z503⟩,⟨Z1453,(R (R Z5644 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2395 45),(R Z6825 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3390,(R Z7552 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5044 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5842,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R Z7092 u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,Z7722,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1038 u82 82) u88 88),(R Z5254 u91 91),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z2152,(R (R Z6330 u16 16) u80 80),Z2152,Z2152⟩,⟨Z2849,Z7377,Z2849,Z2849⟩⟩,⟨⟨(R u72 Z334 72),(R Z4487 u91 91),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1309,(R (R (R Z5529 u60 60) u91 91) u124 124),Z1309,Z1309⟩,⟨(R (R Z2289 u100 100) u124 124),Z6578,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R Z3237 u61 61),(R (R Z7471 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z531,(R (R Z4918 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1489 93),(R Z5692 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,Z6863,Z2467,Z2467⟩,⟨Z3460,Z7582,Z3460,Z3460⟩⟩,⟨⟨(R Z746 u16 16),Z5083,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1765,(R Z5984 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3691,Z7776,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4143 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1107 22),(R Z5284 u102 102),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2184,(R Z6366 u82 82),Z2184,Z2184⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7409 u16 16) u80 80) u82 82),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4551,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1355 u82 82),(R Z5558 u102 102),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u109 Z2315 109),Z6743,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3284,(R (R Z7488 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨(R Z564 u91 91),Z4972,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1556 29),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R Z7641 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u22 Z894 22),(R (R (R Z5135 u60 60) u91 91) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1827,Z6088,Z1827,Z1827⟩,⟨(R (R Z2678 u100 100) u124 124),Z7248,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4219 u102 102),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1169,Z5335,Z1169,Z1169⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z482,(R (R (R Z4611 u60 60) u102 102) u124 124),Z482,Z482⟩,⟨Z1384,(R Z5599 u102 102),Z1384,Z1384⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6791 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3325,(R (R Z7509 u82 82) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z600,Z5008,Z600,Z600⟩,⟨Z1624,(R (R (R Z5780 u60 60) u100 100) u124 124),Z1624,Z1624⟩,⟨(R u49 Z2524 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3581,(R Z7674 u88 88),Z3581,Z3581⟩⟩,⟨⟨(R Z983 u91 91),Z5172,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u40 Z1935 40),Z6198,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7300 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R Z5226 u102 102),Z1004,Z1004⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R (R Z6308 u16 16) u80 80),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u103 Z2823 103),(R Z7336 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4422 u91 91),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1254,Z5407,Z1254,Z1254⟩,⟨Z2249,Z6542,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7450 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z507,(R (R Z4712 u60 60) u124 124),Z507,Z507⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z5654 u91 91) u102 102),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2411 109),Z6834,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3424,(R Z7557 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5051 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5851 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z7158,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3641,Z7738,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4074 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z5262,Z1042,Z1042⟩,⟨Z2159,(R (R Z6337 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u40 Z2856 40),Z7386,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4504 u60 60) u91 91) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z5537,Z1322,Z1322⟩,⟨(R (R Z2293 u100 100) u124 124),Z6594,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3259,(R (R Z7476 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z539,(R Z4925 u91 91),Z539,Z539⟩,⟨(R u93 Z1493 93),(R Z5698 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2484 u80 80),Z6872,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3467,Z7599,Z3467,Z3467⟩⟩,⟨⟨(R Z771 u80 80),Z5110,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1791 u39 39),Z6004,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R (R Z7198 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3708,Z7785,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u22 Z1116 22) u30 30),Z5298,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2188,(R Z6380 u82 82),Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4576 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u82 82),(R (R Z5574 u60 60) u124 124),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u109 Z2319 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3310,(R Z7492 u82 82),Z3310,Z3310⟩⟩,⟨⟨Z569,Z4986,Z569,Z569⟩,⟨(R u29 Z1566 29),Z5737,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z6952 u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,(R Z7646 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u22 Z901 22),Z5144,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u40 Z1831 40),(R (R Z6112 u16 16) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2682 49),Z7264,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4235,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1193,(R (R Z5349 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2224,(R Z6466 u88 88),Z2224,Z2224⟩,⟨(R Z2997 u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z488,Z4659,Z488,Z488⟩,⟨Z1415,(R Z5610 u100 100),Z1415,Z1415⟩,⟨(R u45 Z2336 45),(R Z6801 u82 82),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3335,(R Z7515 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z607,(R (R (R Z5018 u60 60) u100 100) u124 124),Z607,Z607⟩,⟨(R (R Z1630 u16 16) u30 30),(R (R (R Z5799 u60 60) u102 102) u124 124),(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨(R u49 Z2528 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,(R Z7681 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z988 u91 91),Z5177,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1949,(R (R Z6234 u16 16) u80 80),Z1949,Z1949⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R Z7304 u16 16) u80 80),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27369 ok27369)
