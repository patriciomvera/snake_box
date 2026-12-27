import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s20797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558702215196) (lf 57349) (lf 57349)) (node (lf 1400971) (lf 1130537660177088582) (lf 1400971) (lf 1400971)) (lf 123159329734856) (lf 17181868264)) (node (node (lf 13490135177) (lf 882790748243132424) (lf 13490135177) (lf 13490135177)) (node (lf 1098981675319574692) (lf 135251742343216) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1810643) (lf 3309867)) (node (node (lf 6641530511650192507012) (lf 85222083985428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058205) (lf 1925349) (lf 3244397)) (node (node (lf 1269899) (lf 1130537657895387172) (lf 1269899) (lf 1269899)) (lf 48933166964745) (lf 15906726091) (lf 116560312827956))) (node (node (node (lf 1409392645) (lf 7527082324569524437036) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 17181139032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 64327135158341) (lf 9408965512754617893054)) (node (node (lf 112711552835723) (lf 10403020812) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968320663) (lf 13959364688) (lf 135801968320663) (lf 135801968320663)) (lf 794717) (lf 3375425)) (node (node (lf 100615582834835) (lf 1130511268676403222) (lf 100615582834835) (lf 100615582834835)) (lf 17114325175) (lf 6778560549) (lf 3473789)) (node (node (lf 999903581552459926) (lf 1071947981182058534) (lf 999903581552459926) (lf 999903581552459926)) (lf 128106595147913) (lf 1957999) (lf 139650862661696))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (node (lf 1071961176731336846) (lf 96766418878476) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1098999269653250196) (lf 3211529)) (node (node (lf 1543675923) (lf 698139315632504846) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455200006170) (lf 17181818990) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6510338135) (lf 3359055)) (node (node (lf 7895918115861830975622) (lf 1269816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 46734412161093) (lf 7047274535) (lf 116558433779736)) (node (node (lf 125906229436549) (lf 16845045816) (lf 125906229436549) (lf 125906229436549)) (lf 59928551710733) (lf 7852433461) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 116561923440716) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 8707800032884510294036) (lf 16308920467) (lf 16308920467)) (lf 1108007568553853078) (lf 3408159)) (node (node (lf 86321931657363) (lf 1130534357884059662) (lf 86321931657363) (lf 86321931657363)) (lf 9224227824150015983770) (lf 1843297) (lf 3375457)) (node (node (lf 10330573028832560988180) (lf 2097307) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 127008023060679) (lf 9076870068535266164902) (lf 105563719991326)) (node (node (lf 11879637129) (lf 1130534361507938372) (lf 11879637129) (lf 11879637129)) (lf 8707854109071898132620) (lf 17114783959) (lf 123155503644696)))) (node (node (node (node (lf 1106053) (lf 94568603549726) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 1044949473161969744) (lf 26941055131661) (lf 26941055131661)) (lf 123159329734856) (lf 208914994659388)) (node (node (lf 2885804043) (lf 936833943771676680) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675319459988) (lf 2097208) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1827027) (lf 3277107)) (node (node (lf 7822230220957683957892) (lf 1130533258775068692) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362592311) (lf 1990891) (lf 3195253)) (node (node (lf 103914386137229) (lf 137999849816102) (lf 103914386137229) (lf 103914386137229)) (lf 57730333745221) (lf 1941613) (lf 105565330604086))) (node (node (node (lf 4630683653) (lf 7527172396562072010796) (lf 4630683653) (lf 4630683653)) (node (lf 11879669927) (lf 1130537662861443182) (lf 11879669927) (lf 11879669927)) (lf 64327135043605) (lf 17248821441)) (node (node (lf 112711552966797) (lf 882790748511567884) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107986125593821334) (lf 135253889826896) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6241820701) (lf 3547567)) (node (node (lf 118208171548823) (lf 137998776336406) (lf 118208171548823) (lf 118208171548823)) (lf 1581121) (lf 15638241445) (lf 3383707)) (node (node (lf 1315079681447600132) (lf 1107976778201088038) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 128107132035209) (lf 7986913395) (lf 139651399532616))) (node (node (node (lf 4764803079) (lf 139650191573046) (lf 4764803079) (lf 4764803079)) (node (lf 1450157) (lf 135249326424076) (lf 1450157) (lf 1450157)) (lf 65426915254295) (lf 3244301)) (node (node (lf 12013723795) (lf 10403037198) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 936845484885475376) (lf 1548443) (lf 1548443)) (lf 778327) (lf 3359063)) (node (node (lf 7896026205551422750854) (lf 13288824902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 117111747322053) (lf 7986798663) (lf 94568469331996)) (node (node (lf 161635054829607) (lf 138005084799032) (lf 161635054829607) (lf 161635054829607)) (lf 59928551661581) (lf 16443547861) (lf 94568200896536))) (node (node (node (lf 13356032135) (lf 137998641618964) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 10067050518) (lf 31339638464533) (lf 31339638464533)) (lf 53332287348809) (lf 3195173)) (node (node (lf 117108525670547) (lf 738675560972320788) (lf 117108525670547) (lf 117108525670547)) (lf 4362575901) (lf 1585320401457315920) (lf 3514795)) (node (node (lf 10268885140) (lf 90170355810340) (lf 10268885140) (lf 10268885140)) (lf 126457260597382) (lf 1621353597059760200) (lf 123155906297886)) (node (node (lf 15637815461) (lf 1130538759554515012) (lf 15637815461) (lf 15637815461)) (lf 7449747527) (lf 16577650871) (lf 86871887822876)))) (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 1130538760359821392) (lf 59926672416805) (lf 59926672416805)) (lf 14295916691) (lf 1720444884563509310)) (node (node (lf 7453250302387237781643) (lf 1130533257969762312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 127556503011396) (lf 65424767508503) (lf 65424767508503)) (lf 1728715) (lf 3424567)) (node (node (lf 47830836387863) (lf 1130537656821645332) (lf 47830836387863) (lf 47830836387863)) (lf 8523341879) (lf 7852597349) (lf 3342711)) (node (node (lf 990895282651873420) (lf 1130512369261789222) (lf 990895282651873420) (lf 990895282651873420)) (lf 48933703852041) (lf 130307900154029) (lf 123157516910646))) (node (node (node (lf 11074084997) (lf 7896161321232462676012) (lf 11074084997) (lf 11074084997)) (node (lf 16040468623) (lf 9127264264) (lf 16040468623) (lf 16040468623)) (lf 134705007206597) (lf 3260675)) (node (node (lf 918828892453707914) (lf 85221547114508) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737953558553) (lf 16509747288) (lf 35737953558553) (lf 35737953558553)) (lf 15101305045) (lf 3293509)) (node (node (lf 100615985488019) (lf 1130534358420930582) (lf 100615985488019) (lf 100615985488019)) (lf 1441187619047669808) (lf 16443547845) (lf 3539327)) (node (node (lf 12148121765) (lf 138000521166896) (lf 12148121765) (lf 12148121765)) (lf 1044949476249731208) (lf 16443662515) (lf 123159530176596))) (node (node (node (lf 2617434119) (lf 8265096213702441074752) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 9932570644) (lf 3691421747) (lf 3691421747)) (lf 103366625961301253300994070) (lf 3277079)) (node (node (lf 15944596496403) (lf 85221681070094) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564827) (lf 1153035866970128452) (lf 1564827) (lf 1564827)) (lf 778271) (lf 3227993)) (node (node (lf 48929945346069) (lf 2056280) (lf 48929945346069) (lf 48929945346069)) (lf 117111747289221) (lf 16577798375) (lf 109961632350236)) (node (node (lf 1368199) (lf 1130512371275055172) (lf 1368199) (lf 1368199)) (lf 130305886871693) (lf 2023543) (lf 7896071238244798824472))) (node (node (node (lf 9740205143286557491204) (lf 698139315229851656) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93089501971846011145191444) (lf 96768029491236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53332287234073) (lf 3326245)) (node (node (lf 117108525703317) (lf 1130500273425743892) (lf 117108525703317) (lf 117108525703317)) (lf 499765) (lf 140752589668572) (lf 3309923)) (node (node (lf 1269787) (lf 1130512369127571492) (lf 1269787) (lf 1269787)) (lf 44535120453701) (lf 15638257865) (lf 105564659515436)) (node (node (lf 127555161342116) (lf 108862053744710) (lf 127555161342116) (lf 127555161342116)) (lf 7449698319) (lf 9372058511608756486326) (lf 6715425576528734748700)))) (node (node (node (node (lf 872488965) (lf 116558836432926) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 130852286480472) (lf 130304007577765) (lf 130304007577765)) (lf 1089988771796639890) (lf 141304358887615)) (node (node (lf 9887652997285959254020) (lf 698136016963354636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93696104730988573316399126) (lf 13288276038) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1663131) (lf 3359035)) (node (node (lf 30238650327047) (lf 1130493676490096662) (lf 30238650327047) (lf 30238650327047)) (lf 12953575583) (lf 7315693637) (lf 3375485)) (node (node (lf 10551960982613777399822) (lf 137999850078246) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128106595147973) (lf 1067481769849749676) (lf 112163071557696))) (node (node (node (lf 13221601413) (lf 7896107282434980642868) (lf 13221601413) (lf 13221601413)) (node (lf 855780697633505422) (lf 127552476479496) (lf 855780697633505422) (lf 855780697633505422)) (lf 990909030104334484) (lf 3449251)) (node (node (lf 2080497675) (lf 1071941932861472780) (lf 2080497675) (lf 2080497675)) (node (lf 516157) (lf 134156257230956) (lf 516157) (lf 516157)) (lf 14832803997) (lf 3293511)) (node (node (lf 118208171532423) (lf 16845668388) (lf 118208171532423) (lf 118208171532423)) (lf 140750441922748) (lf 1892455) (lf 98966247473176)) (node (node (lf 15369412773) (lf 108862053597240) (lf 15369412773) (lf 15369412773)) (lf 13758980235) (lf 9224480056519836713138) (lf 1835104))) (node (node (node (lf 10134560903) (lf 139650862661696) (lf 10134560903) (lf 10134560903)) (node (lf 12148170899) (lf 8707601874500905631764) (lf 12148170899) (lf 12148170899)) (lf 1108007568553951430) (lf 3440925)) (node (node (lf 46732801155093) (lf 85221681332238) (lf 46732801155093) (lf 46732801155093)) (lf 2056371) (lf 15101321375) (lf 3440987)) (node (node (lf 31337759285257) (lf 16846258284) (lf 31337759285257) (lf 31337759285257)) (lf 1026937276696404100) (lf 16040911015) (lf 139648446742556)) (node (node (lf 15503646887) (lf 1044942876092203076) (lf 15503646887) (lf 15503646887)) (lf 130305886822541) (lf 17114783987) (lf 112160387203096))) (node (node (node (lf 110511187370119) (lf 738675560167014408) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915996881045) (lf 135250937036836) (lf 103915996881045) (lf 103915996881045)) (lf 761939) (lf 3260711)) (node (node (lf 99516339626117) (lf 891797948303196180) (lf 99516339626117) (lf 99516339626117)) (lf 12953559221) (lf 942181) (lf 3260777)) (node (node (lf 221195) (lf 1062939682415673380) (lf 221195) (lf 221195)) (lf 48933703852103) (lf 1908937) (lf 1409068)) (node (node (lf 1342130966025822218) (lf 1130533262130511942) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 6510223437) (lf 17248985321) (lf 7379562406379015110684))))) (node (node (node (node (node (lf 155653) (lf 9371900838335818137628) (lf 155653) (lf 155653)) (node (lf 1925291) (lf 1130538759688732742) (lf 1925291) (lf 1925291)) (lf 14027423944) (lf 2089211)) (node (node (lf 900803497552822404) (lf 1130511267736879112) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098981675319574676) (lf 13959299128) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1810635) (lf 3211569)) (node (node (lf 7822122132367603810436) (lf 137998642118676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12684992669) (lf 1990885) (lf 3285391)) (node (node (lf 10478164998020038606868) (lf 1107975678689460260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 57729259986953) (lf 15906726059) (lf 123157382692916))) (node (node (node (lf 2483134469) (lf 7822230229749414133804) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 1130537662458789992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 64327403610181) (lf 17249067233)) (node (node (lf 95118293049477) (lf 738675560435449868) (lf 95118293049477) (lf 95118293049477)) (node (lf 855784546461073558) (lf 127557308317776) (lf 855784546461073558) (lf 855784546461073558)) (lf 6510321693) (lf 3408193)) (node (node (lf 118207768879251) (lf 891797948437413910) (lf 118207768879251) (lf 118207768879251)) (lf 1564831) (lf 15906709733) (lf 3506557)) (node (node (lf 999903581552459918) (lf 1130534359494672422) (lf 999903581552459918) (lf 999903581552459918)) (lf 128107132035269) (lf 17114718443) (lf 112163608428616))) (node (node (node (lf 1006706695) (lf 7896107283534492270646) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176328683662) (lf 107761535320076) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1761367) (lf 3293449)) (node (node (lf 3422724115) (lf 1130484879860072462) (lf 3422724115) (lf 3422724115)) (node (lf 1564861) (lf 135256305746036) (lf 1564861) (lf 1564861)) (lf 794719) (lf 3391829)) (node (node (lf 7896026205551489900690) (lf 2056248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11953940565911115726917) (lf 7986864231) (lf 1245208)) (node (node (lf 1026919682631049348) (lf 138004279394360) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 59928820162629) (lf 13724904574675183108148) (lf 9371648634557661675544))) (node (node (node (lf 13355835527) (lf 117661971955796) (lf 13355835527) (lf 13355835527)) (node (lf 1089971177462849682) (lf 1153035863748902932) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 53332287348821) (lf 3440927)) (node (node (lf 99516071190675) (lf 1107970730014720014) (lf 99516071190675) (lf 99516071190675)) (lf 1548349) (lf 12986944728738600517712) (lf 3408225)) (node (node (lf 84122774184073) (lf 2097403) (lf 84122774184073) (lf 84122774184073)) (lf 118210990497927) (lf 1908841) (lf 109961766567966)) (node (node (lf 15637815463) (lf 1098986071620747332) (lf 15637815463) (lf 15637815463)) (lf 8707854107422429315212) (lf 17114783927) (lf 139648178307096)))) (node (node (node (node (lf 1138821) (lf 98966650126366) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 1071971070926241872) (lf 59926672416811) (lf 59926672416811)) (lf 1728595) (lf 208914457788476)) (node (node (lf 9597722763) (lf 85221278679048) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 108864805060676) (lf 1499191) (lf 1499191)) (lf 1827019) (lf 3391797)) (node (node (lf 7822230220957885309060) (lf 1071941933398343700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4362592287) (lf 133056612319460) (lf 3162487)) (node (node (lf 846763051944411276) (lf 882796796832153638) (lf 846763051944411276) (lf 846763051944411276)) (lf 48933166948361) (lf 7315742765) (lf 109963377180726))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (node (lf 11879637135) (lf 81372987424776) (lf 11879637135) (lf 11879637135)) (lf 102762974726248130400632852) (lf 141304291655872)) (node (node (lf 774704907278172292) (lf 891797947766325260) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1107989974220062870) (lf 17181573200) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 761933) (lf 3178821)) (node (node (lf 100615582834823) (lf 1130531059885998102) (lf 100615582834823) (lf 100615582834823)) (lf 11806208975238779568176) (lf 16443613413) (lf 3408255)) (node (node (lf 1315106070263595045) (lf 1130538757541249062) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 936859236700815496) (lf 7852679219) (lf 116561923440716))) (node (node (node (lf 1543626759) (lf 109964048269376) (lf 1543626759) (lf 1543626759)) (node (lf 12953460909) (lf 90169483231246) (lf 12953460909) (lf 12953460909)) (lf 65426781003799) (lf 3293453)) (node (node (lf 14161436819) (lf 738675560569667598) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 1062963868517138488) (lf 2056381) (lf 2056381)) (lf 8523604055) (lf 3424599)) (node (node (lf 1253401) (lf 16845946950) (lf 1253401) (lf 1253401)) (lf 112713432342661) (lf 7986798631) (lf 98966515908636)) (node (node (lf 161635054706694) (lf 138005219033144) (lf 161635054706694) (lf 161635054706694)) (lf 100344827939109294114947084) (lf 16443547829) (lf 7896026202248525037592))) (node (node (node (lf 1122313) (lf 2056219) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 135249997512726) (lf 64325255864357) (lf 64325255864357)) (lf 53332287348761) (lf 3227941)) (node (node (lf 117110136283283) (lf 1130493676355878932) (lf 117110136283283) (lf 117110136283283)) (lf 532541) (lf 1585320401323098192) (lf 3539297)) (node (node (lf 84122707067016) (lf 137999715598372) (lf 84122707067016) (lf 84122707067016)) (lf 1035945575462789254) (lf 1621353597059760200) (lf 1294366)) (node (node (lf 15637717129) (lf 140750642962500) (lf 15637717129) (lf 15637717129)) (lf 5436399631) (lf 140204310421719) (lf 6641602571436743295004)))) (node (node (node (node (lf 1204363) (lf 7527172388865490616350) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 127553751547992) (lf 59926672416781) (lf 59926672416781)) (lf 16309215443) (lf 1720444884026638398)) (node (node (lf 1155085) (lf 1071941932593037320) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 129755526299716) (lf 65424633258007) (lf 65424633258007)) (lf 2056403) (lf 3178809)) (node (node (lf 47832447000599) (lf 1130538756333289492) (lf 47832447000599) (lf 47832447000599)) (lf 8523341855) (lf 7047258181) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 936839992360697894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 57729796874249) (lf 130307497500845) (lf 1490998))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (node (lf 11476983951) (lf 107761266884616) (lf 11476983951) (lf 11476983951)) (lf 121510330671253) (lf 3293443)) (node (node (lf 7527046286980775231620) (lf 137998105247756) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953542169) (lf 2097240) (lf 35737953542169) (lf 35737953542169)) (lf 15101305037) (lf 3342661)) (node (node (lf 118208171532435) (lf 1130537656955863062) (lf 118208171532435) (lf 118208171532435)) (lf 1441187618913452080) (lf 16443547813) (lf 85772107743256)) (node (node (lf 11611185285) (lf 1044931880975925296) (lf 11611185285) (lf 11611185285)) (lf 630859) (lf 16577880275) (lf 1736788))) (node (node (node (lf 4764917767) (lf 116561118134336) (lf 4764917767) (lf 4764917767)) (node (lf 7717969971) (lf 114359142055956) (lf 7717969971) (lf 7717969971)) (lf 103367511432038939215151126) (lf 3424537)) (node (node (lf 46732801122323) (lf 882790748645785614) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056383) (lf 1098992666073038928) (lf 2056383) (lf 2056383)) (lf 8523603999) (lf 3277145)) (node (node (lf 31337759301641) (lf 15570526312) (lf 31337759301641) (lf 31337759301641)) (lf 1026937276964864197) (lf 15638257863) (lf 112160655638556)) (node (node (lf 1892519) (lf 936856485035114564) (lf 1892519) (lf 1892519)) (lf 130306155323589) (lf 69826975260759) (lf 8265006119719660945432))) (node (node (node (lf 1188989885655097350) (lf 1130485978969063432) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 93091568025198314593337364) (lf 108862657576996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12691792317210438565912) (lf 3162407)) (node (node (lf 99516071190661) (lf 85222083723284) (lf 99516071190661) (lf 99516071190661)) (lf 4094009373) (lf 140752589668560) (lf 3178857)) (node (node (lf 237595) (lf 90170356072484) (lf 237595) (lf 237595)) (lf 48933166964805) (lf 1908967) (lf 109962706092076)) (node (node (lf 127554490237064) (lf 138001997561926) (lf 127554490237064) (lf 127554490237064)) (lf 7449665551) (lf 17249001717) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 117658348077086) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 134150821412952) (lf 130303739076749) (lf 130303739076749)) (lf 1744981) (lf 9445881521099734106302)) (node (node (lf 9887797121270128132100) (lf 698139315498287116) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 100617327796375) (lf 127556637229126) (lf 100617327796375) (lf 100617327796375)) (lf 9224371956932425629850) (lf 3391803)) (node (node (lf 47832447049751) (lf 747682760361295894) (lf 47832447049751) (lf 47832447049751)) (lf 17114341567) (lf 7315693605) (lf 3391869)) (node (node (lf 105014031999119) (lf 1044926383417786406) (lf 105014031999119) (lf 105014031999119)) (lf 110514274869385) (lf 130307833036972) (lf 116561118134336))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731369638) (lf 135249057988616) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1098999269653364884) (lf 3514795)) (node (node (lf 10671480971) (lf 1130537656284774412) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 135255768875116) (lf 516147) (lf 516147)) (lf 14832738461) (lf 3342663)) (node (node (lf 118209782210711) (lf 11141341222) (lf 118209782210711) (lf 118209782210711)) (lf 140750441922736) (lf 7449944167) (lf 100065759117336)) (node (node (lf 15369281669) (lf 138001997414456) (lf 15369281669) (lf 15369281669)) (lf 15772246155) (lf 2007157) (lf 139653010145376))) (node (node (node (lf 11208302727) (lf 7896161336625625464904) (lf 11208302727) (lf 11208302727)) (node (lf 16308936883) (lf 7674638249566820237332) (lf 16308936883) (lf 16308936883)) (lf 999917328870719638) (lf 3490077)) (node (node (lf 29139004465157) (lf 137998239465486) (lf 29139004465157) (lf 29139004465157)) (lf 1400987) (lf 17114587351) (lf 3473755)) (node (node (lf 48929945329673) (lf 16509747227) (lf 48929945329673) (lf 48929945329673)) (lf 1026937276964839556) (lf 16577781959) (lf 94568603549726)) (node (node (lf 11879637157) (lf 1130531062973005892) (lf 11879637157) (lf 11879637157)) (lf 130306960629901) (lf 16577880279) (lf 116558433779736))) (node (node (node (lf 10268778629) (lf 1130493675550572552) (lf 10268778629) (lf 10268778629)) (node (lf 134702859460757) (lf 114360350015526) (lf 134702859460757) (lf 134702859460757)) (lf 778323) (lf 3309863)) (node (node (lf 117108525670533) (lf 1130512368053829652) (lf 117108525670533) (lf 117108525670533)) (lf 12953559213) (lf 942183) (lf 3309929)) (node (node (lf 1286299) (lf 1130533259848810532) (lf 1286299) (lf 1286299)) (lf 57729796874311) (lf 7449976939) (lf 100067638165556)) (node (node (lf 1417387) (lf 1071965573368102982) (lf 1417387) (lf 1417387)) (lf 6510223433) (lf 17181884660) (lf 105563585773596))))) (node (node (node (node (node (lf 90119) (lf 117658213859356) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 114359611883600) (lf 15771984011) (lf 15771984011)) (lf 15034097868) (lf 2056435)) (node (node (lf 1138699) (lf 891797947497889800) (lf 1138699) (lf 1138699)) (node (lf 1098977826827436180) (lf 720952) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2056413) (lf 3244337)) (node (node (lf 7822230220957885309074) (lf 1044920335634071572) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 864795044384964764) (lf 1925351) (lf 3482023)) (node (node (lf 10478164998020038606860) (lf 1130538757407031332) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 57729796874309) (lf 16040943819) (lf 1474612))) (node (node (node (lf 4630618117) (lf 98967589650476) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 1130538761970434152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972254741) (lf 17249067201)) (node (node (lf 112710479093893) (lf 1130494775330652172) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161190) (lf 129756331606096) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6241820749) (lf 3506497)) (node (node (lf 87421443301511) (lf 1130512368188047382) (lf 87421443301511) (lf 87421443301511)) (lf 2089151) (lf 16443580645) (lf 3539325)) (node (node (lf 8191210140077751713934) (lf 1098969578946330662) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912455598217) (lf 17114718439) (lf 116561655005256))) (node (node (node (lf 1543577607) (lf 109963377180726) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 114358605185036) (lf 1450033) (lf 1450033)) (lf 65426915254343) (lf 3326217)) (node (node (lf 10134659219) (lf 698140415144149006) (lf 10134659219) (lf 10134659219)) (node (lf 1548467) (lf 17181884534) (lf 1548467) (lf 1548467)) (lf 8523620447) (lf 3424597)) (node (node (lf 7896026202252887867526) (lf 13154607172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11953940561512800755716) (lf 7449927751) (lf 139648178307096)) (node (node (lf 1368103) (lf 138004547862584) (lf 1368103) (lf 1368103)) (lf 44535388872717) (lf 16443662549) (lf 86871619387416))) (node (node (node (lf 11208417415) (lf 139652204838996) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 9003074038853966594068) (lf 1482805) (lf 1482805)) (lf 48934106603593) (lf 3490079)) (node (node (lf 117108257235091) (lf 10403086356) (lf 117108257235091) (lf 117108257235091)) (lf 4362575925) (lf 1585320401457348696) (lf 3440993)) (node (node (lf 84122707067016) (lf 747687708499165220) (lf 84122707067016) (lf 84122707067016)) (lf 126458200129735) (lf 1621353597059760200) (lf 112160789856286)) (node (node (lf 15637733513) (lf 1130537660042870852) (lf 15637733513) (lf 15637733513)) (lf 5436432455) (lf 16577781975) (lf 6715326497336932417564)))) (node (node (node (node (lf 1204357) (lf 100066161770526) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 1098992668690514000) (lf 59926403964941) (lf 59926403964941)) (lf 5839167571) (lf 1711431637323710524)) (node (node (lf 13624254603) (lf 137997836812296) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 114362363281476) (lf 31339772698647) (lf 31339772698647)) (lf 2056415) (lf 3424565)) (node (node (lf 1237015) (lf 1130534358286712852) (lf 1237015) (lf 1237015)) (lf 8523358271) (lf 1876069) (lf 3252619)) (node (node (lf 990878240020267148) (lf 1130511269750145062) (lf 990878240020267148) (lf 990878240020267148)) (lf 57729259970569) (lf 7315497005) (lf 112162400469046))) (node (node (node (lf 9463472261) (lf 7822338316140471222316) (lf 9463472261) (lf 9463472261)) (node (lf 16040468647) (lf 6124994647185017716744) (lf 16040468647) (lf 16040468647)) (lf 134704470319301) (lf 3162371)) (node (node (lf 918820095354028164) (lf 1130512367516958732) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558581) (lf 15570108504) (lf 35737953558581) (lf 35737953558581)) (lf 6241755165) (lf 3195205)) (node (node (lf 118207768879239) (lf 1130533258909286422) (lf 118207768879239) (lf 118207768879239)) (lf 1441187619047702584) (lf 15906676933) (lf 3441023)) (node (node (lf 1315106069726666756) (lf 891809493645049904) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1044945627757707400) (lf 16577896691) (lf 1671244))) (node (node (node (lf 2617368583) (lf 112163071557696) (lf 2617368583) (lf 2617368583)) (node (lf 1581233) (lf 9530179598) (lf 1581233) (lf 1581233)) (lf 65426780905495) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 1130493675953225742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 140751447654456) (lf 1564851) (lf 1564851)) (lf 6376054815) (lf 3490135)) (node (node (lf 13745439023113) (lf 13959913552) (lf 13745439023113) (lf 13745439023113)) (lf 117111478853765) (lf 6912794663) (lf 100066027552796)) (node (node (lf 1324114369164140550) (lf 17181139000) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 114912724082885) (lf 16443416757) (lf 100065759117336))) (node (node (node (lf 1188963496369373188) (lf 138005084799003) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64325255864341) (lf 17181098006) (lf 64325255864341) (lf 64325255864341)) (lf 53332287332425) (lf 3260709)) (node (node (lf 86321931657349) (lf 747682760227078164) (lf 86321931657349) (lf 86321931657349)) (lf 4094074925) (lf 141302345490641) (lf 3162467)) (node (node (lf 10268885128) (lf 882795697320525860) (lf 10268885128) (lf 10268885128)) (lf 126458200121478) (lf 197919140266056) (lf 139648580960286)) (node (node (lf 15637815433) (lf 936857584546742342) (lf 15637815433) (lf 15637815433)) (lf 7449747471) (lf 140204310323415) (lf 7527046286976412385308)))) (node (node (node (node (lf 80273610948740) (lf 109961766567966) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926403915789) (lf 138004279394392) (lf 59926403915789) (lf 59926403915789)) (lf 14430134419) (lf 141304358953199)) (node (node (lf 42333143932939) (lf 1130537656016338952) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424633159703) (lf 135253084520516) (lf 65424633159703) (lf 65424633159703)) (lf 1728667) (lf 3211577)) (node (node (lf 30238650327059) (lf 140747891441684) (lf 30238650327059) (lf 30238650327059)) (lf 12953575607) (lf 7047258149) (lf 3187075)) (node (node (lf 1302559) (lf 1130517866820010022) (lf 1302559) (lf 1302559)) (lf 57730333745161) (lf 130307833233612) (lf 139650191573046))) (node (node (node (lf 10000375941) (lf 7379517383576880857140) (lf 10000375941) (lf 10000375941)) (node (lf 16040419471) (lf 108860778528776) (lf 16040419471) (lf 16040419471)) (lf 134704470204565) (lf 3350935)) (node (node (lf 918828892453707908) (lf 1044920335097200652) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1405154423445291032) (lf 135255500439656) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15101304989) (lf 3162439)) (node (node (lf 118209782145171) (lf 1130538756467507222) (lf 118209782145171) (lf 118209782145171)) (lf 106115624304816) (lf 15369543845) (lf 86871619387416)) (node (node (lf 15369347237) (lf 107762541953080) (lf 15369347237) (lf 15369347237)) (lf 614411) (lf 16577880243) (lf 139652204838996))) (node (node (node (lf 4765048839) (lf 8265105220901695832128) (lf 4765048839) (lf 4765048839)) (node (lf 11289920813158069854226) (lf 9932832788) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 122609976533143) (lf 3375389)) (node (node (lf 29139004497941) (lf 891797947900542990) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466539) (lf 140751447720016) (lf 1466539) (lf 1466539)) (lf 15101321431) (lf 3359067)) (node (node (lf 48929945346057) (lf 16846225512) (lf 48929945346057) (lf 48929945346057)) (lf 954875284611965060) (lf 16577847527) (lf 116558702215196)) (node (node (lf 12282290311) (lf 107762542116932) (lf 12282290311) (lf 12282290311)) (lf 114912724033677) (lf 69826975031351) (lf 105563317338136))) (node (node (node (lf 1188989885655097348) (lf 10402988040) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 99517816152213) (lf 114360215797796) (lf 99517816152213) (lf 99517816152213)) (lf 12691760790363645214744) (lf 3211559)) (node (node (lf 117108257235077) (lf 137998641856532) (lf 117108257235077) (lf 117108257235077)) (lf 499757) (lf 140752589652176) (lf 3211625)) (node (node (lf 253979) (lf 137999715860516) (lf 253979) (lf 253979)) (lf 57729259987013) (lf 15638241481) (lf 112161729380396)) (node (node (lf 127555161342088) (lf 1044943975603830854) (lf 127555161342088) (lf 127555161342088)) (lf 12322920488879407054862) (lf 16577896681) (lf 9371756723147742019612)))) (node (node (node (node (lf 2483101701) (lf 139648580960286) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 138005084799064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 64327403610195) (lf 9445881521099733975230)) (node (node (lf 95118293049483) (lf 1130484879725854732) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968418967) (lf 135253218738246) (lf 135801968418967) (lf 135801968418967)) (lf 6510321749) (lf 3522875)) (node (node (lf 84023517546404981246148614) (lf 1130494776001740822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564855) (lf 7852564549) (lf 3416479)) (node (node (lf 855771350710796430) (lf 1130531060959739942) (lf 855771350710796430) (lf 855771350710796430)) (lf 128107132035271) (lf 1067481769849749676) (lf 123158187999296))) (node (node (node (lf 13221666949) (lf 9371846808334429126708) (lf 13221666949) (lf 13221666949)) (node (lf 1071953479747289230) (lf 7305658325498614562824) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1098995421161226388) (lf 3547567)) (node (node (lf 10671480967) (lf 1107970729880502284) (lf 10671480967) (lf 10671480967)) (node (lf 516139) (lf 17181802604) (lf 516139) (lf 516139)) (lf 1008927826794610844) (lf 3457357)) (node (node (lf 118209782145159) (lf 16845684774) (lf 118209782145159) (lf 118209782145159)) (lf 140750441906352) (lf 7986815079) (lf 105563317338136)) (node (node (lf 99517413499013) (lf 114359611818040) (lf 99517413499013) (lf 99517413499013)) (lf 128656552321162) (lf 7852679253) (lf 2080894))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (node (lf 12282388627) (lf 1062930883168108564) (lf 12282388627) (lf 12282388627)) (lf 1108007568553951382) (lf 3522845)) (node (node (lf 46732801187861) (lf 1044920335231418382) (lf 46732801187861) (lf 46732801187861)) (lf 2056363) (lf 14967038111) (lf 3490139)) (node (node (lf 48932092846101) (lf 16510050422) (lf 48932092846101) (lf 48932092846101)) (lf 1630279) (lf 16577781927) (lf 98966650126366)) (node (node (lf 11208532105) (lf 1130533261996294212) (lf 11208532105) (lf 11208532105)) (lf 8707854109071898132676) (lf 16577880247) (lf 9371900836136794882072))) (node (node (node (lf 110511187370117) (lf 1130494775062216712) (lf 110511187370117) (lf 110511187370117)) (node (lf 134702322458773) (lf 135251071254566) (lf 134702322458773) (lf 134702322458773)) (lf 12765570287955020955674) (lf 3326247)) (node (node (lf 117110136348821) (lf 936833944576983060) (lf 117110136348821) (lf 117110136348821)) (lf 12953559197) (lf 1594336947366314084) (lf 3342697)) (node (node (lf 1302683) (lf 1071946881670430756) (lf 1302683) (lf 1302683)) (lf 44535120453641) (lf 7315742763) (lf 105565196386356)) (node (node (lf 11611234443) (lf 1130534361642156102) (lf 11611234443) (lf 11611234443)) (lf 53331750395977) (lf 16510779624) (lf 9371810766343270563868))))) (node (node (node (node (node (lf 1161938600137375748) (lf 139648446742556) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1417261) (lf 138002668650576) (lf 1417261) (lf 1417261)) (lf 15034097864) (lf 2056427)) (node (node (lf 1006739467) (lf 1130512367248523272) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 16509747256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810587) (lf 3195187)) (node (node (lf 7822230218758660702340) (lf 1130531059751780372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1564735) (lf 1990887) (lf 3178869)) (node (node (lf 85837127663780156267462668) (lf 140748495478820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 44535120437257) (lf 9224444023324234301610) (lf 139650057355316))) (node (node (node (lf 2483200005) (lf 105564659515436) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 1130537662727225452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 64327403610133) (lf 141304358772929)) (node (node (lf 112711552835717) (lf 85221546852364) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161174) (lf 134154378182736) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 761941) (lf 3522881)) (node (node (lf 100615985504407) (lf 1130517865746268182) (lf 100615985504407) (lf 100615985504407)) (lf 17114325151) (lf 15638241477) (lf 3359103)) (node (node (lf 1351717) (lf 1130537658029604902) (lf 1351717) (lf 1351717)) (lf 128106595131529) (lf 139654017663206) (lf 1638472))) (node (node (node (lf 2617319431) (lf 116560447045686) (lf 2617319431) (lf 2617319431)) (node (lf 20401496108) (lf 129751768203276) (lf 20401496108) (lf 20401496108)) (lf 48934106488855) (lf 3195149)) (node (node (lf 12013707411) (lf 1130485979371716622) (lf 12013707411) (lf 12013707411)) (node (lf 1548459) (lf 1153056755678101542) (lf 1548459) (lf 1548459)) (lf 6510338079) (lf 3539285)) (node (node (lf 7896026205551489900678) (lf 16845930564) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11953940565910847266820) (lf 7449927719) (lf 86871887822876)) (node (node (lf 161631833481222) (lf 130852286480440) (lf 161631833481222) (lf 161631833481222)) (lf 59928820162573) (lf 16443662517) (lf 7895981166252251250712))) (node (node (node (lf 13355901063) (lf 139652339056726) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864371) (lf 108861718052886) (lf 64325255864371) (lf 64325255864371)) (lf 48934106603545) (lf 3178789)) (node (node (lf 99516339626131) (lf 16845537300) (lf 99516339626131) (lf 99516339626131)) (lf 4362575917) (lf 1585320401457348688) (lf 3490145)) (node (node (lf 84122707067016) (lf 1130494776941264932) (lf 84122707067016) (lf 84122707067016)) (lf 117661167575174) (lf 197919140266084) (lf 116558836432926)) (node (node (lf 11879620745) (lf 1107993270875504708) (lf 11879620745) (lf 11879620745)) (lf 5436432399) (lf 16577781943) (lf 7084261378811794538524)))) (node (node (node (node (lf 1138823) (lf 9371765731446508404766) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1130537660848177232) (lf 26941055082509) (lf 26941055082509)) (lf 14430150867) (lf 1720444884563640414)) (node (node (lf 13624270987) (lf 1130531058946473992) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 13154058308) (lf 65424767508519) (lf 65424767508519)) (lf 1826971) (lf 3359031)) (node (node (lf 30238650343447) (lf 1098963531162615828) (lf 30238650343447) (lf 30238650343447)) (lf 4228309023) (lf 7315726437) (lf 3277175)) (node (node (lf 990895282651873428) (lf 891803996086911014) (lf 990895282651873428) (lf 990895282651873428)) (lf 57730333810761) (lf 13429720636300764741676) (lf 116560447045686))) (node (node (node (lf 10000343173) (lf 112161729380396) (lf 10000343173) (lf 10000343173)) (node (lf 16040583345) (lf 7305586267904576503816) (lf 16040583345) (lf 16040583345)) (lf 117112149942421) (lf 3187075)) (node (node (lf 918828891447050372) (lf 936833944040112140) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772813337) (lf 15972810840) (lf 31339772813337) (lf 31339772813337)) (lf 761885) (lf 3227973)) (node (node (lf 118209782161559) (lf 1071941933532561430) (lf 118209782161559) (lf 118209782161559)) (lf 1441187619047702576) (lf 15906676901) (lf 3506559)) (node (node (lf 1315106070263537668) (lf 1130512369932877872) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1044949476249747592) (lf 16443662547) (lf 139651667968076))) (node (node (node (lf 4764852231) (lf 7896161332227578953792) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 135249460641806) (lf 1466419) (lf 1466419)) (lf 103367511432038939215151174) (lf 3162391)) (node (node (lf 1220629) (lf 1130494775464869902) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 17180590136) (lf 1564843) (lf 1564843)) (lf 1040479) (lf 3178841)) (node (node (lf 31337759301653) (lf 1269848) (lf 31337759301653) (lf 31337759301653)) (lf 125908377247941) (lf 16040927463) (lf 105563585773596)) (node (node (lf 1499303) (lf 891820488761327684) (lf 1499303) (lf 1499303)) (lf 114912724082829) (lf 1103514964915290292) (lf 7822284261949826400280))) (node (node (node (lf 1188989884648439812) (lf 698134917183275016) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987297813) (lf 7305658333195195957270) (lf 64324987297813) (lf 64324987297813)) (lf 53332287332377) (lf 3309861)) (node (node (lf 99516339658901) (lf 1130494775867523092) (lf 99516339658901) (lf 99516339658901)) (lf 4094074909) (lf 123709958095056) (lf 3260771)) (node (node (lf 10268868744) (lf 891802896575283236) (lf 10268868744) (lf 10268868744)) (lf 1646665) (lf 197919140249672) (lf 98967589650476)) (node (node (lf 96768164659336) (lf 1130517868967493702) (lf 96768164659336) (lf 96768164659336)) (lf 7449698375) (lf 140204310192311) (lf 94568469331996)))) (node (node (node (node (lf 1089541) (lf 112160789856286) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 138004547862616) (lf 97318390243469) (lf 97318390243469)) (lf 16309182611) (lf 141304358887647)) (node (node (lf 42334217805837) (lf 1130538755527983112) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 114362497499206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056395) (lf 3277113)) (node (node (lf 47830836371475) (lf 16845553686) (lf 47830836371475) (lf 47830836371475)) (lf 1581247) (lf 7852630117) (lf 3219847)) (node (node (lf 10551960982613777399830) (lf 91269867700262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912455614661) (lf 130307833233580) (lf 109964048269376))) (node (node (node (lf 11074117765) (lf 7822320306140008218676) (lf 11074117765) (lf 11074117765)) (node (lf 16040386703) (lf 9127526408) (lf 16040386703) (lf 16040386703)) (lf 1098999269653364932) (lf 3416479)) (node (node (lf 1171471) (lf 1062934733606715404) (lf 1171471) (lf 1171471)) (node (lf 1405158271937314840) (lf 17181769832) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 14832804045) (lf 3211591)) (node (node (lf 100615985488007) (lf 11007123492) (lf 100615985488007) (lf 100615985488007)) (lf 1153027620231151792) (lf 9003074085041038983332) (lf 94568200896536)) (node (node (lf 12148056197) (lf 138001863180344) (lf 12148056197) (lf 12148056197)) (lf 15772262603) (lf 16309182643) (lf 1753174))) (node (node (node (lf 9597689991) (lf 117660629778496) (lf 9597689991) (lf 9597689991)) (node (lf 12282405043) (lf 135249863294996) (lf 12282405043) (lf 12282405043)) (lf 135804116066455) (lf 3391773)) (node (node (lf 46731190542357) (lf 936833944174329870) (lf 46731190542357) (lf 46731190542357)) (lf 1466523) (lf 17114603743) (lf 3391835)) (node (node (lf 48932092846103) (lf 15838961772) (lf 48932092846103) (lf 48932092846103)) (lf 1026932878649892996) (lf 16040911047) (lf 1277980)) (node (node (lf 12282290311) (lf 138001863344196) (lf 12282290311) (lf 12282290311)) (lf 130306155323533) (lf 13798700558169410289718) (lf 7896125281440327368728))) (node (node (node (lf 10268778631) (lf 16845438984) (lf 10268778631) (lf 10268778631)) (node (lf 134702322573461) (lf 130852890460196) (lf 134702322573461) (lf 134702322573461)) (lf 778333) (lf 3227943)) (node (node (lf 117110136316053) (lf 882790749048438804) (lf 117110136316053) (lf 117110136316053)) (lf 499741) (lf 843877) (lf 3228009)) (node (node (lf 221203) (lf 1044925283906158628) (lf 221203) (lf 221203)) (lf 40136939708425) (lf 1908965) (lf 116559775957036)) (node (node (lf 127555161325704) (lf 1130531063107223622) (lf 127555161325704) (lf 127555161325704)) (lf 1712209) (lf 17249001705) (lf 9371765730346996776988)))) (node (node (node (node (lf 4630585349) (lf 7379508371979579588652) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 138005219033176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48933972369429) (lf 9445881521099197104318)) (node (node (lf 112710479093899) (lf 698140415009931276) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015642742935) (lf 17181491270) (lf 105015642742935) (lf 105015642742935)) (lf 6510321741) (lf 3350935)) (node (node (lf 87421443301523) (lf 137998776074262) (lf 87421443301523) (lf 87421443301523)) (lf 12819292319) (lf 7852564517) (lf 3441021)) (node (node (lf 999886538786652302) (lf 1130533259983028262) (lf 999886538786652302) (lf 999886538786652302)) (lf 114912455614601) (lf 130307430383788) (lf 1572928))) (node (node (node (lf 13221798021) (lf 112162266251316) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731369614) (lf 90169349013516) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 9003002017000365523092) (lf 3178761)) (node (node (lf 86871016292486) (lf 140747891376140) (lf 86871016292486) (lf 86871016292486)) (node (lf 516123) (lf 135255903092846) (lf 516123) (lf 516123)) (lf 1826911) (lf 3490125)) (node (node (lf 6715326495144419672198) (lf 11812429872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1613893) (lf 7047274567) (lf 109961363914776)) (node (node (lf 125906229502117) (lf 10402594872) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 7852564533) (lf 7895909108658213191704))) (node (node (node (lf 10134610055) (lf 139651399532616) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 936830092259754004) (lf 16308953267) (lf 16308953267)) (lf 1108003719927611542) (lf 3359007)) (node (node (lf 83418980840614172431630340) (lf 1071941932995690510) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 2056347) (lf 17114587295) (lf 3318163)) (node (node (lf 48932092846089) (lf 16846340214) (lf 48932092846089) (lf 48932092846089)) (lf 12027736550504451858438) (lf 15503777959) (lf 100066161770526)) (node (node (lf 15637733541) (lf 1071964473856475204) (lf 15637733541) (lf 15637733541)) (lf 8117504253868195217548) (lf 17114783975) (lf 117657945423896))) (node (node (node (lf 13490004101) (lf 137997836550152) (lf 13490004101) (lf 13490004101)) (node (lf 846776247694688404) (lf 17181229094) (lf 846776247694688404) (lf 846776247694688404)) (lf 1827037) (lf 3195179)) (node (node (lf 117110136283269) (lf 1130517865612050452) (lf 117110136283269) (lf 117110136283269)) (lf 12685058221) (lf 1892581) (lf 3178861)) (node (node (lf 1269907) (lf 1098968479434702884) (lf 1269907) (lf 1269907)) (lf 57730333745223) (lf 16040960235) (lf 109963242962996)) (node (node (lf 15772000427) (lf 1098987171132375110) (lf 15772000427) (lf 15772000427)) (lf 123709085556937) (lf 17181884648) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p20797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cb45ee4bd38c8a2f4c2b44c3597a61912619c55306de0da2618c06708ae0daa5f2c05117c930be25b843a985b154c615c05d06d11c46023854b0e2130a61478b8d0b311a6639486990581309e2bb850a81bf03040a884250052037a081c0a902052fe62238bf8984b148c03a4bf98a9a2fe4611c28d17fd30862a983a106d11c462cc85a90bae1c4433e44418bd20aa221ec43d0902110260ac0551829307e2f4845e97f32fe41af4c1d8972063260dc49109161162327c7150c9d306627b8c17851a0732608c039182130562a48bf90b31304e2bd858e97f32fe435c4c1187b20d5a607c12f02d930362d38c0b8bb2142a604c0490a911c4634f87108e171c543854bb7808e16662a58bb680eb15fc2cc407380e6000403a4c07803e0d1a602c6570cc1300e10182e09803007c5cf4bff8a9a07325fec035171515262a4844506bd2fee19384df03411bf637e867c97cf2e345f34bf98dbe19ea5fbc50f0ad52fd65cc86f2973f1474211834688c30e6c5cf445f88be12242304b4d80d22d325f9c40f08b92fc62d685310a15047621283468007011408e800300e10a5614a8be68dfb1a7c37e8566889b1524226835e97df2f7402486438df60b3603882ab8dbe190a154c2a9059a0aaa5f6c02d17952fae14781cd174a15b209fc00d001204fa5f4c1cb175601c25f3c54100a207325f2c0c1029e0a340e6811d0cf2194638186508513018c1b440ff836e03fc142c289058a0a125f1c175098a0c4c3088665032d2f8626a84ee94ab04a426e845c94a303c425c843a828f051c528815b1509051e0ac815f14a9050e0a38011028510c62f1843097bf0c2c2638b7c95fb0314080459f896213ba2cdc013013e2bf2280c59f0a02166a5eec53f0ad52f6e29a81c297b30854411442f885e126a5ebc08b01552f5618e82a2828303140a04bd38d3e1bf25e8c023042a06b25e7c0c5020d19c62b58215004619c25e6c0fd05052f2e04580ae978b123417044f581d22f12279c4f508fe13ca34ec2c10d521a725e4c297178f1cb4348c7130d212f1625c8332832305ec0c84bc389b213ba5e0c08b01592efe0c0817b01591c2638b8708977b022c05f4bbb8c2a169a5dcc1fd00292ede14781cc976b0c5c19a4bb380aa0d7a5d8c25705c12ebe16482db04392eb62ac850a97571a9c31f470d80de19a633487170c811a163868684975315a45d3c1cb174b1a9c3794ba38d6a1c5431f4ba1939209a448846c58e261b125cfc03306b11c6e28586050b66126a31bc71b0c6e2e7637184e497370ba41964b998e2a1ad25cbc059010516be30285ae972b144c1c28344972707ec17045af8b5e126a5c8c2690a2a009c0d74b8f8a260e242b54b8d856a19cc38a8692971703140814b898646068205ac4df064e187a058c0b1001602d257ac31f15e92df65be84e4970f12dc1a483de970b180c26d85ef0c392e0e0ba830f021e065a5c0c2f50b1a182a5bfc4e716fb0cbc19ec6e70dd21a920d0c17d0341042e0b984e5084e060a082c105001a042a19dc33d05860cea5bdc03d06a90f3e04683cf015d2dd60338b7496f3184c5bbc7270dc12c661258b188ca71c4c3294b7588ae156c1b64b73864a18825b8c52706a5186e28a81ac88630c8430d442d885a10c424d4b6f8a7615b25b6c5cd0bf92dae12b82a496d300f40834b6796b21a525b2c7150de5188630186208d2f1c0c34b4b63807e00525b0c40f09352d465a8847496bf0e645aa48e196ba15aa46fc8e111be126a5aecb590de92d6e29a803f06ad1ac636f86b096b31c5c3344b57873a2d562a9836896a700ec13e81068ce31bf40d686358c6a19c2048c18101212d4637c86d38e061b4a5a2c55f0475197e5a2865e969f168411f4b4d8abe0da25a5c0c5027d2d261ff84ee8cb712d432d4b478606063a5a2c7290dc12d0e07d80e900292d0607280f50029063e25c818e967f12dc21c4b3d85f60ce2357c6af0c931c3432446c18e521b02326c7030c991c0638687008d5b1c5c3564b3b8dc21b2639486c89673195c3714b3795d21b8a366c6e90d9918e631c86ca966b1ac436f866e966715e41d84ad989762b62598c5790bfd186e301861a965f15ac596c6ad0e2e1bd2595c17d030202fa594c24d06692c9e34687130e3d2c960fd823a836b07ec2c981b5043d142628385090b4d2c8e27f85010b4d2c8631d8722963f024c2c48b14963b03fc1a8844096371c9c38c4b1985f60cd258bc0a503212c560fd822295f70c2457d4b1396020cb2588c6a30caf1c7432b432b96020caa587c1b105fe08720d1c0bd03451a2e38e868a961b10342294b0b814e06f41124b09819e16ec21d4b0784ae2c160fd82ff05c12c0e0b984af03052c0657486a295ff0c04077833295fb06440c68301020d2bee128829695f312bc3044af781ee05ba57ac17d024e0682376c53106b11a9e38a86728c7b18f4353462f8c5e1bb427e4af380ee2bc6095816c95df031400a4aed82fa068a575c40f08752ba638e871a95cf1a84572c7290cbd199639786e90cc91c9e394872695c7024c1114ae1866a0b141524adf85fe087a56ec32f15b71c9c39486a095b305ec054865b8606064231dc63b0cb5063e0bd80f1031d0cce0bd818e86630ccc15c833095af05cc25182e9030513ae0ba84c70616065a274c08102dd11de275847709d1) (ReplayFast.packedGroup 6 0xc4c3088665033134de06a8182964f2c9c1394d3585aa087a699c0fd066531be25a8c6e9a6317543084d2f8c5230ae25884f08d9b1b3439747218ab630aa34fc69f0e451af639086bd079534b608685d1054d34ae0e7823894df12d40c84a3d80ce0d9a517c315067128b65378a2f00aa014c5164a2f94de28f40288a2e94df0114023804914dd34a602383810a9a01c45d1835e9a4f148465e4d2582c60502691c04300d919a60ac8cbb0cd201ca690c02b19a62cd45cf4aef80be2bba68fc54d039534763868cbc9a370aac0394d198df6159268bc01d0e1a33e268ac541192d344e03782ab0df62f72688c4d70c3914760318b64885310a428e4d0f803e1c52686c5410ad5342e2a08b8e86cb110c1b24d098c7e1a9c6204d0780360e2c08e4d05851a071a681c3930ad906a613481a899d314d46744d018a3e09bc0368cff8cd206ba35ac5210d6916c62d88262821300d421a801506b6027c08447e187f21f8267ec03906a933ee28a8bdc99f3145465e4cf78a6a00fc1ad4cf580e631ee1558c7a99e714fc1c1801d19cf14546734cf1803e01c261dc515187533be5e98ced803233ae021806e99d300fc1ac4ce797a601ba672c15f00e5338e1cb8c62829b05340384ce18a42047266fc521068a06b41df82071795337629383a318c51bb601e86ec98c700e4631469b868e0d14252840d07961af434d4cdb8a3e32f2661c52719853366107809a99af01a45af4cd384d6334a66ac06716a9154e2908344873b154c1ce4cd38a3e06ba668c3b70b0d333e12b82a6999b151c0e54ccb8a8e33260238cc780de33165d581ca873b0e741444cc387320d5a660c37b0ad132fe5978344997b008c10781ac997700a413481ae982f014460b4cb98d8a11f2657c02b06ea32bc0d74ca199421bd265bc257063a0a9a65ac47f08b932ce17f8b149963048c0664caf96b21bd45ee4cad8abe31625b3c02b0a42047413486b30c6a06ba15bc26917222d9c15b4cab8a823262470c8e10c3532a61678222994f2e4406fc51511c1001e01480c1000e037a652cb9119472d6437a856699432d640d74c9f851a31e264ec0ef19370c0425d8332993300ac28a85690dea1ab45ac8345035a0efc1038bec992f14542b546b580560d1c0d7841b0d692e962a08ba4992b011c6224c938a9a0154648c6a70395310e0298c42866f0c5419b4c8f89ca323634086e2991710d41ad46af8a32021c012821301361abc1a24c89886e041a643c3c3172929ce19082e0949729cc5254a778cae2b5a539ca7314ee292a623c051188d29de02e8a7507da0db42ab8a76990b155c1b64ba5974a2fba3e5c157052211243e54c838d5a320637a856c98ff0c9c26f8aec98fb0a2c62e4c7b8df615b263cc51318b931de35686f5171d31d607580cc97d300945f4451d8a3a0d1a639c03318e3149c1ab4c6f85fa0cca636c259019931ae3c9811b0f6d31a612e80cc98cf12ec0c64c65896e314e21c849107bd15be1ab83550a6210ea2b6c56f09ee15b2539ca7314e91bb621a86ec989701741b34c2989be0692611c3b9012130664b7897109352fe6319867a974b2e945f54bef809a31025f5c5130ad12fa61e28b9494e70fac5394b1d89b22bb258bc62906752bee1e280250a262cbc5ca4729896a0632326c50f0acd001e326800686d7154c1b5410b8946042a38ec54117d51c5e0238be88e2b0e0c5f747138a822ea2388c54118951c3e0238c288e0b01545fc470386fe30e2378c04318811bbe14787108dd3011c0e546e780a2306236fc05518451b7625b8b1c830705cc0c1419982ea066236dc4bb162d06160b98184830f05cc0c346d9855a2bea0cbc175032d068e19181a2836b09240da46a98712314a32ec6a90cb91a1e37486868d7f1ba4373469f8dd21afa322c69f0c8918ce36f86328d731b7c35c464b8dbe192a35ec7050d791a36389868c8d031c7434042c18e3a0b02344c7290d111a3e394868e8cff1c0c33f46d78e061c3a12ac71704a918c638b86308c8f1c5c323462d8e2a18b227ec6f109f91b5637784fc88fb1b6423e469b8db611f2344c6d508f91a1e36e847c8d031b5c23e42c18d360b0212ac68704a919fe344825483f31a040fc46318cfe07e2003c631000d18b631680068c6718cc0034c1d82f630725e1c4b517852ffe02a8bfe98130e046044bd18a362f4258cc3171631196e0bd865a819b05fc06645b98c0a16e230ec6030c39187e301861e831705ec0c5418d82f606320c9c17b0325161e3038586833f05f40cf41a582fa06920cec17d03392be617b8af89863156c6184b8586422e1205ac6030169318e1ea835698c30b5416782a498bf047c00a4c4d8712313262ec54118920732113c27705c1088611082c7044d316e067816898b30e6c1b44433871210ca62bc55b06d13156221836698a700a42194c5180ba2d962ab83688ce714fc3398b6517b930462968c10960f0c7458346b584ca041a33ec69f0cf919ce33986b5039a0d7c1458443028915962888564989f136c5b94c4d80522e3c59684328d9711f4365845298971664624cba50ad5166e25d859a8d871c7436144338a260472217c433085d311e2a08c16988b006c0ad80709887111c1af46cb8d961c4c36c4c418a82072a61fc08d093530f62898c3b8a7615a261cc51117b92eee2bf8bba986f)) (q (ReplayFast.packedGroup 6 0x604411882d10de22045b1885d10f120b6416856d0df60aac039815f136920b649f817f02f606045b1882d1146145400e856d0dea1bec5ac82ab035e2264132814b02aa056c44f889b10e300f457e482d905a217667c8b59190120b60c0817f16c631ec416482f87a601d2416c07302be25a2411c823127d20a6024835e90472504640817f03021ab45ac86a90ada1bec1558ce510de21c4693887900760052410c52d0d5d1fae29e856a8eeb06f410e46af87a60d5a338c0490867057c03844258a0a1672002c005127d0da61e28774800b255c6cf82c905b6088c24c84871b5a00141b48213086600cc1f184250d5e36bc4ea86711b461dd2338c3a9073e276433889ce8d5f084c3f54425892a121c019802f087212641f18369042620841e4882d084a24043578b6511f11096212894e904300cc4a246718a3614fc1bf86708d63021c04d46af8932121c19f837307c620a2219c00510e90da600b8499090e21bc0198031005e0f8c45488b71146226c1b488b50866368c44d88a9090e12544588439084a20b2219c89b1152121c24a83a916ae22ac458843906e6109442e43698c3619bc3588433116102661ba8bdc812b0dbc2b64005914236b46cf801705920b6c1118005012a0da404c80d116562372068c0490a1e0e0c68940998092084c00b808710421abc4ec803f007a25dc4828bd10cce19ac337862d0c920aac04c80d100d91abe1bb86ae9043143c1c1853f19dd0da600b8369042627d44108683048d2086287849902fe123c243849503021ab45ac8bd118322d8c4e785f587920e341a243698932121c2ab836906de0e5c1f185f51656084c46987eb879220ba2fac6af13b231ec6764095800a084c6cf8095078e368c504803f14ea0df667c866b0d0a091a04ac499090e0f8410982c905b6088c3ba4005842636b46cf801705920b6c111849902f6121c16b85f5034e146c65e86670cde0aac487882307c200140248d1d00da0ddc1be89d3141a00f414388fd04de1fac410809501a218b2002c499090e0f8428d8cbd0cde0aac33586490cce084c00b82c905b6088c4f5836f000a01b400b817b0eea1d241e38da3012a00f431680d111f90016002804301360f1c4bc49eb8a3632f433782ab0cd619241098d1d19da001404d83c71b46235c4f683990a39208e2fa851b197a19bc1558dad1b3e005c5ab88231a3a33b40248047139b235411b898e9047243c28d8cbd0cde0aac00b882300920ddc1c0806d13aa00f44808159137d208e164821305b6088c4ff81a70592121c16b849513e20e2c4e7803d050e23e421d826f084e208a487c51b197a19bc155866b0c92084c00b890f013600140438d1d00da0dbc2fc8a210702057c4dc851d11a1245648a89ed072227c248ac37d07022812487c51b002e0b2416d8223078e243c01e891506de0e8c1cc8d1d009227b248ac213122925e646b851d13d924561df8b710bf2173441289cd04d22452487c3c90fdb17e44f545f58426367c00b82c905b6088c24c817f090e06044bc8db116c600ec0db83e3121e1fb41e489b5131623dc0ac804700da18fc35385990bea279a3f6c17b0fda208424384951b66037421c882c9b6723dc2bc882907162402487c48709320f8c0bd8495087e36cc41087ed105a170406e890e9b670f244da89e311ee09b44124db180d607ba4bccdad03be08dc6d982131b3e005c4658db1010e25e4320864701360f244b683a31b6925e600b89791a4536d61df84029b67077c4b446af87921aba6d8c2c905b6088c24c848707c229d41e387749b5f36bc01f803310f136be440803112d936b616d82d1165608fa6cec15912d125e60af8972916f25e46ce88b692f3083c10989789b57324c3334da99656369e16d82d104713696185832c9b47368c1e383c31151368e45783c913a5368664886669b3f05fc0c080149b3b08444514899830205f469180bf1131366e04b81849b3313742f4813b08b9161630385850935023e25c808f0116126c16581909b2f128c69b4d95826604e400a4d9384fa36021e5c49f0795364618f84dd027606826c7c31f024e06726c6c4dd0252067a6c5c4dd025206826c4cb3909cd361e29886ed06b2361605281929b071244245845c9acf197c27246bd881a119c21544ab89561af46b34d818a66070a6bfc1d103dd35f619282418bc2136c30e423d84820b3c11e4d7b81e230726b7c3011add35e60e782a89aef03c421c4d75825a05b230fc4d70c460c9430f4aff896a2bfa594cadb0c211c7e18b8b2886730c5c17e862906711b16362871e9ae70c4c26986129ae3135c2784d6f81de062a6a2c0cf1a8916ce2d984189adb0be419c4b4f816e2d3a6b5c5e30c3935a617e83389acf1634255860c970312ac5c04d658b822c9a6b1c5330bf90f2e1d983ca8d8b1b142154d6183ae2f526afc30d0c21357617885c10c111b3636684529ab706c412c827e98b7043462d4d5984ae0a0a6abc52d06b135562e8810d055107560ea82a29aa72c043054bc7978e18426a8c0f70875353e25a865b066600d404e80e100292c9e1788b270c11353629883568d8f1044066465d8cba1b1a59ec31b0c4a2cf26a5c2f7095e16243054d4983620a026a3c40f08b535162dd82829a8703dc1414d41880613ca69fc7230d7e138a69ec315066934ee26c8af49a73) (q (ReplayFast.packedGroup 6 0x255c0bd813f172a0efc0588207115619041558b590df6186c61e8beb11d214f4214885c915701bc02188c8827f05f435986ad0c8a1bd4037807317d6010c022814b0a7a231447182a1027d228606c81ae90bb25f44c1897f0b5b15fc2d6852b17591bc6411869b006a05c4378806f00e6011c46c88ec8de3208c34d8037006a00e40b880ab05561bec378885d008e237a42ec2ab0df619043568957131625dc476857f0aae10a45f589a50a7a14ac4d485ad0a151bc64b689650a26343234dc1710156208c4ab817f0302241442e83bf07b21a6c450806f0c8218fc35686a7172a262c378801500c622aa450c17f0302010400a469b904605c442e80ab120a1a6c4ab83d9077e190415586ad0df62e5468a898a90bb2efc411469b80de011c49d4171815601ac056c017120a07d2055c82300d6255c45080ab002e007c00e80ad07ee05c431ac3d9128905c60bd81810166086c42e896c815b266c4ab40ab92ae05ec0c0869b02e202b449f80ab1116081c10d86b30c6a29d2445c3bf10f2263a0b8c69b02e2190444541718126255c24c817b091e121c24a81810d5a2d6445a8945172a0efc05982070436186c0b88c18916b0fdc035895710bb0ebc608469b807200dc491869b077e22d4356887910b9248e01b8207116a2d6430d8936916b22d4320806e916b0124023804313991a6e0bd80b082e305c4024853f00de18fc1558b990df61a6c1af46358c6a186a450c82302f620b44bc88b513f614ec4508c3d0a261bd437d86ad05560d1c0378073083601140a58923137205645fe88f89143255c0bf8181139e00e400a88a10082339a45ac09312ae05c40bd8181009214fc03786410c7e0aac3568b5917321bec1af89b3138e1a6c4ef88b507b2186c10380b28d37132429f851319821a6c1a249c7899214fc0498171007200dc4ef897d0a26154c660869b87661a6a4d9c95707d230f44cd8039006e21724cdcbbf131f0f5c1ec89d292f3255c0bf8181002e007c00e88b511420fcc45580610029228624c817b091e121c24a8181183222844e748b582f606044ef88a112f922ae0bd818111a6232c450c3d9105f086c059482392f2255c41788231366271c4fa482f905e00140308979008222d445088ab131e0064684806e914300140208979105e018402f88b511420064037863f0d4e2e644cd8c411235266e29f8c431882265a45ac9f5116a266c00c854d198d271e1c989ed06de0e344a089ce937b081c12348798a260d12374c54d0dd120be00282db05a2074411c4823975e208c4d989f511560e4c1c689ed139e20bc43c49b387060e0450949ad85b608e24bcc2d1000a018c16d8069047125de4cd89a1187a262a4a6c3971281228e45189d892830f4c5ad47518ea2271a468c12f02d11d461f988d08e931d243a883f3141524fe1eb8bbe925f054c1468d231756071a482c17f030201a400a470d8a4200ac38681ac9203054c03948df8726150467348d789a6066246ac92f13420f7c50c48a9895e0bdc305488995ce0cb2411c9b3070626b23a8c3ed07d627ea3a4c499091e121c24a88d711be0fa446a46af986a2fda335c3810e090f7e0aa84471a510016411800500fe367a04bc5910a150016411817f030224040028823012e0da44a2893f07be22841df8025126e083c693866b0c921ac43574737805614844548d268d5f2cac46443df8806025a1b8c97d07e6232a1b4c52d00660e94357409790460dc404b893f05b605fc164818103ba0874444801514ea26f416482d7005e23f413f82690edd025e24c848710460dc44bc83df127e0b6c0bf82c902f60b5c0c088a103ca077410e8015005e01fc03d827f012e0da41c2875111ee1d2439b80d50edd0da64ec8977041e0da2454cb350689037e06f8cf8911322bc1078a748ea325044544371905a369c1b888230ea225243b9c39b0a391d46411894d120a0b2416d821d1112126424383df114225144a983850ea10dc616482db120a08744a688230932121c450882d111225e41ef875106f60dc44ec475182f6367c03f80978f461d4404b877292f305fc0c0803300292226002857f05920b6c482821d11112506107896c921f0fac4694905904606040bf890180620052479cb2b11bd2376480815f11e523660ad8996916f13dc0e548a38716284a449c019003e22a2445c06f111601244dc488b80de01cc024815f13e1208e4118dac905b0b6c168823a904700142bf882d1046222629185969047208c4a948818076364a416c82312a6153c002857f091e0b44440882d092a153c16482db043a0014297857f05ae17e42dc850a910300142bf82c905b60874297854f181921be4378377071627c2437c9cf07022752411c00505b605fc1648181104621bc444888116c60874417488186de2d944408885872a0e344ea4881910a0dd444048899046224c444838f1115224e411839507262812437c823127e228c4378395116225cc1bec20f06f921e624c848f090e125460c88b713f521be451893f10de224c43c88b78a7614546518cf89147208c0bf818116c6228c44083891115228e0c0817f16c60dbc1c68383139e228c16d82d1168a0a22451c2db05a208fa44fc3f311a5208e411894e9137286461e89d49133010c46c482f8a5a20ba42ec9cf12da0124679482d8c3a169a411c93f02fe) (ReplayFast.packedGroup 6 0xeb24d0c2571337073c152460d894e18324cbc25b0b71261e2ba8986932706c4142498f8bc2313a4c5c2590029261e2e585fc930712dc1a4893f086d25fe25d8192918b12ec18088c50db60ccc0d1859b12fb039c00a49798666064401a80ae922b0644199803517950a1e48a828692ef22245c1497389be0c9c310496f8b4a142a459c4b9116525b60ff8cd092d30c2458949658c7a0cb24abc5a319a1254e086816892930c044624945823613340cb493f89220f7249dc0f7087924de0dc81f6925f17442fe4923869210f248dc5790c01076628585dd03b20a9248ac2d50449243e0fd82248bbb17742f3850a92170c0419941098a620422334c3750cd12416023892e811f05ec0474433808e10ca338c3810ce123f62908cae91f314fc66048f7870a2bea479c385174923b61c48c788b37002c2cd48af8b9a22ba44cc53111312086260882091d314ec5fb48e58a221faa471c40f1aed0f2e1fc83ca91bf134c69c48dd85de34da46cc2ff1a9106a61ca8c94823b009c0d4402980520472026c04d039512b617984ac9157134c455489f8622227a399c2f70e65154e015855291ab015468f48d3894e3572465c38b180110a601484289193016469248c5897234ca226c05308991b6e0bd86da834705f40d148c185fa063a34dc52f0d35031e13b80c68b4f14c42d348bf874e31ca45ec03f17b522d61898ae50e4e22d245cc3191b1522d626988ab032e1744086845c895b12b46cd48b3866606440458b42916303ec0c948af84ae2f32455c3130c21229e17b84af0cae2ba40c18d4515f1228e25380d705ee060a450c1cf17a9227e2658d309137135c190861c91330d4c25d8d869127134c5728727032e0a44308488b898a1392442c3031a9d21d62f182a690df130425184e490bb22cc458849a905f13340888196905b1394411cb770c2120862318b0c8fdb0c7469547518b9a35423a4c2ff036234d46a44733895e0612386c5e10bf5177e2ef8c0a8de30c9c614469b806e086c0e14669803e144c38a853f0a262f7400f86f50de61ab45cc834708ce20a2063c0c70b6118d60238c408b5b1ab45ac86b48b4f00f46454549874e30b224cc059018a058c0a243718aae169a168c4e10c550b361a483b080d30a3462e400580d221d4002817f03020b3400a40b38a4202ca166c05b00ae369a002c009005a0012059c02b059902ae0158521035901a64ab80ab01660b44034886f01622452059c2d101662522168c37116560b44055890513590dc605582db05a224142d640b3815601a44ab804906e2006424c80b3115e22c4453815f00e618fc5cc8549117a15441f488b9177622fa059c371003a24dc4ab80ab06e2007c0bd8181043618d40594499803a007c0bd81810162224c4b683d7105d0dc6055895706e224fc24c837106ba20b43a4817d0a9f01845de449986e2255c03485230afe16542cb83d7040e086c24c895707b20f5c024854f046e1c3448789d28a9f255c1ec804900de1c3431f898b0d4e347a24cc04914ea01bc31f86a707d6232c11b8d1f12c90dc6002895700d20dc424c805f00c2148c2a7857f0a160124037863f17321a9c2d38d1f123611342ec89a889330b6c16882390a4615fc0ef8baf0b2d0dc616d82d1047e0124037863f17321a9c002806100be0dc41af8499199a246c223899689330014030805f11a90dc62a2854d13410b361a28b35035902c61d18820815700240028037006a00e400b80ab01621264334869b00921d443788733059a0dc2399c89f13bd1bc60048005006a242c1f988c0859b0cfc0ac82cd0cdd1a6e4e788f912de121c4dc4669801200140be8bbc89330024002803910dd02c60348009000a255c291857f0b2a029c2cb40ab80d200240028037015600e400b80b10932056c03986410d5a2d6433489b519c225a2334c009000a00e401b80170cd225b4214897f0bf2261a334c33f19a61fb44f1449993aa25cc4df84878a4219a219fc521197504fe09f873901ae1d2a09fc0dd01b21cca058c009000a00d447240ad8d66191403940ab801230cc034c957104601a41b78c11110a01a4411895706de3044451406992a601ac05580ad016202ac4118069093204fc6d48957131e241411b8039006a00dc46988f712da010c4ea806f02b619046808b59067e278a09fc823015601a42438905007200d401b813e890f208c05580b100d212644ab817f0302121c5b1869b14ea264c0b8c51502e1121e4c58047090d1a6e2968ce28933255c4c78009177d01a605582db05a201a424c85ad80c608e224cc0691b51121e037863f05561a9c37d8c4112ed05c6023871280d3208c0558905006e00d428980b112ae16b403488e911fa30f41eb890b046e2304021870d040e1402034c0ab120a208c01a80370a2616b4058895700d219043568b59111610a4354817112ae25cc50d833f8c3614ac103807482e30cfc44d4069920a00d401b85130b5a01a403780730086056c44c8237187a12642478487092a23ca058c82302e21a6c01c8035006e1bc40588237027e144c2b685ad8dea1bec3568b5905560d1c03988dd1142367209fc96d11ee14544ef853b0ad21bd45ac8b91136902c601c8037006a255c058896d11ee234c28a804300de19041558b590df606bc2b4826f0a7a14ec4f189e70b5a277a058c037006a)))) (q (q (ReplayFast.packedGroup 6 0x11ac238846f10b509fe376827e9baf0bd43044dd585e606126e9c12f183d213e071884e9ba31314263876c973b131c5ce4b2196422e026e5c30b105d0506032814095c7229c39982d515c52e6e1858b9a9b731b8c273465f8cbe139a2c3c55f0a150d5e01c835686ab372c6dc4205840a161a143c28706a9317e1798182815f208c2734013802600340574a45879229125e0cc5f17812ed617c8bb498eb104463a4db99b721cfa6e7c9b306653736174818498830bac6204dcb88e211b43a04cb198be2f2a5e3c73d08de1e6a427c41519611f4624f849d0f550a665e382988f9f1f443e7846b109d1f4623784630fa137261868b00850f00fc143482d8e6a11bc3b34419898a20b212cc25905b2096c20c4dc78602262c4d982829b8b12ec1ee475b8eb61d1c256876498eb096463a4cb184b232c2212c4ff0849370e4b98327186206821a9c52d06a5197e32f81969acf131c6b3819694e7180c12b8a729b830144034428785fe00e401e82869803017c0308c009b7f262c1704b0185d62c0459a4dbd95d22e026ddc4c70616139c32f81989b7311bc3d244ab8b1a0bd42554ce78b8a339a6dbcb4102dd36ce58d860a9b6304ac0eb82a89b5f2ef40c94dad81e2064a331c30f0cc5238e25c88e29b5312e40c84c61839e31843f64baf917a070c29783dc836706cc5d745b5814603b40c5429d853a16d26d3c00b001202fa2dac0c90b6a098a699cd330675364e25d80ed1b2534a60908d289b4717346a14d25825a015c0b64165805a05924bfc30312fd0c5e17d831704963492458c4b90606028c4584d9d89ba2fca4fdc31d13f509ce17282729b2702940c64b7785d6182a38dc55b0e35198e331869104a20abc5bb4a0b863a073c18984d31142282c1524d098366364a2dcc5a10b712c0e6848b0287c312dc1f18d9d07c1367e2f08bf28c43178c3104d9d8692101a14bc2af052d366e2f78bf29b27029c10e4d87963e1a8a6c2c5b7082a098a5b8c31316e12c9612f82a48ccb09240e7831d0cc916e612481cf063a2c9220bc4170b7135de6a486129adb101c5554d6b8c0a09841704d5d8b82129c06c8b269aa3168430742cd8af20b32695cb0315f2033c6954d4f9a022c844694d4985ee3522588c2b3162223726a4c72b0e62351668f89649793044c5e442a784ba0a9a36cc5d50db134e61c08d378a9a1c5a553ca83154e09ac53a4d35858e153a699c0b5046231fa595c321165534c616282a6985b0c7c6164bf980aa2fe446a4d2d8642178c312861c9a5716ec57546db8db6196268fc2f71a3d34a612e88a095c3073c126831915c12f2618885d51792227a693c1d7047108a61148c6093f72b943938a0505aa27ea692c1fb163e1cac33089fa9a3f195c5748b031a2b09b457c4d138b9217144b74d0984de2be2680c2ef095203740c14cf386120cb258fc2f7095e195c5748b1e93f70c4c4fd4945861e251258fc733163e182a2a8c5510be133be32b81828c772be425787230c762372673c5c90a1500de01b803504fd25be2d1896e99c70a0c01d82808a9f08fc2a7823a99c3003c00480ae99a3134c189819691270c4c44948d78626235a5b8c32d15ce2dc2663c2f90e3d3306100809f184532f62948525050932ee2078caf86922cfa64ac52b0b2d070607c81c10509322e032823c990314bc2cb4c7984ae172c2e381d89807181c6014137881e12dc1a48436826304dc098801498e723240f7424f861e093a149c31109a622ac149819698bf00d401b828496c312dc5b049bf89760c044df497d85ce0cba485c6630db7194c0b0459b92920c040bd84bb193a1b6c2cd897d12152e5618f8b9481fb173425c80fc940b134c1898ae50e4e281262ec3211ad5313e13f85330505075618f81d481fb03f45754c41861a0cba61ac31b0c4a35b2580cb01065d30ce1e18552985b137409d81a496232c44196470183f6092410f46f78e021bda614c4a905d2035c0c14c0d85fe06f45d74a0b8ba204345054c0b89160274048499785ee2c0a209c4130bb6171c4cb4665862619924f6c2f713d9300612b82a297ab024c5ea4bfd85fe03e4051818a97b7195c39944198832126a504c4cd0626227c08d8a0884eb09d4170468f8d1e19525eac63b0e652f3612b85e305492efe2bc81f28ccb07ec11c8b25016e168433288d6866b0c6419a4bbb805e0a12332c6651ae5075609b81d4951318ac5444baf81460872586c46716192e562f4813b054d2dde087829696e3134c5c14afd84ae279c583860515f92d8e18482b106592d3e11682a4968b0964062827e966b0bac3044b2b8bde188257ec257160e0c7430381d895f704a40b44a218b9a03dc1424a1b8b9606e41424a19807210e2509c05700be059a506c12d06c6117a505c8ab141319940cb4a05915634b40cb49ff890212441f149e3861a278a4fdcd73169e235a4fac96112c62c1a4f8cb210e6527b65748657095e1ccc30580930b1232ca4f5c60703fe0b824f3c2ff037e172c14049e38e321c944efc89312c927660928c5e92ff02a44bf49d5837e172c14249d3823e1b1a4e7c40f14a1093e1278698939b05fc12c8b04937312bc17b89b9030526a605e89a8938f06f40798284937f03e46c249b996422be24dac4df15e926ce07380f9002926b6588832e820700d408149a9817600524d2c3af07a6) (q (ReplayFast.packedGroup 6 0x220447a801b02990f262cc81e90006270c4c4891f052a1a9c3798541043219344e243658032143c2fa41c787920d12001c59903d2014c0e384f90006267449580470a962edc0a9867b0556193c4ed801f00e20dbc384870f04ca19441248d810386288c27f83650ddd1946004803b120e31545f2464f83d226740a98249117a099438740038b32071c27c85d70c9e267c2878003072a2662327c53d09f22edc35386f30c9a175c4ac40038a7a159c00180470e21000e37d82ab0de6193c48e829102a637bc00145d78c0e19421b8c6070c060dc227cc1e900a6223c43e8873052a1a9c37986790dae0a3c2a080530ace13e42eb84491119194610c8c80838f16640f48053038e1944447887d10e6225c2a08c470ab61a9c6f586f311062e3c44646518c0e125c16f848d090a19444ce891d135601140a9855b0e3637ac299898d134e210c4cc86b10c811946328855b144a24d462381530cf60aac0398395143d210e1c68cf08ca3011c30386051bd6142c28685330ca2210c2a0804700d215ac490893312521ac437a48438ca224ac4ed8a2302a6007c03886df8c822854358c6ad1195194632889db07162852328c395071a275a0e3c59903d20b6416982a300a61ac46f581c7145a1b7c328888f10fa327c44146518dbe194442146df8c0a180c4958935124a24845ff85f108860d7c5fa80988ca30a340a986510dbe311c4fb46518c0a180c33c867b0ca20aac00180710886007c2f889e89087267448e8991131a054c3e5c5131a1d1ac6029859903d214e4358899d10fa24744c8838310861f2c31f484382a60e0c03947cb9732310c4cc46b180a616640f486b10aaa289444b893514060e0c62381530df3346c33d46b180a628b42cc81e90df20a34439892b124a0e0c35886fb055601cc385c15f12511be629c81cd0d4e1bcc33c869709fe07a402986070f961ac412485970df21c2c447864d11211be629c80530df2223c5fb88908df313fc29c81530e2e1be415a47cb80a627dc4fe8b6f110e0e544f9470b80a6054c1c182b50e12099445e46f984ca005c0e146b190e624ac498838316dd179e50a83831119166602981f50ae6014c0fa85290847181c302850a838f071c44689f306ee275a0e3c1c711060e044e841c786e60e2c443405383ba079c029836f0846071c39082d905a60a8c16e8605091a180c249845b0df114be4e0837f1375071e21181c700a607740f5859917fe0dbc226852f13e633a44dd8991124a280c2248be511f610d42fe442380a60dbc2118c310b33079c0ee81eb0c0e18142fe85330a16155c16e82d30475108e0f381dd00a6071c211844d1bd6123424985e508b10d0e1a1894a8847108c5ff844d129614be1bf837b1332270450f8a0700aa1ac42cc4423889a108c6f5444d889a0dd41bf89d6889b27cc1c489d088470dbc01882dd0596121424984ff068627cc1c4838f0bce27444f7849919d20da4631843b044617340e1434386fe25420e5c369144d071e0f5895480a707ac02981cb038e27da0e5c05303d637b435381dd11aa26720e3c1eb03ba079c0298ded0d4e270c4ce81c712560b74169823b16ea358a029cded0d4e077416982d90ada1bd43568c890546014c2a08bef0396181424686030926247c4638929084624d41a1892508b601542f88ccd0aaa24c21a1c607092e0b7c24684850ab61c6c6f5852f0a66248449689330686249c1cf828888470a3c0e441cb80a2072a029c1dd05b20b4c64482a303ce37b45cc82dd0c0a180c48e842317fe2644029844d06be26ac22186f98be2155411d44239912077448e898905b20b4c1518ded0ada1be4369870b091a124c211855b1356266422e844905221f2c04088428847324430386051bd6142c4c68533134e108c4d582910b52175c6f7c4491331108e3028603084617c2648c6070c0a180c29c853d1bd6142c4d5898d0a6617c44d3842388862664211815708e932262b686f50d5a324429c8541191132466f68def1922077449e4c8983ba00c43038605090a124c6f5850b131a14cc0dc89a7085232244774def9bde2dd40ee894b00aa24f26f7c1dd1bde37c449e4d6383d6181c30285571ac6142a6f8c943051e257a6f7c1dd1bda1a9c0e4893c9bdb07ac379856d12a932260b180c5191137ae30386050a6a142a1a1c51708460f0c1a14bff8a7e15044c84b7f93f20da44f74a07942e0da4503470993ee276c1bb888e8dcf015438946b18a1e1bf20d6c2110359026628980988d270c2c2638b7e8cef1a8c35286498cae2ba435f810b82162be20e3c28d00a2071a27dc28d056a1a4c27d86a70dcd13ee34a86930e121a9c27d404d809a1ac43248676971b2e345ff4c17803a01ba5d9c54d176513ee2e184fb182d2ca618684cb165231026f4c491090610da430c8330b1a21826f3c7ad0b1a1de26f2c7a707fa1eb2057c4c5015d378e25b84369bc3043c1878d669bbf12c45754ddd8016002403e8db6980b265c6028196905f2374602882e979309445e44d4384ae350a6edc32309be31fc6ecc1a1023e26a26cbcd910e9935ae251875693a7234c2e086c492af0bbc0c14671803a19c2457c0e513a5080e1018956882f0c0445742db85de365a130c261082d0b2616d80050b120b24111467380aa19ca66fc02b19bd05fe0bf8d6a96f313145bc84e490b7) (ReplayFast.packedGroup 6 0x166623f83328b0f18ac559458389b6126a2b2c28f171915561b98a328a972a3c54c8377146d14ce263830f0cbd14a61f48abe89f32c8425644c984ae229a252c6e30986139223ec30d06590f1e1e38a92889316ec06789b88853024c4f888a883770e3428981ba847f2fa41c28b2e82a715fc2c1823e80df010c1c9806e808b011400e815300e110961e28736838f14640e343f387e62ab4550837b1531108e2118a6708922a72211c447088a29aa210c3eb149d06b628d81ac87e70fcc551837f152d0fce1c7837915350fbe01583468793310c48f43658dee23a21aec2f7162622a214ac37113c1086663b8b9e838f00940e342178516110c24c41bb8dea1bcc37d86ad17320aac29f801f180e02b44148345081a13241d984a50d9505de024801b02b201c2029c3ef0d1100661d98c8c8007000c029836f169a0062029c053003300644a540ad808a054c4214053800605340dc81bb0a66086410b805303be02b40bb800303be014c0a68533042e08640dd81b9015a007c511892b008a1b7c0374177852a247c02281770ad90a562b686fb055601cc480870a815b1214249843706ba007c4e18a23142a0a540568b9e86bb007c1ae89c91382320c5cf435d99ea0a560a58bcf0b3108664a382178032000c29a894b029b181c302858680a7014c43b401980a621dc00c83830ada000c0a68deb0aba1bcc5cc89511812257a0a6c383009205344db809902ef007c37d82ab00dd05360bb83830a7e251c00f8669042e21b43e581590299085e289801f042e09f438a8669003e0e0c29f815910d2053604c86f50de61ab45cc814d10f220a4252840d08560ecc2648cb8842f14cc30285cf08360264596814c839309f434d41798c0a180c2ae82a10be105de4a38177070614fc024801f029a21e42108c390de61bec5cc82ab1052210c4a1800303be054c43583b3099212942dd847d0c7224bc58641778a220e0c61b414d8a260e346034003800600664aa85290ae6108a001c9430006014c00c814d10fa220c2a0851302ee221c5ba8897051e159c2a081c882ef026402a8541174d053600c8943000604340a6853f00920e0c4a3801f0a2619a404c86f50de61bec35686a71732301c1a2835f094a10341d984c902ee11f431c8453176e24f20bbc17702f218ca0a6c01900a6158c0fa8943000605344c68047042e2edc35386f304320e544eb42198a822fdc2eb89dc842f2744302860313d2085c22b855b186214342f8836f18f905364a180030a260e3410c835d029a1ab437a856b1a1a2ffc5ba89aa829b250c10c838d0a26053415586fb1a1a0a520a6c94304320e340a68365134e10a44774365808e1664421414d8a26007c1c68c070836000c4a1821906ba00ec0628295008e0534421814b020e06e44a58607092e0b7c24684850e36287a1aec38d0a2614f42b586f50de61ab43538bb7052b269c465899884330e34289801f0c0e181429982190a7a15ac37a86f30df61ab435382ab180e0d145db841b077e173c0db81b104fa1674477899f02b20d9403888a500862f2c46742198a660e342898607092e181416f848d090a0a54285871b0a7215ac37a86fb0d5a0aac6038219083609f42e74295871a144c00f89911a1a1bec155814d13e508664d58913008e056442142178c0e125c16f848d090a27a438d89d08033250c029856303ea0a541e4835d000613e40628219042e006428785110bae289a00cc0190706343438a86fb0296057c155867319da017c46d435d89f210d41ae421780a6158c0fa83f31bd6143c28888bb144e085c1ec842487e7250c029856303ea0a541e484f904320e0c0248deb0a722ea210ccdeb1332086400c88a5042e22f444089a70e061bcc5cc8c09135615544d183f307d2233c4ca83d5196108664cc815f0aca1c5410c85111102269a27cc4f911de006c2eb856489f316641c180491bd6152c27c83830036240c47f8c15122615541f4890c8a9716641c18deb007e17d400d854b1206085c1ea8c151796244c461855507e624322fac383009213e21aec38306ba37ac29c8535007e158c029860506b633a42e783af04fa0f541e9854b0aca1c5c2ccc15f02b2240a2b2c999133e057c28787148a97006400d889c89f3190c2b643c9852a014c43e805500a637ac29c888d06fe2e9c2b642959bd614e429a80530ac607d44a18607092e0b7c2468485052a21f4443871b112e0a3c2eb88910c9a072637986a703910a56029856303ea0a541e485d713f10f2614a894300a6158c0fa85350c0e125c16f848d090a1c6c2eb899f1576285c02383950e390a564a183c91bd6123429a84850c0e125c16f871b0a1e14e427c8295127913e628789ab143e011c1ca8712879326441e486f30d4e18d21e4cdeb0a72193214ac6fd176d05361ca84328007014c2cc81e9000621fc4c489c3123e011c2a0814d13960a541e489b717d61bec155884302aa27021e4c05310fe07a44e182950a82181c24b82df091a121429a871b13760f243798b99188627021e4c05310fe07a44e182950a8213e44e483c904322fdc4e244f98a8215921e4c48d090a181c24b82df0a6a1c6c4dd888111ea006c1ef89c0852b0e341c189b71376156c6f5414d80a6000c43f8989008e247c2cc81e913860a5433d86a705561bcc1e4814d072a27020a6c8e51392))) (q (ReplayFast.packedGroup 6 0x1284262886c80d3129c4e9404f849a18aa020c069169a087c0e5814d00d215cc2b180030c0e125c302848d090a124c1648c190a7e05e412981d30aba142c5f8850d04da2f7401e86f31732310c414835f123221ec020804f054203140b188cd13522d2a0e9c6070c0a074c2fe425380d2087c1648493092e000c2468485183205e42b981cb029a158c16582d904a6174422c883904fe17f2129c069043e0b242498497000612342428c1902f215cc29f81cb029a071430386050596180c16c89850aba142c5f8850d0a5a0a045ee897b107a20e437984cf08b617a408688350e020c4440f82990b16094c31741798006110c2228447130a05e448c42c980d2181430381cb0592074e29881d30a150b262b9851500d2087c0e5814d068622ec136853f17ba00f437986fb17320aac621894304d619c4499889500ca0b221a1c00305b20b2c140814d1075087e0e5814d00d215cc0018497091a121424989751382145410f89f317ba1bd45ac8b9112061bb450e88c319a606ac00e8023111a21740f08c111362084450b41cb829a01a42b981cb13ae2d3400189750a2a18144f988fd17ba099446186f50d5a2d641f785530156106c2e7852b0b1a285a0e5c14d00d215cc4b1821f0fa6251c0e589bb0a7e14543348bdd189a21fc37a86f311ea0b745cc83c88397145469081cb06e219a450083430056145430286ad16b20fbc2a980ab035e106c13285cf0a5616344fc43718a2a1814443889511fa2f7413286f50d5a2d641f785530156106c2e7852b0b1a22420e5c1cb12950d0e37a87eb0be6280a0e5cb671a421454302853f11fa2f7413286f50de61ab45cc83ef1886106c1a189110be6173c0f0852b03950d0e48b82dd818a058c01785ac843f2d3403441cb921223c4489853d0a31053603485730ade15cc034814d0b76000c28881cb12ea230c5a6821e852b14ec467421f93e614fc65189f306f6158c2f3800312ea06ac42a8472839705342dd800305b20b2c1408511072a0dfc1c78b4d12e2231c44389ef06d227e40e589fd0a76193437a8b59035608440f089ae8397000c4b8822d135e087c1088824829b072c4e0852f13920e240a68531136d072e1a182dd084e0dfc1c78389052a19b40e58371029a2dfc22643718a6214ac4ee41cb941e072c4f2429587120dfc34b814d052a14c41b88a288d2f181c302844d140227f42988bac8cdb109c1bf80030a762d342268a0112e21bb447d864d16ba2e42213ca1d084e15be5a6844c88e707844d84427800625d428a86070c0a14c4376850b120614e46524343872a0e0c1c68a1d13e61f3c4eb42dd911a22541bf8389110e1f3c44140698ae6158c001806903e50ade1568cf280d315cc4b1860305ba1f4c28a80690e3625442f9842713562624477853d17220574626866d16b20adc4c686d30dea0ca401985310ad618ac1ac837f09c2106c4c8834308e5109e4a180690e361f4c4a888e70a8214545c8815d04d231343368b590d2e1bd415a8d0d051e0e3c2f98a1113d20da43268aba80d3254449e87d31286245c28a848d09260a340288c4711da01a433a837f16b22e442f9845d128e1bb462588fa8687110c51e42dd8ae6000c42882dd12d6259c2a0834304da1c6c48c86fd188d0d0e001896b12ce25d41a1891902ae0a345f34343800626044ba82d905960a042b18497091a1214249871b087623ac213883706fe17f46188c1885bb15cc2b183430e3609b42fe8c310ae60d0c46d800305b20b2c140883b00060b64165828105ba1214249844d071e0dfc01989ef14022e5c1b4816313f210ec2b788fb07aa109c456822517b1236e2b18485092627044cc88c30a8217f461889f311fa275c0198b9702c610ec4818d571722285c467cb590dea19321a1c573068601742b18c570bf90d0e2b983431296250c4a8893d0e0a245a463c8c306fe22ea461c9c104d6287245dca0104d626ea41fc8250b1a20fa2b9c9550c0a181c2b948a585622dc2136c003114a25ac4c0826d11d522965d0826b04de23d22b9c573184d22760238c1690ab000c4ba8211140e1132428c0030a2a14444c0456f890a124c2b7421f80060b74165821d1822087a3e9c0031271146628c802b042223823e7c53102991c6e01780590593058c041418185661c6a01bc31d03f6095c58389cd03020b2401b80151802349a233c7cf10a2215423387d2912f09144fd488f87e2323a12ac2550d310afe12b8a0480a7132c206849d09c61b8439386c90c22183c22782bf00a51c7618684c509421c7243eca770dc521de17282b3065911f6174847c90eb0c54667471f85fa1c7a439c22b1a6234f2436c6370c15087e16e821e90d7041c0c940b3842202ca434cdb31ae5210e1e283c3148d1f2e56c84048e6f2a345228aa4843f000c10f42f385e6084c0c2471d85d62df238dcdcb15ce369238ac4a105d61a4a31ac63501691c4618d86251ad1006620680188e1f0cf4196470b87f2139a21fc4b7087d1c2618f8127199d19762e6893a8857340432e842a8e072c9c39282bb12c91bde17c8d588ddf0c9c6c546df84ae0c8443a46d786ee28e2195c2f10656234a365c2eb16c50a8e12b831505451ac6371867995d2234a32fc1cf0ca30c845e6464f8c5617ea321c4c51abd18d62fb897289e312d427845f58be602d22ebc3231b15) (q (ReplayFast.packedGroup 6 0x21c04d415b848a072c2ab823c81a3047455a8a5710ba03441b78cf481a30a8453e8b5b169a2a7406883eb15760f4c554411d94ae0734527811d153a152451d801b19ae29f45af806714d62414543411d82b62a040e68a4f14ae06bc5548cdd07462924010804d117e2d6c51d8a79023a2ac2026c04d14fa33745248087077e0f4c55d809b0c9619bc0ef8bd114f1013666e8a490746153402a8a7912822d6c55d83bf042601320d7c1cd0841056e0ad81ed1475056e55881cd14ae006c0ad81e903c62a1c53c826900db29f4527804300da190431f8b590d4e22dc0d741f1953a0fac55441cd94ae073402b806300c228ec54e8a7d00362ac4211838103e22e8c5d941cd95622d7c0e68a9c83e310cc54341cd839a29e40f58a3b03be29f452b815b003634e20e6ca57039a29f41158a8103e22aa466e839d14922a74558837b023b083c013815b009201b43208b59023a2a1a0f8cab114ae073453e81f106e60dee0f28a3a86e701ac1c8815b02de1cfa0f8c39903e10dae11b8abe83e308dc2948a9c839b015454081ed1476073454e839906d60e745548a8706e607c20e6c055150207b451d802710ba073469b437980aa2a040f68a3b003a017c0318a6b153a0f7c55841c580aa2a040b88ab503da28ec1b98171156a015454081ed14762a1c0e2801d008e01c4320863f16b2334c561837914ae1bb41cc8c9315390de60b88ab500aa2a0454381ed1476007402381c500e219045ac8269035e13dc38b41f180aa2a040f68a3b003a011c0e280710c7e2e642218bb316be2a720e2c15f156105c60e28a3b072605c20e2c5410a2a015c0f88a9d06f62ac40e28a870e0a329c5358a57018a19ca0e2cab1153a0dec54385410e0a329c0e2421582c6295a0f8c03300ae150428a839b01062a1c558838f194e37040e2ca5702c629aa02ac2151476015454e8379152a152412281a7038a07c21bcc37907162aa21bcc379149e085451d8055153a0e1455f851d06de0e842128ab5195629221c2c379149e085451d8055153a151c1c28425149200b464c8ab5074221b21c2c055153a085451d805d06de0e145aa8ab487170de4527802b042a28ec02a8a9d073a209455a8abf0716186c5ac86f5187a0e261c48ab08717081c108820f157629241eb8bec86f3085451d8055153a01741bc8aa911e6308455a4379842a28ec05b8055153a09140e2882504790dce1c88ab0842b01ac12281a7038a07ba0d5c38b156101560d58055147607361c08ab080ab06ac02a8a9506e62ac202ac1ab00aa2aa41bc8ab080ab199c2a6805506d2337455d8a491b422f420d5c667048a069c3558a3b03562aa41d481cd152a0da466e8abb0442085441541cd8cce1aac51d81ab15520ea443881cd150d1aae2a68055198a2272333cab50cce0dfc55846678a2a1b9a0d5c1ab156a145428dc8f9074f324c37941ab87d6293c35b8a49005a324c33386ab19be2a541d38c111576146c0d68211150e009c0d58a5704d61bb456146b78a9a01546d08cdb042f2b0c2fc8ac4839b073452b8b67156107362a6805505ba19d435b81cd042e2eca436c87100b2020c558816310da2a1a438ca6b038a2a1c154828d0f1521b65b38a5690bb056c5584855988629aa428c51303ce07845438a7914fa37045b38d0b14d6295c16e86f48847017c0318422907b103c6cc483b801a00240a246fd8dfa0b6a41ac30d098a35da0c1c4db1069054617486a10d462b9432b84eb02a2060a136c46304d9060617281809073143c6094837855e2f2241ac12f1b35143626e850c87a30c545b542c98c460b22129c3d104a520a62c8896c904b0e7c628481f85ee34aa3f5cc9d1189076618e81d88fc30bbc5814353863a31e2143c353050d0b5e1808dce84b30b5c12c4023804634723e9c4df1b851f3e078897e84830c6c31282408e1f1c3c272471b864a0b8237ec6570dc60fa2369c46910dd19b62dd866c877b10341de4215842a28fc1088a40889b113415d8d5c8d2f131c5c1467989422cd2336c0cf1bbd09fe237827e8cbb1284580464d94ba29941358a588a9709bc55c417982f2152a31bc12f0881189e1778b108c3b136c6cf460f87fe13ca303c081177d085610a821314e10a5e12882968c0b26a463f45ed87f61e9a2f5c4e10fc21f622f3c3f90ec916be2f48c608b5b22240cb458d8cba2d6c510458186462c722b9c11108d6359a2b7c49f0616163428245559b7a1b8a222c32308890f2631183c88a7b11ac272452f898209fa28cc4a109cd143620a813308b9141e2f685eb0a150fa6235886e87cb0f941f486810e56183a282c2eb1aa60cba27fc4c5093a18dc46944a989ae189c18d861c88e7195c5748d2a887710ec438843688a3173448d444d85ca0acc19686790d45111e57284ea888b136458e8aef034110ae185890b032d109e32b8ae9132e2c2430443ef861a10621e4c4b51ae10ef625480dd085501f603e80790029026e109809a86e3022c01a8aee86bf0e2c672434395da0b0c0c842d98a0a095c28384ff03b10b262f1889a85432fbc5d58d22853316bc21685ce84ff1274272426d881a130422842538b0202341de421f870e30ca0e9c541008e145400e81d3039a087c03882af1942343210fc51517a5074e2a085151891072e02e8c5882f305e42aa8a3482f30e2c1c08a8a829b) (ReplayFast.packedGroup 6 0x8c55a4027803a2ad402a8a8100362a54011c851156100760118a3b003a009c53e4023950e007453e801b152a007c01180390cf60aac0304039803a29f400d8a95003e00e402186b2807300e453c801d14fa011c00d8a95003e00f454e804514d6019c5588b5711962aa456188b70093006c54a834500520f0c1e28a57157607245244045803a29f40238d0480871914030403d803a235453e4039803a29f4023801b152a007c01180390c8218fc3568b590156334c103803d15522b0c292820700362a542a983bf0d4e007453e804300ea2aec0e38a4919c22d5c46a8a9c808729f46668abe807b006c54a8553077e007453e801f043e2aec6128ccb157d00e600e8a7d00362a54011801f00c1008e00d81ab1529007600d8a9503ca28ec0d5801d14ae006c54a81df14f214840f28a3b003e2a1c0f18a8100722a7402480231492010c32086ad16b2154c0d680ab007a0efc55d820715523094294404380362a5400f8ceb008a015a01ec01b152a077c53c852103c62a040f28a3b00722a7402480231492007c0d680ab1576081c1eb85008073006c54a81e51476007c54381df14f200e43208b5919a6085a01cc01d14ae006c54a81e51476007c54381e31502077c53c8ceb008a293c535839d06e22aa42128a48803b006c54a81e51476007c54381df14f2056419f866f0556348c527801d153a0e745548387090d00761bb81768037007451d801b156a00e40f28a7c8073006c55a801d1476009e0f681eb1502015453c401b807a29e400e8a3b00720e945548ab106de009c54e853f0036010c3798b9918860fac5358a4f02e229f40f083711502037c5244043807a29e428a803906de009c5ee8a9c807b00e400e8a3b003600f456184350b4e220413e8ad90102041201ec03906de009c54e853f156200f45358c430d72346201ec01d147600f40ee8a7c807b007451d8039003603140b1803d1586144402c836f004e19cc54e403d886a2d4a013c01d147615241cd8026803b010c55a803d14d6007454e806716bd007600e8a7900862ad40ef8a7d15620e04543815f0df21ba201ec043156a2ac400e8a79150e00f454e866b03be29f201ec01b00862ad400e8a7900d604340b68ab1150e057c293803d07322d7c66b8cc30dda0d640088a7d1586106c27d8265117a2b64080401d80862ad4558804d153a0e6466b8a7d19aa29ac0aa801d06f22d5200ec01b00862ad40268a9d19ae0e643768ac3003a01b41358a86809b010c55a8ab10702012404a801d013629f40398a6b02aa01c431f8b991886151455f8237149e0fac554804d03c62a02039c09b14fa006c0218ab5156202541df801d007a03140328a87002a19c403980850c822b0c32386ed07462aa4210822b06e22a0466c8a488137006c0218ab5007a026c5548cdd0162292455d8dab17a1026e1f581c5149d025600d8043156a2ac401e8cc3153a169c5618a8700e7147c00e867104d633fa030c4331561015e5358371149d010e543803915620dbc0af8cf48073158c013c01b0dda17f200dca87023a2ad4558802714760e5400d8a8114ae00e453c81d3194e29f429d822d157d00e608e8ab51562009c51d839500362a0452b81db14fa31ec0d440279562009c53c8043153a047455a853f0072295c6538a8680872ac40138a7914ae047455a8039150e329c29c81ca807f2d3453e4039823a2ad452b837f071e2a745548369104a2aec55f8a87052a2e42013c01b03ce2a0200dc11d003600e454e802714f22ad4558837f0ada1bcc0ee8c9314f900e600d802714f214d40218a4f023a2ad452b895d12be1dcc1cd8461157e00e45548ab1071e312c558841b08862a1c0ae8b5116dd00e629a846107362d6c02b803f079a020c625816908aa103c2168c2e8037047455a8a571476006c01c815b14fa28ec55a8541199100e608e8ab514ae018455d850f012a2afc29d8039153a0e0c02485690df60aac6228ab08073047455a8095157e14ec0308abb0a1e010c5278a570abe0344039856915521bec1558038812b018455d811d156a010c5278a570ab22a1c0ac8095153a034467a4095870614fc357817680e70e5c1444061823a2ad40138a7900c20aac37d80731a062aa2039c0951281018608e8ab5004e29e452b8039155225344a08a9d06de2ac40248c4480730e4c42e8072804f010c527811d156a295c0138061039a2aec04d86f516b233e430d8a49040e00e41ec8bca813728ec55a81af01362a720d7c05514fa06bc55a41cd9476015453e8ab5004e06b45ac86f501362a740d7c55f01a2325c29d836a81a30dbc144409b870633ea030c05514fa2ad404d8b590dea01840e68a9c80c30184656409b99f2186c0d68a49040e2aec1ec8bec808703440218a3b07360e940f8404381a20dbc04d8a79023a2ad452b8027008633ac68b81af0c820aac5248abb16b21bec29683d90c36081c03a8c3b157d073628a853f0acd06be08e8ab5013629e452b8027035a19bc1558ceb02b70e5455840d1813629e408e8ab514ae009c02a8a7d06fa29240688b4d1539034629f851518222aec65181ac813702dc52b85350136008400d8a49147607740ad8a9d07d62aa41d28c628137034451d81dd01a228ec29a80b7023a2ad453e8bef0cea191c0ad8a9d07d62aa41d2836916b6318c55d83bf1492))))) (q (q (q (ReplayFast.packedGroup 6 0x15c42ba850a80ab0c8c02a438781b201221c2c58510510e062078ce7030a0d3c6f1437f9772308a051c0a31b290df64698852836707ec124830303650dee04e835e86e307ec1248b0f06f230341b84379849206c403b8d7e86ef04bc6bc42b785ca0ada1afc12d06bd0dce0c982ab813a0aaa1b8c09d00290db61818481082a00f419980a3020d0dae26182b10e1d0da626e832315da068409989a880570ab42e0802a86cb103c25b875086bf048c00a434787f21eba1a2c12301c205a21a1cbfd01de213c6b7809d002a04b40b4405d860612e401e805d06650cfe04e8091090600f216bc09d05ad022e13e8d8d0252137457d816d1a4a03840408015011600f4240845b0e42117216ec0110012041a169c46f10610af63ef846f10c505160a282388557028c00a42a18bb225ba14fc55d0be10a6e1758d1f1b490a5e19181fb060609f400f80d1135227646058aec803f047c070801e80eb12cc27683ff00e90a561268b16852716244ff428981a212240708c6884fb0c0c2da423f9636234a11ec63309f907e631981f8843f12842aa84e68437195c571421986ca20e2038c4b500e100a60148736842f33f45bd8728842b0c0401a420f895e23720f8c9a9198107b615889768283174443a814107a1011e1918dd90b0100d625a8a6f066600d418f804701162c720f2c69f0795078e3318b82828b03240a241e1894207820a2c065028907865c081df966e1c2a0edc31302ea2b9439382930d3106ee17c8257114e06ea0e9c2571415073625786550e320bcc45441cb893e1c2a0e4c4d306260b9419786a10e4e184c57288d707da1c520e3c24b176907161618a048377198439588ab19a217440868874835f18a451741898ab6062208ec507023906b6086861c835717a443a41a98b9a04da0c4c36d16ea018c37841858bca176c285417785d2046c26685ac82e304a430e415f80f634a403b8014826304ac0ad405d831203ec09883711166018c02e415b813e029400a415985d61284381867882ab01f46ba801481570ab4015408f8156139a046c4dd1292103c25c817b011e2bac1998439031a172416182cb069a0a640d0808d1b29023e26e840f01d203ec098808f1b2a00541b1805c8263137420784b902f6067c57683431b2a0b4c61f40ab8156184a08ecd951b39041620a813301ce31b2080c3030315037e078818f1b2635ec162809f115e276400a82c314260672068c32313520672011c1cf004502ce25084e481632d0c60e40ad9ae602ae1f688d6813731fc28e87d281332ba432b89970cda2be204ac4d517e5020e5a0801506a210e203ac041093501ce3118d7c80e30c0c32d809d0666028c222406f88062f0a036c257172901361a4804d0b76260c6f4858908522e1a035c2eb1b4901862598b4880bb13746a3405785f22ec202ac9a90349014646e868f052d013625b89b915f2033c3918bd518a5012623788d300d21c8c23d86bf04fd00ae1758969166900a6014802a808f136409881a0808b0c5412688a11af2073c16a85d11aa208ea021c2bd041a082c4d68184807f00540808107013a36a201ec303032100e61288d64806317844b9402b9086290a014c73710860f1a011c72715ca134c0118196804f128469f88d2804b2b943938cd100473554455401d853e0a6c170401b8182012c3164001803a2ad400d8a950712000200fc59903410006558801f00362a540008a3b0df60aac1af8a86803f00742b68ab48003007455a801b152a009453e8ab11a16007c0008aa9073e2a7401283a714f900060008abb00462a040128a7d00aa29e4018801d156a150400d8a9511ee00f44798a49153a293c045869b043601745f68bd707b60b5a000c01d156a009453e8541003e006c54a85130ad21bd437986ad19262a741cf8aa9190e0004389402580462a0400f801d156a006c54a80270a7e2a741cf8aa900522aec1e180b3004900a600e8ab5004e2ac429d8abf00362a542bf856d0dea1ab45ac81dd14f200ac2a980ab173e0efc1038ac30a561672013c01b152a007455a80270a2615a401c8aa911ee292465f86f50d5a2d641df801f156208640148ac314ae012453c80810156081c01680130d6900e600d8a95003a2ad428986f50d5a0d1c20d86f31732007c1cf8ab1153a08640148c431586295c535816305ba03145a98a78804f006c54a802b004b077453c401f804a28ec00e8ab500362a544ad8a87004e007c54e866903760262013c01d18f62ad200fc02715522a1c00d8a95004a28ec00f801d156a144c03780ad149e29ac28e8abf0a7615ac11f86f514921ab45588d0706e2295a013c01b152a009451d801f003a2ad401386f50d5a36d443c402780362a5400e8ab50a262f742b58a9d003a2ad42a0803e804b007455a8027153a14fc0128a7d00362a5455881dd14f22a1c5b3809914ae1bd437982dd17322152013c03f004b00e455d801d156a006c54a8513004e2a7401e8aa90a82100c1df83d71492009465f403d803a2ad400d8a950a26146a013c03d004e293a01ec01b152a00745d28ab4804f01740138a790062007455a801b152a144c28e8abf0e2630f402886f514d61ab45588029042a020a01cc01d156a150400d8a950a2615a437a86f30d5a1a9c0e38a49150e2fbc6238a4f14d60dc452b86a91561008e00d8a95003a) (ReplayFast.packedGroup 6 0x4bc31b81d7029900fe01d8343007600ac2f084db0c060c0c0bd803f141a053409182ab15b209f45dc835f067e0c945b985a3036608c42ca8b14807f2b6401d802b0dde067c6f284a1011e131c27386e30dd62ba431e80c700d61e4c1568784807700ac01f803b0056136c2f0813b020100ee015805d011a138456c84050202012407c803b16960d8c02c83ab075e15d41ad4049818a136c181817b16d20b740838b4b005e2cac5c2804904be028a046c4e10336120402e830303162b6420287d10056178408684db02f6116403382ab177a032409a839701b2356c04640d9949a2acc55080a307da2aba051c6030c322e4a046c7d1105a0bac263830b09d616b419e8ae50d4207fa02ec02b0bc204e4099832709b6180c181817b09c2028c080805d0f9603645b48399011a2c12080c355033d028e05181008367140c1318b92833f138456c8409033d06962048de515a9067e6f28aa0807f18742f084db081e116403384b901fa22c4181819b01d200fa0cdc303066505362f084db0722117420a8394827711740d2836c81b3178428683270c0615e41d8802f1772041c170808d84ee17f202ec0a301b21162024c3b10aea25ba01ec1f319ee0eb201dc3210bde0c0c0bd8bfd14e6333c0fe813d026a0052015cad9007a023401587a10f5e1ea43c382eb07fa00ec20788b1071e1d1423882b308ee1bac31e8da519e61db46cc879480771e1c3da804908da0a5c6e880268057023401e8ad909420c0c0ef803b005612e4458838f09ea0ccc01f88b1071e12e420782eb00ba04ec2f4813d08be2d34220413b827605343c584710e75053626288a5011617ac273413b8ec611c439a405d91160fbc37185d115d22cd42dd843718e217f2015c4a100ba00ac082cdd300c72d3431b402b8056018c082819b05d613144f1808b09ce0ff43d288d30efd022e18686e113be1baa031c2eb061a1314445870f03660a1a02ec35511161b8437186eb15d218f462082d7112e067a01dc05d09ba077c046803d06060bac04585e9185a2bd46cc813b183e14341aa848100c61c740a682ab048a16241c582210076064a045c4a1011a077c01e808b05af0bac18684c506aa222c38782870dd618f40ff42878f1e13fc3bd41ff8d960ab439c41df898a023401e8ad9094213843cb877d0f320bc41fe84e70dc62ba406386090b76273c39e847108022a82046c08d0f7906ce44986e083371e3c236878a820b1eac23687a2811f1d8c2368766811b00f407e808d068612841aa888b0dc62ba459a871d03662dda046c4e115b200f407e82870f321e5c3cd834107fa10043158ad0807b0c0c01e818f007a2b64250808d0f5e1ed414b8dd1011e0b5c3c3408f868600f2046cad9011a0414250819b03fe0c3426284e103be193c2dd8b350e321c8c57287270d7e023a0efc76503be067a19ec78d0f1e1dec16bc1df11a500ae3b3875f00561d720ffc5d10bd20e4c26286430e5e1afc27387310c7a1cac574830d05d619e4196819f02ea237c1f38687083a1e04156878e833f1d9c469875c83371314250879903be031a082c03d020a066c5068373072204340cf876a833703bc4ea84a10ba2061432181ff0e561cc4574863d109e03bc181867916ee31042dd8589048a271c111809d06be01f40b54105807a12840bd8afd15b204142e88a0d06e60e440868396811b0a5c01ec303007a12e445880fd03361e843a2878705d60acc0468dd10eda13d4199830b007e16b41b1810d021e307c3ca419b807a03f445884b915b20c0c16b84f5066600fc1b1819b08be043409e84a1072e13140cf87350eca1d7c365833d0e150e5e3b087990f120fe4299419b81fa17442f4819a85af023401e419b898a1284082830d0c861cbc39886bf0c7a139c2f586cb10ee1dea082c4c50f321e2418888230e1500f6250839b178e024401e882d033617442708104833f1384668866115d219e42dd864e833705d418684c505d6237c4558be30e561cbc3988ae90d7e18f433c84e7065a0f9c0ab8681083a1d02048c74508de1ed201ecd9109c200f404881058c562cc2048c39b178e0c3426284dd09420c0c2e886110e561cc4574863d16ee31042c48245033e2bb40518ca8807b0244181817b09c2041428683970146066c01e848503f60b8431585b10bf50416048839b178e0c3426284a106061744308872b0e622ba431e8b77188216241228105014604cc0c582210076041a082c4dd171102461cd8bc70942138408282d7012104160828bfd13510b5e18684c50ba21844167c7310c7a1cac5748c4116ee19e40d9c2450b1216ec3a441a588be0e441b182d70079031e3cd88d30ef9024604880c7059e0cfc5fe8d94818f02440518303018e06cc0c940918a1a137418181a508be360c1c882cf06c60aac0c9809113650dae184836a873713842c3439788be0e440318395855600f21c9c41907de0c443c4438f871e238a1b9c30301de213c1b94391890232d21c7cd4d139d0366240803c80931d143da878701b21d143da80490f0d025e2c9809686ff0dfc00a4287860622641434275800609d20d9c1050146120c0d981391b2a2ee404840c78826041409c80a302760c0c0bd80f913662ee4048849707760b84063838f030a15dc3158600871f306c2fe838916a9028e04e80a28717120420a886a8713)) (q (ReplayFast.packedGroup 6 0x228c3d9421984321f6212cc4bd04b1066644f884080a7128c0b9840d08c6014c0cc844e85d30fec23484e285c3214c14c885685bf11ac23187da823b0d441a7811c85bb1b8c16cc47109c90b5e17f825a85a312b43e342cf898600aa153c5cd01d710440758c2e85470bfc0be831f04ae1c244f389eb0bb9096e2e68da31a8618042fd825b0aa104a6371812916f90a6e3da889f0f1d088e260830905d612841588222853312dc0c2428f82de22043004083896e020a143c31309a605d430988690e56082c160427f82420a9a13cc2f10b82129c13c840d08ca1b1213cc5c10c19033616280cc84bb097407286c684ef0ec445e81f684eb0c84310425f82de091e07180f3002902c620784b109b2068c2c080bb06d22d0c50c80b084670c740e785dd164901ae6c3806a845f0bdc213422d858e08044bc422b928a1f7a0bbc2ad02ed01760bd830300b902560868094845308ac46e422589422dda0cfc5e304520892089c46b098a0c442ea811308f21062089c89f0226067a115c0d50db503ee10284e10f6e101404680fa82c3130429e40fb88d62a8202ac0cf01f603a40b0810d00a9078626381e0844b189419b422388d61c3a0e8c2d5058e0a0a0e6c771095a1d3a0e0cbdb0dc5067e2ea86cc82a30c4c2b94043861a04d417589e303b6010c45441358d4207344be403795fa0b7c01b40978bd20c740bd8301033e095c2098cb7012e300c285813506a6313c0e08015050208040e8414f85d2128c263830b02a21394387814f1acd087617381ec84370b9c172876e80af015c11982a284331f2425687c0840b02342708405003614046f38aa482bb073c0f94157863a2ec20a8c2e902ba05446d2865502ae111a0aecad705d205440ae8da483ff2e043bc41fd970220220e5c4c30395053e0a7887c82ef0c3c0bb4151894605420efc2b30899074613c8274836b118c2974057862a015a05cc30b017106ce00d87b683570c744d0419f863a0b620cdc5310531066626783e4830b0bdc2394183861616b2029c46300a505fe17b8676806f0bfc01b417182f61faa09ec4a1027905361fc884c8253091409441478826172c285413f8776081209ec2eb0e1d006e58c801a82532ba4094413b80660d6a094cd4b043500fe0fd8d0903f606d40e8896f02fe00fa085c6030b05041e019802f0871040e3e0846f1001036e0a38a2b1462057451b4091892a024206cc66115ca195c57486e10215029e08681aa814317dc1d6409783ae04f4220409189263614170401b80361e7a020c2f70081018e26e812900a9010639586490e5d00ae13f8b391145006e0318d7d0036104c0fd802b1ad6036402081030272041c0d48ab308260bfc55e8223012e029c05085a101b63744416809106160b3c309410380c6036400d84130272040c083c5910b260e240c285fe82070dbc209896303f6110c55e8097014e08c4117822d139a29fc01f8363153e2ecc35d867d11a9029e1b783bf040e2b04414838904322ada04bc2ff1615010600d841300c607ec0158d6b05fe137419183691b162bb40208139037a029c112821d1566041c2c88097046208ac1c483610ac10366080806385a2180c00d8325139a136c0158413131e17844b7806304ae279a031c5cb0002138408189870bfa036403184070a4e148c240893e820706fc00081fb05fe018c2c9822515be029c118803f0192040c4ea4063898606fc6b584e1080a023427386e30dd6195c574863d00c607ec17f822515be024c122822d1b9a0cc453d828f0e9904e627085ed1ad904ce12b88a70ead041e2e885e101220b3c321410189c210140468aaa8193103c22c806717e5010626e817d0b9a103c09b8c2f096e378c36e8041085e0e1406440db909e055205cc30d0612203a031c58916ed006e3cf802b1ad6018c0838785020204cc00d86e30dd6195c31e82db056e347c14d847d0e6a1d7c0c1876c8037130c272870b05ca106c1b78207088603e43b2830b0c4e11d436786d10d0a006c123832e80370c2c26186a10d462b9432b84eb03322b5c05c80db003504ce0158756820304cc3c28063020e103c0158d6b1b3204e437186eb0cae18f416d82b7020104e6261870b01f21eb2099c7850986018c083840f005635ac6cc874d01560adc2dd86a5026e1afc3858752820f00ac3c287571a9e1eca07cc137089232ea031c02b09c235ac03187970efa1d3c1fd84c309ce1b8c32b8d010f36255c0678ae905de1f8430484730b7612dc21e840116b629d2031c5ed0056018c6b584c709ce1b8457284eb0dd618f437186571b7603e417282b70d26091414d80b70b5e1d3207cc10d0e960ba456b8da5019e053c0b4873880c700ac3c280f91ad6130c27386e30dd6195c31e8ad705b60adc06780630e6a23443af4063856e195c6808063081e3664080c73b02e2347c23e879480c700ec3c7812900c6307a07ccd6b0e961d1c26184e70dd618f415b8d9681b3117422c812d16c903261dc8d951b3a17941c040c79a3e1b8a062c6e30dd618f414d40a38f6a1d646a78786811f023c05183750dad028e54d838d1469023e5458a91070628ca01fc37f0142005201dc13f0eaa1d0406a878080570c0c015803b007e12e445880f1032602741af861c811b0fe43d6405d8c0607ec38d40498606005415580ed032500fe01d802b007e) (q (ReplayFast.packedGroup 6 0x64c04f815b06be03fa081c6e115ca25143c940ff80ee05aa045c2e7098e13945ef808b112e1b82045c2e7098e1394045879281fb316c56b40f39032118c40d40418ef2010404d876a81b3104c2f0898f0b4a168c4b78147197a17f2020c04109421d5c17a84c709ca1b8c32b8ae90c160bcc5ef8c5f019e37541068dd70b761b840ba879f05f21bdc453824f0f25010604d876b0eae128407987b3098e010406c84c702ea1ef46b988d707e20fb427386e10dc61a2432b841f18bd03ce3d9846308da1edc3d384130bc2263c4c3896e81cf046c0c140e380be322a04dc3230056026c03f8c7f017602f4123828503a2038c0f585fd0c0218540ee81e70475038e015809b014e31fa03fc5c700fd029e05d80bd04bd026e663802b09c2029c07184e90135038e07180f302c60342053c02b0646331c0be84e102de05b407180f313b226a41008aed091a029c059c62b123604e2053c27b044d026e3158138812f2bb41008bc4809f07dc0f9804f013500be0e6879880571d0c001c003005606cc2358603005e253c583402f800603ec56c8003049200bc001801b028606cc23581c705fe029c0498097022229a204bc4a102c21b8c32b80971b9a088c3f240a783f62c3a04bcb1f0fcd00ae00181c709c218ac4fa84e10006071c315802f012e00ac2218111028629b204bc02f022600ae0d98002803b05d427286e115ca0c4c5bc841911ae0cfc6684003800603ec01787d90f8a1f2426385eb043d000e3a1802b003a326c07380cf1292029c4df830102f6025c25080b30f260c7412b8c0306a6000c1408201002a075c5b581b90bb902ce270811d08ce378200ec743014e00ac01780970f6e11ac08884a102a215cc0b08de105721b8437187930d922ba420b801d0c1221942dd882102821bda04bc02b014e03f404b84a10f26378423787b2814f00ac180817b005e331c4a48c9b0942033c3e28811105a206417580a70986206c05982230dc61e4c361831d04ae1af42dd8003040226cc0eb8d6116d604342e8834e814f00bc3e2809706d62032015c02f014e00ac25087c50f921f043ea82f5061604d457284eb021a03fc3f186df0f9a08ac08684c70bc2187400087db02fe0a446d240ff861604d402181030f9900ae053802b01fe128409b88050ff60c2c2b941378942053c42b846b02a2378442c865f108103fe017876a8057029c0cf802b0ff603fc2f481aa805712842638443029e00ac42982e10b9a04dc37182d91095067e01787e90346067c167881882070c7415f40a78e8600bc61a82f9014e040c25081a9100e219c23583e91bc21b8c2648848835312840a887b682071fa440d83e9067a044a053c02f186a068c26380a7100e128401588650b9a12dc09b818505ba217a053c02f186a068c18984a1036e029c238810303521ffa053cde11ace029c3c941b7894200bc61a81a3098e06ec0db85cd096e04dc0c286610dc61a5c2728471108906de263802b108e1a5c33086570629068e25087e9103a131401588190b9a12dc09b818505ba205208ec30b098e043c0f682b108560b9c23582d281ff131c0a7830b0f2608743f740b5840a0ad416887be8007095c0ab8003050100be01780b501fe0924102817d15fa173408e80bd0176068c4588dc683470bfc0fd8bc10eea068a08ec20502fa2bf42e6811c83470bfc0fd832302fa047405d80bd135236fc63a800316890476191819d023a23620a2ccef0dc502d607f820501f617ac3db84c1016a252401740ff805e1734270814501fe06da0a2c24d028a068a0dbc1b70c5603ac30241a3805e13840d181b70c560a9c30241b788a204e20d1c5cd0db906261fb82cd0bd901fe2e5807e81b7227c3e640b581f6128410c407f86b625bc05a402f805e03ec3a1405798060d4a017c02f0272036c2bc832309ba0da40d0807f00ad036e55982df0579026e14f85fe80af0d2c1d684570bfd00be270802f04ae07542cd80570c56137c63f8651046e09d202bc257064605f417c8c0306a61bdc67182811716000c02b819c805f09941b18c7f09c200bc2fb85790aee18d4000809b080e17b411b896f15062a8453d8a970826216c2b2402f86c60d6c5fd8c7f017600bc118803110762bbc14281e701b61d0a017c35b18fe02ec26f81a302e22fec191802f03120b543028aef13160a1414181dd058e08ec30a826112dd062626f817117f600bc63f81f703ea06dc11b836912e606242ef836104050d6e2e585c70be60d6a1b1c4e1198e18aa1b0c4e1134a101c1f987a6805f286c49b802f17150b560db8bba8433139c10c86e2828b0be419a411d85aa0512085c40f02fa12dc08583b702390d6e4b7897282a7054c64a418980ce06221aac20118450d3e26086e10d922c3440c401d85f2180c00e4113901a044c40e42198cae086215ac0fb0fad095625b81850949036617b80d8844b254c275419f89b617840d4840f019211645aa8b6c803b1b7c6968651033e123c00e412985d60bfc25081290165082e07b836509d2163208bc30b05d6131c0ba84a108c606d45ef813d1ace1b84371811b022e2ba415a8679044a1a542de820b04a90d0e1f88688868305242f1862a867f112c447433d89921b8a19bc89f0baa1cb431c805284c716dc131432180f62cca0c4c189190a25ca149c7331152024c14943158eae) (ReplayFast.packedGroup 6 0x31846d882c51b5d037e26382e70f2631ac156818281a70c2c38a865d0b760212068c08b022d033604082768047008c3db802f000e138431587850f7a03340788cbb11c6101c2f688bd14ea298c1348acc819b02b425081c9048a1ecc2e088d301561c644fd879281171ac40da4023815a0c2c263808b0f7a28243c980230dc2128405084e70f4e02040c4408b8f661ef424e8463011502f619285e3133502ee1ea8438816f0b0c69a40b382420972017c0b3016e0534261874f0946139c3718657005d02de0598757001202dc26384a3011a139c37086e315ca195c07e84ea816f128c26185e71b121d6a019c6550cae00cc6dc40b38f3e1d5c05680070f0a353c3d984c70946031427383f7009a17b2056c0090ed50286234801c812f04ac0b540838bc600b2029c2ad01cd013e0e5881680672b9439380ac805b36c418e827f0029005e52f826f15a5002601680bd002e02ec5a08009009e376c019843d004f009c6898972809f02f400b80bb1b6d00b663f8008804f344c2fa401f896e126c1dc808280130024034400b81e212e452884390b920d5a004c00b002e35ec04980091bce1eb40f281fe8017002404684e1080a130400384a10a021d5c2738a83154a1b8c68f883e8013005c06f8017001613840048793024e025a006cb750141002e2708017003e002418c800b09460a2c2608443000e025c08f89d913520d545768093091200342e28d81049a0cec2fc804f010217b40e084e6801b005c00584a3098230bc6f180cf069217b4126800d0669007e00b8323003e067405e80bb168205a200fc007002e007c18284e105160024029401f89c202ca006c2e31b12061a005c017003e0a2c221800709c200340048097001602dc6c087ef016e0c8c270811f093226a45768027091232bc20385ed14ea0934016826915960844564402d94c2084452d400b89c2005c00680090646007c14584b70886001c0b6816f024a047c4ec89a906aa0ee45768489001617146c08109004e0f742038579009d009e12681528017001c6f188bd06920f542f68aa68013002c00480f506a237746db8407005a3192006c0170516001c0138305001a014c04bc0d101ca05a2029c32302fa047c4ec89a90b62025a006c007002e0c142e48323096e05f4270800b001a002407a8351010616c42488c030b2e0f742748406804f005c1458443004e014c05bc0b701a203942088c2e816f0c8c08f8499135230bc2448aec80a7005c013805301a203940b34053802e009c191801f000e047c4ec89a906aa2bb40c484891bc622f41a483d514ea2a0c156826b0ff211a4569402781ea0d4421e401f800e1fca00bc053004e1bbc00f80170f6e130404687ab043e20ca00bc053004e1bbc3db84630982376c0768017093a138400f8bfb021a31fc202808d09c61b8436488210ba225cc11b8bfb021a127423184c109c61b8436488210ba225cc2d0826d0d82140463f80b7000e0fd41da8aa514a629ec41f80d317f1009e0138053003e175c3db87770f562e0438c872701de0a6a013c0cd004e014c2eb87b708c6131424e80ef011a03ac27140ef95ea049c077847f01da05940c640cd80a6007e6c9801f023e07c44ec401f864603440d080e1003e122406640698bae1eda013c5d70f6e103423184c30276009c03483fb019e13a43d440ef95ea049c14440638c4a34ca029c7b300a6018c45c8c7f000e0c1419389b5131e178411a809114a9018e3db81b50dc62ba432b800700c634043c2406391a61d2a029c7b301de018c0298d010cae1b8c0da87b711721e7a029c113064604dc08e80f7024e363c09c85d10f6e13140da8b3b00a504de00388b90ef903de00380f70f6d0476003877c8227044c45c87a08227001c08986570dc606d43db406381de018c093811d01fe340432a8727026e190a08ec0070226195c37181b51b221eda031c49d023a1edc0a084c501fe340432a86570e4e1b8c321888b09ce174423683f70a1a018c3d3808d06960c820a0c0070226195c351813b056e1e5209dc0070f0d047600381b50dc21b8c39386571a02044c44f877a822734043c340ef8bae1edc24e85d7098603bc27286e315d21b84393811d022504e643982a8826f17446bc411d9b1e02ec093815f02d9044e00388d30fea227c3f84103913e2b6c15b40ff800e1e1207bc4c10f0e0cdc3bd40ef88c61eda075c6e101b31c9c04dc89f0f2501660e284c880af06643fe40078056026c00384e1041628842e680f700ae0ca4274816915ee163402c81eb01d618041a08b6c80af00ac04d80070b9a03dc02b80d90dee204206cc02b0136001c10587b70982015c4088c3501b21b843938793113e1db202bc007098e015c06cc02b01ee173428c8085811a248c2f640578056001c07b86e115ca089401580070b9a03dc02b865f03a61bdc42c40578056001c10581030f6d001e04d80070ed501063718ae903fa205a003c02b0082015c00381130f6e128404284630f6502161858d6702361e4a02bc0ef060205ec12b831d00ae3562003c11306521384015804101de036431584a104ca00ac42780ef143603fc046830b023a131c2708dbb09ce1b8457284eb021a012c0b5807b010201dc09d8409002a2b445318085000d04762708d67021a05ac04081a48227331c3cf40ff909e03bc18089bf0976)))) (q (q (ReplayFast.packedGroup 6 0xcd43b5401f8092005c02680090f3e20d42dc8040803b03ec01840198046006400e8025098a012425184e50dc21b8c393865705b6036c3db8299003d00960118019003a009c251802f0f6e0954102401d809a0074055886e803b007402684c1094203ac272401d809a13040048003000a1fdc25084e50dc21bac393863d056e2c6402b4019803200742518025098a1394371865705b61d0a012c02300320074251802f0f6e081420784b71b3208bc5ce8024803b008c01384c509421394370801d13f600ec02a883d0f6d0076126801c8077007400c82f10046009c25084c509ca1b8c574803b02a2015407d84b70c1216ec37086c90e4e13140018ae1008a17440868453081610ea02ac0030fd1012600187568033006400e403b80061f02017c0050dfa1d12011c0030942008c26284e50dc6195c0178957007600642508023098a1394371802f1a3e0014270862b159d00be001802309fe2002011c0050092008c02680c910c9008e0248023098600ba024c003000a200c1c3808b009a1f0a017c04d0006128c27286e30cae00ec4ab4023800a1bf401140278006009a011c0c90fb9007e07d8003009a06cc05a401996320022001c01f0032000c3c2401f800a006400f832905661384544401f8e3e1e7a00ec005073500663a1817b0012013414b8b19004600bc024830d00321d7456c8afd09421d7c2ea85e7015d0066017817b0012013414b8b19004601241868a090032128400f8792803301340178a0902f6002458c80230982128400e8ad915fa1e3400c878e803b1284260878108c60072024c77d0ec22bf45048788805f002458c8023009a0a5c0bd80050f0e1db456c8afd09421e5408d83470a65008e0048297009a008c00b830d005e128400f804182061e4a00fc0090606034404e88b101e2007c25c80b3005a01242e88097015e01e46f2402f809a00bc02681030012022c332878e8047005c0048297009a01040118760809f0ab401c404d83660022018c0050e89009e0028806804b00143b6402394120c0c068809d01e21e2405982ab012e01f402d8023004a1b8200fc7cf0011005e3de8005802e001c0158027002e00ac003801b03f60bfc3018325139a13840d8837906e209245878701006228845de854f0b12094c11c8617000a007c12c8b048063005c015800703f60bfc192837904922c3c2a78bbd0202007c11c402780fe034a00bc785009a03ec0a5801704ca013c06f82b300aa0c9c5fd8c7f021a009c25186fd01aa0b6c31382290f6e06cc32c82bb08de00c46c88305046a1a3413987b3012216ec25b843a80ab037c0268055029e1daa02ac04d01be005c02a81b30fd2131c02e80e680ab06043f4404d8e86015406f8027136a00240d9808b094613043d98793061202b402685ec80ab01540d980dc80ab037c3b584c10116128401380c5007f139c2f6804d0f65009e3ab8017807e039426f80df02f6180c3a180fb05660e1c3d980170f6e103c5b083b900c5005e06f8083007e03943a182b3070e1ecc07d84a109be0b9413284e108d6058437186e515d2194c304860b0b76162402a80271246021445e8407002e29d2041c03f01ca037c0d987430942130417280fb056611ac0b0897f015204f437186eb019e0aec3458ae90c7a09c43058331034e16241228220807f033401f876b0012037c263874300bb0b941598181030606b43db403f819a037c172826500360c0c56c88b10f6e03ec260808d0942139c3718ae90c1216ec04487c501a20274528805d010600fa044c08d0942139c375863d05ca1b8c574860b0c12081c0ba830b0e2a36ec6d28267058202242be86310d0626f2066c0cd0036037c073c0090f66077c3a140cd8f6e022c3d940a595d20df2013c027019a029407380e90c09039e21f89230922101c6e240e5852e002206fc04f0f3d018e0be84db0c062d840858de9167e033c2dd8158809f2cf407f80630e22037c0a586250482013c3db81430dfa29b408887e881bf2cf406ec0090e85034e4e38dda81a312e46d640cd9bd20f82027c31b0862178c02740cb8b761c32064c5c108c60ef2005c00b1af5031e429846310ad02b627382ef0dc635143754039894e00e2050c5030465000e0a58002807f032c131401f846e00fa004c779015a031c2518009003e131c27c804d09ce1b8c3d6865715d212dc1a48293045d01361fb804d0119007e3d380ad018e002400f8007098e13e425187850f5a03243db846901421b4c3de86e30c4a347c56740c9896e128c0c286e30bda139a063c01f001223043ab40bd80fa2bc400a40339646070a004c7790f66007c38f8009003e001c3c282ed006609043db8463017a1d5a019c00700121e14263849d01461d5c0198d008013001c004880b1a9e1fa205ec49d01ba131c0a284e48157031c542404f867628bc1628b4e803f013c00f8826809f013c00f800903c22042020c08b10a5007e3bc8041009e131c00f80070ade087c12283f71bca15e4066404f803e1eb2020c009003e0104027402f81161d9a00cc175003206d2011c4c10f2e1284174401f8f3e1de4017817b0046180c05e84db0bc202ac30e840f0192048c00f40ab804602f42f084a1000e1e143d985c101560ddc3c940bd815a001c01780230f0a1edc0a580d10f6603c425d800901a6091406f85e3017a) (q (ReplayFast.packedGroup 6 0xcbc3508ae5001e001400687b7128a004e1648792801b12bc0658b00800f0ca400780051a9e1ecc00387bd09ae31743c982b702ee1a8c04c87b68017091425782f70f0a002c32b8ae90e66182c04982130b1232cc3bc400b8616003c00286610d462e6c2688197001a1ef400582c918d50036194800c801704340028b850f260a3414885e10bfe2b1c22f800b1699003e002800f0c461ef2007c4af05ee001418986290f3e001c3d98d4f0f0a003419785050d421a8c0078ae50e4e195c3c98cd111ae35cc3998997022a04640ed8043010e15ec01081f8801b001c3d98d4f0f0a1e7c257800d0ef2010c009400d848a0bfc03582450626134c4f6872b0cc218446688291006e1e4a003c79f0626134c2578005096200343db8a090f2600543c28d490c2235cc2e98007040e005c44b86550d421c644ab8d151735005e6a486110a8612bc17b81731b920cbc28285bf0d4615ec3178657045e1bfc399840b0b1e0f043404007800e1de200ac005001a1edc504801383a61e4a008c6231855003e12b86a100b21a8a006c31309a6026439586611156065c2e88094801715d4004c62300120c9468840098542187a003c4cb061a05cc257813515ca1c9c66888d7115635cc2258342800300043db800509aa12d41e4800304361e1400580070012018408280b90f7a1e4c15682510ed61ecc1958039094e091414380cf0b421ca405b83328017001425a80010f6e2f841fb83c900061e1426a821b001a100c005800f01721eb43c9876b0f660ecc0ff82ad04a205d42e0872506561a7410484aa801f303c1cf8dd280130004034400781e232ec0038008801b00043db8d8d002e362a005c00300021edc0bd89cf031e35ec471834d05960f3c0cd40099b26059c633809f06bd001e25c80f1081e35ec083838f068a05a4096815a80072c6400087b715b209f400480010f6e0a5c181818f000e17442f080030f061eec3b487b1047e22aa003c0010f6e002c181818f000e09f4181833303160dec1c84007819e000c3c1879d0f220ab4003400b84fa0c0c2f4812f005a0e4404e8190801312d45f08885001e00440aa8402800f000c3c1879100721ec2000c00300022bfc3dc40018f0a001419c80050792001c00084f109e61224004800b096a03c405d8d7a800300141e48007001200346bd84b501e2004c3de85f30f2617540004013985e10f424483d509dd003600280070792002e3de801901350026002800708860024006806f003600540058013019e379c00f401380261ca200fc01f055a00e43d9401f8f1e09e43c5401b81e235ec009cce10025005600280070792216400d807b0029004e39481690026052200dc16f01da0052006c005000e110c00d800c802b005400ec4d9008d0056172876d099a014c3c9400d89d202042bc80ed01c205b4006814913521602006c06500ce00f2004c005110a01dc004400b86fa036438c4009800a22140b6806500be04345a384b506060ccc06781fb000e0f24124823901c60c1c2d080090016132c309872d0d221b643c9400b8f26013c4324009800a2d1c1e488590996184c052872a800f001400684f109120024078800709d2002a004c00d000a00743078d9315b213c425f848b063a34ec1e484b5088634a40e78af3001200541b3872914de080406782c505c6228415288c90ba2007c122802302ba15dc1ac83e30b1200ac012830d15ba357a012c17910bd008e0f4828e803f08ec01981ee803b00140068d410046073c04086070af20a3a006c005001a001c00f801b81e213a2006c005088600346c98ad91a7612d40bd8d2915e6002400a872914de0ee4162801c80331cac57488d30f650036002800d042e006c18e8d3b079212d422181cf15e622141b38501045a00641228029004a245405f8231058a04fc15280a103b217cc2fb8536804b132c12185a10a122c8c2e7802505ca0c3456e8612804b14042018443004e0094067802b8f2e09e43cd402995e6073c201831d03ce07a40b7816d011e03b444081c30bfa2c8c14e824314162ef40148812803312d411681cf063a1fb411d8da7122a2ef459182c50e52070c63988a0801b0014011801914de0b14006402790c2234c38c87271ae62042012c16f0c9a152c5254023910a196c13e809d002202f200fc403001612242cf401d863a073c45082a5119217dc2d981f300ea2eba006c31d039e181c04088a1054a22f400640099a52002200dc00507921ef200cc0051a7600646708bbd096a08b4221831d039e02042bc8243190a00f200ccaf31109005e1618914800f03c4003872880132bcc0ad4007816604c40b440058f72000e0028017000600ac026800705fe0124004889f0baa1cac5948245163d0026001802b000e00241518792800b005c00180070056006c02681c7000a1384250862b00320c442ea841905ae031a00cc003000e00ac0e3800905462102004c0170006001c01581c709c20134260801b05fe0014315800900320074186812904b603ca00ec0090006001c0e3881080330154004c0030056002400b804d14121e4a004c003000e07ec0e382ff000a1384315896112c6055a001c7850092002400184c51a9e128c3a182db0cae1b8c01f40038032002400e802700060014051874508d611c43db80f90f51002602480170012007c12582fb062e) (ReplayFast.packedGroup 4 0xb243c9800b19e5001e001879f05d600043b58005061a0cb4003879300170ac415b87430f0a00742c0807b014d001e001879f061a310412280010ed6001469d874310ee1e1410a806d0eae1edc26581ab0ba21844395872713da04d43bc4003852a0012000c005052a001c3cf800f0e86002c132800300021de2007c00b001e1edc00981810f3d004e00787b7099a002c00280150f7a12a42e881e30025005600787b700160c4c00a8757095e20ba00ac00f0f6e002c00288370f260bf40d7400f8016001426a800f0f3e00543c982af002e1d5c63780cf007234bc3d94017802a1e4c087830f001e1e7c0058005095e03540288c050ba2134c25487bc802b0014007879f0c52001426a800b0bd213c42fd87570b7618ea007c00509aa002c185800f0f2621dc0ef86a10f66103c45a82c90f79003e00582f1000a229400a400b800a1e140058cc715fe001e3ab80070f3d003650d80088017002c3a18195000a1e4c00787bd0c46005c0a1800c802f00143a1800f002b01cc3de400f998e1e7c17588a4801b1d0c3db811114d9002e00581d30f79002e1648004800f12bc17b830b000e002c1978b010a0a1a84351851715ca1c9c32b8733132e008400687bd09a618446b98cd111ae150c2d4857b00960304043823c801b0c2c17b80070016))) (q (ReplayFast.packedGroup 3 0x994004877903fe1eb4005875702e61ccc4cb8af91152083406785170b160c8c00687bd061a133c16086110c26030c2d585430c5e1b54383867f0b86227c06b87b71b161d0a006c00d0009002e00280010ed613640b84009800e1a8c000876b000a0bfc0048793042a04ca004c0010ed6001400480710ead0026001879f0612002c17f80070d462ba432b86a10e4e0014000876b06ba1ccc2c48093121e06fc0de801d0e8630a43d984b1103e1edc44f80090f79002e00386a315d2195c001879f00161d5c4cb8af9019e16ec4c9400b80021dac002821515fe1e4c1588742800f000c3cf82eb000a00043b580070f7a) (q (ReplayFast.packedGroup 2 0x14000876b09b2001c3518ae900121e1446987b300161d5c00887bd061a1a84393810309961e4c308831f006a1744162899a8017001400386a315d200243c288d30f6612c432b86a10e4e00043b584d9041e207c3a187b71a761e4c008889f0f79002600386a315d2195c350872700061e7c17580010ed6) (ReplayFast.packedGroup 1 0x10ed6001400386a315d200243c288d30f66002c3ab800301621eda001c0030f3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20797 : (runProg 6 (evenMask 217) (s20797,get4 s20797 0) p20797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h62 h64 h72 h80 h84 h87 h92 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have good : Claims4 f s20797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5174 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z6592,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R (R Z2078 u72 72) u103 103),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u84 Z187 84),Z5990,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1355 u92 92),(R (R Z7432 u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2314 109),Z3524⟩,⟨⟨Z506,(R Z6206 u108 108),Z506,Z506⟩,(R u93 Z1532 93),(R u113 Z2507 113),Z3813⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6392,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1827,(R u113 Z2713 113),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5434,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,(R (R Z6650 u64 64) u108 108),Z1144,Z1144⟩,Z2144,Z3263⟩,⟨⟨Z283,(R (R Z6042 u16 16) u80 80),Z283,Z283⟩,⟨Z1406,(R (R (R Z7461 u16 16) u80 80) u108 108),Z1406,Z1406⟩,(R u62 (R u45 Z2332 45) 62),Z3614⟩,⟨⟨Z541,Z6256,Z541,Z541⟩,(R u93 Z1592 93),(R u49 Z2532 49),Z3877⟩,⟨⟨(R Z773 u80 80),Z6434,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1854,Z2787,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5659 u56 56) u120 120),Z88,Z88⟩,⟨(R u87 Z1199 87),(R (R Z6934 u16 16) u80 80),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R Z2188 u108 108),Z3352⟩,⟨⟨(R u1 Z408 1),Z6102,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2383 45),Z3680⟩,⟨⟨Z560,(R (R (R Z6306 u16 16) u80 80) u92 92),Z560,Z560⟩,Z1723,(R u49 Z2579 49),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z929,(R (R Z6508 u92 92) u108 108),Z929,Z929⟩,Z1934,(R u62 Z2965 62),(R (R Z4917 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5798 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),Z7267,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2240 u108 108),Z3462⟩,⟨⟨Z486,Z6156,Z486,Z486⟩,(R u93 Z1499 93),Z2435,Z3758⟩,⟨⟨(R Z588 u16 16),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1799,Z2626,(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R u84 Z1021 84),Z6556,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1974,(R u124 Z3031 124),(R (R Z5047 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5218 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,Z6606,Z1098,Z1098⟩,(R (R Z2082 u72 72) u120 120),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z206 1),Z5998,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1359 u92 92),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2318 109),Z3559⟩,⟨⟨Z510,Z6216,Z510,Z510⟩,(R u29 Z1554 29),(R u113 Z2515 113),Z3843⟩,⟨⟨Z714,(R Z6408 u92 92),Z714,Z714⟩,Z1832,Z2734,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1175 87),Z6692,(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2156,(R u124 Z3309 124)⟩,⟨⟨Z293,Z6062,Z293,Z293⟩,⟨(R Z1410 u92 92),(R (R Z7466 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2336 45),Z3620⟩,⟨⟨Z545,(R Z6268 u108 108),Z545,Z545⟩,Z1606,(R u113 Z2552 113),Z3881⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6442,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,Z1863,(R u49 Z2895 49),(R (R Z4867 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5704 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R (R Z6944 u16 16) u80 80),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,Z2199,Z3375⟩,⟨⟨(R u65 Z446 65),(R (R Z6110 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),(R Z7635 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3716⟩,⟨⟨Z564,(R (R Z6314 u16 16) u80 80),Z564,Z564⟩,Z1749,(R u49 Z2589 49),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R (R (R Z958 u17 17) u20 20) u23 23),(R Z6524 u92 92),(R (R (R Z958 u17 17) u20 20) u23 23),(R (R (R Z958 u17 17) u20 20) u23 23)⟩,Z1943,(R u124 Z2986 124),(R (R Z4962 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1321,Z1321⟩,Z2247,Z3489⟩,⟨⟨Z492,Z6178,Z492,Z492⟩,(R u29 Z1503 29),(R (R Z2460 u16 16) u64 64),Z3763⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z6358 u92 92),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,(R (R Z1814 u97 97) u103 103),(R (R Z2651 u20 20) u56 56),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R u84 Z1028 84),Z6564,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u39 Z1983 39),(R u124 Z3035 124),(R (R Z5069 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5264 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z6624,Z1108,Z1108⟩,(R u109 Z2116 109),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z244,Z6012,Z244,Z244⟩,⟨Z1370,(R (R Z7447 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2322 109),Z3575⟩,⟨⟨Z519,Z6224,Z519,Z519⟩,(R u29 Z1566 29),(R u49 Z2524 49),Z3857⟩,⟨⟨(R Z721 u80 80),Z6416,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1836,Z2770,(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5488,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1184 87),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2179,Z3323⟩,⟨⟨(R Z297 u72 72),(R Z6074 u108 108),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1419,(R (R (R Z7472 u16 16) u80 80) u108 108),Z1419,Z1419⟩,(R u109 Z2356 109),Z3639⟩,⟨⟨Z550,Z6280,Z550,Z550⟩,(R (R Z1631 u16 16) u64 64),(R u113 Z2556 113),Z3886⟩,⟨⟨(R u84 Z920 84),(R Z6468 u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,(R Z1870 u108 108),(R u113 Z2928 113),(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2211,Z3427⟩,⟨⟨Z460,(R Z6126 u92 92),Z460,Z460⟩,⟨(R u93 Z1491 93),(R Z7747 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3727⟩,⟨⟨Z569,(R (R (R Z6324 u16 16) u80 80) u108 108),Z569,Z569⟩,Z1756,(R u113 Z2603 113),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z6536,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,Z1960,Z2999,Z5006⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5962,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1328,(R (R Z7399 u16 16) u80 80),Z1328,Z1328⟩,Z2260,Z3496⟩,⟨⟨Z498,Z6188,Z498,Z498⟩,(R u62 (R u29 Z1507 29) 62),(R (R Z2484 u80 80) u108 108),Z3773⟩,⟨⟨Z618,Z6368,Z618,Z618⟩,Z1819,(R u124 Z2662 124),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z6574 u108 108),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,(R u39 Z1993 39),Z3051,Z5115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5294 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1134,(R Z6638 u108 108),Z1134,Z1134⟩,(R Z2133 u97 97),Z3246⟩,⟨⟨(R Z268 u8 8),Z6030,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1386,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1386,Z1386⟩,(R u109 Z2326 109),Z3589⟩,⟨⟨Z529,Z6240,Z529,Z529⟩,(R u93 Z1582 93),(R u49 Z2528 49),Z3873⟩,⟨⟨(R Z748 u16 16),(R Z6424 u108 108),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1847,(R Z2783 u120 120),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5611,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1195 87),(R (R Z6787 u16 16) u80 80),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R Z2184 u108 108),Z3333⟩,⟨⟨(R u39 Z315 39),Z6086,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1468 29),(R (R Z7480 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2362 109),Z3649⟩,⟨⟨Z556,(R (R Z6296 u16 16) u80 80),Z556,Z556⟩,(R (R Z1655 u80 80) u92 92),Z2575,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u84 Z924 84),(R Z6498 u92 92),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u109 Z1906 109),Z2942,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5749 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),Z7210,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2236 u108 108),Z3454⟩,⟨⟨Z475,(R Z6142 u108 108),Z475,Z475⟩,(R u93 Z1495 93),(R u109 Z2412 109),Z3737⟩,⟨⟨Z579,(R (R Z6332 u16 16) u80 80),Z579,Z579⟩,(R Z1762 u97 97),(R u113 Z2614 113),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨(R u87 Z980 87),Z6546,(R u87 Z980 87),(R u87 Z980 87)⟩,Z1969,(R u124 Z3026 124),(R (R Z5025 u56 56) u120 120)⟩⟩,⟨⟨⟨Z176,Z5974,Z176,Z176⟩,⟨Z1350,(R (R Z7409 u16 16) u80 80),Z1350,Z1350⟩,(R u45 Z2298 45),Z3503⟩,⟨⟨Z502,Z6198,Z502,Z502⟩,(R u93 Z1527 93),(R u49 Z2492 49),Z3797⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6382,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1823,(R u124 (R u84 Z2674 84) 124),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R (R Z1065 u17 17) u23 23),Z6584,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u39 Z2032 39),(R u124 Z3089 124),Z5138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5177,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z6596,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z189 u72 72),Z5992,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1356 u92 92),(R (R (R Z7436 u16 16) u80 80) u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2315 109),Z3546⟩,⟨⟨Z507,(R Z6208 u108 108),Z507,Z507⟩,(R u93 Z1534 93),(R u113 Z2508 113),Z3823⟩,⟨⟨(R Z694 u16 16),Z6394,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1828,(R u113 Z2714 113),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5436,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,Z6664,Z1145,Z1145⟩,Z2150,(R u124 Z3296 124)⟩,⟨⟨Z290,Z6046,Z290,Z290⟩,⟨(R Z1407 u92 92),(R (R Z7462 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2333 45),Z3615⟩,⟨⟨Z542,Z6258,Z542,Z542⟩,(R u93 (R u87 Z1593 87) 93),(R u113 Z2549 113),Z3878⟩,⟨⟨(R Z774 u80 80),Z6436,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1856,(R u87 Z2828 87),(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5666,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1200 87),(R (R Z6936 u16 16) u80 80),(R u87 Z1200 87),(R u87 Z1200 87)⟩,Z2189,Z3357⟩,⟨⟨(R u1 Z414 1),Z6104,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1484 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3708⟩,⟨⟨Z561,(R (R (R Z6308 u16 16) u80 80) u92 92),Z561,Z561⟩,(R Z1733 u33 33),(R u49 Z2586 49),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z934 u81 81),(R Z6512 u92 92),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1936,(R Z2970 u60 60),Z4920⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5839 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1304 u81 81),(R Z7271 u64 64),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2243,Z3463⟩,⟨⟨Z488,Z6162,Z488,Z488⟩,Z1500,(R Z2456 u64 64),Z3759⟩,⟨⟨Z593,(R (R (R Z6348 u16 16) u64 64) u80 80),Z593,Z593⟩,Z1800,Z2628,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u84 Z1022 84),Z6558,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1975,(R u124 Z3032 124),(R (R Z5053 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5243 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z6614,Z1099,Z1099⟩,Z2083,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z6002 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R (R Z7444 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2319 109),Z3564⟩,⟨⟨Z511,Z6218,Z511,Z511⟩,(R u29 Z1556 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3850⟩,⟨⟨(R Z718 u80 80),Z6410,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1833,(R u62 Z2743 62),(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5469 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1180 87),(R (R Z6749 u16 16) u80 80),(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2159,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R Z294 u72 72),Z6066,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1411 u92 92),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u62 (R u45 Z2337 45) 62),Z3632⟩,⟨⟨Z546,Z6272,Z546,Z546⟩,(R Z1628 u64 64),(R u113 Z2553 113),Z3882⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6444,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,(R Z1866 u108 108),(R u49 Z2902 49),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5713 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u87 Z1229 87),(R (R Z7068 u16 16) u80 80),(R u87 Z1229 87),(R u87 Z1229 87)⟩,Z2205,Z3378⟩,⟨⟨(R u65 Z452 65),Z6114,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),(R Z7707 u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2394 45),Z3719⟩,⟨⟨Z565,(R (R Z6316 u16 16) u80 80),Z565,Z565⟩,Z1751,(R u49 Z2590 49),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R Z6528 u92 92),(R (R (R Z959 u17 17) u20 20) u23 23),(R (R (R Z959 u17 17) u20 20) u23 23)⟩,Z1948,(R u124 Z2987 124),Z4996⟩⟩,⟨⟨⟨Z141,(R (R Z5894 u16 16) u80 80),Z141,Z141⟩,⟨Z1322,(R (R Z7305 u16 16) u80 80),Z1322,Z1322⟩,Z2249,Z3491⟩,⟨⟨Z495,Z6180,Z495,Z495⟩,(R u62 (R u29 Z1504 29) 62),(R (R Z2461 u16 16) u64 64),Z3764⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z6360 u92 92),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z1815 u97 97),(R (R Z2652 u20 20) u60 60),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u84 Z1031 84),(R Z6566 u64 64),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u39 Z1984 39),Z3037,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5268,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,(R Z6630 u108 108),Z1111,Z1111⟩,(R u109 Z2121 109),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z247,Z6014,Z247,Z247⟩,⟨Z1376,(R (R Z7448 u16 16) u80 80),Z1376,Z1376⟩,(R u109 Z2323 109),Z3581⟩,⟨⟨Z522,Z6228,Z522,Z522⟩,(R u29 Z1569 29),(R u49 Z2525 49),Z3861⟩,⟨⟨Z722,Z6418,Z722,Z722⟩,Z1837,Z2779,(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5490 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1186 87),(R (R Z6783 u16 16) u80 80),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2180,Z3325⟩,⟨⟨Z298,(R Z6076 u108 108),Z298,Z298⟩,⟨Z1425,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z1425,Z1425⟩,(R u109 Z2357 109),Z3641⟩,⟨⟨Z551,Z6284,Z551,Z551⟩,(R (R Z1632 u16 16) u64 64),(R u113 Z2557 113),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u84 Z921 84),Z6470,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u45 (R u39 Z1873 39) 45),(R u113 Z2933 113),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5734 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1267 29),(R (R Z7194 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2212,Z3434⟩,⟨⟨Z469,Z6130,Z469,Z469⟩,⟨(R u93 Z1492 93),(R Z7800 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2398 45),Z3729⟩,⟨⟨Z573,(R (R Z6326 u16 16) u80 80),Z573,Z573⟩,(R Z1759 u97 97),(R u113 Z2604 113),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z6538,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,Z1962,Z3011,Z5007⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5968,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1330,(R (R Z7402 u16 16) u80 80),Z1330,Z1330⟩,(R Z2265 u60 60),Z3498⟩,⟨⟨Z499,(R Z6190 u92 92),Z499,Z499⟩,(R u29 Z1508 29),(R (R Z2486 u80 80) u108 108),Z3793⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6374 u108 108),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1820,(R u124 (R u84 Z2663 84) 124),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z6576 u108 108),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,(R u39 Z1996 39),(R u124 Z3079 124),(R (R Z5123 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5299 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,(R Z6642 u108 108),Z1140,Z1140⟩,Z2136,Z3259⟩,⟨⟨(R Z270 u8 8),Z6034,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1400,(R (R Z7455 u16 16) u80 80),Z1400,Z1400⟩,(R u109 Z2328 109),Z3591⟩,⟨⟨Z531,Z6242,Z531,Z531⟩,(R u93 Z1583 93),(R u49 Z2529 49),Z3874⟩,⟨⟨Z767,Z6426,Z767,Z767⟩,Z1848,(R (R Z2784 u120 120) u126 126),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5613 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1196 87),(R (R Z6791 u16 16) u80 80),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R Z2185 u108 108),Z3337⟩,⟨⟨(R u87 Z340 87),Z6092,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1473 29),(R (R Z7481 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2364 109),Z3651⟩,⟨⟨Z557,(R (R Z6298 u16 16) u80 80),Z557,Z557⟩,(R (R Z1657 u80 80) u92 92),(R u49 Z2576 49),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R u84 Z925 84),(R Z6500 u92 92),(R u84 Z925 84),(R u84 Z925 84)⟩,(R u109 Z1917 109),Z2946,(R (R Z4897 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5768,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),Z7230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2237 u108 108),Z3456⟩,⟨⟨Z476,(R Z6144 u108 108),Z476,Z476⟩,(R u93 Z1496 93),(R u109 Z2420 109),Z3738⟩,⟨⟨Z580,(R (R Z6341 u16 16) u80 80),Z580,Z580⟩,(R Z1763 u97 97),(R u113 Z2615 113),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R u84 Z1016 84),Z6548,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1970,(R u124 Z3028 124),(R (R Z5038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5976,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1352,(R (R Z7415 u16 16) u80 80),Z1352,Z1352⟩,(R u45 Z2302 45),Z3505⟩,⟨⟨Z503,Z6200,Z503,Z503⟩,(R u93 Z1528 93),(R u49 Z2496 49),Z3799⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6384,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1824,(R u49 Z2682 49),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),Z6586,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,(R u39 Z2035 39),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z5144 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5179 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1088 93),(R Z6602 u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z194,Z5994,Z194,Z194⟩,⟨(R Z1357 u92 92),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2316 109),Z3547⟩,⟨⟨Z508,Z6210,Z508,Z508⟩,(R Z1552 u126 126),(R u113 Z2511 113),Z3830⟩,⟨⟨(R Z695 u16 16),Z6396,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1830,(R u113 Z2719 113),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5439 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,Z6668,Z1146,Z1146⟩,Z2151,(R u124 Z3297 124)⟩,⟨⟨Z291,Z6052,Z291,Z291⟩,⟨(R Z1408 u92 92),(R (R Z7463 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2334 45),Z3618⟩,⟨⟨Z543,Z6260,Z543,Z543⟩,(R u93 (R u87 Z1594 87) 93),(R u113 Z2550 113),Z3879⟩,⟨⟨Z776,Z6438,Z776,Z776⟩,Z1857,(R u87 Z2831 87),(R (R Z4861 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5668 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,(R (R Z6938 u16 16) u80 80),Z1201,Z1201⟩,Z2197,Z3359⟩,⟨⟨(R u65 Z434 65),Z6106,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1485 93),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2385 45),Z3710⟩,⟨⟨Z562,(R (R Z6310 u16 16) u80 80),Z562,Z562⟩,(R Z1735 u33 33),(R u49 Z2587 49),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z936,(R Z6516 u92 92),Z936,Z936⟩,Z1937,(R u124 Z2975 124),(R (R Z4933 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5849 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,Z7284,Z1307,Z1307⟩,Z2244,Z3465⟩,⟨⟨Z489,(R (R Z6174 u16 16) u80 80),Z489,Z489⟩,(R u29 Z1501 29),(R (R Z2458 u16 16) u64 64),Z3760⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6350,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R (R Z1812 u97 97) u103 103),(R (R Z2649 u56 56) u60 60),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R u84 Z1025 84),Z6560,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u39 Z1978 39),(R u124 Z3033 124),Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5254 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z6618,Z1105,Z1105⟩,(R u45 Z2084 45),(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u65 Z227 65),(R Z6004 u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,(R (R Z7445 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2320 109),Z3566⟩,⟨⟨Z512,Z6220,Z512,Z512⟩,(R u29 Z1557 29),Z2522,Z3854⟩,⟨⟨(R Z719 u80 80),Z6412,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1834,(R u62 Z2754 62),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5474,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1181 87),Z6766,(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2170,Z3317⟩,⟨⟨(R Z295 u72 72),Z6068,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1414,(R (R (R Z7468 u16 16) u80 80) u108 108),Z1414,Z1414⟩,(R u45 Z2338 45),Z3633⟩,⟨⟨Z547,Z6276,Z547,Z547⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2554 113),Z3883⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6458,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R Z1868 u108 108),(R u113 Z2921 113),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5721 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 (R u84 Z1232 84) 87),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,Z2209,Z3417⟩,⟨⟨Z455,Z6116,Z455,Z455⟩,⟨(R u93 Z1489 93),(R (R Z7711 u64 64) u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2395 45),Z3722⟩,⟨⟨Z567,(R (R Z6318 u16 16) u80 80),Z567,Z567⟩,Z1753,(R u49 Z2591 49),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6530 u64 64) u92 92),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1951,(R u124 Z2988 124),(R (R Z4998 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5942,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1323,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1323,Z1323⟩,Z2253,Z3493⟩,⟨⟨Z496,Z6182,Z496,Z496⟩,(R u29 Z1505 29),Z2469,Z3765⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z6362,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,(R (R Z1817 u97 97) u103 103),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u84 Z1034 84),Z6570,(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u39 Z1987 39),Z3042,Z5093⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5273 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1114,(R Z6632 u108 108),Z1114,Z1114⟩,(R u109 Z2122 109),Z3242⟩,⟨⟨Z256,Z6020,Z256,Z256⟩,⟨Z1380,(R (R Z7451 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2324 109),Z3582⟩,⟨⟨Z524,(R Z6230 u64 64),Z524,Z524⟩,(R u93 Z1580 93),(R u49 Z2526 49),Z3866⟩,⟨⟨Z724,Z6420,Z724,Z724⟩,Z1838,(R (R Z2781 u120 120) u126 126),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5588,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1190 87),(R (R Z6784 u16 16) u80 80),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2182,Z3328⟩,⟨⟨(R Z299 u72 72),Z6078,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7477 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2359 109),Z3642⟩,⟨⟨Z554,Z6288,Z554,Z554⟩,(R (R Z1653 u80 80) u92 92),(R u113 Z2558 113),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u84 Z922 84),(R Z6494 u92 92),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u45 (R u39 Z1886 39) 45),(R u113 Z2934 113),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5738,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1278 u17 17),(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2233,Z3451⟩,⟨⟨Z471,Z6134,Z471,Z471⟩,⟨(R u93 Z1493 93),(R (R Z7802 u64 64) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2409 109),Z3733⟩,⟨⟨Z574,(R (R Z6328 u16 16) u80 80),Z574,Z574⟩,(R Z1760 u97 97),(R u113 Z2612 113),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u84 Z970 84),(R Z6542 u108 108),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1963,Z3018,(R (R Z5008 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5970 u16 16) u80 80),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1341,(R (R Z7403 u16 16) u80 80),Z1341,Z1341⟩,(R Z2266 u60 60),Z3500⟩,⟨⟨Z500,(R Z6192 u92 92),Z500,Z500⟩,(R u62 (R u29 Z1509 29) 62),(R (R Z2487 u80 80) u108 108),Z3794⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6376 u108 108),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1821,(R u124 Z2668 124),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z6578,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,(R u39 Z2001 39),(R u124 Z3080 124),Z5126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5309 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R Z6644 u108 108),Z1142,Z1142⟩,Z2139,Z3260⟩,⟨⟨Z281,Z6036,Z281,Z281⟩,⟨Z1402,(R (R Z7459 u16 16) u80 80),Z1402,Z1402⟩,(R u45 Z2330 45),Z3596⟩,⟨⟨Z536,Z6244,Z536,Z536⟩,(R u93 (R u87 Z1590 87) 93),(R u49 Z2530 49),Z3875⟩,⟨⟨(R Z771 u80 80),Z6428,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1850,(R Z2785 u126 126),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1197 87),Z6809,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R Z2186 u108 108),Z3339⟩,⟨⟨(R u87 Z343 87),Z6094,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u29 Z1474 29),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2381 u126 126),Z3675⟩,⟨⟨Z558,(R (R Z6300 u16 16) u80 80),Z558,Z558⟩,(R (R Z1658 u80 80) u92 92),(R u49 Z2577 49),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z926,(R Z6502 u92 92),Z926,Z926⟩,(R (R Z1920 u97 97) u103 103),(R u62 Z2952 62),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5770 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),(R Z7243 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2238 u108 108),Z3458⟩,⟨⟨Z478,Z6146,Z478,Z478⟩,(R u93 Z1497 93),(R u109 Z2421 109),Z3739⟩,⟨⟨Z581,(R (R Z6342 u16 16) u80 80),Z581,Z581⟩,Z1765,(R u113 Z2616 113),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨(R u84 Z1018 84),Z6552,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1971,(R u124 Z3029 124),Z5041⟩⟩,⟨⟨⟨Z182,Z5980,Z182,Z182⟩,⟨Z1353,(R (R Z7421 u16 16) u80 80),Z1353,Z1353⟩,(R (R u45 Z2312 45) u61 61),Z3506⟩,⟨⟨Z504,Z6202,Z504,Z504⟩,(R u93 Z1529 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3800⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6386,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1825,(R u49 Z2688 49),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6588,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2041,(R u124 (R (R Z3102 u92 92) u108 108) 124),Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5189 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1095,(R Z6604 u108 108),Z1095,Z1095⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z195 1),Z5996,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R (R (R Z7442 u16 16) u80 80) u92 92),Z1358,Z1358⟩,(R u109 Z2317 109),Z3555⟩,⟨⟨Z509,Z6212,Z509,Z509⟩,Z1553,(R u113 Z2512 113),Z3842⟩,⟨⟨Z696,(R Z6398 u64 64),Z696,Z696⟩,Z1831,Z2731,(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5460 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1147,Z6680,Z1147,Z1147⟩,Z2152,Z3300⟩,⟨⟨Z292,(R Z6058 u92 92),Z292,Z292⟩,⟨(R Z1409 u92 92),(R (R Z7465 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u62 (R u45 Z2335 45) 62),Z3619⟩,⟨⟨Z544,Z6264,Z544,Z544⟩,(R u93 Z1595 93),(R u113 Z2551 113),Z3880⟩,⟨⟨Z883,Z6440,Z883,Z883⟩,Z1860,(R (R Z2834 u103 103) u120 120),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5689 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R (R Z1224 u8 8) u20 20) u23 23) u56 56),(R (R Z6941 u16 16) u80 80),(R (R (R (R Z1224 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1224 u8 8) u20 20) u23 23) u56 56)⟩,Z2198,Z3373⟩,⟨⟨(R u65 Z440 65),Z6108,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1486 93),(R Z7632 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2386 45),Z3715⟩,⟨⟨Z563,(R (R Z6312 u16 16) u80 80),Z563,Z563⟩,(R Z1736 u33 33),(R u49 Z2588 49),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R Z6518 u92 92),(R (R (R Z957 u17 17) u20 20) u23 23),(R (R (R Z957 u17 17) u20 20) u23 23)⟩,Z1940,(R u124 Z2976 124),Z4960⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5859 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1311,(R (R Z7298 u16 16) u80 80),Z1311,Z1311⟩,Z2246,Z3488⟩,⟨⟨Z491,(R (R Z6176 u16 16) u80 80),Z491,Z491⟩,(R u29 Z1502 29),(R (R Z2459 u16 16) u64 64),Z3762⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6352,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R (R Z1813 u97 97) u103 103),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u84 Z1027 84),Z6562,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u39 Z1981 39),(R u124 Z3034 124),Z5062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5257,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z6620,Z1107,Z1107⟩,(R u109 Z2110 109),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z233 65),Z6008,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R (R (R Z7446 u16 16) u80 80) u108 108),Z1369,Z1369⟩,(R u109 Z2321 109),Z3572⟩,⟨⟨Z518,Z6222,Z518,Z518⟩,(R u29 Z1565 29),(R u49 Z2523 49),Z3855⟩,⟨⟨(R Z720 u80 80),Z6414,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1835,(R Z2757 u56 56),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5477 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1183 87),Z6770,(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2171,Z3318⟩,⟨⟨(R Z296 u72 72),Z6070,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1416,(R (R (R Z7470 u16 16) u80 80) u108 108),Z1416,Z1416⟩,(R u62 (R u45 Z2339 45) 62),Z3635⟩,⟨⟨Z548,Z6278,Z548,Z548⟩,(R (R Z1630 u16 16) u64 64),(R u113 Z2555 113),Z3885⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6460,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R Z1869 u108 108),(R u113 Z2927 113),(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5732,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,(R (R Z7080 u16 16) u80 80),Z1254,Z1254⟩,Z2210,Z3422⟩,⟨⟨Z459,Z6120,Z459,Z459⟩,⟨(R u93 Z1490 93),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3725⟩,⟨⟨Z568,(R (R (R Z6322 u16 16) u80 80) u108 108),Z568,Z568⟩,Z1755,(R u113 Z2602 113),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z6534,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,Z1954,(R Z2997 u126 126),Z5005⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5954,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1327,Z7323,Z1327,Z1327⟩,Z2255,Z3495⟩,⟨⟨Z497,Z6184,Z497,Z497⟩,(R u29 Z1506 29),(R (R Z2483 u80 80) u108 108),Z3771⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z6366,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1818,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z6572,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,(R u39 Z1989 39),Z3044,(R (R Z5098 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5281 u56 56) u120 120),Z35,Z35⟩,⟨Z1133,(R Z6636 u108 108),Z1133,Z1133⟩,(R u109 Z2128 109),Z3245⟩,⟨⟨Z267,Z6024,Z267,Z267⟩,⟨Z1383,(R (R Z7453 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2325 109),Z3585⟩,⟨⟨Z525,(R (R Z6236 u16 16) u80 80),Z525,Z525⟩,(R u93 (R u87 Z1581 87) 93),(R u49 Z2527 49),Z3868⟩,⟨⟨(R Z747 u16 16),(R Z6422 u108 108),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1845,(R (R Z2782 u120 120) u126 126),(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1193 87),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R Z2183 u108 108),Z3331⟩,⟨⟨Z300,Z6082,Z300,Z300⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 Z2360 109),Z3644⟩,⟨⟨Z555,(R (R Z6294 u16 16) u80 80),Z555,Z555⟩,(R Z1654 u92 92),Z2574,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u84 Z923 84),(R Z6496 u92 92),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z1905 109),(R u113 Z2939 113),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5739 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2235,Z3452⟩,⟨⟨Z472,Z6138,Z472,Z472⟩,(R u93 Z1494 93),(R u109 Z2411 109),Z3735⟩,⟨⟨Z575,(R (R Z6330 u16 16) u80 80),Z575,Z575⟩,(R Z1761 u97 97),(R u113 Z2613 113),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u87 Z979 87),(R Z6544 u108 108),(R u87 Z979 87),(R u87 Z979 87)⟩,Z1966,(R Z3023 u60 60),Z5023⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5972 u16 16) u80 80),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1343,(R (R Z7407 u16 16) u80 80),Z1343,Z1343⟩,(R u45 Z2297 45),Z3501⟩,⟨⟨Z501,Z6194,Z501,Z501⟩,(R u62 (R u29 Z1510 29) 62),(R u49 Z2490 49),Z3795⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6378,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1822,(R u124 (R u84 Z2669 84) 124),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z6580,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,Z2030,(R u124 Z3083 124),Z5137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5433,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,(R Z6648 u108 108),Z1143,Z1143⟩,Z2140,Z3261⟩,⟨⟨Z282,Z6038,Z282,Z282⟩,⟨Z1403,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1403,Z1403⟩,(R u45 Z2331 45),Z3613⟩,⟨⟨Z539,(R Z6252 u92 92),Z539,Z539⟩,(R u93 Z1591 93),(R u49 Z2531 49),Z3876⟩,⟨⟨(R Z772 u80 80),Z6432,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1851,(R (R Z2786 u120 120) u126 126),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5621 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1198 87),(R (R Z6932 u16 16) u80 80),(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2187,Z3351⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z6098 u64 64),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R (R Z7484 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2382,Z3677⟩,⟨⟨Z559,(R (R Z6302 u16 16) u80 80),Z559,Z559⟩,Z1712,(R u49 Z2578 49),(R (R Z4741 u8 8) u72 72)⟩,⟨⟨Z927,(R (R Z6506 u92 92) u108 108),Z927,Z927⟩,Z1924,(R u62 Z2964 62),Z4915⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5785 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R Z7265 u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2239 u108 108),Z3460⟩,⟨⟨Z483,Z6154,Z483,Z483⟩,(R u93 Z1498 93),(R u109 Z2424 109),Z3756⟩,⟨⟨Z585,(R (R Z6344 u16 16) u80 80),Z585,Z585⟩,(R Z1789 u33 33),(R u113 Z2617 113),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u84 Z1019 84),Z6554,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1972,(R u124 Z3030 124),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5988 u92 92),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1354 u92 92),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2313 109),Z3519⟩,⟨⟨Z505,Z6204,Z505,Z505⟩,(R u93 Z1531 93),(R u113 Z2506 113),Z3810⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6390,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1826,(R u113 Z2708 113),(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z6590,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2067,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R Z5153 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20797 ok20797)
