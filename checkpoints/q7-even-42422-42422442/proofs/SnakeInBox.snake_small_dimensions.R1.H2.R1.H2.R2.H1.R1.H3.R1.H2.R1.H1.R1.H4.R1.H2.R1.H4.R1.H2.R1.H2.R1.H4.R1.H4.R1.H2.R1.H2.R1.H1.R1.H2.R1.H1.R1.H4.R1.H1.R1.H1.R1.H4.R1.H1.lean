import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s36134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105568) (lf 134149814779916) (lf 57349)) (node (lf 846763051944411276) (lf 918834390481076278) (lf 9076734934150581715000) (lf 846763051944411276)) (node (lf 12416630952) (lf 138548935098396) (lf 12416630952) (lf 12416630952)) (node (lf 6241820701) (lf 1130493675550572552) (lf 6241820701) (lf 6241820701))) (node (node (lf 7305658333200028598407) (lf 3359023) (lf 114359142055956) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 954842291477086224) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 774711502401011752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 11141341222) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 3211625) (lf 114360215797796) (lf 112711552868493)) (node (lf 15906218125) (lf 810733698323546136) (lf 15906218125) (lf 15906218125)) (node (lf 44535388872717) (lf 7896161321232462676012) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1130537660042870852) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46731190542357) (lf 810737553593761820) (lf 7305658340891777351716) (lf 46731190542357)) (node (lf 101716973625493) (lf 13690830872) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509764628) (lf 117659958689846) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566549) (lf 17180983304) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1204363) (lf 3211529) (lf 8707691942095406694412) (lf 1204363)) (node (lf 319523) (lf 109958679560227) (lf 9076734940747651481668) (lf 319523)) (node (lf 1466539) (lf 7527046288075924013086) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 1130537656016338952) (lf 794719) (lf 794719))) (node (node (lf 79791760605869320014209028) (lf 3473729) (lf 8781478922788425629716) (lf 79791760605869320014209028)) (node (lf 12416524455) (lf 711647913478176784) (lf 12416524455) (lf 12416524455)) (node (lf 118210990497927) (lf 900812291967615016) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 15973179502) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750411) (lf 3424633) (lf 17181229094) (lf 25840603750411)) (node (lf 12819226767) (lf 1008893184392282136) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323533) (lf 9297978763947629002798) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 140754334384208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519248530) (lf 783715955963707422) (lf 8560172045895129923620) (lf 954862087519248530)) (node (lf 30239992635415) (lf 1135024762163740696) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134471) (lf 138551887888456) (lf 14430134471) (lf 14430134471)) (node (lf 1135041811574325428) (lf 7674674271766769500168) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 127552879132686) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 14362001475) (lf 1153052359779008582) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 9297969747952281223198) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490641) (lf 1130538755796418572) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11476770955) (lf 3539273) (lf 1153052356423565332) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 95667175669776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 6715398563727063498796) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3473791) (lf 135253084520516) (lf 783713206178758790)) (node (lf 3691421747) (lf 900814488306286616) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 1008901981559586862) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040935654) (lf 140754334695542) (lf 16040935654) (lf 16040935654))) (node (node (lf 118208171532435) (lf 11274838056) (lf 7674674288259443916838) (lf 118208171532435)) (node (lf 135801968418983) (lf 92369446043676) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101239497) (lf 8265105227498765598796) (lf 15101239497) (lf 15101239497)) (node (lf 7986913385) (lf 9002902895471056437256) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1153030365788028942) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 116561319690324) (lf 1153056760107286632) (lf 88859811084653856798556166)) (node (lf 2621496) (lf 116558836432926) (lf 2621496) (lf 2621496)) (node (lf 1876163) (lf 1044920335634071572) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888517) (lf 3391835) (lf 9076536757075279380502) (lf 24740957888517)) (node (lf 59927477723173) (lf 9298059812248247402512) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012101) (lf 8264961094718503436332) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 936849887965347896) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 936828446616682632) (lf 98966985670680) (lf 130857453863016) (lf 936828446616682632)) (node (lf 33538930286629) (lf 819754091852234776) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159329702032) (lf 12080513076) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852679219) (lf 7305586267904576503816) (lf 7852679219) (lf 7852679219))) (node (node (lf 1261038683667218452) (lf 11677491246) (lf 1153052357631524902) (lf 1261038683667218452)) (node (lf 3825655833) (lf 98966515908636) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 9298122900026426048596) (lf 1810587) (lf 1810587)) (node (lf 141304224653533) (lf 1153056753664835592) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 6789140486433576091660) (lf 155659)) (node (lf 8117414155484147122316) (lf 963870381587218467) (lf 9003056044246666379320) (lf 8117414155484147122316)) (node (lf 499739) (lf 963856089681149980) (lf 499739) (lf 499739)) (node (lf 15101305045) (lf 1130504670667014152) (lf 15101305045) (lf 15101305045))) (node (node (lf 40133315338245) (lf 3277107) (lf 134150351650836) (lf 40133315338245)) (node (lf 57727112241161) (lf 6641530507245635469328) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 6715425583125804515368) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 16845832248) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3195245) (lf 134151425392676) (lf 112711552966797)) (node (lf 25841409253391) (lf 954848888546885656) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 8265105209906579554348) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1130531063107223622) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 10940022812) (lf 9002758795676143108132) (lf 46732801187861)) (node (lf 134702859460773) (lf 112157702848536) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804037) (lf 8265096208204882935862) (lf 14832804037) (lf 14832804037)) (node (lf 68727329300533) (lf 8560027915313891016712) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 7158066364012550996100) (lf 3457291) (lf 7674737324360576057356) (lf 7158066364012550996100)) (node (lf 1368227) (lf 13690830915) (lf 1153051260133146692) (lf 1368227)) (node (lf 2056363) (lf 774706004842872862) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 1130484879725854732) (lf 778271) (lf 778271))) (node (node (lf 110512261111941) (lf 3178821) (lf 7674728321559367811092) (lf 110512261111941)) (node (lf 128105521160359) (lf 7379454313390888255504) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035937878814244998) (lf 918826690477129768) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 16509747227) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 127555697705016) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 810740295393411096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 7896125293534955274286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 1130537662458789992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1237015) (lf 10940039198) (lf 8707755005684329529380) (lf 1237015)) (node (lf 11437512781245968695334) (lf 6420178592157042720796) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14967038103) (lf 963880278936961096) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 9002839845076273135624) (lf 974935) (lf 974935)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 135249460641806) (lf 10000375941)) (node (lf 99517145063557) (lf 15033983072) (lf 9076843033735778336848) (lf 99517145063557)) (node (lf 16980091061) (lf 7822239229252087496734) (lf 16980091061) (lf 16980091061)) (node (lf 17248821457) (lf 828747553117241358) (lf 17248821457) (lf 17248821457))) (node (node (lf 13624500363) (lf 3457357) (lf 108861718052886) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 7379508356586416799760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 8264925065921484406828) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 891803996086911014) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 10939662403) (lf 129755660517446) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 963864884028997656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62128917192721) (lf 109963242962996) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040902830) (lf 8559919828922833928200) (lf 16040902830) (lf 16040902830))) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 9002839861568947552294) (lf 118209782210711)) (node (lf 135801968320663) (lf 756690506821730332) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034138824) (lf 1135019264605814860) (lf 15034138824) (lf 15034138824)) (node (lf 206716105818168) (lf 8781587002582412951560) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 4764917767) (lf 3326245) (lf 9076842997451894620174) (lf 4764917767)) (node (lf 96218610196615) (lf 1135024762163740739) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 138549069316126) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130538756333289492) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3408225) (lf 1153022669743390742) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 116557896908816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027399305) (lf 8265042159511796252716) (lf 14027399305) (lf 14027399305)) (node (lf 1049465172316979368) (lf 1130533261190987832) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5570453523) (lf 112161125400600) (lf 130857722298476) (lf 5570453523)) (node (lf 64324987297813) (lf 954862082686615576) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 1153003977105915912) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 1135002774548742190) (lf 8707746009480191049784) (lf 253979)) (node (lf 3825639449) (lf 7896026204447548293148) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 1008923971792142422) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131196) (lf 6051198665889813790732) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 8707601870102859120652) (lf 1138821)) (node (lf 105014031999119) (lf 1135007172595253302) (lf 1153052358839484472) (lf 105014031999119)) (node (lf 1548467) (lf 1134992876326748188) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045))) (node (node (lf 40133852274697) (lf 3424567) (lf 7231862348601457147924) (lf 40133852274697)) (node (lf 57728185999369) (lf 702640714223419408) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 9297969753449839362088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 16845946950) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 107763280150566) (lf 7527046286980976582794)) (node (lf 1360147563759878182) (lf 1134992876326060056) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 130306155323595) (lf 9298167914032467279916) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 1130538759688732742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 7305739405685070168100) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 15033171992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 112163608428616) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 7305658325498614562824) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 82472901722126) (lf 2483101701)) (node (lf 29140078370853) (lf 1008918479804039244) (lf 8781587036667273412678) (lf 29140078370853)) (node (lf 499765) (lf 7822203200455068467230) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 828747552983023628) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3293509) (lf 8560226080294565445652) (lf 7379454313395251101828)) (node (lf 15637749925) (lf 7379472327789397770256) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453701) (lf 123156577386536) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 2097403) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 3441021) (lf 135252279214136) (lf 96217938927759)) (node (lf 11611218065) (lf 11274616856) (lf 11611218065) (lf 11611218065)) (node (lf 8707854107422429315212) (lf 116559910174766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 1130534364192292972) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 30238650343447) (lf 89620801781790) (lf 1153030367264423972) (lf 30238650343447)) (node (lf 135802102669491) (lf 8264852999531353325596) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 116561923440716) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 8560172030501967134728) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 7231862345302922264590) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 1597552) (lf 9076870055333542608976) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 7822320294045380313118) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 1130517865209397262) (lf 827427) (lf 827427))) (node (node (lf 42333143932939) (lf 3244369) (lf 130851950936086) (lf 42333143932939)) (node (lf 11745452171) (lf 9297969740255699828752) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 7822230229749414133804) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243881) (lf 1044926383417786406) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 79724190736521) (lf 13087408144) (lf 17181491270) (lf 79724190736521)) (node (lf 12282388627) (lf 819750793317302296) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461164236816) (lf 112162266251316) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 6789041405042750504968) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386419851410) (lf 11543273516) (lf 8707800042780114944038) (lf 963870386419851410)) (node (lf 9076626847213796245654) (lf 8264916049926136627228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 138552693194836) (lf 761883) (lf 761883)) (node (lf 2056435) (lf 8707908112678497615880) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 7674521155976508391444) (lf 11208302727)) (node (lf 127005875298439) (lf 711647907975200784) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728707) (lf 9298113863140357341214) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130511268676403222) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3539297) (lf 1153035863883120662) (lf 95118293049483)) (node (lf 11611234445) (lf 138548129792016) (lf 11611234445) (lf 11611234445)) (node (lf 5167996939) (lf 7896125292435443646508) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 140754334187576) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 116559171977240) (lf 134156391448686) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 1135006070465789976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 1135006070466281524) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 107761266884616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 12080930868) (lf 8560181064089500958776) (lf 1269907)) (node (lf 3825541145) (lf 112160655638556) (lf 3825541145) (lf 3825541145)) (node (lf 1663131) (lf 1130480481410842632) (lf 1663131) (lf 1663131)) (node (lf 210014640652382) (lf 91268860657676) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1153011673955860492) (lf 1138823)) (node (lf 999903581552459918) (lf 13423370312) (lf 9002902928456405270596) (lf 999903581552459918)) (node (lf 1564851) (lf 756691606333358110) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 1130531058946473992) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 8560036929110215540756) (lf 79791760533807327459983364)) (node (lf 11342766245) (lf 6715326490739862650896) (lf 11342766245) (lf 11342766245)) (node (lf 12027664485213765386246) (lf 819747498674798632) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 16846225512) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 3539313) (lf 129753513033766) (lf 17043571204107)) (node (lf 16040452267) (lf 900806791724777496) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871693) (lf 8264952088618760306734) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1130534362313244752) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136348821) (lf 107212853608476) (lf 9002839860469435924516) (lf 117110136348821)) (node (lf 1499191) (lf 116555749425176) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 116561655005256) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 9002758780282980319240) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 101164599672846) (lf 4630618117)) (node (lf 55528894275589) (lf 14227767363) (lf 8707908146763358076998) (lf 55528894275589)) (node (lf 4094074925) (lf 98966650126366) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818512) (lf 1044920335097200652) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1006739467) (lf 3227975) (lf 8707908119275567382548) (lf 1006739467)) (node (lf 12416524425) (lf 8264916043329066860560) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453641) (lf 9298113868637915480104) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 882795697320525860) (lf 16577798375) (lf 16577798375))) (node (node (lf 711647915559436422) (lf 3359103) (lf 127556503011396) (lf 711647915559436422)) (node (lf 11678351504) (lf 1134999473395925016) (lf 11678351504) (lf 11678351504)) (node (lf 62127843418185) (lf 138550143057966) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210991) (lf 1130538762373087342) (lf 7584210991) (lf 7584210991))) (node (node (lf 47832447049751) (lf 900812289282998307) (lf 1153051257985663012) (lf 47832447049751)) (node (lf 101717107859607) (lf 6641584557038233780252) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 138552156323916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 1153029265873731592) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 7674674275065304383502) (lf 1006706695)) (node (lf 1368103) (lf 963886874261880867) (lf 8781713156148537688168) (lf 1368103)) (node (lf 21475328056) (lf 112160789856286) (lf 21475328056) (lf 21475328056)) (node (lf 106994141370981130044981282) (lf 10403086356) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42332338626565) (lf 3424597) (lf 6789140491931134230550) (lf 42332338626565)) (node (lf 24741897609229) (lf 109960827043856) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 9297969755648862617644) (lf 13490512009) (lf 13490512009)) (node (lf 7584161833) (lf 1130538757541249062) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940489) (lf 107212852920344) (lf 134154378182736) (lf 9731940489)) (node (lf 31339638579237) (lf 954858784151683096) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 9298077846437966217268) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662138960) (lf 7674512142180183867400) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13745439023113) (lf 810743601377476654) (lf 1153035864956862502) (lf 13745439023113)) (node (lf 3825655861) (lf 7895990175650529263644) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 15033303136) (lf 1827037) (lf 1827037)) (node (lf 1711436585662906428) (lf 9003074032256896827400) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 91269397528596) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 819734300642705424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 7379472340983537303592) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 1130537656955863062) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3260771) (lf 91270471270436) (lf 95117487743109)) (node (lf 11611185293) (lf 711654505045000216) (lf 11611185293) (lf 11611185293)) (node (lf 1053954476615417994) (lf 117659287601196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 1044942876092203076) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 10939662360) (lf 17181868148) (lf 15944596496403)) (node (lf 134702322573477) (lf 1008906378532012056) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 7896125297933001785398) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852679221) (lf 129751499767816) (lf 7852679221) (lf 7852679221))) (node (node (lf 10478164998020038606868) (lf 963869287243235380) (lf 8560226100085774745656) (lf 10478164998020038606868)) (node (lf 101717107974313) (lf 116558702215196) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 1130485978969063432) (lf 8389402717) (lf 8389402717)) (node (lf 17249042656) (lf 114358605185036) (lf 17249042656) (lf 17249042656)))))) (node (node (node (node (node (lf 90117) (lf 17249042656) (lf 135249326424076) (lf 90117)) (node (lf 990878240020267148) (lf 12215148598) (lf 1153035866164822072) (lf 990878240020267148)) (node (lf 12416614568) (lf 8265096193911231774748) (lf 12416614568) (lf 12416614568)) (node (lf 8389369933) (lf 747682759421771784) (lf 8389369933) (lf 8389369933))) (node (node (lf 1122313) (lf 3408175) (lf 127553281785876) (lf 1122313)) (node (lf 57727112241189) (lf 79172353589264) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 7379481348182792060968) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 16845684774) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3309929) (lf 127554355527716) (lf 95118293049477)) (node (lf 130303739076749) (lf 900805692213133336) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625501773) (lf 8265096202707324796972) (lf 59929625501773) (lf 59929625501773)) (node (lf 59930564993069) (lf 1130538759554515012) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 29138736029701) (lf 900805692213452828) (lf 8560036937906308562980) (lf 29138736029701)) (node (lf 134702591025317) (lf 954875276826345496) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 123157516910646) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 6125057697579801018376) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335435) (lf 3227913) (lf 8781478918390379118604) (lf 1335435)) (node (lf 352291) (lf 109962102440008) (lf 1153035866970128452) (lf 352291)) (node (lf 1466523) (lf 94568603549726) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130538755527983112) (lf 6510338079) (lf 6510338079))) (node (node (lf 110510650499207) (lf 3506497) (lf 9002839851673342902292) (lf 110510650499207)) (node (lf 11342766217) (lf 9297870661063897497616) (lf 11342766217) (lf 11342766217)) (node (lf 127008023044231) (lf 9298059825442386935848) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 16846274670) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750407) (lf 3449251) (lf 107764488110136) (lf 25840603750407)) (node (lf 16040583343) (lf 86868935032856) (lf 16040583343) (lf 16040583343)) (node (lf 130306960629957) (lf 7527172397661583638574) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1130533264412213352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087049461892) (lf 810737553727979550) (lf 9076680879959936892964) (lf 954862087049461892)) (node (lf 65424633258023) (lf 123152819290136) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650899) (lf 8265096218100487585864) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 8560117987306438590472) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 129751902421006) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 14362894422) (lf 1153055658313941062) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 7379517371482252951582) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 140754333827084) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624254603) (lf 3244363) (lf 90170020102166) (lf 13624254603)) (node (lf 1400875) (lf 7822203192758487072784) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 7379481350381815316524) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 828753601303609382) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 3506559) (lf 17181474884) (lf 1187857)) (node (lf 3557187603) (lf 918828887084204056) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 9298167915131978907694) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877742) (lf 76974940848136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145171) (lf 963862690173468712) (lf 8560118003799113007142) (lf 118209782145171)) (node (lf 135801968418967) (lf 7822176177757792567324) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159665344712) (lf 963882477960216652) (lf 123159665344712) (lf 123159665344712)) (node (lf 7986913337) (lf 1153030365385375752) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 8707800029585975410702) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 1135023665269669972) (lf 1153052362329145452) (lf 88859811120682653817520134)) (node (lf 565315) (lf 117658348077086) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932933) (lf 3490139) (lf 7305658333195195957270) (lf 42333143932933)) (node (lf 59926403915789) (lf 112159850332176) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 109962706092076) (lf 13490495625) (lf 13490495625)) (node (lf 128108474212521) (lf 1130517868027969592) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1204243) (lf 100066497314840) (lf 134155988795496) (lf 1204243)) (node (lf 31339638464533) (lf 900818886352863256) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 138550545711156) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986896947) (lf 7674521149379438624776) (lf 7986896947) (lf 7986896947))) (node (node (lf 1261038683667218440) (lf 963865988708352046) (lf 7305793459875714990136) (lf 1261038683667218440)) (node (lf 466999) (lf 8264952078723155656732) (lf 466999) (lf 466999)) (node (lf 1827019) (lf 1008922872280514644) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 78074720927756) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 7231862344203410636812) (lf 286739)) (node (lf 1302559) (lf 963870386754863158) (lf 1153049060304551992) (lf 1302559)) (node (lf 417835) (lf 9298122869240100470812) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 882790748243132424) (lf 15101305037) (lf 15101305037))) (node (node (lf 40133852209157) (lf 3391797) (lf 135249863294996) (lf 40133852209157)) (node (lf 31338833158153) (lf 7526974222785304559632) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 7379508369780556333096) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 13154607172) (lf 7852564517) (lf 7852564517))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 135250937036836) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 963856087935844376) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 963864885774172204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 1130533262130511942) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840614172431630340) (lf 10469531676) (lf 9076545771971115532324) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1135019264605519896) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 963870383332311094) (lf 16443416773) (lf 16443416773)) (node (lf 68727329169461) (lf 8707601867903835865096) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1089541) (lf 3178765) (lf 8560226075896518934540) (lf 1089541)) (node (lf 1400995) (lf 13691805772) (lf 1153055658179723332) (lf 1400995)) (node (lf 2056347) (lf 9297933719155262193694) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 10403020812) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261177481) (lf 3195205) (lf 8560172037099036901396) (lf 110512261177481)) (node (lf 128104447402121) (lf 92368640737296) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466154191170060422) (lf 9298077839840896450600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 16510050422) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365067) (lf 3375485) (lf 129754720993336) (lf 87420906365067)) (node (lf 11745468585) (lf 819747494782369816) (lf 11745468585) (lf 11745468585)) (node (lf 8117504253868195217548) (lf 8265060175009817395246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 1130538761970434152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17044108140563) (lf 10603749406) (lf 8781541981979301953572) (lf 17044108140563)) (node (lf 11437512781245968695318) (lf 6641539521041959993372) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16577650887) (lf 9298122893429356281928) (lf 16577650887) (lf 16577650887)) (node (lf 974903) (lf 1153022668803866632) (lf 974903) (lf 974903)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 17181032462) (lf 11074117765)) (node (lf 99517413499013) (lf 917539) (lf 1153049061915164752) (lf 99517413499013)) (node (lf 12684992669) (lf 9297978755151535980574) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1130511268139532302) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 114359276273686) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 7527082309176361648144) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 7379508371979579588652) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 1130512369261789222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361882121) (lf 900799095143686160) (lf 130855172161606) (lf 44531361882121)) (node (lf 12282405043) (lf 1008900880973791256) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 7896107282434980642868) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131407344877742) (lf 8707493781512778776584) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 900814488306475052) (lf 1153022670817132582) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 6420241642551826022428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034122440) (lf 117661971955796) (lf 15034122440) (lf 15034122440)) (node (lf 206716105719864) (lf 9002947931467330224136) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 1153049057485979662) (lf 4765048839)) (node (lf 100616656707719) (lf 123152819290147) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 7896161313535881281566) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 10403102742) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720907) (lf 3473761) (lf 7674728322658879438870) (lf 86321394720907)) (node (lf 11068532865973856059404) (lf 117657408552976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 9298059827641410191404) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 1130534360702631992) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 286744) (lf 134156257230956) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 963869282075574296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 963869283820683316) (lf 16309199059) (lf 16309199059)) (node (lf 16577880275) (lf 90169080578056) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 819754099167117364) (lf 9002893914660080746552) (lf 221195)) (node (lf 466997) (lf 8264961085922410414108) (lf 466997) (lf 466997)) (node (lf 2056403) (lf 1135024762163953750) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 7231790286609372577804) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 8781388846397831544844) (lf 1204357)) (node (lf 855771350710796430) (lf 13422362659) (lf 1153055657374416952) (lf 855771350710796430)) (node (lf 1548459) (lf 6346436652957855711262) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 936833943771676680) (lf 16980353237) (lf 16980353237))) (node (node (lf 40134926016521) (lf 3359035) (lf 7305649324896429572116) (lf 40134926016521)) (node (lf 10920940896786378440740) (lf 9297861653864642740240) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8412670170696942895236) (lf 100066832859176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 13959913552) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3375473) (lf 108862791794726) (lf 7527046286980775231620)) (node (lf 1360147563759878158) (lf 774706000279355416) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 114912724082829) (lf 1135001672419770412) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630988) (lf 140754334302278) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117110136283283) (lf 963856087936163868) (lf 8560118002699601379364) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 917528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 7822338331533634011208) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 7674593206973476683784) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 7674521152677973508110) (lf 4630585349)) (node (lf 55528357437477) (lf 112161125695564) (lf 9002947965552190685254) (lf 55528357437477)) (node (lf 499757) (lf 7895990176750040891422) (lf 499757) (lf 499757)) (node (lf 1585320401457348688) (lf 1130504670935449612) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900812293645844612) (lf 3342661) (lf 8707800032884510294036) (lf 900812293645844612)) (node (lf 101716168319113) (lf 7527046280379342618640) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 11275206696) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 747687708499165220) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3473789) (lf 17181376568) (lf 96217938911371)) (node (lf 95669055717520) (lf 963862685005709336) (lf 95669055717520) (lf 95669055717520)) (node (lf 8707854109071898083468) (lf 117659421818926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 1134996726899245086) (lf 8707908128071660404772) (lf 47830836387863)) (node (lf 105015777091751) (lf 711654510547943452) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 117661435084876) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 8707745983091911983112) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 7305649321597894688782) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 16912769148) (lf 1153052360450097232) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 7896107270340352737310) (lf 12819292319) (lf 12819292319)) (node (lf 876647) (lf 1044920335231418382) (lf 876647) (lf 876647))) (node (node (lf 42334217674763) (lf 3293521) (lf 135249997512726) (lf 42334217674763)) (node (lf 15772016811) (lf 100065222246416) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 7896017206044386557996) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274537) (lf 1130531060959739942) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731956877) (lf 1008895936393117712) (lf 127557308317776) (lf 9731956877)) (node (lf 16308953267) (lf 900815587817930776) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 7822338320538517733428) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 8707502788712033533960) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 8781587019075087368230) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 9297933718055750565916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 123159664394326) (lf 778323) (lf 778323)) (node (lf 2056427) (lf 9076842994153359736840) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 8559964871516177481748) (lf 13355786375)) (node (lf 6715398561535624495238) (lf 756683904919994384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 963857189192777758) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130512368188047382) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093899) (lf 3162467) (lf 8707908120375079010326) (lf 112710479093899)) (node (lf 15906218155) (lf 954842293356625936) (lf 15906218155) (lf 15906218155)) (node (lf 12175328511995280900106) (lf 8265060173910305767468) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040960235) (lf 1130512371275055172) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 116553870237720) (lf 135255903092846) (lf 14161207443)) (node (lf 101716973740197) (lf 900819985864507416) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 109963377180726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 108860778528776) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 12080144436) (lf 8707755016679445807160) (lf 1269899)) (node (lf 466985) (lf 7822338307344378200092) (lf 466985) (lf 466985)) (node (lf 9224371956932425629850) (lf 698136016694919176) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 25636552814) (lf 101164465455116) (lf 25636552814) (lf 25636552814))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7231952416195958210572) (lf 1204359)) (node (lf 8191210140077751713934) (lf 954873077803057219) (lf 1153030369411907652) (lf 8191210140077751713934)) (node (lf 1564843) (lf 9297915704756752678942) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1130533257969762312) (lf 16980353181) (lf 16980353181))) (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 7305739396888977145876) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 7379409277394614468624) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736542807803314182) (lf 109962437656616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 15838961772) (lf 15906676901) (lf 15906676901))) (node (node (lf 25839664226315) (lf 3539315) (lf 130853024677926) (lf 25839664226315)) (node (lf 12819226791) (lf 918821190502694936) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301381) (lf 100067235512366) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 1130537660848177232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283269) (lf 1134996726765027356) (lf 9076626836764408348708) (lf 117110136283269)) (node (lf 31339772698647) (lf 1135023662652096536) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 117661166649416) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135041812513980596) (lf 1153012773199069192) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 107761669537806) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 14228676692) (lf 8781695123058330501190) (lf 88253503491431971867082756)) (node (lf 4094074909) (lf 7822230222052832739358) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802128) (lf 1130531059214909452) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 2885787659) (lf 3293511) (lf 9003056024455457079316) (lf 2885787659)) (node (lf 15637881001) (lf 6641611572038928285712) (lf 15637881001) (lf 15637881001)) (node (lf 57729259986953) (lf 963862686750916648) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 891802896575283236) (lf 15638257863) (lf 15638257863))) (node (node (lf 783705509597364358) (lf 3383707) (lf 129755526299716) (lf 783705509597364358)) (node (lf 11678318736) (lf 783720896249823256) (lf 11678318736) (lf 11678318736)) (node (lf 44535388905489) (lf 8265096203806836424750) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449960495) (lf 140754334629998) (lf 7449960495) (lf 7449960495))) (node (node (lf 84022336846697872777953286) (lf 900812295390167080) (lf 9076897052742051069988) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 6715371533333206204444) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 7896161338824648720460) (lf 15101255893) (lf 15101255893)) (node (lf 1112522164304265398) (lf 7674737322161552801800) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 8781478919489890746382) (lf 1543577607)) (node (lf 30239724216359) (lf 963886879429279828) (lf 1153051262549065832) (lf 30239724216359)) (node (lf 21475328056) (lf 7822338308443889827870) (lf 21475328056) (lf 21475328056)) (node (lf 1892581) (lf 1130494775867523092) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3424599) (lf 7305649325995941199894) (lf 24740957921293)) (node (lf 59926403964965) (lf 7822320286348798918672) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 7527091331768779194412) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 140754334040102) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697043081) (lf 89620801110040) (lf 135253889826896) (lf 114908697043081)) (node (lf 29140480991253) (lf 963865983540641816) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 116560312827956) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657386792527921232) (lf 1153002877594271752) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 31337759301653) (lf 900815587818102830) (lf 8707908129171172032550) (lf 31337759301653)) (node (lf 31339772813337) (lf 8264925057125391384604) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 138553498501216) (lf 1810643) (lf 1810643)) (node (lf 1711436585126035516) (lf 1153051256106614792) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 101165002326036) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 900799095143333904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 7527046293573482151976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130538756467507222) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 3309923) (lf 101166076067876) (lf 112709673787525)) (node (lf 15906218149) (lf 756690501989793816) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 123156845821996) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 138549404860440) (lf 17181884534) (lf 29139004465171)) (node (lf 103916265447589) (lf 1135007169977434136) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200348022960848916) (lf 8265060179407863906358) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329415253) (lf 130851011411976) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10478164998020038606860) (lf 1008905283517022260) (lf 8707800052675719594040) (lf 10478164998020038606860)) (node (lf 101717040857256) (lf 117658213859356) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321693) (lf 10402988040) (lf 6510321693) (lf 6510321693)) (node (lf 2105596) (lf 127552744914956) (lf 2105596) (lf 2105596)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 17181016076) (lf 155653)) (node (lf 990895282651873428) (lf 12214362166) (lf 8707908139066776682552) (lf 990895282651873428)) (node (lf 499763) (lf 954848890426392604) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 1130494775062216712) (lf 6241755165) (lf 6241755165))) (node (node (lf 40133852209159) (lf 3457327) (lf 129752305074196) (lf 40133852209159)) (node (lf 31338833174537) (lf 1134986279256260624) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 7822203205952626606120) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 12348489755) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3342697) (lf 129753378816036) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 918820090991050776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140365) (lf 954857686519414828) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129722662989) (lf 1130517868967493702) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 46732801155093) (lf 900827138327379996) (lf 8707610890496253411364) (lf 46732801155093)) (node (lf 134702591025301) (lf 963882476215304216) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 12214730806) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564533) (lf 6789140484234552836104) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 3293449) (lf 9002839847275296391180) (lf 1335443)) (node (lf 417827) (lf 1135017068199903304) (lf 9076843027138708570180) (lf 417827)) (node (lf 2056371) (lf 7895981169550786134046) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 140747891343368) (lf 778327) (lf 778327))) (node (node (lf 110512261111943) (lf 3522881) (lf 1153022669609173012) (lf 110512261111943)) (node (lf 15637749927) (lf 6346436645261274316816) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575462789314) (lf 112161460944936) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 16375832692) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 3539321) (lf 108863999754296) (lf 81604190059559036492267526)) (node (lf 16040452239) (lf 1134993975837704216) (lf 16040452239) (lf 16040452239)) (node (lf 121509793800333) (lf 109962840309806) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 1071984265065775208) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 819744752982736926) (lf 1153029267752779812) (lf 7822230220957683957892)) (node (lf 65424633258007) (lf 1135030259721961496) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134423) (lf 954873079682203720) (lf 14430134423) (lf 14430134423)) (node (lf 974963) (lf 8707691939896383438856) (lf 974963) (lf 974963)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 130851414065166) (lf 11074084997)) (node (lf 99517413531813) (lf 15033720928) (lf 1153056757825585222) (lf 99517413531813)) (node (lf 12685058221) (lf 7527091324072197799966) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 10403037198) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476787339) (lf 3375437) (lf 91269531746326) (lf 11476787339)) (node (lf 3154485291) (lf 783705507516235792) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077023300) (lf 95669054717996) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781959) (lf 1130504672680280102) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 3539327) (lf 114362497499206) (lf 9346855575561)) (node (lf 7717953587) (lf 11543085080) (lf 7717953587) (lf 7717953587)) (node (lf 53331750363153) (lf 100067638165556) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407344877742) (lf 6789032397843495747592) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488007) (lf 92369916395560) (lf 8707691956389057855526) (lf 100615985488007)) (node (lf 105015642742935) (lf 7895963154052764991516) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034138836) (lf 1008918474234003532) (lf 15034138836) (lf 15034138836)) (node (lf 7986815033) (lf 8560226073697495678984) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 8781587005880947834894) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 117658683834454) (lf 1153056760509939822) (lf 88859811120685952352403462)) (node (lf 581699) (lf 123155906297886) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1130533258775068692) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3318163) (lf 7674674279463350894614) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 7822338300747308433424) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 7822320301741961707564) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 1044936279022436408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 109962102112280) (lf 135255500439656) (lf 1543675923)) (node (lf 64325255864357) (lf 918833285130780696) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 7896161325630509187124) (lf 5839167571) (lf 5839167571)) (node (lf 13651122103080490516530) (lf 8707538817509052563464) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1261038683667202056) (lf 1008901980485435427) (lf 7674728341350577111096) (lf 1261038683667202056)) (node (lf 3825655833) (lf 810733702350274588) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 9298167936022699835476) (lf 2056415) (lf 2056415)) (node (lf 139104664527037) (lf 6789041407241773760524) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 7305649320498383061004) (lf 77978150488493595035746308)) (node (lf 1288081172555055126) (lf 963870381587324982) (lf 8781713129760258621496) (lf 1288081172555055126)) (node (lf 1414163271698956314) (lf 1008892085954936860) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 16980386013) (lf 1130511267736879112) (lf 16980386013) (lf 16980386013))) (node (node (lf 40134925950981) (lf 3424565) (lf 17181081620) (lf 40134925950981)) (node (lf 57728185999397) (lf 85771570872336) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 7822230227550390878248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 16845930564) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3309933) (lf 17181212708) (lf 7526974222789667537028)) (node (lf 61026049810447) (lf 1008892084880637976) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 9298122878036193493036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429613) (lf 1130534361642156102) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371454885892) (lf 13087506460) (lf 1153012775078117412) (lf 83418980840616371454885892)) (node (lf 6936804533563976614036) (lf 14227767320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 1008906379606097974) (lf 14295802005) (lf 14295802005)) (node (lf 112434676543674628493180980) (lf 1153011673687425032) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 872488965) (lf 3195149) (lf 8707908114877520871436) (lf 872488965)) (node (lf 1466531) (lf 954875284275494988) (lf 1153056757691367492) (lf 1466531)) (node (lf 9224227824150015983770) (lf 7379481342685233922078) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 16845471756) (lf 15101321375) (lf 15101321375))) (node (node (lf 756683911430455428) (lf 3227973) (lf 8560181044298291658772) (lf 756683911430455428)) (node (lf 12416524453) (lf 7895963147455695224848) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575395639430) (lf 116559507521576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 16846340214) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 3391869) (lf 130854232637496) (lf 87420906365063)) (node (lf 11745468561) (lf 900812289282998296) (lf 11745468561) (lf 11745468561)) (node (lf 8707800064226900869260) (lf 918829989012013102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 140753058881640) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 30238247673875) (lf 13087522846) (lf 9002902910864219226148) (lf 30238247673875)) (node (lf 101717107957927) (lf 7526983236581629083676) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 9298167929425630068808) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 6125057700878335901710) (lf 13221601413)) (node (lf 125906229502117) (lf 1335408) (lf 9003074071839315427408) (lf 125906229502117)) (node (lf 16980091053) (lf 7527172388865490616350) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1130512367651176462) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3178833) (lf 127553416003606) (lf 1155085)) (node (lf 11611234443) (lf 98965710602256) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 7527082324569524437036) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 936839992360697894) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851340) (lf 10939924496) (lf 134153707094086) (lf 1225023080250851340)) (node (lf 12148170899) (lf 94565516541976) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 8265042163909842763828) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856946281) (lf 1152998479547695112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003734659206) (lf 918828892922937388) (lf 7674728331454972461094) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 6641602571436743295004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 123159530176596) (lf 778333) (lf 778333)) (node (lf 206715971502136) (lf 9076734907762302648328) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 1153055654555844622) (lf 9597689991)) (node (lf 100617059360903) (lf 123152819290179) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130494776001740822) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3490145) (lf 7674737329858134196246) (lf 95117487743115)) (node (lf 11068532865973856010252) (lf 123154966773776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012041) (lf 112161729380396) (lf 15638012041) (lf 15638012041)) (node (lf 128108541313192) (lf 1130537659237564472) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12013707411) (lf 548888) (lf 135255768875116) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1008905279020367896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1008905280094470196) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 91268592222216) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 900818892459933748) (lf 1153029269094957112) (lf 1286299)) (node (lf 3825639465) (lf 109961632350236) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 1135030259722092640) (lf 1728667) (lf 1728667)) (node (lf 9445872513899808129212) (lf 7674521151578461880332) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9002749775282748817420) (lf 1335429)) (node (lf 999886538786652302) (lf 13423108168) (lf 1153056756886061112) (lf 999886538786652302)) (node (lf 1548443) (lf 7379454321087469649950) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1130517864806744072) (lf 14832803997) (lf 14832803997))) (node (node (lf 40134926082057) (lf 3391803) (lf 8560027921910960783380) (lf 40134926082057)) (node (lf 10920940896786378440712) (lf 6198817656675055681552) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412670172895966150788) (lf 7896026211044618059816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 16846028880) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582788) (lf 3457393) (lf 114360350015526) (lf 7527046286980976582788)) (node (lf 11745452199) (lf 783713199668314136) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 7379508373079091216430) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 1044949473161969744) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 1008895937198424092) (lf 8707691955289546227748) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 16912449560) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 7896125307828606435400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 8560036922513145774088) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 90169483231246) (lf 1409392645)) (node (lf 29140078338053) (lf 112163273179212) (lf 9076734941847163109446) (lf 29140078338053)) (node (lf 499741) (lf 9297942726354516951070) (lf 499741) (lf 499741)) (node (lf 193520556818524) (lf 1130512367516958732) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 900812294115631238) (lf 3162439) (lf 9002947938064399990804) (lf 900812294115631238)) (node (lf 128105521160357) (lf 94567664025616) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 138549740404776) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130494776941264932) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3506557) (lf 108864805060676) (lf 96217938911367)) (node (lf 11678351528) (lf 1008898681950502936) (lf 11678351528) (lf 11678351528)) (node (lf 1712209) (lf 123156980039726) (lf 1712209) (lf 1712209)) (node (lf 7584211051) (lf 140754334613612) (lf 7584211051) (lf 7584211051))) (node (node (lf 47832447000599) (lf 774711505823563816) (lf 1153049058962374692) (lf 47832447000599)) (node (lf 105015777091735) (lf 9297870667660967264284) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 123158993305676) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928259798) (lf 9002893888271801679880) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 8560027918612425900046) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 16912449603) (lf 1153055658985029712) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 8265042151815214858270) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 1130531059349127182) (lf 843843) (lf 843843))) (node (node (lf 15944059559941) (lf 3375445) (lf 17181098006) (lf 15944059559941)) (node (lf 8633859947400709554314) (lf 9297978747454954586128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 8264952087519248678956) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161893) (lf 1130533259983028262) (lf 7584161893) (lf 7584161893))) (node (node (lf 9731956873) (lf 89619862257680) (lf 129756331606096) (lf 9731956873)) (node (lf 8929043885775664726162) (lf 918829986595848216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 7896125296833490157620) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657386792662171752) (lf 1152999579059339272) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963870386419851398) (lf 94568939651116) (lf 9002947947960004640806) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 95667980976156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 14362214486) (lf 778267) (lf 778267)) (node (lf 2072701) (lf 1153049057083326472) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 1153003977911222292) (lf 10134610055)) (node (lf 8486322024707362447522) (lf 783705503086870544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412161093) (lf 1008893185466564638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1130517865746268182) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3195235) (lf 1153049058022850582) (lf 112711552835723)) (node (lf 130303739125901) (lf 9298113855443775946768) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 9298077842039919706156) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 936856485035114564) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 117653516083224) (lf 17181818990) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 918834384642424856) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 7896107283534492270646) (lf 1744981) (lf 1744981)) (node (lf 8389566579) (lf 114358336749576) (lf 8389566579) (lf 8389566579))) (node (node (lf 1286173) (lf 13087703092) (lf 8781541992974418231352) (lf 1286173)) (node (lf 466969) (lf 8265060165114212745244) (lf 466969) (lf 466969)) (node (lf 6510321749) (lf 1130481580922486792) (lf 6510321749) (lf 6510321749)) (node (lf 25636552798) (lf 107761535320076) (lf 25636552798) (lf 25636552798))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 7674674273965792755724) (lf 1335431)) (node (lf 1335331) (lf 963880282359513160) (lf 8707800059272789360708) (lf 1335331)) (node (lf 1564827) (lf 6420241643651337650206) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1071941932593037320) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 7674674278363839266836) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 86871082516496) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 7822320299542938452008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 16846258284) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3277173) (lf 134151559610406) (lf 17043571204103)) (node (lf 11745419407) (lf 10603446296) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 7896026214343152943150) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1130538760359821392) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810733704834072708) (lf 1135014318951071772) (lf 1153022670682914852) (lf 810733704834072708)) (node (lf 65424767508519) (lf 1008923970718318616) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 123158724870216) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135041812513849524) (lf 7231952413996934955016) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 108861181181966) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 14362001443) (lf 1153049061244076102) (lf 88255274414894044227608610)) (node (lf 8389107765) (lf 8264952079822667284510) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 1130533258238197772) (lf 15101321425) (lf 15101321425))) (node (node (lf 80396297311661228071944203) (lf 3342663) (lf 1153049057888632852) (lf 80396297311661228071944203)) (node (lf 15637749897) (lf 7379481334988652527632) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 1008898683024703528) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1044925283906158628) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908618) (lf 3408255) (lf 130855037943876) (lf 783713206245908618)) (node (lf 11544101008) (lf 810742494416699416) (lf 11544101008) (lf 11544101008)) (node (lf 62128917192781) (lf 9298113871936450363438) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 1130538762775740532) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 900812289283219496) (lf 1153056755543883812) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 7379454319987958022172) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150857) (lf 8265096220299510841420) (lf 14430150857) (lf 14430150857)) (node (lf 135805122822326) (lf 8560181037701221892104) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 1153022669206519822) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 963886874261880899) (lf 1153052362060709992) (lf 88858040197222780681601030)) (node (lf 21475328056) (lf 7896125284738862252062) (lf 21475328056) (lf 21475328056)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3490135) (lf 8560027923010472411158) (lf 42333143965709)) (node (lf 59926403964941) (lf 8265042144118633463824) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399365) (lf 100067101294636) (lf 14027399365) (lf 14027399365)) (node (lf 7047028777) (lf 1130511270958104632) (lf 7047028777) (lf 7047028777))) (node (node (lf 14026940557) (lf 94568939094040) (lf 17181573200) (lf 14026940557)) (node (lf 64324987412517) (lf 1008901980485435416) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912656949392) (lf 117659824472116) (lf 114912656949392) (lf 114912656949392)) (node (lf 1990771) (lf 82472499068936) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301641) (lf 918829992434565166) (lf 1153049059096592422) (lf 31337759301641)) (node (lf 3825655861) (lf 9297942725255005323292) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 16912449648) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 1153052355618258952) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 107762072190996) (lf 13355901063)) (node (lf 1384489) (lf 918813493921251344) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 7895981175048344272936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 11007123492) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293082253) (lf 3342691) (lf 107763145932836) (lf 95118293082253)) (node (lf 12684992653) (lf 774704900767711256) (lf 12684992653) (lf 12684992653)) (node (lf 44535388921869) (lf 11543642156) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 774708756574732316) (lf 6789149506826970382372) (lf 46731190509587)) (node (lf 103916265447573) (lf 13422362648) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 9298077847537477845046) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329415221) (lf 134149546344456) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 103914386137229) (lf 98966986162228) (lf 8781587028970692018232) (lf 103914386137229)) (node (lf 12416630964) (lf 123155772080156) (lf 12416630964) (lf 12416630964)) (node (lf 6241820749) (lf 16845438984) (lf 6241820749) (lf 6241820749)) (node (lf 17249042656) (lf 129751768203276) (lf 17249042656) (lf 17249042656)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 6125057699778824273932) (lf 286725)) (node (lf 990895282651873420) (lf 954863187500105782) (lf 8781695115361749106744) (lf 990895282651873420)) (node (lf 499755) (lf 8265105201110486532124) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 828747552714588168) (lf 8389369885) (lf 8389369885))) (node (node (lf 13745036271621) (lf 3195187) (lf 130851816718356) (lf 13745036271621)) (node (lf 57728185999399) (lf 6198808649475800924176) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 8264925063722461151272) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 12349300792) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3178861) (lf 130852890460196) (lf 112711552835717)) (node (lf 1433647) (lf 10469212184) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 9298113870836938735660) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 1044943975603830854) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004465157) (lf 918823944650850332) (lf 8781397866791225835556) (lf 29139004465157)) (node (lf 103915996881045) (lf 1008918473160097816) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319253) (lf 138550679928886) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852433461) (lf 7305649318299359805448) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1153022669072302092) (lf 1597587)) (node (lf 1351843) (lf 13690830883) (lf 1153049061109858372) (lf 1351843)) (node (lf 1400987) (lf 8264916051025648255006) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 698136016963354636) (lf 6376054815) (lf 6376054815))) (node (node (lf 110510650499205) (lf 3547567) (lf 7305793440084505690132) (lf 110510650499205)) (node (lf 101716168335497) (lf 6420223621556246741008) (lf 101716168335497) (lf 101716168335497)) (node (lf 963880284776317062) (lf 8265060171711282511912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 16846323828) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 114361557975096) (lf 9961376916589078724614)) (node (lf 131403384938639) (lf 774711497837576216) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 112161863598126) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 1130534363923857512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087519248516) (lf 918823944785068062) (lf 8560181053094384680996) (lf 954862087519248516)) (node (lf 65424633159703) (lf 138546787516440) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038151) (lf 9298113886230101524552) (lf 14967038151) (lf 14967038151)) (node (lf 974951) (lf 8781478916191355863048) (lf 974951) (lf 974951)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 134149948997646) (lf 13221568645)) (node (lf 95119098552453) (lf 15033172035) (lf 8707908152260916215888) (lf 95119098552453)) (node (lf 12685058205) (lf 100066161770526) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 738675560569667598) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624270987) (lf 3391821) (lf 101165136543766) (lf 13624270987)) (node (lf 3020251147) (lf 9297942718657935556624) (lf 3020251147) (lf 3020251147)) (node (lf 12101532530700077006856) (lf 7895990184446622285868) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781927) (lf 1130511269750145062) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 98966985793588) (lf 127556637229126) (lf 44531361898509)) (node (lf 7717937171) (lf 954857684640038936) (lf 7717937171) (lf 7717937171)) (node (lf 62127843385361) (lf 8264961099116549947444) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040935598) (lf 7305541231908302716936) (lf 16040935598) (lf 16040935598))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 8781478932684030279718) (lf 118208171532423)) (node (lf 135802505322663) (lf 8264898035527627112476) (lf 135802505322663) (lf 135802505322663)) (node (lf 14363033800) (lf 9298167931624653324364) (lf 14363033800) (lf 14363033800)) (node (lf 7852597305) (lf 8707800026287440527368) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617434119) (lf 3309861) (lf 8707908115977032499214) (lf 2617434119)) (node (lf 100617059377319) (lf 1135024764781297750) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 10604118046) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130537656821645332) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 9076626829067826954262) (lf 81000833945388945089052676)) (node (lf 11068532865973856059428) (lf 9298077826646756917264) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638077641) (lf 7896107278036934131756) (lf 15638077641) (lf 15638077641)) (node (lf 128108541542568) (lf 1130531062167699512) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3422724115) (lf 109964249595928) (lf 17181769832) (lf 3422724115)) (node (lf 64325255864341) (lf 12080021528) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 8265096207105371308084) (lf 7718215763) (lf 7718215763)) (node (lf 16577896691) (lf 9002686722688942260232) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 95668451278894) (lf 8560172056890246201400) (lf 237595)) (node (lf 3825639465) (lf 100066027552796) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 1135023662652325972) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131228) (lf 81373255860236) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 8560027917512914272268) (lf 1106053)) (node (lf 1288081172555055118) (lf 963877534855512118) (lf 1153051259327840312) (lf 1288081172555055118)) (node (lf 1564861) (lf 9298167905236374257692) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 891797947497889800) (lf 15101304989) (lf 15101304989))) (node (node (lf 22541666230281) (lf 3359031) (lf 6789140490831622602772) (lf 22541666230281)) (node (lf 57727112224777) (lf 7822122127965194256400) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 8264952085320225423400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 13288824902) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3244399) (lf 101166210285606) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 85769423388696) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 1008900882047959084) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930162339885) (lf 1130537660177088582) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339626131) (lf 954852741669879836) (lf 7231952429390097743908) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 14362001432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 9298167919530025418806) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576213) (lf 6789149491433807593480) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 1153049057351761932) (lf 1409359877)) (node (lf 1351717) (lf 1008918477656555596) (lf 8707800060372300988486) (lf 1351717)) (node (lf 1548349) (lf 95668115193886) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 1130494775330652172) (lf 14967038111) (lf 14967038111))) (node (node (lf 900799099506311300) (lf 3260741) (lf 1153030366190682132) (lf 900799099506311300)) (node (lf 11342749833) (lf 9297915697060171284496) (lf 11342749833) (lf 11342749833)) (node (lf 1646665) (lf 117659019165736) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 2097307) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 3416479) (lf 134152767569976) (lf 96216999387271)) (node (lf 11745435793) (lf 918826688060915736) (lf 11745435793) (lf 11745435793)) (node (lf 8707854109071898132620) (lf 9298077843139431333934) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 140754334580840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 17044108140551) (lf 963857187447791646) (lf 9076689887159191650340) (lf 17044108140551)) (node (lf 101717107957911) (lf 86871887822876) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 1135017065582559304) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 7674728314962298044424) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 6789140487533087719438) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 917571) (lf 1153051260938453072) (lf 6641602578041397330052)) (node (lf 16980091037) (lf 109961766567966) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 936833944174329870) (lf 876645) (lf 876645))) (node (node (lf 24740957888523) (lf 3211601) (lf 129752439291926) (lf 24740957888523)) (node (lf 15772000427) (lf 7822230214356251344912) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 98967589650476) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161895) (lf 1130517866820010022) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080250834952) (lf 9664225296) (lf 135253218738246) (lf 1225023080250834952)) (node (lf 16308936883) (lf 1135001672419213336) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226405969936) (lf 900818889037381684) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946257) (lf 78074452492296) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963857191810515078) (lf 11544059948) (lf 7674737338654227218470) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 94568469331996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 14227996756) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 1153035862943596552) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 1153056754067488782) (lf 10134560903)) (node (lf 127005875364007) (lf 702640708586242064) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 954849989938020382) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1130504671606538262) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3514795) (lf 8707800033984021921814) (lf 112709673787531)) (node (lf 11611234469) (lf 9664593936) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 7822338316140471222316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108407095464) (lf 1130538758749208632) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14161191059) (lf 1597464) (lf 17181802604) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 98963563118616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 9298167918430513791028) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 101164197019656) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 918833290969448500) (lf 7674737348549831868472) (lf 1302683)) (node (lf 3825639449) (lf 7896107269240841109532) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 698134917183275016) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 90169349013516) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 9076536751577721241612) (lf 1597573)) (node (lf 999903581552459926) (lf 13422362691) (lf 8560181070686570725444) (lf 999903581552459926)) (node (lf 2056381) (lf 7895963155152276619294) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1044920334828765192) (lf 16980353229) (lf 16980353229))) (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 6789149498030877360148) (lf 79790579942186610048679940)) (node (lf 10920940896786378424328) (lf 6420178585559972954128) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1630279) (lf 8264961092519480180776) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 15570526312) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3482023) (lf 127554489745446) (lf 1171471)) (node (lf 11745452175) (lf 810734797835190296) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 98967723868206) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 1130531063778312272) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525670533) (lf 89620667564060) (lf 8781478931584518651940) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 1008922871206674456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 918844282663174216) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 8707610875103090622472) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 91268994875406) (lf 2483134469)) (node (lf 55528894341157) (lf 14228414548) (lf 1153035867104346182) (lf 55528894341157)) (node (lf 1024061) (lf 7527082316872943042590) (lf 1024061) (lf 1024061)) (node (lf 1585320401457348688) (lf 936833944040112140) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900812294115631236) (lf 3211591) (lf 1153035863748902932) (lf 900812294115631236)) (node (lf 128104447385737) (lf 7822194185559232315408) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 8265096200508301541416) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 828752501791981604) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 114362363281476) (lf 6420178585566483398790)) (node (lf 95669055717520) (lf 92366493253656) (lf 95669055717520) (lf 95669055717520)) (node (lf 53331750395977) (lf 11677859886) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211047) (lf 1130537662861443182) (lf 7584211047) (lf 7584211047))) (node (node (lf 47830836371475) (lf 783718705078321192) (lf 9076861023945032040484) (lf 47830836371475)) (node (lf 135802505339063) (lf 6346436651858344083484) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 13691125836) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259766) (lf 9076680864566774104072) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1105927) (lf 3359007) (lf 9002749776382260445198) (lf 1105927)) (node (lf 8412526040113556504708) (lf 16913031292) (lf 1153056758496673872) (lf 8412526040113556504708)) (node (lf 105015575691422) (lf 9298059819944828796958) (lf 105015575691422) (lf 105015575691422)) (node (lf 876611) (lf 1130533258372415502) (lf 876611) (lf 876611))) (node (node (lf 24740152582149) (lf 3391829) (lf 6125057705276382412822) (lf 24740152582149)) (node (lf 1417261) (lf 7527172381168909221904) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 810742498443296812) (lf 15638012103) (lf 15638012103)) (node (lf 7584161865) (lf 1130537658029604902) (lf 7584161865) (lf 7584161865))) (node (node (lf 14026940559) (lf 89620666875928) (lf 130855843250256) (lf 14026940559)) (node (lf 1482805) (lf 11677319192) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 8265060178308352278580) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662171728) (lf 81372987424776) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026205551422750854) (lf 1135001675037114412) (lf 9076734924254977064998) (lf 7896026205551422750854)) (node (lf 1515577) (lf 7822203199355556839452) (lf 1515577) (lf 1515577)) (node (lf 12765570287955020955674) (lf 138552827412566) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1711436585663037500) (lf 8781713103371979554824) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 90169885884436) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 810727101253746704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 1134993975838375966) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 1130531059885998102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 3228003) (lf 1153051257046138902) (lf 86321394720901)) (node (lf 12684992677) (lf 1134986279256981520) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 116559775957036) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130517868833275972) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 7516479512) (lf 135256305746036) (lf 1220629)) (node (lf 99517816152213) (lf 12214255640) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 112162400469046) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 127552476479496) (lf 7852679253) (lf 7852679253))) (node (node (lf 10478020865789331144716) (lf 954862087988478004) (lf 1153030368606601272) (lf 10478020865789331144716)) (node (lf 3825541145) (lf 9298077833243826683932) (lf 3825541145) (lf 3825541145)) (node (lf 6510321741) (lf 1130484879457419272) (lf 6510321741) (lf 6510321741)) (node (lf 25636487262) (lf 108861046964236) (lf 25636487262) (lf 25636487262))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 8560117989505461846028) (lf 1597575)) (node (lf 303139) (lf 963880277192015939) (lf 9002947964452679057476) (lf 303139)) (node (lf 2056383) (lf 7379472335485979164702) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869320014209030) (lf 3440961) (lf 8560117993903508357140) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 7822131135164449013776) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504384708614) (lf 7896107275837910876200) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 15972810779) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3252619) (lf 135251071254566) (lf 25840603766799)) (node (lf 16040452263) (lf 963857187447488536) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 8264961095818015064110) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 140751448268880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954848892909928580) (lf 774708756708950046) (lf 7305793448880598712356) (lf 954848892909928580)) (node (lf 65424767508503) (lf 117655261069336) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 13422690376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1103514964915290292) (lf 7305739390291907379208) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 114358739402766) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 14362632278) (lf 1153051260267364422) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 810734801861902366) (lf 4094009373) (lf 4094009373)) (node (lf 17248821471) (lf 1130537656284774412) (lf 17248821471) (lf 17248821471))) (node (node (lf 9597722763) (lf 3457353) (lf 1153051256911921172) (lf 9597722763)) (node (lf 128105521160329) (lf 7527055287578597376016) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 9298167911833444024360) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1130531060825522212) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206245908614) (lf 3441023) (lf 134153572876356) (lf 783713206245908614)) (node (lf 1466419) (lf 819749693805658136) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 963865985285799982) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 140754334679156) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985488019) (lf 11275624488) (lf 7305739406784581795878) (lf 100615985488019)) (node (lf 100617327796375) (lf 7527028272577902870556) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255881) (lf 9298113888429124780108) (lf 15101255881) (lf 15101255881)) (node (lf 1112522164304265398) (lf 8707754990291166740488) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 1153029266276384782) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 1008922877850550356) (lf 1153055660595642472) (lf 88859811120685952419553314)) (node (lf 2621500) (lf 8265060166213724373022) (lf 2621500) (lf 2621500)) (node (lf 1990885) (lf 1130512368053829652) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3359067) (lf 8781388851895389683734) (lf 42334217707533)) (node (lf 33538124849165) (lf 900799097828081680) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 7896026213243641315372) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 1130512370469748792) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940553) (lf 95668450738200) (lf 129757942218856) (lf 14026940553)) (node (lf 64324987412501) (lf 1135002771930857496) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329734800) (lf 123157382692916) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986913395) (lf 6124994647185017716744) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 11678277678) (lf 1153051258119880742) (lf 31337759285257)) (node (lf 3825655849) (lf 7527082315773431414812) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 963886876006727764) (lf 2056413) (lf 2056413)) (node (lf 141304224719037) (lf 1153055654153191432) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 108861583835156) (lf 13356032135)) (node (lf 31338833174565) (lf 9663873040) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8264916056523206393896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 16845668388) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 3178857) (lf 108862657576996) (lf 112710479126669)) (node (lf 15906349229) (lf 783712100156669976) (lf 15906349229) (lf 15906349229)) (node (lf 59928820162629) (lf 138550008840236) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 1130534361507938372) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 29139004497941) (lf 783715955829489692) (lf 7231871364596804927524) (lf 29139004497941)) (node (lf 134702859493557) (lf 109958679560216) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308434414017740820) (lf 116560447045686) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 64329148440629) (lf 135249057988616) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 121506572181645) (lf 1135006073083625524) (lf 9002947957855609290808) (lf 121506572181645)) (node (lf 101717040857256) (lf 10469900316) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369941) (lf 738675560167014408) (lf 8389369941) (lf 8389369941)) (node (lf 17249042656) (lf 130851279847436) (lf 17249042656) (lf 17249042656)))))))
set_option maxRecDepth 524288 in
private def p36134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc1d8842ca7a711441e553d18cea00a29e7c16b039d4f3632d865d0e854f2e8fc91fd0e9a47ea9e4c06b08ca1b7c24dc8ff124e22d424d53c18a9215046da49059132241243ed3c110f908fe10f803705c608fa9e3c16b03454f1605f813aa78702fc08747bd8f9e1ff23dcc7b90cce1ef29e0c92f12794aee0f792bb0be54ede0c893b6a77f18bc0e953bd82760b3405f8304a77711ac304860b0929225e20688a7112d4ee61d5893f1123248c44853b78c2a08129dac65b0e85081e0f68206a76707cc0f6810c8ad715ac3b853b1817e04e29c2c05f27094ebe35b8740a75b0e7413153ab860e1d129d4c6b527494e9e18f86c30e894e96232849aa747114c0e953a186461d0a9cfc6c10e814e76232806b09394e6e1928746923b244448e5399869610b29cbc39508054e56028819ea7274a4c40f539182e616942b9538f882a17ca568d38f15a21e04567538f8f061e1c57a538d81362186430938b925220829c4d29311fd234e47288d2a70f4dbc466538588ca126c04d8939916a249c40f48d5927224ec46a53838036008409c53819efa1f047bf45798af224c446cc92311b14dfe23584e3008e124a9bec6770fa21dac2f9537b89c21b929bcc6b70dcd4dde006885f124e20129bac21f25da090a490c5c11005205e40b8920a6e710dc3eb537188c611fa7f5c037007e3faa9b7c92711694db610f823ea6d701bc057536987ea29ca9b3c43d0fad4d9635b86e4a6c70e9c59547698fa21da29b0c7dd0ff54d7e231867f097a11fa9aec82f10c54d6e179842c8ed31da42f9535986c61a0401d8240a6af1e5c3f5411582d6067a088c111002204529a6d34d0c694d5630884850a551e4e0f481b104191e3e3c9878f0ced4d4e3d487f0a6a3110438887daa69f18dc9a6c45f269723b447788a2842f07bc10b47ed8b3e236c42c42b38c2e1fb20d3c7cf0fd61fb43b386970ced06860d08013034d02de11380450d3e0e0c1598254816b02dc00780b4a6930144247480b8042006c3178138901300344058808a68f030c289810e895b01f425653458c6e4d0e3fb932da4ee239a423c923108d12b623685b70d8a12b21e4c693091909ee11483b9055209e209fc05b00ba017c02c8057027e40f48649113063a08a499e914704f61b1c8a787c5224a0a841dc827284f74cf48a38229268609ec89283c90f8a453a862c681047d04fe0a1805b00ba016402b846d265a39ac81890c5063a1b2409f84ad260218bc2298216a65b052c02e805900ae4cb481f9115063a1b2499e93012686454c1e491270f8a456a9a1c22905420ee413c53418b1e171299fc5ab09554cf611486bd054a09da98fc3c9263d4cee308852ea6730d2c1e6533780a2068a99ac43708bd4cce01081cea66311242268256a65f0b5c19c532d80ae129e23684a6a65711ac113805300514ca62b485f2a64f1a642918494a64b14742ae53238d42014c24848b191ca22c2990c92910c14c7e3b387baa63b0f6459444a78b5a1344253531b89a64c6635d930ca62f05b42165315809e0e2c0d148698b561eea40ac81510d1032e0f980caa6270c6c18a842ca61f11b4253530d88da12a242ec46d261d207642e8637103a23c242bd30d10ad4c463798740a61f1b24254526d8c1e49b2986c93b11cd4c2e0cb819100514c26362930788da12b2982d2ef0c6d4c0e23686c909594c0611486c904f520be48f882e907f244441f490b923e242a97fc60b0a554bf6306844925f71f3c3f652f9925222aa97bc6c904f14bd6485891f11594bce42688e8a5e324bc43e52ef925a23a246ec8ef11b9236e40b88daa5cf07b497352ed91622394433526f8c3249ba973c61b25cd4bae455892912014ba60f781f302714b9e2278206a5cb1e0c21e87d8a5c749dc3fa4757922a1d5a970c6b90dc91bbe32d87b68ddb1bb432d86eea5bf08c487d52dd8cce19b43a052db8cb619743a052d990a624d296bc6bf0f6d245649c893b1225206640c8914a55b10fc956492ba4ee24aa96ac92d258310ec96052d387aa4b462108328a59f041410352cd845608b421652cb88ba49c43fb486b90d6249c45452c989ee17ca963c27d06794b163e7844d0e4a1fba961c28322154b0630387830fb14afe44e884d925e213241dd2a308b5206e451814d103620ea675c437086633aa95ec13504314aee0b98216a5732274445c92f11154ade23784710be54ad62b2857ca56715942cf52b1820e092c18252af886e1c2495252ad8c0e1c243ed52ab86964aa6165844508594a9e0f3860703f14a961f5878308b61f5c951c92d11394a862228305253f091419d529d840e080c22381a2a537181c3ec52998d221b9294bc69d09254a5642f9293924e21aa3a4d27108c11d1e3a386650e9104f609e8019027d4a464a2845b114b207445248f38e721eac3f94807900e23cc32c528f88aa0ce2946c7f725170c4c4a08885922e2212944c739250f18a43fb488192762202942c16b00514a0e0f78218a5030924160492d925e24b293fc1e908be083c93ec89b24f724ec42b52799286216e477885aa4ef24ec49c52758cb223fc49388f2a4e7117c938c9391276226a937c1ed021249b62258206a4d710d40f3845f01b6228c0fd88539036214a102c1ed040949a60f385fb086a07e2933c1e90c46083231dc4f50a5118e631d85cd0c71) (ReplayFast.packedGroup 6 0x22241a442c990f20b2205ec82901790036407800c901b20340064805900a0032408c8110019204e409800ca81f1f7434b940ea9bf19b4394546b83da51aaa6ec6c109494d6e032935aa86701aca19439788da0e5a9eec22727b915ae3e8856a847f1a1c11f539188e24e429d4c06b27513fae01d8fea85671f3c1595359851a4d629a4c46b2691129e03e84a6a663089c998532788d64c9a1e4c46b079149b60f6926c82eb07c40ba47718fa21dc216ac22b05a909de114827684eb08a413a44f988de13e2100c1ed0401080e0f68202841307b41044257844e095a12ac22704a90946113825084a7089c1294273845209ca247c46b091d125623584948df71f4c37d47eb8f9e1faa3f4c7cf0fd11f9e3e787e6895711b42554355845a0d522b9c4710ae5093e113824e842b07bc10a421b83de086a109c1ef04251fbe3e787eea537110c94d449188d61242246c46b091916de36285b684f701ec13d43c784560f1aa30c07728c14c0603f9300a64711ac99152c58c2e4b12a6dc06500d64132a6cc51f0921535e15181550161535615c94d382b202b2a68c4d92619533e15c8155015953360aa9428a9970674a64c0210215531e03994c58d824c3242ec4d900e62172a09d4132865530e2c7943aa8b31a64a2c54c186764aa419e54bf8c5a1722955c451255552f61ab81a2a97701c415383ba90eb226443a54b98572100aa33c28728cd52de27b852ea96b0eb4216447f8072037c23f54b38cea19ac3da54b18d7e1ed29c4d3890dbd52be353849aa95b011c27183d2a957031c09d53458c424d1224dc46509355046a0886de84f308a413c8277075a4c4a398c6190e610eee11483baa7d71b149f554a991d2235e49788d6a94f0a8497b5303a57e11620b9c7690be605cc2b9459180fe4c0a2c2c5910b095296110830f04c11206231848084c70884131546784421aa4a3343c78dee0f1aa51c4490859528615083b9080150ae110935b061e50aaa0ac6a72829527e0a2809aa8771a5ca1d464f8c9e1b7a97bc22907724bdaa4ec0c30be5526e03a81d2a9330e643dc43bb8d8e0eeaa4bc767292b1b1c3da4905904e241436f5493920a209a2dac8ab013916c62da85b0a92321d432c889911f94ff603e93fc8b6f11b403e85b709554fc603393f0a91f0af437444a988da01cc254490992522422a46c20b039d20ce4938832921f247c4874125817204929f7c05f03b205941d3859927de50caa45c043016552262c585c6a85f1a4c2c6942e912724ec449840ca88b1aeca2254878cca1b9aa42c2f102c10ec6110839907620994a41c307066551b6a36935aa90351ec04c547f8d1e0282a3ec64d274951ee4138899117a12662328498a8f30e6ca195477808602baa3ac46d0d76136c254547384524bda249c46b092551c6187946fa74a51b60948837117151ae30a8202a8d31bac32f87b49083249c42054678736098aa2cc46b009a5162a32c3850b1e1e7aa24c05f289202729d6c22127590ede378871487630ec41db82f0a8c705940de53fd8d7611b426b93fca8c30c7499e545f8cd219ac014545d860e04eaa2dc465074e501ca19941ba83622eaa2cc5270921515e29285170be5511634994448b6316c42f9533f88da1ae426b933ea6b71ab49d243c7862e0bcc06282d487830f041e3842c91eb24a447a86588fcb1c9c39587e526b551563ee89210f31514e35c86e6a8a308a413c544f8d761334a26c6930dd5512e05f8153027551264138899117a4ea2a23c22100ba4eb635993ac81431bcc395409f813e00040505445899a1b921ddc3bb04f1510e23180330901510635b8744a85f11aca17543f8d6a4e12a1ed40d0e4d50ee3b387dd0f314e2e169842c91574e2c455543984421acc1d38262a86f1d9c3da542f80a250baa1ac2a50dcd50ce11086b504c509ee35e827aa84f1194a13849ca86316bc3dc542f89c2124aa16c6b50442119496b87b90cda165c3a1849d060e50ae45d941b04c150a615c80b4a84f165c3dc5425801e007c34e858b0925508e2c6819e85e30bf4178842ca8434be445b5413a82621d2a0fc00f003650762c783850345506e4728872a833178c29448b59152249c45a93a4a82f0c04293810ea82b209ca09c899117a4e922d4c5a90b4a17caa08d36f11fd503e394940d8cda1e62a05c07f10b9502634e858b26fd4a5e2359296800b016c0de800501394fce1d393f2a80f1ac42cc849ca80b0274412c8e510490f4e03780b287a30f4420c83d2a80701040a893c2a8031a443755359843e4d629f9c22127e54ffe4378837923e20da9fec5ad09554fee009800f03994fe600781cea7ef08841428261272602729fac6750cce0c7403b8276a7e71aa40338262894b11b425253f1844205940ed839b04c64fbe0de8871108b244442253ed857e13b405a439780f212a21c9c39708220e4a97bc07f25ed4fae2d584a4a7d3137c34986e4a7cf10dc218843319b1075602080ad0032043a0e8c1d5003607429f2d3e527ce440c1459128a7cf0a3c14890faa7cb3ddc7b7828d1ed54f8e7ab8f7d06d23daa9f0c2270096093a3d0c62326991e763d0865f0f391cc601080f325391cb6398865d0e594f7e2a9860b0a6521fe48b887ea7bb1a8412b45858b0a17ca9edc6f30e854f6605f810aa7af1d9c3cd4219882a103c3168218a7ab)) (q (ReplayFast.packedGroup 6 0x2024829900b007a3fa2829d4e1006a4242807c06f2012403c05c81270416073c9e78163212a00d440947e78c1a1f9a828c84d24d1413e2098206a09b0ebc0e9501780ce519a327c4630172538401c864f1151402602094d292771b04983464f9066201409381632919046e15e811a873b138c8cf411b98a609f425782b902360e748c191932a1613648d3439d82360ae413e8c53095e0e74826904f0736536426c9052873b046c62980a522020e7432786a30d4e4c1c8c0464f857245f4271917f0cfe018413e84af0f8a1f1c8c5918909b21d9c8c094b1230e126e9d2875128210e7615c827d095e138c1ce84d9232223dca6c949923350e76354806104fa12bca338873252622ec47f93a909b2467ca7187c50ea246bc3e3951f2355046e15c8c5304fa12bc08d904d20aa413c35484d920a6536c3e294d90732126c82887c7236d046e15c827d18a612bc880811b21ba435c86c80630d52402486d94d90c9e0e6449d839ca0130ae4052930921c1046e15c8c53014a02ac054827d095e4024a5f90172126469c8c191932342119403293a904425454a6c88b7117a0e6443a81d304c2058c0b59095007a202408d83e514fd424e13e9101212646048be917f00ca1a9c9d2936f11fe538c3a887c50f8e461c8c5950d2311424e13e91012a2a424c8c8918f275219fca6c88b726de0e6497c88ff03a6538c010816b0ea6423c8ca803d060246ea849c06304fa44048d181d30732098c4399293212622ec47f93a9233e538c3e28753235e1f1c8d891a9298646b28d1c06304fa44040b5909304c64eb41cc91a2a3774dc427d810ea3471f1ca1d93a926de23fc8db94e30f72468a8dbd1010ea61ee48de91b726c246eaa1dc7b9235d424e436887325264be445d88ff2752467c849867f29c600f43e28753090246bc3e391b1235215d4a1d91aca02f138c62950138c1614a2804c2b918a6029413e84af220252fca93900909c6404c80b918129f645fa80bc2212a4a51e4231919ea02740348038065123e536480987c5073224ec80b54798172018ca8a9525233e00e4a3c5009a32245f4a929008aa4f469c8c1900f2a4b018c05c81472752536445c8399106e07441058126a97f13646295479a9c222a4949880504c6058c82bc39903a5414636f94e30cfa4144a04905698a751e4a5f8c532185548e9c3854eaa43064c0ba54e180725382a8fd1ad2a1b1d9ca584d758d121202629d50d16f9310e6218c53036235d2621c1b50366310aa86cd9b036a06cc6b9950d189d54660da849ca1bf1634249464fa1ba435c86f8063061e1d44130886f2526243c47f864f0e7d5406a808128a8f354643769478aa3b011ca8dc6930921546615e9478aa2f178c32555158d521ad48d355138d721baaa88c2bd0dd9543e03882a3016154362298212aa170e6ca6c550981860432a83c34d02e951a635c9468aa0b34cc0dc8d1aaa071ae4a1b5501906e2032a7fc5e90a5522d601c94e10d4e22d2a7ec2a300e24d5aa7dc6a700ca00e445a94e0a9f3230c45650e1a1ba43643e290e0a9ef18b410a54f580c6088483b8fef2186059401a80b9101153ce2c99296a9ab01cc9875479a20253540399478a9ab535488054f189ee032a969c45125a50e761cd839d21c153be4088872a9af14049b8547da8fa4dc2a5fc06f29ae004c0e781d308a652fc94154eda06a051c7f754e9a5d6538aa6bc06f0166535ca7454eba9c619fc01e890125f21202a74c2b921f5539e93d820ca9cb1a9c9d248d391a6240aa71c67f0dbd535e88094d7057a0f4aa6cd3a9283650caa6bc3d300de4c3ca6b94d8a9c314049af54d984fa40d487f910300ca1a9c5be93a5054622f487c887507c250caa6bc06f29ab4c3ca3c54cfa6f64ea2a47c699092151e688184b721fd516e0758028a8ab4b6c9b252dda5ba52c2a1ac16b279e074c229942d8c5a4a0aa15c60f088e081aa03c60f04054fde09493ff04c14dee45e887504c14d5e18f93538d8609da967c83f00194af636484aaa53b1aec25550c58242202249dc6bf28591f9634b87e4925f17ec31a4173a56e05ca494c69728a909e61508278924f01749fb492383da4a7223fc46308fd247e356942a923711aca6c491780ee535a488c04129a923f603694ce91f71adca4748f98d1e50d247bc06b28b523be232940691db01aca3c48e5843e4312471c7cf26ad2386312935291bf1a4c9bd41f983ce07e2107c1e9041d234630c92ce847b087c11e4243843e090a11dc21f0475090610f824083f7079c0fd41f783ce07da23dc46308f511f6231847c8907118c241420d83d20832132c22104c90976110825c893b119424e42618442098212fc22104bd229e22a92bc893f119424f4855914e215241ec8a7107921e64778878919723bc476489991de232a424c8ef1091204e44c8812904f2264413481191ca204245dc8e5117520c64728830817b245c05e48c9922e232245fc917117d21de48b88769073245c41c488d92462232414c92f10511036497840c918f24bc46345d79276175a447c93b111d203e488880e89e7247c27948c3923e23421a4c929069120b6494882c900b249c402476592361d9232cc8fd0cb1225647d8658911323e432c488791ee19622ebc8df0bad21e647185d6905323842eb44f3918613ca206c89508190d264438348901f) (q (ReplayFast.packedGroup 6 0x14baae0c52b2b7f1a6424955bd90f224d2addc7a303520f42adcc43710761f62adbc6292af556d638395b388b656c695187daab5f18343f548999132142a446c43d111956b63078204ab4b112cad255ab8ada05d2492c8a5124956a641d9596ab4f1ea43fa55a58c1e55c2446c36f111a24c43ec55a38db21d6aad0d2e70c360c0497d559f848a0e3aacec0fd25cd566e3c387c8ab331ce43ab556d8cbe55b2319c8cb0c65565e2ff92e4ab2b0e143ce47578eae1fdaabcc4552af1564e3fa9591a4f2083aac7c6c5094956363b4879eab1705fc0fc55898cca1b929fdd3fb07a5561e2ff87810fb156163c0929aab07066410255818f9255fe40b893eaafb1ebc3fa557b8f561fd2abbd5770a1955e6098942caaef232442848dd91ba250a44cc899126955d634f8250aae713e42f9557181fa081aab7c6970f3655b63368726aad7013c127556983521e8c1e755678d2a0942871c60f040d3e4603e930e9ec31144a5a83289ebf438c7b0806b00d23d7a7b0d0e31f22019c7b050e380b6017402f90e2aacb1a54ab1c04504a555860ef941f10c2027a2c3c5db0b0e05ca942c0752509557e35a8260a9471e7c3cc834b294555760b68354a62b163c98a555b8d0200c4410881f26424a4c47282410a6610e41629558827f027409f809eaab31aa402e853304c60d04441c40d11060c4aaa7c5412a9d555e03c94c49aeb15dc6ba54138732504aaaac6a109ba246a193c077064d554e34a9378aaa30d5c12050c58cda1e7a32ac2bb297914960268525092106ee40f884125262084110941d0736059432a825d218a06eaaa7c3b126e1438626e90e0aa771a84a9d5529809e54a286dc68d21b546ae350805323555536027869f07160952aa5c04d091d437e26590deaa931a840298494aa8f227422e55458d4e12ec01886811209550e019809caa8319b432e879ea9b70c74a6d549f805a0164a4f553f8b5a132c95e553d855a0e0c12a553b80a6124aa9cc02d0d4a052c3a88905920a026aa9bc50f0a3654d62d385a10be546268c48240a8970c74a255533861e14caa98c1d9013954be150833caa5b16349a4449b8d4a126aa95c69309be246aa79c05129e5246e026891aa35b0a7c8d65529856a1a54a93c38104a954561b29514aa4b01f498c551f8d1a4dc2269c6bb09a554563458240a9af1a34a6b54fb8d5a53eaa85c4df0dd153ee016814b270953d627a86faa9db1aec37454e986960f3aa6dc157066d46268c4818aa9a71abc13054c380fe09e29c9c6af00ba0524187809b27260982a5fc15d067952f627386ec89a7134c1cb46eb8d76135c37554bb82ae04eaa4cd49704f2196c12a825306e60bbc989842d076609caa4bc2f706f6093aa46c6c904ed51f6177842ca8cf1ab402f802d0296519c9d2547980b24d6ca33c9390131517603880b2a8772014a1ac82b01d14bae9b892eb0dbd05460368151017e4362a0fc03d06c60902a0ec0670736098aa08c6490ac1500e34f8254a79f0d2c22883cea6f7196c9865353820214b298fc2b7008a01c48d651bd8d2a094a8ddc8b3102a09028dbd37b093946be346936d25da12028d6c6bd0d2a46aea28827704aa4aac12951a98d4209528d3c6a104a5468e17c8252a3430114127519fa6420f74120519b80e20a8c0565195a64209028c7c07328e9462e27d855ca31320fc4325187808e139405851818c3208128bfc03f0d021b7c48092f926424dc49b684fb05ae500a870c51f0ac54376192944aa1b700fc24082410aea52f2299c6a905120982296c52d0bba14ca82bd29321b250cc0109056a1b31ad4035929328ba0982193c32726a5435ea7494e0837705940ed81ba85eb1b1c98f4003800640d2060c2f50dee0302849c0390a02153c46788cd25f24dbca3e5019906e04a2629c16b266d15ae1a9856a916b0b4c33b40038006314c88088b5203213b403284af2976442c35893a5116e4be415380712206138c87e94e120123fba829c7a9171d40660018c5309da43ec88187c50f8e442ca4b9108a02b4e1c9d25011a8424d6a807c5930929403633287268183030416a500ba5b64de27f4c6b721210ec6454811ba6de4ea2001d03518a613b408d8003116a43e48818c5309c612bc88093a9117a21d445b86b500ca11947f48143028e53b487e90c3201601048049467003643eca0e83b09fd3314c27184af22024ea445b92f921fa53847f481591fdd3fa662984af22024ea445b92f900ca22f443a84e321fa538435a84651fd243ec8068043015a507c1d8ce7d1cfe3fbc88487c10762442a806d10120174be4a7a9077007a4d7c27d84ff2125401e27f935e9fd30a1ca6c83e514e522d662984d921fd193e9af839da9f2153a001c11b18a612bc880806f201253b41ce80652016000c8c188b5200d000e629847300ca4404232806f201253b425782210d6a4ea445b88b9117a4be441b8875201e414c33f864f024e000c9af848109fe15d480885c5286a3fa42bb901926c24052805d00b09c645fa805c06508ca01bc80484af04421ad49d488b7117222f441b8875201e138c805905321ad0e761ce84d923010e761ce806f0442018c26c91a70c9e40321cec4d90739435e05c8126a127441418081d4a1231a3c37343b18762100282ad2ab0801414e97c80630442082c0e781d1279e058c1cc82650242) (ReplayFast.packedGroup 6 0x391e729828f1c8d4f6e361831f27b53aee783828f1d755a860518dfa9d87028c6fd827d1d865a7e17d833cad073a1c1488e96accf599cb414ec384fa5a7432a84e71d6f53b4759ceb705160a147594eb79d860a0475b569d9cfa0a3c74b55059dca0a3c75b4ed18522541275ed69d1da20a0475e569d85120a3c75956839dca0a24761566b9c060a0c6ff566785220a14768556f851a0a446ff55059c2e0a2c75e54ed8d7a59aaa38c69b0606094a051d4ed014623e474040a381463a1c13e827f28e153b6051827d1d0e3a5c146947091f31af447c5471a8e239f2735c30f2a0a30ba051c27d28e2028c0f881ef1cd601bc0e683b91cfa4024b515471808a57d2804c4ed0dd9028e13e80a30056011c02280410086402432e866529da0b5c38e871b1c5639f4745868d28e23a4c280956f0486219c458951f29c212bc3748e96aadf39641ab83692ade3a92a76c0a30082010c022804704fa51c42f885e10a561cb420a84230bda38ac73e8e8b1cb23a4c2808eaf0fba0e542ca96831d4951c60af969ca8df1a3c39553978d1e53b2804c0a304fa402405a84af001e010419d83071c56136427684e91d1e3a5c9748e9300d21a9c722814728dd4026051804100860114023827d0be2179c2f0815f014e14ac804865b0e4e4e5c3ee864b0806238c2e55397882a108c9cb50098146010c022827d082a108c8048697272d402620a84230e4e4e5c00a80172c4e100a051c27d0be21784b4f96a1014602cc80480ad28be51c4271852b2cce1cac19686e704fa517c13b96a4accf07c40f99666ad4f10542f0872d0e561a5c3f5547183e207cc33786710051028e13e80a3016a12bc47e969f00e25a84213841d2d4a3fa4194833706023a4c039807128e238ac0a38e44814701c4b50827d01461bb4b52ce7d2d473a041418e96ad4309f4afa569f82be09f4b4ec4e9016957d617d95f4aa7b1a7ca9e569b80664e120d2c59303494626345836923115a6634a82b10dd1208e4178822ad2f21849ac56558d3a5952b4ad29526d95a4e25a93a4ad230124085568f8b161e7ab46c15b008202c2b45c4cd26c95a26346803f271b4e349b6409f8522077404f56878b32290ab3cc31d2cf15a16140809aad070da42bb8d52ad030ee413953f7861e1abc9fb567f8c52083ab3ec00f028153e6a7c9370acf719ec14486deacf307cc0f7967780ee0502766cf1505123b32b3ac4350bf61e82b39c60708861f6ab38d27d08b951c67228e2b1d1e3a8474080b90d5a0194a38548d80fe5232a9cc4c30d020a3ca9c4ec190fe2282727cec1051e3c9271bca8d156a03945714e279c4e38dc0a281471c2538de6f781491c6d389e6f98e270296393ab37c3d50801508e0f881ed284559b631495b724f21e4aa7dc4b929f5382e70784b71c16593c70952cfa59e062ab35c68f0dd159a635a93f0accf19843318028ac8f591c74556658cde19842aa872aacc71a9c032946ea8831bcca2056618d7a1b9ab2fd2f9101205f423e565d915611f2b2ac4dd2ca90aa635e82a8acb71ab49c242a985521b9aac4c68f2b121caa9aed35d01d1596635e9658ac13013cb04546f817251bab2cc29f0dcd382e70784b31c153bd6b2c84c109863bd2b2cce13097a382ab29c6992ca5595e26e851d2cab162c246554580be5512b29c51d01414eae9d58260aca3017c24e41a587160692b26c6992c994f460f881f30ce64f42b27c69909ba593628e8490a8bf07c40f9945eac970c3c6935643ac8608faa62c4d12989592602d81d9012d591e74784b31d2d591628484c126e1590e4338825027d5906324855aa7d31adc9f4563fa6e222ac04d4eb99d72014c0238dfe9d73382c0228eb8ac2b188cb0a563d8b2e0e64a31c05b03b2518ab1dc6bd04ed58e62d583ce91c7184c22488e2a3571b2403f91aaac6f06641fd563587060942b19c0e503f558c630a80c7017e17cc20b8206ac5f17ecac5562da5ce0124b00562b8382071c01448298c42079c2fd8828ac130e2cb04562988d611bc29456278f221e5433b52758c42574499686348e1f1c3c3819274ac4b114c31781c9042d588e333865b0f3d588622981c50425587e2fd961325e618d2b0ec6392c37053441e88f0ac331a74a7984932c2f04141045615841e0bb642b863485d30bb420382e8ac2710fc06d81faac2312c425f8f9ea4eb49d436f560f8dea13e2b06c44f0fd5578e30d95e2ac03186cb0055e187d65782b05c4332bc946167c591b305124612b04c69f04ad581e0668160ac0b189cad355bdab7a1f6aacdc7f52afe0facacd52b38f524acab01c0ff25cd58062278204abff113c9738521056557f693887f4abf703fc10155f98d8e09d2afbc57102e924c603b82728afb15f449843ed887208c41f68370abeb1a6c12950c58d2e431439555f38c061f6a3b5c76b0ae557c63e4957f0fe957be03d8272abdb102c1b655eb82ee0802af4c7390fe5579e34f869b0fdd579616282eaabc7113c97d53518c064d42af0c7872bbf10ccaa395dba5e2222caed55dd8c56192aaedc2eb08160dbaaecc697014115f646c857cabaf09b49e955d58c4a569aae9c9372b09167e46e859eaba31884abd55cf82aa032a46ac5650f5215f446a87f4ab9b189c93b95a6ab8f03e4ae355cb848a0e32ae4c7390fed571e0768028ab8b0d2c1c855c38bc6)))) (q (q (ReplayFast.packedGroup 6 0x5ade229842cad6b0fd422e56b388aa0ca28d1c04b23455ac62239582ad5f2294a6756ad8bd214a2b55c4450332042410455f38e0e57cab54c6072c255a9e956860725b2584ab52c3f108c15a862108304ad3f1dec47a569d860a0b2c19d5693845e0ba2b45c447040906ee03381baaa9f151caa745878bd2161ab3dc4b1295d424e2589092a9330a6ca4c538f8c2e4e3a766c4b71d994fde03193f6acf31aa4b3d563183da58c2b21c0372c85530e36494c2a8db0194a36449b896e126a86bc4bd21ad1cc60088730aac31a74ab04ee18d163b82b24c6932d15568602f9692ab3f00bcb2455938c52564aac5c44d2b41551621d958a827f00b409f5533888a567aa33c4b928cd542e349950aa9af0a3caa2541780ba54ca8d7c03729ad413601f91ae82e305c482641eb809a505a05ec1eb0179203e112880e869308941a442c984460b22279c46709e559be21f9632ac6b18a43fa541f8886507aa25c0772895547e01f951ea9db0a94a76555f80d6557ab06c69f2c6935d601e8d74aae3112cab855838c2a560a17ac5af05e9437e02890dea92f0ab4a4b553f80fa54fa9f5c46d27d523be03488eea54b10dc952536790764d9a468c1ed11a1229e0f788a69e2b1a7478a51a780a6469aab2c61b2c190ade15b9564aa3b1394a8e52bd80fe4af29eec05327b94e3e3e7851d0a1e4e3c97d566b8bee14f431b55edabda0b92b19c6052c65599e302845d257e58cab32c5fb087618d4979962eacc3081410380bf261559660cb8208acaf17fc0c0844303f1593613393d2aafb1894abe56198c4a1ea4afe94ceaadf10cc22c470f8e161c3aab0c48d0c325862a91c6012c254e263029388aa0b188431a492f8c3e24baa67c3f508c11fb63f6820ca90f49dc3fb87f30baa0e8c44952cf817200d496754718c4e06cc10654658c6a517e99687f4a87b10dcac3541f8c0e07ea2c2c0510b0a56faa02c619040d4eae39282b2a71303740fd5305808a0abcafa45238a2a148c2f9453380ba14ca807d2f92642436a78ac051201d3be601f868d09013bd634b943c9dcb19243fc4ee186d20902768c6992cad3b36035849a9d934be47074ec3861e0e9c68d4ebd801e4c3275dd42526193ae615683909d674e241304e6180ea0502723c68d1c8d394e346803f1ca538de0358e369c8f00fc723491f80d6247a729cd7506d246ea727c6b500d64a4c9d54e49807e1a349b6429f853e380a723d37125da4db271cce2703be50144334e378d6a533a718c68d2ac1389e346941e9513389c53b81811511389e0c4818514dd387642f88410379385e94a88e49c2706141204e0f8cfe4dc2705c4c92c99381e98287da9c07012ca384dff9cfa0a047404df380a657d2327c0a31d350eee1dd8ed12a090eee703956f1c2d028e051827d0be217841dd8df31bfe1a6cafa82fb0096014c29594871bde59e43274defacce385c70182871c0d193e1dd8dff04fa57d4029804b0056003c02782fb045e37cc05193571c16193c6f78ee105223c526f7cdef1ca60a447244def9c4e17c42f0852b03da01646f78ee51c723be473080b90a02118c25f81df144e2fc404c965f104137be71385f10bc214ac0f682911c62058471b464f9c4e00ac7098eb91bde38742808e170ea23bd43274e0b8d3659626ffcdf3014609f46ff8e0f1c0e55bc7058e169c1f09f40518df31bfe383c70595049c1f09f40518df31bfe3b44705c68f2cc137fe7598dff1c0609fc7034df3814609f420e84231be6382c761868f28a61b9c7f486bd1c9e517c707827d084e10747234e4f884e107400792e91c8f0ca419d4e0b84fa5a7a6f9c27d1d920eec0518df30602382c34794530dce1af420e842302c2383e03a966e9c1737cc180827d1d92003cafa83bb01463b3475e4df384fa3b2400795f502860eec051946509f6599475e807f00ee4f6c6f98e4f1c8e3aec7059101051e3c52705c4b926b622e4461969d0a9d37ce7098df31c2e38747078e0b26b61d44a915665a8ca09f41dd85f1084e10742f0868f1fd21bb437384e10d7a14ac0a983290669519613e8ec9001e57d41dd80a303da07cc0898ecd1d7a3c1e34794869d9b01dc0b04ec98776028c13e81f1083a108c0f996652cd657d417d804b26565194a43872b0cca1bcc0b096791d924c1c2d685ab2cdd3b262778dfb1d9a3b24b508ea09d933c1c1448ec8ad4312e46cf969d8ea23a5aa43d48728dd59aeb3283bb014609f40f981ef2cd61bb437384e10cca517ca32872b065a0c04b41c14102c1508e0289422acd7028c761566581461a3c34d8ec29d7b3af4b358e16a8cb17c42f080fb0a553b0eb4e8dfa877709f476196a12d4a0eec27385550ab25a0c75e94650cb6197413b832d10025a9aa32d6a504fa0eec27396a12d063af40518ed12a0a3b0c2ac855509ba057420a85e12cca0cb413b86670cca517ca328726accb5a941dd84e72d425a0c75e80a31da254141148ec30ab2155426e815d03e210542f081f32cca1cac39680290cda519602a94651d6d5a0e76183bb0ab2155427396a104fa10542f0869b05f61cb4b4196351d6f20043f543bbad4a5a8413e8eb70d360beca5e827d1d2e0a241488e811d0e0eecb1a8eab0f823a9275bd6a12d3a5a8413e8eb6ad4b5a8413e800f2bea5a94b4e8eb78caa3adab52d6a104fa003cafa84e72d39) (ReplayFast.packedGroup 6 0x4a4c4858461113a21349d984fb0e2e194c3788ea1063e4de474096a304bd4ece0a193b3170e01045e3979316195ee640092faaf531804bd4575f886a5d7abdbd61917625bc6b128c06970f10d45c386012de15ed62288400af67186cb0083850fdd5ec602e8262af5f5c8cbb64b87886a5bc40fc938903022e1abd6c61b25ce0c043f757ab8c0210d4bd4c18103f15e9e141910eaf4b19a43378740af47006413957a18c520d2c1e697972eb31e8c0d49758ad971ae4b6587b6af3f1ea4ac9579d88864a9ababc6292eae4a1abcdc5df2d155e662598fbaaf2f0d2c1e5574f8886181cba75795a4f6363abc9c08f1bf55e4610b807525055dee222819502060802126c44504995d363cc838eae4b01040574b9d973a3e6ab55c6152d5509361268691071d574ebbd902690ab110c95388552ba55c8636b8758ae3b216c4a196348373189cabe81b92ead5c4eb89828b050a43e2b89cf6d04fe3daab69d6d3050e0a147bb56d3a22e0a447b656cb8cbe1b9aa99c37708594a8614690f8a06301dc03d9030a4f301bc0e94d41a4ee23ca447c01303a5140e0218392847b08f46ed430b8e725d1c93c9286847b0c2c1958503061608f40f684012f0a4aaa281c30b06561ffcb92430b886e08f4222845f1136227493b892d0a060f5cbae824507f20c2caf9888f11e6360a447d7211a5650f4b558d3a8617223c93b84371a823634bc8957b0f5606642e685d50fe61f64185877311260cfc1ca504d8c4a5722281c43708be2274496889b24ee08f4222814306760914281834b2a660e343b981990fb217342ff87f71bc61ce469d4503828608f421b845f113a24b43ff833b048a5b2c44d92770a065c4c1f095f31a3e5c74ae481090b9a4a82281c245086e117c44e892d113649dc0fa8445028641342e586152d560664b66856307260c049018773241e1f6428185cd2da65724695504d848a467413e82d7095e5d342ba8199209a0e4c2c591ecae9b10dc22f889d125a5d32bc8d43d1bc55b2eb6581090c325aac5cb85ff25431f6c3ec86fd0ee65c64950578f88aa4aa2bc4c09103c95d36a1e8dccad9b1854b66529f8f4606a41ea4d8f8c521e4a6a1c6030a0e1f6a5d2c00f04e52e767c682831fa92c861f0845c847b050c3ff8eaf1d6208f4955833b07f22e947588eaf255610dc22f889b24f649dcb648b20847b1ffc11e832b16f21004899423daf16226c93b889d0ffe08f46a18ded11e6363a11ec14306760914886827d125a0b5c1ab84372e9a45e4345823d10be219c9909293104a24045ce82bb05720a848b38f81224200c402e85330d52325c04887c12bd21b7a64bcba30dae02725cec43722664a7cbc44b2196ba5d1caea8b212c4a2e725d2d6c917492de65bc83f107c2325a5bccb7907be2cd2bc6c34d02d60e32bc5c46108be10d4bc4cb0d07c22faabc3c4370fb15e163de8eb0af07050c19e57818f4658d2bbfc43508662f42bb4cc0d0e721d1c8ba573daed230326bdcbeb1af610d49c4973d26055df6447927711261eac18587f2ad431114b50838caef705147d55779a5d23912bbbc70b22a9582e760960aaeeb193c7158bc701ba329abb9c3f3178d5dc6b979388aedf013408541a7a56e069abb6c80122655dae124838caed310d46e2930327115d9e2a0855f224d5cf61f1972f2e795d9620d8304aec71164ab7843517a15d8621a9388aebf18040fd575d82860ceabadceb125995d66b1a9757a4f20832ab4d6352ad20832baac3f308c15d4e116970aaea314248f2574f8fb64b64a0f55c38bb2570a94fc92d109a4a9c94d81770ee64a7aba6c7730fb24a6c2e6974baaf62faaba4c7d3059e10b2b90c6190c2a5c82ba3c6292de5521ea438310adfb10dcb7e845eae8b01b405857438e120b14173570982125c221d4cc272d522ec2185c40b06160ea2ba0c1f1069a4aa243fc607088621fc0fc5717826a5c5ab9fc1952c2d21fe96c929a90a321fc428573d97d64e246bd573b97b6096c5e3573980f609dab9bc79907215cd697a8714ae67063c0ca8028ae630fd41f18b78ae5f4afc22f572da4fa117ab95c3f52e5359c4a385727a4fa083ab92d1332e470fcc1fa8b34ae4350f46de571f89ee5b9ab8ec4372d960f846bd529fa53e0e4ab8dd17522ce1d348b757198842104c1c75717826600a2b8ac34f0ee1212642488a2ae2736341f08ba2ae231c24679570f8a621374297570d8c06181c5fa4303888a066430a820906060e4ab85c34d00515c2630c8208ae0f380c1ca55838c32111cac188d1040a229c3989705831e00a2b81c4f509ee0b52b7dc2052df6081a45ad2cd116a10b2b80c04b23795bfe02593d8adfb2274496943cadf7012408756f9840e081402493c2adef4afc23056f5869e10b2b79c11f041d5bc660193891b795bbe32f865b0f755bb6b508394add7242c43156e9885a4b341678676adcf085c94196e580ea04eaa3ec44506e651f2b71c04d09295b8601081d2adbf18648ae8521040d5b7694a8240adb7157c8ae56d98a42157ab6bc0cd029d5b5603882729c8f12147239142ada737140848c0cada3031416a56cf86e610b2b66c19904115b2e5d195f3170d598630a9660ad930fd489956c7859e53d2b62c241252a098ab61c627041d5b0693d820ead7f2274b5ec84d27115aee21b9351126f24dcb5cc8a508bd)) (q (ReplayFast.packedGroup 6 0x5dc630885f30a2e16521adc35b19613e5626a80ae8fb319ac338874086b71f64195835a9b831e2c2ff818511191f663ec8dc117b63e545d857698862532a6e0cd351b825d1cba5d27b11365bc621a845ead7f5cb4ba34dc198ca1f663ec822f1abe34d4218845f113649dcb5f8beb2e960fac2ea8dc0ad7f10c40f383eb1b0637061a0977c8fb320041ad822f0fb211349d58dc117b63464695843b2d7e532a6e0c35b0fb25da422693ab045e37046ab92d5886a5dc26e0c44d275610ec22f889b113a49dc42693892baa58946e04d69886a4b523ecc22f1ad22f8c607843d266a1e0c44d889d24ee24b4b7887d89ad308bc21a845f113649dcc0895d52c4a35a2c08c43508be603e44e892d2582376ac06c1851805602e0d0907a86cf0d9c44e58099a6a1ce46ec58078342060483d4187836a061a1adc35b19f55e9ebd3889aa9df226c93b95d4a7731194a774c97a4f649dcb3f9287022e4ee240dc81b08c10d6e4008cb117fa0d6c21f845f1136227493b884d2c2617343fa87ab1b050d6e1178d5f02860d6c13380db060e08bc8029121192e0fac89958058c5249fc22f8117113649ec93b820d2c6a4a1c0d487a30e664b4a9dcc7330651325e15c82ad05763e048869167277200c402e8533211a21cc0bf8825192d1de63bc87850cb15ff635d8676af2b1734ae4435b99f62ff469a9795058a0d6c44e843f29950d6e06d835aad47045cb19c4532d452146af288512c650d6e21f81e7109a4bc420681f706b60b92bf2c26725a553be03594ef2abd5f6616d836cae0b5c1442756f18b9a55ecaea96f117d54b5696a889d29970fac22e53b98092532a1b3c44306cd061e3d793b92af905ee0bd818710255f5634a8254af4f49ecb3f5795845e357a953c92b2ba90d9e426892d254e0d9c94d5763887618040c481f8a77f1e8c3fa52e3851e482a8d4c05323513ade009801b01593a06025940286eb008c00a810c847b5e9c894422f845e08f40a1837507f20cf21bad76d07ea2e42117c22f25c60dd4bea8307047a0d5cb9897d91d6d0dd6b98822f028608f408886172faa3a0422a81ef08921f3c40087eb2eda0dd421682d1062e042c94182130026003c9df4eb79fe6100415682a105760ae413e8fef1fe23fecbfe8f429d035cc41178eb725ce08f44009763200a5f9444d8e8101b62facbca8b0c9d6f08bc75b92e3ae622004beb91329d6f08bc224823d0286044430b92e31d6d5ef6bde889aa5c708f4117879719f6360c971884b24ee56dc6325803a03a3e840a29058b00310cc1734eb99d720e52447d7ed111e043abffc43305d55fe6007819eafef0e44027838ea7834f046ec57ed8032003c08752e3a5c62ff43008dccafb35f6467d57e78c520832bd0c4490f2e184c3f7550f8082543a971d61317f908bebff822e9bd3184429885e90b2908be6ed823d2faa5fe41a5822f2fda589422a81ef02861ffc758833d04ce59341e681bf0f4633ec6f484472ed64b3421682d1149200a26f4cde92fee189497143a9afce01141c6422f9bb65ffcc0097d508a2050c11e833d04ce10dc3ff8eb11d5e0d2cbd083a908be309c63a8447113a1c249c592f122de5fac11743a9b006309c1d484412e5d5fde22097f6b00710dc22f956911356006bfc97ffafaa0c1c11e835702861ffc19e82a105760ae4156827d2242459c7c0910d2ffb14cc34080312db95fee33386e6aff31ffcb989132afef226c22f56a788ba49f46c74de9980e37a4b538d08afeb2d2cb0c8d08afe70a1c7cd57f18e223712079c2d101e653c2bf7c0cd02ee0822bf6c1c52bad5fae34b87288f771b1c3dd57e990321d52ac8d2870c525642bf3c38d2f9a094abf2cb4b184e5f8eb368ce0afc31a6c394538b8fa64e2abefc6650e515f760e281bf00510e963149635074a0832b7ac7d12de94ca63089328afb700440574f6d9eee3db41418f6aafb3036c5fe57d7970e5592beac23d2f8d582eb0597ceae7f1864223973eafa723742cd57d18ae217cabb5c447032a5daabe7c43308bd216642c9705908e0782468d6b1088e07b430c88d10e625c14b454a2f945e28c401455698c5249ec93b9568af9b0e3434f8390af97114c1e657c980fa074ab5bc34b2d6d5f1e0a18338af8b05dcb00422f871e10b411782c305cd5c0eb81842caf87010c0cf57c192865efe42d9470af7b49dcb1a54879102521abddc07503995ebe16282e4af2758646e9578ba57e533abbac45f257e5ea2bb3d2a325354a2e39c928b2b915d7627f951eae7b1ce418956d383022152b51c62f0392086a9d9c6c50f6d214e42989429f2b0c2c6064f839f1e3e0c1468f949d03309c06d8bb09cb3052c7a84653ada63dbc8878289225108f611e86531af72004ac54b87870a5802329cbfd047a350411e84350ca64b145c34d419002238a329c23d088a194c1958d4110024eaa6a0c23d0f2e194c74083d707f25cf46bd8e592f162f6c6a0889a9d0308f43cb81431d024ecc5868bf507ea5d9a9d9c23d0f2e10d45c3d72f170d3a065d18c0d07ea396621a9303170d1fb62b286270fd9194e11e87cf02865ebc3ca86530dfa1c94180833b2eea41523cac4452c020e14bd64653af5e0f5c11e87cf0faa111416b83572eba0c1c165840107324aac2f08e9b0fde0e143cb8795070639641828e7d0d0e00ec121885f10c6) (q (ReplayFast.packedGroup 6 0x604b8297a8af0f17e4bc358b18bea54129a2c739268962be311934eb15b11043848e06b1570f8c22c53758d1a4dd2740c3831d0121864309514b15303fc29658a789ea14bac52c06d015d628e05c830f02515c061589700ad0b00c4b4258a185f2469ab80c2f92e014e7635a939cb13f1ab4403589da1f6443c1408f6e848700fc1215269ae5e49a2c4dc6252bfa4cd2536ca6d1ad91c5e3788716a8bf1884a2f5375a6ea120abfcc01b2ff14d9e218870926cd62660d882ecb12f183c1045895888a0914b7641878682061abd3d7a708c15e1e21b950528ca23a4478892d114a5e1c3e1845cb12710dc38495b12f9d624622e934b0c71623e3188800b11b1aec25254cb8c724d2ca65532da65a18e2c45c5fb1519622621883eb252153d638c94f4b10f18c4c42c801275515f6acb878b0af9620e03b963ab103229423057ad889a5eb2398c1ed0e61543e0ac950eae1b17e4b864ee180763b82c3fc691055158be21d962eb0fb00c4880555985125562aadc2892ab5597e231965ea0af01d482b55ed887257b2adec4372b79235631288d49c0f17e4703579b83da0e04bcd8f88b09710d4c2553438c424d0c31a587b8b5a61c2c3cc021033d61de21f81fab0974c0c0fd499d8d26612a4c8c9910f022672c3ac69d09290e462c58390b0e7047cb0a52d9a5b24d42c38c07d095561be00c800f021561b63648676b0d7130c55451c38a4e470ac18d831091d60d6c1a8594b0d310fc0fc586788921fba319c6331285517ea2f8636b0cb18843fa58638832103c1c758618c424d3ac2fc63930bb4d2c230585b8042004c08758598a123fe2c2bc16f033d615630d87eeb0a713bc23584870ced0316062842cad9b111cb665851ada25ada1a6c56d0699613e04881e2ad6f07bcb5b584dae660812c25c04d092561260669847886a07eaa06c5f70bea2b92397c697281a1cbac22c69309255ece22497b2b08701441c95841a4fa5f3ac1fc5fb0bee17d45f9583180a660c25f4c7ab17d1599e21f9666b07b1124b1387eea8cb1884a32583b888e5d4c1c8838f044e5ccac1cc6190a5160de1138229058160d69918392aa4303ec014434d869a5482ab1c69b2ac52fde2fc85fb0bee2fda11ec23d21f55ba622296e8aea35d448fd56e3a1f60b8c89556cf8d3212328e1c6992dc5464e21a8433086e2f4a8c1d039224e051c7f94f4f9e9e460c7fc81451ee9460e0a381491e853f8e039804501613d3e81f8fe302963d3a176c62305da08327c4c37b2d9d3e1630f86349f073e248be8f8505060a3c7c1517d9f120a441438f829f0b3e14144917c9f133e248c1827f05163e0a8c1d1c305023e8a7c4d19323060a147c458338b5e085ac18c445009a0144b76582f8cce15cac16c44703da5c2e966970b085960ae9518460b053199c32d8798ae9b089c116974c926f10dc49b9786a80b03fca02574d8cea198cba65827a87a10dc41d48578c6e215c107580face2083ac06c6af27e15f3699a97cf185536fe2fc85f70bea36fab9bc3910ece5f34b9b47118bf210dca1e87db168e1c445c156e180325b82c02c6152ae15fd6b3792bf2f9d4a4694895d4afd319cc330879e90fb579443e95c890a303943858850afb35fa44a055d9aaca5764af157bbab9224acaf941a783da186c0d357958d3e1e6a813d203204e052c7d54e39806638e2b84c615040d04de09b97baaba7574c82e56d78022003c09c56599d6e49e209bc021003604daaefc22d004a00740e783d4abb7079c0f48bb0aaff4a44abe5491aafe1f2a9e0d6d725cd37b6225970884bf08bc6af825f1bda050cc134ded84be37b49d58143278137b6218845f301e2ff26a3c6150896040cb2c4c3d82fe6032536ccbd0462343a3ebc1812119097e12f97828e033fcc9f090fa86b71c243eb425f84fa097c117981684bf097c380958b06b529ae218836e8e03118444d927724f6097c117814306721c045358c3d0c5259fc9439635041a045c39987a30f5606a4bf28d4694d7118444e888b06b6578c37e95650ee610c4aef843106b6578c37e8461113a55943b98267300a309c9739601019a05dcaed4701845e357c1ad825f2bc61bf4230889d111655943b984312bbe10c4230889d06b6097caf186fd2aca1dcc97396012c4a03340bb95db2fe9097e1ad825f045e357c6ec8ddb0862118444d9277113a24b419595f324de34acbca92e484bf08bc6af825f1bb64abc67d425f82860ce41838461113a24b4445889b24ee08bc9f38d6d14d629b46f68d0f254a4b9438687010b9a1744abd87f52fb236343d3913304ce524412f82b9057624048ee8f9b1746024436f55dfa5ce5804066817706de577c1a08ce0b04f49bc9e054918e1a1c04bec88f484bf0884a48825eafb30d143be97d9112560961808338b04710dc3ed537d8d8a4df2c10c79d22f15c7e2f1971eb03f061495a581d858a10e420647d78f061f5abe0d7c12ba9606e008802103456066b00962d03455d6622882670c525934bac83cc85cf4bc4206835d05cd5d0e3848441125a5d0c2e887daae870b1422092f1081a0d64ba157f18e8e60248ba5711ae22371c688870b1bd95c46bf887072e215fc6bf88d0ea75711349d5554587d25bdcaa2581787d60fd45b653c18abe4f048ae5815889a10b2c09c69b0e4d6046011801d026d5df6010801b0275) (ReplayFast.packedGroup 6 0x39ce3e88e669cdf1f449d94e699c7e3882733c6c50b561ed272ec67f0982510a72dc7c122d91d2e3e9874a835b06b44044e3f8fa21f3c1c19794800b00141588e9896e701740a298a2882f0fd41f18b72872316bc3da411b8fa61f4423697fc800b3a2400282af0236105c70283911c191afe02582f90b6b054c9e14391855e16d470885ad1cde1f441c845b58d520abc13e84b30f8a388c2da94e30f8e38bc71085af2a1a387a2dac4b300d652ba20bc11b1d12001413e87d10f9e089c3e287c7082e1a7c3cc97950aea0e2c35f85b516fe1304a2188a911664a4c4138e3f0b5e1ee43da83990d461b14bd88eca9c7f3b64734805d03be21a25bfc7d30bde10ac2f285df1e063bcc236937c8d7f19fc33d87bf1df916d625d805f04fa001408d8e890f8a1f1c20b87d10f9e5e541c5869f0f3215d435f8e5b1d8e00bc0ef85b528851afe25d805f0f8a09f435f86a731a216bca0987b88d7f15d413e87cf0ff216ec35f83990f723ab235fd43310da4be4a218e8c882f1f443e794f91e7a3cfc76b85af296201743da8f370d8a3c3c24d8ee51e35046e744811b0d4239e4c62411b9ce63974c6386a11d121f443e78e7b0d7e397c13e8417084a046c75c93dd05f60be471f8e671dbe077c5bf94fb1c513b7e25d94489ccf00b40178e289c7f1f1c79b4b7f89761f1c78d8e671e6613740ef874d16fd046e35080530b1a1254a9d84dd02361f1c78d411b8976046c47f87c71e6e1d44a7d96791c7e149c7994e7b9d121f14c6b86a11cf31f443e78e5e9ce71a8474487d10f9e397c15787c71c41069602981a49cbb1a8423582af1d121f4c2f7842b0bca177c1138e5d1c224df4737c7c51c45397672e8e6f0f7e3c2a737ce5d1d121a8423587d30bde10ac2f285df044e4df43df87c522d939760028e6f00fa3972737c27d1d1239bcc6386a3000a3b2c02e87c51e2239cc47f929304c60e64a184e73acf212bc3e3953b0b163c3a737d8c70f7e39bc785874d1e1a1afcc654e6fb18e1a8423587d30bde10ac2f285df044e4df436087c51e721d348b64e5d8b5a132c9874e338f9e1f04776858b305123de016814b013512763e78ee487231b143da4005855e09f43e8841f084a0f2c15880051c123b147738e6f0d520e4477788f71c663b7472e849d27663b7a72ec7d129c61efc96b8e791dd11276354805d11fe240c949936f104a50cc24e81b510d138ce1578e0905623b9c47b805d0fa617bc21585e50bbe089c23586a126fa3b7ca5798c70d7e3bac2f2822708d6177c3e985ef08561a849be8edf00a60abc70482b11dce23dc13e87d10f9e39747768e33048a5e5272ec6a90cfa3b3436f8ee30e9a593c7744e33a7ba105c3e784252c12162cb9b48f7898212ec76e8edf0d8a631a1c8c2af000a3824762805d1cde0ac4773827d082e10949f98873104a23dc71984af098212ec76e8edf31a64f741c8953a9c671f0477696091cba00bca9848f7856200147738ec504fa39bc9f9886d25f20abc70482fb05f23ba47198e731dba23dc257953b0b16630247bc67b1d8a39bc9f9929311fe1e8c35488f70dbe390473cc74d1dd539ce016867b2c8939b62849370800b0ac40028e638f9e1fec7974e5f8b161e62002c7c500091efe3e987cf0f7d39063e9939e9c5f1f4c3e7874d1c361efe17d97e0800b0ac4212841f07960abc13e87d1000a1efc9d98e228f7f1f443df93b31db11efe02e87bf0d8a3cac73d901703ba21cc41288691e063904257953b0b16635a434c4c12a851efe23687d30fa2089c33b869f0f7e21a4c6b47bf8fa221a479540058562109420f83cb055e09f43e88e2f318e0014c6d98d9317e1efcc6185971cbe12ec2608ef29cbf0abcc6f8e10800b3d7c3e880050f6e388a002ce63000a397a731c7d10f6e39ea002c39b03ba001447690171e1100163e8887110e621144128005013a165c01987bf1e05397e3e898cc9c5f0abc7af82b1084a107c1e5827d0d46397c7698e051cda3b2c76c84bb1c5e207c9b794269c5f077425d813f013a38bc01782f91cb65824c624e5f855e3d7c158827d1cbe1afc7958e231cf63c4425d901703ba21cc4128e41827e02743e38e41005e3cf417c96091cd1397e1578f5f0562109420f83cb0d96397c1cd8df91cee1ee473984bb0cb61a8c3e887cf0b2e127445b92f90f8e39e43cc858b0aea39c433f94429cbf1a8c15882af04fa098c4388873108a209445d87b90b2e398c7848e731c224fc40ee8e5f000a12bc26098dd1de5398e157827d093a12bcc6f84bb1cee62fc9f8953b0b1a398ac6fc4af055e09f470c8df909664fc47068df731bb1634a9d4d1d8f523472c6dce231e2212d478158d99c0a3b2c25a8ec6941f1ea450748f79d8a39bc76f88f71ddd635e3e38f3cb1ab3c743e28ee2b1a71a8486f58d19de21f147a058cf8b5a3e4277bcef7096e12f47794ef79e0a12cc77b58cd8f6e3b62c65c7c51e211d2e360874ab193196c3da58c78fa61f44113846b0d4219dac62c7c71dad630e35386a91d9563063e08eecb17f3c2477d84b51c3153e633f867d1e01154627f868529f2154214ec071008a0a7405858bd8c8654d2703c53d0e0e381a000c4b109fe1a149d2800126e162ee3a786f105c61c52c5cc61129ff53fc2ca4eb38d523acac5bcf6d051e0a2487c58b5aa0a62ce9a58458ae0b))))) (q (q (q (ReplayFast.packedGroup 6 0xadc16b8ef30d2a0bd429a8e4b07fe00143e982271d06468c7858e350d0a13fc73688ad121612743a78f16893b1f4c3e883b71e1a1adc51a86768857075474882f50a6a392c215849d1d06386a6fac2f50a6a3c425bfce831e4510ae215849d80e6011400284d9016510ae215846d0fa61f441138e191c3e1b0433b869f1c421f04771442b85ea0ffc00286f10e9e10ac70c8e0d0cf61a9427f849d1be2435ca7088a9115a242c461871316fe37d47048e05063a5232704ce0d08c6088414388071c121dd47344b7f8e9e3c0a24ec2f51c1a13fc39985351c960014214841f23461afc32d869f1bea388424e930700fe381447dc3292c9512762d588fa885710ac24e8045000a094c17c81d5044e2dfc022800504a60b5c33d807305ea13fc64c890d11625384803803d1c521364a45449d808a0bd43a786f107fe001477d868509fe10ac12991a305ae3c4c71d442b80e6196ca6842f58856127417a8e328f8b1f3c3fd40ad80de02b217ac42b05ea12760ea8e6685eb0bd42158e41093a3cea3dfc28900ba3aca17ac42b1d863b2c72686a50f7e1d341ff800505ea1344744829119410bd63df867b07fe382477589010dbe1f1c3e282f51c413bae70687bf0cf60ffc00292f91cda37c477591a29d873b2c7618e731ded3b0e71f86cd093a3b0a765c1d51d2139360ea8f1902be13a4022873307fe0014214841f053a5d147658e4d06520c3c6924f19800a3852775c4d11dd53c5e9d78f0c9e0b3ccc3e08e7322d91efe3df849d1e69385626a815f1fc52dfe70a8b7e8857075478284731e2e3c640ea8f0508e63c5c23687d30bde10ac2f285df044e1a7c9be8e3f31a93c6678d87c11ce63c72789d7351cd907560ea8edb92ce3a520eac7d303aa4ebc0ea8e8d1db613fc28089671c9600147418e3d25b6468a76dc1d51d1a259c7258f131d063c8c76d8ed30d0a0ffc00292db2752468c45b8e3b25f239b2789c9671c9636dc4b38e4b1d061f3c3a987fb1e693c467258e829e1f01940a3909283ab07547514e23817203a20eac9671d1a392c7118f0f1d063c8c3a88db712ce392c74684971c460ffc7878e831e461d446cf84ef000a14040ea8e3c9c471f4c3e882270d2a3c4433b8a2b09fe140400287d30f9e1c9c7114f118d2a0ffc00287d30fa21f3c35e87271e1e3b549d488b725f2468c71e80390a0211f49b885750d121e647994f0f89fe3c263a78db69e07141c0a3854e9e030194a724eff8f5232ba772c5c10ff23c820eac2f902b20752736c0391cd93a0e3e987cf3025388e8d18e3c9bf34dbc35395a09bef017c01781df0139259e24e8eb085eb0a441438e83000a553434f83ff0fa61f443e782271dca388c6fb82f50d8e1e6473d8df90cee16f40ed89669def12747a04eed9d6e068a772c4e902be0a7276dc7d3274d3b3e1448eda9d8f013ca934ec39e5e1f0479f4e77850a511a73ac8a91ce34dbcad04e6b8e72367a733c49d1e250ffe76183fe9ca31adc3744e4b800a17bc2ef852b1c0614a21ffc3ff1d3123ee3e08e2287ff0ffc47d8e91097637f247dc41f1cee01b42f2806f043601c41ff84af000a10a421285eb1dca3bb47778e670d2a544c47d83d50b720ca472584b11ca23b3c73a8e6b1e31392e214841f0652179410d8ec71c9639c47358efe9ddf398c9914e679dee399a776cee507fe3bb434a86a11dee3c22776c3ff260a3b9402284af000a17bc2ef825305f214bc9918ef70dda3c22772c4af000a3b760af80b49d8712bc00286ec9cef011425780050165399e77d84b11e2d129e11093b887ff12bc00284290bde10942f5822708da0ffc25380451fc601cc0ac8155019600a41e9948b02e9398e00285ef0bbe37ccc50852e87ff0ffc719c4731cc50ffe1ff84c30f9e38bcc638e670f8a1f047198e3f1e363b9479f4e678bca11b411385df0fa617bc21586a126fa1f3c78e8ee51e8138be3e88e151cce3c0a70ac7c50f823b7471f8f0099331bc43a68714894f089c1ff8e0d0d42179423685df0fa617bc215937d1c4611cc70c84af2a76162c3e08e2087ff11b43e984290bde1f4421585e5083e177c212822707fe13047768eb926fa19dc36084a700fa01e40398df907aa0ca46fa8e051c463b0c70f44a787fe13041138eed1d7212bc25e8e771c0a1f443e9846d0cee1b0470f85e50bbe17bc215937d1c463854002841f084a129c6fc83d5074e38bc36e8c989cef089c2368005085217bc21285eb008a39dc7f14eed87fe13042578eeb8d3e1a6c32d867f08c60e5c9bd805700fa01fc0398df91c0a386c7108df50d52390470f86f1061e3b7c771ce731c453b7e110875f074e196443a826487ff11cc25783ff1c3201cc9bd800508e60ffc70c84af00e601147f1846d085217bc21285eb044e39de12983d3291605d401495c72b9d11ce113869502350ffe25f84af000a3c5c76f8e731e56129c73b8ee328e63b4c1d38e411dd611cc00284290bde107c2ef81570f7e1574298804b05f24f64bcd83fe9dd739547698429083e3c9c194830f1a353b8e739841f084a502c1ea4edf895e129c7738005083e109473b81dd1dbe3b4c1e5828507362caa76fd4732c724af276cc05b03ba21a276bc033200d3ae63e987d108da61b2484c9092d3e1c4a002c299000939ee3e89494800b0ab40024e799c7e3b5c73987c11db1) (ReplayFast.packedGroup 6 0x3a4689b985922a9283e3d58a0e9d1b11b42358e991d1a12cc7484851887e214275cc6191d713bae35a806b236d3ba621b95f29ccb0fa47324e3f9c7e11b42359137228a12cc8a94ee7886a5c12772ca510a922542771c5fb086a62ba717c46b1c5e450a76aca43036625ba767d3412c013b2e3cd96b10f313b1698181f89d870fac21b883b25c93ae607f852a9d6703fcb66447588ea44da74ac61901fe0822745c9250f993a0e22782088c271864afd447188d611c43cb86130b2939e61f991289cdf44947b784bb225139b625a8f769cd31e04adc4e679002097a732c43d2b51398e3e781ed0c364ada590c437164138be23691511c5e12cc8b34e579f020a048904e55ae266272726c53f0c6d390e30687cf08de11c47214e4ba4de1ca2721c1ef1c8526164c28a569c8718b42f94e3b8d5e507271ac03f26e9190652b86411319264622a9282930b19043ea87fb1c66286423691511d6238cc4c286690cc2009c00f846f0ce611c42e085bf0f3245e44c8860f0be61ed4316917b039e5a1c86a498583da26140f686610ce617044c887991d4938ce2368e351c7638cc74784b1146138ee2368e91096638bc74c4e339c5238cc5184e3588d638d2320c641095e11b42358e3b1c5e392c89a9137227212ec7218f709c97190472584b31c5e12bc25a8f77003e005c05786411c7638bc72584b3096a3ddc0af91529c87007c00b8e429c97190471d8e2f095e11b400f8017228a451c2608f731c87057c0574e41a52a545271dc6411c7638fe236846b1c7e44d425b91389c7f12c425e91469c7738bc3204e3388da11ac8a184b122a138be25786690cc21b92710c4c12f31350e1a584452b95297e96c966e91b3088c112840c9133181c44c96728c83190452488d9146338bc7498e951c524572515c455042d190646c8639146228ac320846b11d221344968e332f3a507c94d967302ee03343b986fd1bd228ea518c641146223a4426892d283e1424b394a3191b218e2323c0dd2aed190646c86411c421f543fc46419462388423586410c8e3a3474592b6946311ac89b4a2da43e192491548d9943228b4518846b11b2350c52f8e359d1a450c7458e298c8a18fc95b4d439462170452448d98faa198433985750f32350a427c84f11b215ea6a1c46b0f0244fa518c6071462350c7144a318c0e28c4714c8e91c8238a2518c5351c7528b650c8e350a6a39045168a310c0e38a44748e3b925a59cc235884d283e033437e852d145538a671d85bd147528b629a85c11c7e28b2518ca5f146218447144e41ada625ba71dce3b0c6938fe3058e289c7b141c89d4e3b8c3e290a6a1c443109a24b46a1941e9c6b140427f974e9c672134496979d0aee4a6a717c6491d5e192431e86431d624ada714c46f08d658a429586fd019a5d3a710c46b2285387e2bb84829c23130c33f803326e222ac5bf4e0d89d61bb2704c3b3296937d632d86650e552f0e0c2817f17852ee66468bb903022ca26f8c071291532a60a2809696ff01640a484c301351d2e02d874a946b4a4c9b7951904c523ee3a98ca08fb7017c018938c8fa71a0436f474b80620774145809c8d3f02e40a2946c8d0b110438485f90fb512763428e6c88e71b7436b8c18885714f46c8442982ca4dda1ffc5370a8636da1d8c4b107625d7217ac6f3276a1c9a0eac03f090100164b381d5000a1f3c7778e631dca5522002c00503aa37cc74e82f50a6a0754c6380051dde628473183ff09ca1adc6f88e1f0a0e3c221ffc1d50a6a398caa48eef0b82075429a8e63000a62843e787f908e60ffa17ac53503aa631c00287cf05ea138421486c33142398caa485c10ff211cc2158ecf1e5d11ce3a98f2e885732a42838e428853075417a84e10a6a0014c508e632a9217041ff87530e9e3c9a1ffc7cf0ff2390c2838db685eb14d477781d587fe001411382f50a6a392c0ea8ecb08e610ac21486c900fe3ae433c869f26ae4c1c2d5849d1c5e1d4c27f8ed7115a230c652854f011e2e0224ecefb1e523c9c7958463006613fc9b886f10d561d7c4588a27112910a62158ecb08e6075417a85351c960ffc113849d1df63b4c019868509fe088402e9371115222cc4138a3501360a147738e3f1e521f4c79384290d5e1d2a3e9c46d0fa61f4436092db0ced10a672a8ed30852107c47d8f268e973bec34284630e963c9c37888070ebe39cc795474b864a1d2a51acecb08e6075417a85351c9605240a58e550d7e38ea24ec49d1c5e3b2a24ec2f508561d4c76581d507fe3b5c97c89012cf212741488e791d89127621582f50ea613fc29a8e4b000a32a2215cecb08e611b40ea82f50a6a392c1ff80050fa61f44113842b1bea3bf479180330a0238f4025849d1e621b0433b869f1e6628d476a828900ba1afc17c8e57049e052404d882125f235d43e38e6507023ba251acdf51d961274798800500fe4d5a24ecdf51d9611cc7918227146a127476a4a359bea0bd42158efd0a0238f476584731e46075401985351c960ffc14493930d7e395a215c2f50a6a392c2158e831df910ae765847305ea14d47258b7f03aa00cc17a935f11524a4c6fa842b1d96075451a8ed50d52017413183990f5639bc8b64a359d96089c24eceb90d3e3c12215cecb03aa0bd429a8e4b05223a0c7748e3f1e090ade3a783b683ab10ac0ea84731c22)) (q (ReplayFast.packedGroup 6 0x40f600b9582a06f005cb8b48b5802e22d27fec0172cc13eb600b962a9ebf005cb134f5d802e4c2a7a0c0172b8d1e3e00b878e8cef005c33b4029802e00a2781c4bf2eb92ab602d81dd012d2706232989e87cb1aa402e828b006227041318aad07ca0272556c681233e20824e0c05d0d020a2c018886d10e64c84412824107de0272483c3010b691c56986866509f1195e02e955b1d690ade99184f70a1e145c27d91a705ae54ec8d4858d056e195ca56834d2656015c038807300da444c8a28ff720fe432481e8221006a059405c814701d220ac4e088048caf0adc991850f0a2a1bb432b914522923dcc8a384c311f5195e00b953b0b164c8c27a84f70a1e145c2f185e923521a8411393eb319e5c541a686772656128c03c821502c23d3c5398aa9152a2ab40d990cb1eba130c86642b7a646143c15b86ed0cad0ade00b953b0b1a162c99184f509ee143c28a85170be217a427d91a705ae46a402986a1000a089c376871527d646acc679715069a19dc99586c100ae01e40b08f4f056e4e047bb42b79e060884144916322c2457c82090831ff6454c8668683056e02e401a8165120e253c4024f03a22e44542618ad88e2b00148a28ff71ee6451c148814b0512130c8929113293201dc0b08ad88caf09f47818221264613dc28a851709f6469c16b953b235252b42c6834d2656015c039806d1e8245147fb9147229241fc864903d0172051c33d8753006a0594074882b1062201448686570e293d0611084fb05ae11947a090cd2082420c8a98ffb02ca00d405c814728753d06232822109f60b5c1438f5f096e3d027afd03f224e3fe484090cb017200d40b29429100a050ca1a4f418db2367a781d32309ee145428b953b235252b41a6932b00e601c40369113222a44647f89117206e12dc3a98f01270e3c0a79fc14927093cf62c685c69e77013c8d64f39853246aa70ac2af1c293cde35a806b2a9e59ec3e94f3589ba5954a44851b0a1e16a2799ce71103d314e2c68c529e63163499b4f2f80e20a8ca454f2b8aca15f62ff857c9e53011c2474f278062016c04e4a2394461c245124f2187c25a9a773c68f0e510aae03882ab29153b968d788ab11ed3b56151945c9d6b0174b424e8d8a3e4f0a735c28300ba00c4299968511ca0c1c0a1932e9cc70c74b404e5f800a0a241478eb49c8716341ca4e3f82b250a2719c7d10f9e1a7472f4e2f8f8a3ac2714c6a70fa5365e3c38240978734cc39c8dd4977339ac6924a6185723b720adc15b2e490e463e8841f084a0f341e586b90721295e021936a94a305bc95d840f0409292621a85fb14875cbc0fd4a3b87d25ca2518d33524fa5d1a50cc549269d283e05c946c93eb08c417440ef802e03bca9049ad802e03dca2d4999a18e3dbc0ec907a931b0fd41f58b28930b2f0c5dc49598066597404d442b80264fe21ffc3ff0856365a29bc4fb0a6e10ac6cf4951886a4d3246ac8012ac9007e3d4959a802f005c5248e331432005c524801f03da16fc4c287cf1c8638a44d646418f0217fc46a401f802e29244a885c10b7e1904721801e92a3286477380178cde254400b895907ea26644b7c54930bd005e4a8801712de62c431c854914c125be4b7846fad5e23c200bd78714ae005c23789f508623b94a654951802e25423ebc5fb2a0919ce1fa85fb2a0a4d2c20e466f8bf610d4334c621269919862a4863888e34144474446f833211c2236c43107d21172235c62f1321005e00b8a1908de292433480170cc21b94236846b1d1a38fcb2386430c7a4ada237c63108de2004717446f802e286220ec43508b5007e521898c802f007c00b84ed2f4a107451887fb0f9e38a47508e970ea2294220ec017130a005c2df8e431359005e4008016804f0fd4b3340179492007c0558027002e25bcb6497870806295c47197d7033e28ec3eb898c803f007c0a1841d095e11b423584ef2f4a19a4330846d08d620043739175228645447c0827d1e4d107600f8f21095e5e94236846b09ce20048b39175228645447c09133052200cc795401f9e4219a4013801f002e19cc2e085bf130a1f3c72181cf0f6a11bc31f8e291cc6108c20e819f079e283c794446f8ab22614236846b09de3c843378ed52b4a11bca3795e29dab183432585e70cd219cc2df87b5004e007c72181cf0f9e11b423584ef0b8212bc00b819f1daa1facbf48f29141e0f441a591ad07193ca67bf91312116077c4b74ed58cd219cc3da866108da005c2358411081e4cc41e78a0f229e45047bf910b2262422c02f8e39851638e22efc5df0bca192a4d6c027003e073c86a8ed513593c86790846d08d619a433086e709de1564400801f002e3ca47578eb11f02459c1478289221a52648904f2b8d5a050c9c24f2184fa3c84794c4af02865e94236846b22ea450c8a88f811e4f1ab4b4d4f2188da11acc478a490ab20aec2774f1d8c42572278dc54926893c6688f9173061e4122726c6211c993c5e21f97a89e272e74140828f23b9395e72b910c82e305c42164f1185220a347c64f0d9ffe441c17191689e173fdc87f82e322913c2606d90049e0b12dc2618fac9c97392c393492b92564d4277dc453042d3b9e7198a48932304c44c84eb98a0213fc7fe446f88de11ac75c4a43948628ec4b789ad07ea06cc7734ef7a2f6459c3e091789de75594777c58f2c01) (q (ReplayFast.packedGroup 6 0x1e6e0ea8023002a00748db8ea7044e44248978ea5045208ac11683cb085a06a40fe908906c627244ff89a32f9e24dc44d85cd29cd07560118015003a46dc7538227221244bc752822b045a114c21681fd21120d8c1fa8960831b5e0c13e80d70286198c11480150cea008c1cc83f903aa043c0c68a250f3644744f7962508a60aec15c91631efa1aa402e826310da4a4c97c88ff1bfa50b482385c50aea298a6fec229223a19c43358663003a39f419293070e5245c48a6916b09761d34b3c49efaf06198c33a83f9144a1e6c0c6814300460e6406b81d5003a5f1c2288139044e44240a180150046042c1158ea703da08b421681fd211200ec1838229223a043c13e86710cc6411c03182bb057209748b18f7d0e5221b434086a922d64be4990938d13de384c531c14922b20aec28f91631cba44fa512c143002a008c1cc80d72f060fe40ea810b03da1f3c22795a9259906360a1801500460e6406b978307f2075408581ed031a27a63e7897b889e56c24aed34b08c10636bc183f912ba050c00a80230732035c0ea810b021e07d41eb827d1cfe25ec4ff878108c227dc44f88a3108e232c0c681772f1227a44f6418d8f0227dc0a18015003a089c4f489ed0122613c0578f6b1eae00ec770816510ca20fc0c649e98b7a27e42e089fb136717e47c2497b87f225743b981ed07ae09f4113839908721e0c3c38a6312f60aec4d989e9259a07f451293e320ee440c0ec87c121860ef48854a2589f608a411a83691eae41e4841805d01221aa45128263090a21b4764907c93d337f40489291144a16f453349b388a611444d996bf13d125ee00e891083ab0754973897a9cff27243c189d692f7198c33a879b200225744bd8e7f010e0ae47a1497b84523fc41138fef04fa005401283691fce068c15d82b91ff63d0c354805d0122098c436858d201e3fd24aec9610f0625ea0eac2291fe2089c7f7827d0cc600540128675033a3f9c01d895d1cfe0da40ea900112ae1e7c0c482bb05723fec7a186a900ba098c43692f91cba162c7fa4e7f84523fc41138fef04fa0aec15c8ffb1e861a04354805d2d8907561148ff1044e3fbc13e823706d205fc0c29001131e0aec15c8ffb1e861aa402e809104c621b42c581d51fe925764e4895d02fe25f273ec01d004604ea06bc0d72f8d29960a28f809447325c44d40d788a2050c338866b045208ac00e802301ae04e43a0832881af11444e780d7028607bcb1289870ce2198c1138e7f0e521f6419e92cd2dc610bc15d87fb25225c6c532498781b60334973898892d35c9c230447f88a652cc1e640d781ae0fd44ae40d787ae550c114822d073256a41e683cb2b72089c4b48e9d01ae036c0668143002a08ac00e822d1cfe10b4a98847f015e16dc785898705c63dac4f78091144527be4bc870912f5261e1eb866b0452089c88291191ef250cc43693212a2a45ac94c983722be12ec4dd447f845639fc116822712d211fc21649699cfa0b8c74d447f895e036c06f80cd028608a400e8227004654c44b48989088e261c24284ad1e1627bc17190f9206a43f486c90430e1a22a423f504392f60fa44ff49ef845200741138023220a410c88c913b21b222a4a8f4987802a009430c892292d3261c4b4844707d227baadcd5a91d3a036c0a186710cc6007473f87292a625de49664e9d81b6051c0a295b9028619c4331822b045a39fc21695310e52005400e82272b8e0b8c7b58e9d220154c6224844f13020fa4a9855c7802a00747bc91551d3b13a40574e7f8ce2198c11387cf1cfe1ca41718e9cab7307b44c455a9828656a2ad8d2cd2b53114419c559bb0820832ac1c9ff0f0e298aabbc40f0795558e3c089f6aa8709f4bc1553192ae036c4ae552795b215162a2854315dd54861339338aa33152467e55139726152453f550d972614f45c050718c46381a7accf591ec643940ef90709eb354347ac81dd213954360ed81d91f4153e62a48c66a9eb08bc56e4171878e05c2a75d671041953461a595d6a96b181406e984aa96318b496c54afae5a5bcaa4ac455285951be21a927285a70b4ca7a43038f2e0c0cbd0546d8a8a18e2a2dc1b305d951269378338a88f23c445297cea7b311549ec543b815e3dbaa1ad2832f223ff2a18c61f26154d2e9a58634a84f0fd4a09d5d524e210729fcc4372b62117a0cbc44f0c36065cb0b4ec5886a3b129f9c177109a5e72424c1e5109211729eec62d114d4f66316942d002e085a42cc85904194ee61fa84372e514ed621a9774a7674c0cbd447ed83661fb29d7d53b0a614e9e25f8ee4a73f0ee4b6a538d80620a0402e969504c5254e12f8952a70f00cc25f805d2c7d4e0605f8049002d4df6941937b881e081a9bbd1a72ac614b29bac60d0c5a113c10290e32c5a50b410b80bf002d4d7e0bf83e92dee07da0eac03b25f24c8470981d4a68300ec36f94eb120206148ca533783b23c9a455c68d1e4e22ac0ea533180f24c3a997c059005a32a2995d15b209205247bf530b8bea18d2967d79d259e507a96cc60b0aae192a3bfc68908c63924120877f0e1d4aee361831f1c1209d295bc04d2386125434e87eea50b1bd406184f8802f005c942527d802e61328dbc017307546b600b96e8a357005cc1e519f802e5d4a889c0172e1543fe00b982ca0ff005cb995051802e5f72468c01711a1) (ReplayFast.packedGroup 6 0x58d222bc0d708ae161c4ef445792420fd43cd8461113649dc22b87a32c6a57a44d0445781ae268c49083f508ae08a43ef895f07a11e6e0a189b10c521e6c4b4495f88c2226c93d81a92fce26a2490c97912be0c2c4ad47df81ae1f7c5c380d70fbe198c33a8eef0f3d1f7e06b81432f5a0ce22d2d5fd08b111fe1c283fc879b1124b5b43758b064e420c6c45107a9043693894ce81af035c0868139131210d422f889b24ee56dc4d4410d81ae262421a845f113649ec4d4974713bd035e086860d02861f3c115822d03de18b423f864b06ea035c216845508a60ce496285a51311035e0a18921089a112406b8015003a00940ce81d307fa06342dd83cd20f511fe3ec86490a6a07bc30687cf22ea1f7c966942d089a045c23f47df8286103c22a845325f60ce44bf87250b4b10d422f889b113a49dc426976113ba28cc4798a0088ff1f3c966842f08be228441c814d130e273a1bac1ef02861f3c115822d044e1f743ef8305251e10b2086c14306ea19240a18375002a008c086810b0e4a1f3c306844d258a1694331822b0cea08b429485f1085a11fc3cf8a11002a00941168227033e0e3450a832b2f69285622b83f9067528463ec8143002a08ac00e8025045a089cb5b978f12420cec0cf81d3071a16fc2d682b9057628545089157226e454c7108bb888ff08ac3e78143002a008c085844d045a0434392860d06ea4b142d285290be210b43358663003a00942e097a10b761b9423f93a3124111fe0a18015003a02bc335930d08fe284450ed1371c42454a508c5471499169631f8143002a008c086851f0cc6007401286752812162c24985bf0ae6515c9748e451bf605247494587ac0218b430d8143060e1f3c0f786710046248419c926f2f5a13e42f985a50b0d27a63928304938b14fc2a48a32936f19c433593a1081e08ac1138331065a27a4182815902ba19ac3318229044e1b9c4db89fb116a27124fdd16922ae1d4c8b049b78cd6198c3738229044e22d44e28739136d25fe4bf8739132d27a64fd832d13d2262421a845f113649dc4ef8a4d251226a2503c229044e446c883828322c127fe21a860503f127ee19683310ce219ac9d089bf149a114c11489df14061ce412d911a93d319c4331959d24de1c9a221d7d9250d0da622185f924d20da449b47898f121df432c487f8dd227ecbc389fe8dd326245038a5310fe1ba24b1c3f507c6258a43fc22713d11ba652986e9131216ec4c083cd10fd281e4c486e914a60f5c21a845d113a24b42dd9585146d27a6303843508be27a449b49fdb0564ab24fcc3f92a4127a63b9889d27e60e4a4e1c62d042d1ba64c489fd0cea19ac3da82290dd20f5c4aa83d08dd31ba4a098a668dd319d433587b5086a198c1148015045a089c3039413304e27a47628a5b0ee61e0c0bb89f907260e541fc840f13860f542e083d30dd127f64c48a07083a226c93b89fc940f0f8c5088a0b0f52626a4fed5d5147d266e3d58962932b266cbc3899493ef111418249f1850638124f7c5f91d8527b61a08dc093d7188c3c949e9aece11724e4c435276525ee2fc863492e3281cc138a1092af10c421989c8924b0b1439c94868f931f244928460879b0f344ab8970879b0f344bd89f692cb186c74147cb88ba24943e5447f92ca27b423f8a1c831b06344f583e912c5275e2208e0693a7267c4eb89d313aa273421b907093b3160ca2b49a58fee1d3c31b498f8cd6198c3734981ab061e0cab14961897a4baa4abc9610312255a4bdc17f131d2556114801d004a08b40e797cb03a52486316801d004653dc10b845502751ba637488b5b16e3db488b8281220504e60a182290456007401187d902720ca42288a028f37255408f89e688ff10c41f4845d113649dc1148a3b1362061c312904d134a1fd44d087a308a2577a1e6c181030a26021bac0150046042c9d5837483fb06a4bf341d5881a551a0c6c3d907c2258206bc143002a007401180d72f0606340ea877303fa0f348db810b1fe60af43e38ffa879b27c40ea818d01ae050c1138357124225ec23f8229002a009411685bd03461e6c20783cd0b5e0f2a23fc18d004a007445a847f039d268e0f687cf089e4b3223fc22d045211fa45ac143031a07541138229045a0f2c9e98453116925ee7f783651fe524860fe8143002a007405748b5b02222d44d4811f13bd22d681c8365206907f611397830452063416081d504fa035c00e839903fa3fbc7f88ff31e861a2c1b280310482217c94994331cee3fdc99f900283fb050cbc1818d03aa1dcc3388663002a0074011810b236e25ec4d187291cfe07f44fe89ff0f021c244fb892122dd07f600a802302160ce40f6866b0cc619d4116822708a20fac74490fb116a0da40fe907a934707b44f4497b844e08a4160866b0cc61b920ead5a903a91e6e00a80230216460408741d583aa0634bc1827d01ae050c3318229002a08ac33a822d044e008c1cc83cd07961e6c0858e2d1fde3fc47158ff3294615d42c7858b1fce3fd47f5868d1c4e217c4339293116250cc2408ff7095e16da3cdc229031a08b41e686630cea1e6c3e78eca8f3707b4331801504560074116802321fe10b422793d683ab050c00a802301ae40040858ea71d4a25ec0118015031a00740a180d72002042c8db912f03aa1e6c2289811208e0fac4d1811f13b1)))) (q (q (ReplayFast.packedGroup 6 0x13405f85250926124401485170ada17cc405929d229e436442f942f0b16422c3dfcee122ed195e34984b90dd6453a23dc06d02aa0af48c341518cae400c02680bf02a607ac8b687530f7e3dfc0368151095e11ea0a8c06d02a6013414186a90d021b7c47f8151229e133c05747bf8cae400c0a980bf03d645b43a982830d02045c7548031098659e43df890111fe0c1c990929311ca090417082db2ab23b348a780792789195e08b8ea910ba3dfc02e84c3029654e432b485d80da0554271804708f702c415c9131075350241c4c7c722ed0de68ad84d522e5002e2c68204800f09f4003908b001645dcb06957507120de489883a903170a447bf400b807a1a9433f84630f021dd43c187c7112a44c4110800b223e062c97b90d303b221747bf4007aa9a55ac8bb83810f8e44c2000c4ff0de21d4435284bd0cfe118c4ee8001200e547c23d88b7000e00f48858909211655348bb49dd8de222b448588c30e26152c2fc946493ab53f48b9913105460a348858045260a45b427184e92282456c27f87c722ee5534a01838906f2422c1d4803d05ae401c97a897093a701c4022835c939b3b9471c9003138f4e0484549c5889e61524dac215042617649bd49b18922124c4d3c51b0a1e160c2f949a38706500a2e1c5f32a6a18f42e149a18026003c0e9499f808a51724cdc6b72d31265e2838687047e5bacc5d4995861e2dcc9ff955e88831104ad9498fa88e18e229bc43114750ffe29b83fe930f001479c49818c42569a4bfc0051e7525f601e8e1e92f30a4476c49718cf632624b1c4bd1c41061e1ed8186815b010c056495f93464dd2155c4ed0555256e1538df092af0af47064953896e3c02121c68d04852526002931e928f1464942491d8e3a5b1a26ac4d5298d223e0028e0090cb001475f42e788720b9a3c6c05d2ab5069e3e781a68ee300f4b2f4761adc2223a393d6cf306116de223927c86b710e41ad43a3800a51f21d0c28b1c610d760029498868f00147c4434387ae45f2189d26f06790c261a9877085bf113c9628725021237b4aa6969c843b113cb6f95e283af15240e6c6392b9a239a0b3c5f91969035e1dc8328817762cc31a40258f9e6052011c3070ce219ac3a2873922e90076335867500461ed48bd801d0f52278a00ec6750cd61ed48bd822922420074012845508a2075c86a83a70f52282a011c2292242103c3358663003a009433a89df08aa11443db917b00461e648bc89812e9a0f5c0e690d5074e25c2011c40f002a007401280230b7602ec30385f90c0626544a99405145d02ee2dd8227221a02ec33586633126035c27d816704fa08748b386e5095e391a10ec74d27f1059e113910d0452448433586630dce459c14189be81af115405d87330ce219ac331872713a65c6c19586e681771f648ba87fb0ce219ac9d080bb04fa263c50340bb8fbe45d44db80bb1ef605647ff815f22ae0c4c0aa90450172089c883803712be018c1a389571d3e035c3ea840f043a08b418483a10fba45c41a182df08be224c44e85b70ec20d74426886310ca219c417891d01ce1e3430081f902ee059c1ca894710210d0e01b83428743089c78689d5136a0af44fd43138ce2198c4a440bba2ea089c88383470fbe26dc4af80d7081e19c43358663002a008c14080bb0742033497387df12be089c88389b701760a04184831312ad02ee11391070062257c1409175068e1f7c4db80d70ce2198c822815702a6455c7ff83a30176252627d85070e5645a21d1c7df208a054c9738957136e0c4e74f831312b6224a05dc2d901760d0e9ae936c8627089c883803112be0a048ba834712ae22043ef89b7081e102c202845f113a2284426881906864114189832102a6279c4e38fff05c616dc3aa885f252614ca1a1c227220e0a048ba83470fbe035c338866b0cc60054011834307433ffc0ae915707421cac08991690c3658043f78f15227a13fc9c343a182ba455c0188281068e13ec30b8963270e1fbc8b4913d074245844fd84c316fe524cb3c43a1a5325114257943f22950d0e08b808322ea089c88383470fbe033497381610a6a0d0a1a3c6870d160e8c8b4430985b20c244da832f138d0d0e05c8227220e00c4140806322ea1f54335821d0b6e217c43288670742247441291610eb232a4a4f8949132e12bc40297ab25320d0c1a3878d22e116de11f824122d20d741d1c7dd22e10e86354806310be219c949882504c6527c1d183a1095e12ec8b990d10b6e452a4b1c4fb02b2149c7bd913d05024e1a4abc7df136e103c44d845f0fbe19c4331822d044e256c230843312ae4b9cb00940507ae0e3c0ae8f150e5627348ab913d09fe45a24afc6710cd608a49d0911a92b710cc21a897c92431a349c344758a7211d23efc0d712991e6e3a4928882732004af140d781ae04e45224457a586447a09cc457086604e406b8d7b139d115e22f88a3119619845264139931208ac3e784570f36115411681ef085a113421781390bf6290c06d89ce8f37262409c8a49027208ac11380cd01ba036c3ef879b134d1f7e21a86231dc6117c0a397268f37267c22689e888af035c22b98852f8d115e22b8139138a1d0e2fd8587886a618222bc0d70ce219ac3a1897f100245d209cca4501af035c4d1845708aa11444b18461113649dc2c381392cda26a22c3c95b1336) (ReplayFast.packedGroup 6 0x22dc0d694d8837700bc13e83a92262025c885828f05063dfc4ad911e812f1a84763402f812e45940179131056e06ec1d4c27d05220a341438f7f2216267c88f41bb805e44c404b916507120adc0dd914f005e44c404b9165211650242c58f7f2a7612ec6fb969722150ade0dd914f005e44c404b9165211612bc2718f7f0522017ca0a8df6837700bc898809722ca132c0dd910b2a76162c1c44255b19e434a0ddc02f2262025c8b281bb07523dfa0ddc1bb005e44c404b916504aa447c15b83e484ab132ca0541bb805e44c404b916521163aac35386a90d4a453c88f91730996261ca9f92bd29fa0c7c88590d30b2e3dfc980935900b607640b283991c3900be04b9165005e04fe3538909229d00be04b916521163aac756813f223e0a842148f7f04aa00bc88580530d42525c4c3835d2346094c8a7807700f6400c17784bb2092434c95d814503b206ea12ac13f223e0a842148f7f012e4594340828f04aa400c3a2935722e61e343ae84cb09ba453c8ad805f09351e3604b9165054210a47bf828f21161e34261884322b64c8428f8ee12caa45da3aec13f223e0a842148f7f0e8a4d5c8b9809722ca0a3c12a900328b245b4378874d0d02422c01d821f137a1f4c480932111ea3b84120875d22ee0d5c34e968e8e8b025c8b2828f211600ec03b807f00f641248a790d30976133499b915b1042137499094250f7d10a602384e328b9095609f911f0542422c12a917728123dfc21489e3266e527c86990492062398a214c09722ca422c3c684c31086456c990874484ab04fc88f82a1012e45948458ee110be2104214878d1efe011c12a478d895e0a8425d914f294e51cc95e963d21a510a68458ee110ce209410f813f223e10a47bf93372942434a09fc09722ca422c110813f22160a0c41184291efe01743c68011001e013480189e722ee3b8442f8867252620941308eb5293e0c1c0a1813b2091279e3c6804d2006088409f910b012e4594141882308523dfc02e908b1d563ab44f188f7266e456c79a90d293c7162c04b9165211600ec410932111ca08fc4cbc2d722da503c8bd478d844204fc885809722ca0a0c41184291efe0174845803b1d52265c80189e322ee1a742c58493099613748a7915b29f613343c688f693c7017404b91650506422c7708867104a3ad447b814322b61374a08917a932f088409f910b012e4594141882308523dfc02e86812116265c8bb8ee110be219c9909293104a24041308eb50dbe0c1c0a1917b304a45b43a9915b0c9243824cbc09722ca0a0c845803b0d3a162c24a84930a3e132c8ad914f12e3054426690488853422c01d804709c6502415c94cd295a02cc71f89bd22ee4124869805720063b8405c8428904704fc885809722ca0adc7bf80470572095215bc4af012e4594141825900ba12ec261914f22b60adc008800f009a5314801874510be4a4c130830729763c623a2d08b1dc208fc8bb8ed122d90ade7558ead1c1645b415b82d705c6400c48d851f02ba1b0632d954b2fda4d1c2c4847baa6a12aa15bce0b22da025c8b28283211600ec12c8eab1d5a239442f88632526242c1308307056e45cc78c897108f613ec32d8490856f1b043a284a50cba169c4d8413f812e45948458eab1d5a014c35082ad2346094c80182d7006a04fc257953b2646162427d82551efe0a2425d914f056e54d49989049319e051405c90d32b3e208c0744255895e02cc76e807322b612dc8a7413f80a60ab4afa916d012e459409f82891efe138c76e915b0ea6367a09fc0530d420ab41298eab04aa0e8cafa916d2346400ca9e9177012e4594845813f1efe138c76e88fb22b504fe33e917b132e04fc41289030dbe1d4c8ad89dd8c9220024cbc1d908020ed486949098d521a9488f917300fe217615093568c9b456c4a990488adb502c88f40c58276084406244c9a6c245ea23dc4c9072d0d8e25d8e288477502c8a7409789c2025ca888f7e812f422c23d823b22b6138482480970dd906eea3c9172812f0524017805904fa0aec15882a52262442c88f856d06c6025c41081bb2642434c12093fd0c9a453c266c4b91e7d08ee27090492a5619548019131006a255c7bf856d099a09f415882a522160d8c11d44cdaa56400c349950b1ca2513c35e9173229e447c14289948477447c82480592a56400c6548821103e4c84949823b048208fc16b864d22da0984b298f1888f711ec03b911f10ba1332292c4e10dd911ee23d84cda216138415886ec88f7422c23d9461223d11ee23d8f7f050224248a784cd253a555c269859722e6456c357852502a6400c4cb916d272e0aec89893f1137716b4869490988f63dfc140803b0d263aac756890922b6055ca9584df200626ec8b6823f10be4a4caaf83070ac204ec31e8011136126ee26f81572649242623d8f7f0502149425c814302a63ad4b2d9003104245cc9908325288208fc8b6485d88f63dfc14080310d26003c03a90d309c250bca128493211645dc2ba81d9101705948c4452582a2459423d8f7f0502149415d9131101612bc25c914f253a555ca1785ad0b2e45cc845980d21a5202e0a891650a4a0aec898847b1efe00c402e82810ada027440f936f288a195e9d4914e8adb077ca17908a8a4b05448b284e102a2459423d8f7f0502195c3498eab1d5a2aa44dd814b2006)) (q (ReplayFast.packedGroup 6 0xaa4273899a818b01d406281368537027c9d4911e802b027c88f828500ba00bc8a080330d1a0a6c71c908b002a208440f92f926424dbc72482412a2a0b5c1ac8361053e456c15b84d30cad0ade8bb869105ae00bc8a0951f09f63be49b79293013e447c346822108c63aa415480a122da127416d870320060574bf6931b229e1ad49ce88070aca225c3b242a9a23e45cc78c94d2853f00bc8a0951f09f6027c88f805d00663b94781900322da0124a3f890722e64e4c8244015813e447c02e802f22820a6c71c908b050a0f5c01980830e96026c869814302d64ff48a7829f22b64cac4e6801512aa403c2cb88b727390a7e01791410d1a139c14f82412a2a0d5c8bb92990b1e588a14fc8671162462ca8f429b813e447c142802f228200cc25784b5097e453c8ad86bb27fa434c94c91772a2a219c412917b155a09ee32481bb8286158204fc2a5013d06b625a8df6813f52f404f908b005e45040d68f7f22b612fc14d827b22620e8488581bb007a5184b8090492006016405c85010132208497c882d26e2039c328877085375184995427b835a3dfc13d90d300b600bc8a084bf0376027c845803d0132208497c8d75053506ee0d68f7f013e422c0ef81d9226209ec86941ad805e450404f908b007a3aac4a48071221658ec18381ad2006518482480b912ae456c280814729fa45cc0dd80e905c645b4a7684af09b6283c8a741bb8a021a34418882f121a22b4c5d91af22da12bca7641ad80e206eca3081ac837713acb4641ada09201c48ad81ad28ea453a0d6c09f21161af40d684ed280245da0d6c02f228212c46ba88a926de4d6c0a8d4fd22e5027e15b94bd22b600bc8a08eab010600cc25f815121a6016c04f910b2a5225fcaa6913100ee45dc0ee932b0d12026441092f926e213fc280916d053e400a04fc15121a652f48ad80830d7a3aac75681ad22625184824809f04ea0ecc1d68335290a0cea0d6c02f22821a3425f803303ba0a2c0d6874b115645dc410857525f24c84781899726d905460a885970d7a01ec0dd9307229d06ee755807b12fe442c13d91310d7a5ce40dd816b005e4504a5e915b097e00cc041822900be4e9c4e690032656012404d900f104106b63a5828b10c10546a5e802f228206b4a94910b22b60544b1d948d00ae01c48a78f7f096a126445b92f91e0645b434782a882a3054415bc2ab1efd0a6ec3f917682a306b4a94910b02a2456c04fc149005e450425f831f22e6027c11dc4ff2eba1d3c1ce41ad8dda06b426b914e835b12bc017914105563dfc01991310d7a017c0d698832e72434c0ee84e7265652020d6d46122620aac7bf81bb095e139c0d641bb9d563ab4145910b009e46f4bea831b06ee4aa20d6cf7f00be00bc8a08033265651ec04d4151a8c2412204fc8f922d900be017809f02a1069615e8f7e813f06b404f84e31efd027e017809f02a350bc8b2409f835a137404f802f22b60adc2c695492215027e0a8911f0376453c0d684af010600bc24381a522b60adc885823b053601dc03d913120924cac86989531272027a15bc151223e06ec8a786a7051e00c4266904900ee08ea0d2c4dd035905460d684dd035a0adc24381a5005e05441be910a82a3456c15b83a9103e4a4c2998307104a240c410932105121aa40d684af010600c447287d302a20b5c3a9916d0a4e058419c42b7851206b4017858d09961374aa4914f22b60adc88543a9835a12bc04183a922163ad426e915b02a24caa1d4c1a5005e1a841bec2ad1d8d069614481ad095e00bc89883e5221606941be900305f258241c441a5805e207c94990170f8e434c8bb816b1e2a582493781a486fb017425788f709ba456a14dc29b1d8d08ee01780511d5608ec148828f22620d74885423b8376453c35381ad047645cc18f93570532442c01884dd22b61334824837d0286052c9e2900286fb535c3a993db22d908ee0dd914f00be06b4017858d09ba456c24d94fb0cf6400c8e1916c8377132c0d6c02f29e645dc3e3802f035a637488541ada26206b40dd82a1223d06ee89881ad05723dfc02e86a9047606ec01780511d563ab42c693492b7e45b41d487450a3e143c28d816f02d6400c2e190d3047e590c8a78a3510bd08ee0d6802f1d563ab415c8f7f0976130c8a7915b0b1a1d149a4816f0a1e146c2e141ad835a3dfc1be911f0cfa12ec11d467d86fa447c11481bb005e53cc8bb80510b1a4d2424995bf193a196c32e85cb0c161e043c38ca32356322a1bec37d035a3dfc01780511d563ab42c693490926196c33e84bb0986453c8ad9537095519f601780510b1a56fc8b69349035a3dfc02e86a903763aac7568b2d07521d1428f850f0a3605bc80185c3047e453c42f8a3502d6434a1d4cf7f00ba1aa401881bb005e53cc8bb867d22b605443a9932b12090df60d68f7f037600bc028801b0752453c03c858d1e621d149a4819f06fa456c995940530d51d16028858d1e624d240cf837d0a3e146c10343a9803601743548031037600bca7991770cfa12ec59682b722b60ea4824807521a628d442f95511e610ea648f917307522aa40a290030a3e15721d4c14302ba1f6c80182d705c6594c8b642b78d5200c44b841ad843e06ec017805112b60f4ca45911f21a6015c0368073016a41248a784651dba05648ad9003096e254c05c8037165a) (q (ReplayFast.packedGroup 6 0x45dc02c87c71aea1e043c39131211636bc6a7813f0fc60e044828361a98622d21acc01522ca00bc8a080c51efe00cc0dd92f91c1e13ec72e93210cfe1b6415b915b0a021d44803900322e645b48bd83010de64d8439591770d361e1c120910a856f03147bf81bb002a4594017914100664be470784fb06b104de00a9165005e45040628f7f006606ec97c8e0f09f639742ba867f0d4e04dc88f8289056e538c1b0835922b50d86019954f27090d66b20917a856f1a9c47f936f2ca2165c2e34137802a45940179141018a3dfc01981bb25f2383c27d8e5d0aea04dc89887c722ee45ec193916d1dae456c324849d056e158a193c7dd1de904de0628f7f00be00548b2802f228200cc0dd92f91c1e19fc150832722e604dc8ad849b0a02401c1ac4137864e45cc150801522ca1a9c0628f7f03764c841b0813720060ddca6d90490d3e0c1c19a4377802a4594017914105ae0bec885828f1c9104de150813686c300548b2802f228206ec97c916d0e9a1bc424e9003002a45940628f7f005e45040dd92f91cba19fc2318ca114420a3c47a910b0eee3a048bb4327854203147bf805f002a45940179141006606ec97c8e0f09f639749908eab1d5a1b0c193885d063e09d48248019001e0eb41d994e5117a209c1b0915b06ee45b424e900302ba0bc40874377805e4504019801522ca19fc7558ead0de657d43f2910b22ee0a3c6cb4361805e4504019801522ca14048038b7f06b3400c8b68337851e380c88542b782ba400a0ddc0c51efe00548b2802f228222dc0dd82890da6447ca0582b5ab42453a154c05d00b6447ca5390d2837706ec8bd429f802a4594183831f0a66447a09fc015027e45920ddc901104200bc8a0801522ca19fc0dd86df0d4e1a948a782a922e506ee410802f228203147bf8033002a4594367829f229e0aa48b9875122b619242e485ad21a6016c0dd809a855300bc8a080c51efe00cc00a91652aae412402c8b7f013609ec8ad429f916e00bc8a080c52b423dfa14ec64922f50a6e97c93212a3e3be472484fb0aea0b5c39740c5818a447c1518c9b0536453c062911f002a4594017914104fa0a74885828d226253f4a8791732006533476e829e853b0a6c8a780c5223e0a74022801522ca00bc8a094fd2a1e245c0af917320060a7e824915b0ea23c3a14dc0c50ad906961a895f6818b03148858045034a09f414d914f00e602ca14dc02f22820314885801522ca0694982916d0536400c24e88a926de0a1c8989429299a057c326429b802a45940d282871c7e44c20d2c0c5221606940ffd30522d90696062910b002a4594354802f228219fc0d286df12024be424e900303fe453c15781591fc507fe0179141002a4594354867f27920696062910b002a45943a9915b055e3b72062c01522ca1aa40179141050603148a781a51202538c0ff916d0ea61d341bc41ff802a459414180c5229e01cc0ff84c922ed07fe0179141002a459472987c7211644c415c948a834b03148a78073005e450401f801522ca0a0c33f8eab1d5a4be49908e0f1df2239412084fb05ae069447f9293053645b43968df509560a7c8ad94e1200601040ac810f0222030cb0081ff2a690a7e12c84d5072e412403182a8853700548b28283005e450433f803f2642090447292f91df2383c35482210106118c803870f0a121c2c3bf915b0ace0d143b2815f107a053c56f41a586ae0b5c2ba84fb002a4594354802f2282538c38581a4835b00bc8a0803f002a459414186a90cfe22dc45d92f92642240c7078ef911ca0904a7184fb0aea0b5c3858357034b1e1c8b690c522ed03160179141007e00548b282830cfe031415c9131034a22dc45e932110ea09041ee9432834b00548b2806b29c90316035802f228200548b280c522b6057ca72803f050622dc45e932110ea2394aaf82d7290503160179141007e00548b282830cfe3cdc554815902aa400c82494e12842254a04fd01122e5005600a8f7f09da1bb40d28015805e450400a9131013e12fc0624137860252fa04fc0152262027c88f805d005e4504019813722160a0415d865522b63b9480181ad22e64e4c824815305361bac8a78e3707620c1c8b68301066d0a6e04f911f0d5e0a0401791410d1a00cc11084630d1e1a448b691771e0613fc3a786f1115222b4459880712162054389877d048106b600a9131013e447c09b910b0caa456c15d8281005e450435b8fe926f245b4376865d1e06135c4548e4f229d04de00a91310d2a0ad4375914f002a44c4a94908b056a1a5404f911f00ba00bc8a097010caa400c8ad814b26f245cc9d49093116e1d3c97c86ed0dce45b48bd8d750cce24a48bb40c58caa456a00ac09f223e0174017914100660a1400a80c510e6209445d809d03ba434c9fe8656802b0054885802f228212bc25a914f0d765a62062c09f223e0a1402e802f228200cc06288a911664dbc413809d013607740a1813721a64ff48a7939d0b2e415a062c0c5229e06b49fe90d2835b0054885809f223e0a1402e802f22820e6ca0e825d0d5e0c1c8b9944122da1274b809002818b0054885809f223e0a1402e802f228200cc7558ead11da557ca1990d3060e0e6414d88bd104e06b404d908b0286013c0b5931522ee1a24a21857503460ddc1c380c5026f0054885809f223e0a1402e80832656) (ReplayFast.packedGroup 6 0xade77c868d23750ad603394388553014c4d1403b8076202a150c43130c10a7e25c80312cb50a7645296b485071eb4000422da30a08b48ed82811fa108b614782831f2d08ae2239404803b00745264229a32e3e9c14091c6803b1f6400e822d0e72277c197832d137e273c1f9843308b6226c14e8229045604c4b59429da4ee08a411589a92c6a1eac5018451192d08b63ec801d0cd6198c115822d053a0cc437389bf0db23c9492e87fb136e009214ec9cf0866117c44d9277250e57543f989a9147e1eacb128a0285370b14b9e42759d723fd212fd2712f9d09567488eb91c79094e8b382832241094613f91dc849f482c8e582832339092e7898b9d231a0a248da422788c24a8c1ad41ff8a9262b20ddc7ab000106b61f98e6883171ea40004151908e227c230413fa54e50f200eca4d003a1f7c529401d8fbe1fec00e4137a72217ca011c7070c064fe200ec137129a1f7c09f86e904be089c8868eb11d5e19ac3318675045a2624011801d235a0da443f413f8fbe04dc0f6844b00460074bad4137827e1f7c33186710e5204dc8b7413f8fbe1fea09bc709139d03162fc93f8816f49ec93b97e72b7658d2056d04b14ca401204fc6170fdd01de3d494912ba90116125919e807b0f141df842c805f1404258951f284223ba00ac16500c22012003c06101725402000c02f228200548b28001095e12cc25e84c1229e456c7bf80072816385422b4007802a45940179141000213047bf84bd22b612cc8a780071c2a442a003c00722620004257802f228200548b284bd22b612cc8a7813709823dfc039940b02be447ca3b908b26b2217c949941d04a9001e00a9165005e450400084c11efe12f48ad84af14c100060179141002a45940038f7f006601148ad80772262000441092f91c1e3b5ca7084fb22da400c8bd83010e5a1f741c44001802a00bc00380c5008a13bc8ad91411efe00cc000916516fe412403c809f00ba447c364803c813f0054062802f000e01142778f7f00ee44c48a0916512f2434c2d680330002456c5bf9049013a23dc0ef900312aa271a03bc015018a00bc003804509de456c8a08f7f006600048b2813f055201dc480890325f220947078ed729c2026c27d916d200615040dd932a80ef001c7bf8015018a00bc02284ef055204fc8ad9141006600048b294e30ea21d4c8b9916d22f601dc410881f25f24c849498e5d06ee0a7c14d8335055a442a03bc015018a00bc003804509de456c8a08f7f0066000404d88f72656400c03c90dc808b00bc8a080071efe00cc000801522ca3aac7568045229e017c03b809b028602b445488b32526205404f9131016e447c735853322160c1c156833a813f001c7bf8045229e000403b801522ca1a9c05688a926de59442cb80c5013e154c2e28df70f8e422c2c79176816f0a84a97840320aa0cea056c01522ca001c7bf802f228200cc70784fb013f001c7bf8045229e017c000802f228200cc03b809b02860a742af4077802a4594022914f005e001c8a08f7f1bf2207a022c4d1018900f602d89bb260d001e000802f228200548b2867f000e45b4022915b0ea613fc03b86df12c2435c47f802b007a00fc80192932116442c0ac82f9055e4684056838121a644c480b919b223d01de00a91650d521a940a8911e800f031404f93052216001c8b994fd223e06b400a9165018a13648a7895327364122003c02f22824c148858001018a00548b2867f0d4a001c36f88ff26de01148ad90d7200645fc824935b09b2453a022c4e90189001e00a9165016e0312000c0c5002a4594000916d000e45cc0228f7f00ee02de3a8809f89d2456a022c045223e09f400a91651d563ab4148828f226209448854077800245b4022911f018a09f400a9165005e4504038807722160a3489884d909d2453c8ad8911200646bc78788a920924dbc18e94e5273e01a48694077800207fa022c015008a4592003c01522ca001c88f804585120a0c7bf93052215001e13e801522ca3aac756809f04a253f4885828f1efd000613e80c5005e450400a91650cfe000488f828905060a1c7bf910b2262011405b84d909d223f48bb914f22b641243a984ff12a63c3c45b900325f20be49f0897d0702422a000c27d018a00bc8a0801522ca001c885828f1efe53f426c84e922e6453c000915a800f031404f827d005e450400a91650cfe3aac03b935722e61a943a686f113a60d747bf804b2006127428488a9115a22bc458936f121620fc1db871305ae001c15a409f802a459489889d5031501de13e801522ca00bc8a08eab1d5a0064007807700e201fc8248f7f229e0a448989497049e0be417790032576027c24e424fa92e093c12983730cb61974989827505aa3822128c69b05f657d41288011001e0dec1b982792626199416a8e0904e506ee0179141002a459433f82a90d7e241c434910b00924d0484540c5856e031209bc015026e4592062c0c522f504de354856c818b03147bf802f228200548b2803303764be4707915b0a02400c803916d066e0d6427d8e5d0cfe04dc8b986a50dbe240c4128b7f20920a6c35f910a85374c840179141002a459433f82410f0e45dc3ee829a866f00548b2827d066d04de0179141018a3dfc01981bb25f200548b2915b200e45b41ac8137229e397433f8eab1d5a555c9b090492656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221e204888690ff102444a487b881223d232cc4090cb121e62048888900f1024403481188122042404c409101121a64348db315d65e2cbb0486995d621a46999335113649ecba38c6290d32fec225877f0f7200043d58d8090c3045c0d494f690bb112c3bf41cfa992073a41fc83f18c521466c78d8084ab0954748484f8ff6192a421c08f0db23dda420c68f1c9520fe822811f1a6520f6aa59349280d20ee32491429063111c3bf4815902a374a411c92d3046208c9b94829886e116444e98930e120b149b388238ba20b9a40ad7871bad202e2fc87e5886e61823efc54930c11f669558d5c8fa755146ae47bf925a4b946ae47ad99f232bc1188d5c8f1f15246ea478da51e257a3bfc60f21c60814024877c8ec3111c871860f2d1606543be96f90ec253da3bec4530ada02fca1647778a865c823b8d2732b911d961fa985e8ebb561c977930a88d30d2c1fc975888cf55ec93898aa88770cac16f43ed84620a4c3e083ed2fde57b20bdc4090876117c44e884d0c0e24dc9fc941f2f3a1bc405c817b0f110316062933488cb106cab4440988ca1024234846710522274b78475985a20e823a5c56f2e291d160618028843718bc1bb821a8de75f3c379889a8e5f1a9437346bf889e1d64ab0874512c91a96348868f1389110638484408af718bc2b4861503da0854941937d06ee107ca4e450d822e0b14946440988ca5e1c20444638c5e1c0c10a872f26f910263528a4114aa11944c5844f0e96102423194050d7e253a231c4630e9218e428688f088c718e40bb88e911ae118c237897288c7118c23485f50af51d6602894f32b7e2712204ca290bee25b431083f508111d2eb00898a8e9315a430a85bd0f2e5e840cc96cd28b216523a2d1c313891cbe07583768e2b20ec9a847138ae207040c795068e1f26d4381c12d025600a2379c0b704ce0cf2375c549131d09d637484530c2a084c94181bf0bc60edc13a86708dd304b4b10440988d2119c31a80bb11ce10242eb45938e4a4b142c993528da71dcc96246bf8a92293a338c36928d515fe09686708af3113c30d92b712ca014478a84950d322712232c465148d142e0c2857e88cb142c2bc846513161afc4b645798b7628e2285c6a5148111962328a290a161ba42bc926f14aa580cb00817712da27444a783f508661b4a374ca390d4a16ec520457f8f0e15fa369c091109119c609583690c25191e3cb92c48b9f103c871459b894a4c3c32d800f092116069a4954b312d1436452976913e50f96225926d01e2081408183e488cb1194527450b8b36285a141c399050513163dc800088cb166c285850d0bfa191c2dd85cf08c611942c084c5143d191e28685fd0b36118c2328a1b12e6131629c83f50dae1314c4088c08b9f25cc2dd86a512e9143628581e90c52173c52a84fb08c611a423385d7118a191c28680cd25ce1b4a323c50b0c5207a423384690bae226c2cd85390c8e5f3c22f89cb086a56944c145cf88d2119c2e7459d808e01cc057450b8b3a142c4c546478a7215044a5450b8a164b9c06689ab12be115422984fb0b361d1c32395a50ce215744f08a050e720f8c8fe879507f9191e4f08a0513a20b1439c870b08665794a43887a8a1729542cd846308ce1c1c30184372be624cc46486e90a1516762cd86e91356167452a8647129e166c23295790dd61d1c4f086f30e72452a379c59b281638bc21a860509f6118c233845f113a231c28586f3227a44440ab830f20751bce37e81570c1a18b40f78215043201f47c885b30fde17cc34e871500221242375c46308ca44dc8a2944522a61b5c36c89db137a214419889ca8dd314e450b459d88c6119c2ce46d39452262c3148605086a07a4234846710f2228c22f46c391e60f8c3a446478a82191a2cdc5bf0b82166c3528a5d12ea1afe23184690c02060442797aa8b371afc2cd42838f720a0a2cdc5bf0b361a9453489af1326257c22987b903762832352c46908ca1a9235fc46908ca16fc2e0857914ba1a963d495d50c4a5f4a34fc3e3304d1a6e316860f0c95191e23184672ec21814323467f87ea19f621b845c8cef0fd4c1346758f0224da338ca29149e15044a745cf8c061c1cade459d8e0e22622bcc46308d21e042ff85792879166e2df85cf12ea189c23484650f5216742cd45cf8b7e29042c0c6270b02167646d893f2c0916062348465036616722bfc57f0b9e1602335cd37023e319a331c3a727190756162843303a9195e9058fd5050a4772328c3f31319174e38c82d48afb565c2be89350ba6232c985464d8eb2245494345c3a24644a425991248b6f18343f74275876e413c065425584aa09d22b6c62d0742085a2b3c6b51e663c9a2b1c51d2d9d0ade01f82b689d707b452885f289b717dc72644d590064572269c43330c11326a7a8d4c833b00a40ce81a301e25c22255c04f2fa9126e22582068933106496840c59146232c44d92770c4217e44d280c488af5674b018df52bc5007600e938087cb00749ec43dd803a50d21dbc01d135903be00e80ee802f007400b411b803a046a1d9c01d0b6d0ec600e91aa875b0074c2943a9803a41fa0d3c01d034d0e8600e9050873b00744684389803a40f21bec01d206d0de600e8ffc86ef00747d64373803a3d7a1b4c01d1eb90d6600e8f40866f00743c742d5803a19da014c01d0051) (ReplayFast.packedGroup 6 0x228c465950492e312cc8a8496d8c6215842a288bc89ab1514318856109a915162a285491b3d2586023948e92b7188c31a495592aa256c2598e6c92b7451c2608f7292ab44d489c84bb1ee1254e0f897d0929f2a245478a8102fe2b3a4a6caef0a7a2b8a4a5c44b0409215e311885692931c6c49cd5411389245e1f189168397072c0e1802892670ff4899449b91fe126a48bc3f507d62d8224dc8032db5005e48b849b0e9249bc00b891f923e17dc571449b802e49bc24d940d123f541447888a511ab5da4566449b922e18c446a801724de5034a3287a30c36112c102849b031e0e141ee891f0f9e07b495581cb07a209ac19d491fa8ca1eac5694917802e2456bc38af092232b448bc490f86960f5238ec7230e3a0b52483c6811d99205640a86568b0b14ac2c2852e91ff152429f8db691fb0014a99457d830a15f226dc62109b618dc2a48db691eb177406548af859e0c1244bc0210ae255ca3aec431295e349a1eec0f1115d005e3189785002e49bc3ae96b107ba188c0f6863511ce23c493d88a52e8e49d4a678b5725562dda3aec8970bee188c93786311aa210c41f594af2eda1d7469348978c4649bc318889707ea02ecbb696150862100c08f832b1a2d225e5b3890717011ede165845130320d44012475d8656100a1eec5f50bee36c20e0c44b0bb615c424d82050206068a09dc0731f29005e00b926f02765ac447f950511e2067645294cf163904ee937813b033a30dc29f8764833b10c447a94ca82772c6c58b85f7120d005e09d96250c5e49bc22581ed0ad21854b5893b71a8e225c1ee9631040a067400b841f00f217cc2dc84f90cda19943db413bac4a49bc0e0813b2ef61d743b2853f1b6235dc2fa92748ebb49bcb1297870c5e1d7497380cd01e20ddc10a811711fa586c486c53f170123f6c5884db17051d766df927516f504eeb12862f0c620ff43ae813b0ffa5b245b8475d87fa188431887d5086e1ff4b64875d16d10706b12863111fa2434b168903038124361ab83fd0ffa44cc1f483d916f523f61ab87d50ffa23f209dd60125ce58b4c0c883f01e2240c09d41c186ae18bc937890d2c024b9cc0c883f01e204ee0e0813a921b36fc2188621120e2e04484c3e90175241e218853f30c12416057936b00da0852481c62f08aa4a0c10b81c106f904ee09d821491ff17d42fb8c5a91fb1e0cc1048f58a7e3162477cf1d1725226607880cb0bba126a1edc3db13d9225e6a3857a90a3251c390958c907f006c00781a28f2b0764852478f8a22157a204c0431dd90636137818c8753100cab4413dafca0cf206cc3a915d603643c7814d0f2a2fec09e8cf901b610d422f926b113622742e69277109a4bc43fa81f70f5605dc6c08b8f26be10246ae413d886a4b14392879708be357444f8847171e10d40bf935f112e033409e479597f6372c9da8b8e8f1b2134baf44098892238cbd0834b08110ea61d48b8e87db1e1c3e643a9829a1e3c3c680d9089e183493788c707ea226c44e88a124f649dc428889925e2222c43b8cf918c61ccc5e197a72fce58d4169811703521e8c07992d32fca0964136826f1dfe0ea41f68d5c8f1b03643c7814d0ec349bc3c644098dfa1f74204413d890a4f7a06ccdd515d603644778db281b336cc5c7878f029a2bac09e87f718c628f406c413d8f1e05345e18747027a257c3b0845307fa23d209ecaeb027a20fa3b0c14d0ec21e5447ac3f5225923be96a8bfa91b709b496947f788aa257a06cc6290a820fd4a6797a71136228408e811924f649dc41c88192fce1fdcb1a86d503561cdc39a87a510fe204404380d9029d0ea6227834b08d20ea41b983b12e0e2592468c301200923265c7867317f5231ebe7846107ea2d22462c35105e122be0818028846b08d411b881c801b06f4422800c8f1f1e3c6e9421d900208723c7caeb0f1e22ba460c0df0e160baa45ec80122b922be3b28b8e8e0b1e1c0c28a6a8dab1b54382875a91571eac6c547bba8de58d23b6c7ab19290f061e0876d0f75229e36b864c910f197ca6f4869891214b240ec81110fd205614897f28fb30bbc17b842c8fa71eac68e47bf8c462074ba3414d829a375a1c4c0b51f0505365c787bf0fa6053467c83891ba91026b49839487135f3c44d889d125a318c428838908d20cf21c4c35b1ab9053640a84090f7e1f4c5758cf9029a533c44e884d2d522fea0a6c62d03de0e244539495022e04cc99a88a110722274496814d019a19c43ec8d6b1cca377a3ecc7091b9617fcc11414d829a14d43fd869a88131efc204473f8e7e243c44347bf8fa621a43ec87be913349dc9438c628fb349bc5fd87d90ff63aba3ecc6072a8a38bc3ec47bf886e1efcb5a885111351efe40a87d310d21fec1fa843715d6117c44e892d109a11549378bfb0c0e507cbd5979d253659cc3df80cd1b9605dc3b986fd1bd2170424598951c5e02d4200974106fa574a428d27b10a2318a3dfc43708be1efc44e4869886e117c44e892d1baa57cc6d943e58c1e0f923e9c3390fa621a244bcd9b07ea5e223e9d26f17f6181c99a93f9126e227437e8773109a611cbce80cd02ee1f4cc4a833a90d3205443484099b665aec67c401588120052003c409000d1e262048788912b1024967488988123b7a3bcc4090ef12036204880c801b102400648138812204a402c4091009)) (q (ReplayFast.packedGroup 6 0x1d663ac96b688e311c406585f712e6231a238c4710bee032c1768aeb2b3a274c2fb950511ce49dc4ed96a513aa0cac3398bd893b73c743398c0893ab19cc5e249d38bee25ca238c0cb08e227462fb82ec88e32bac31086310ce61d0c2388c0a939f1ea4a2f49cd886208c4c00840b06d5272e2188668935f200447185c4834725fc0d14953ad62171245ececf2ac9167e3d7859e8fcb58b49e3960088e360142e2446f8f72062a176c7a928c9032e23780cb170104e62fc9892819718c406582ed135e4b9c09c96d90473233445e40cb847211ac176846f01960fd44d7959d08e210cc2188cdb18423334c4c87490bea33ba238c45d113649ec62c86230f2635da065c63104720bb44d7959d08de33b421983f508b63164065889a85db11bc3f240bb886a17ec3118635017611c417640e181c2001a149c6d9052518565a283a9afea2c1a13cc953303108261b48964834b11449cc40cba4ee49ec22787cf08a207b419697e72cfe4a1cb1a8801065e06a408b87330f46578cab292d31bea1a5c1368279062a4c4c39593cf06a21bd486283b701960da430a81a5076e0824b6684110751271e1eb9568937f0cbc4dec4030ca244ca3f8c6232cc918ce31086330fe126ee29e853f158923f647e84f8929b2d349a88ba692434f349b248ff81ba037c5e748fd8df210b2467c53d0a7e2a0a387c433086e33d2238c1db08e115be028856e838702940e1470587ea1c121ffc2811241019e033870e80d301a41ff45458a8a549a466c8ff12990e1e1c388fc8adb114c2b642838b2e0a0a1b1c28f06c5167600b80d88853133c2ce42a7854e10a2444c2a7273d1e1622889f88e1f1acc44443ff8d6a28d20d3c44f034d0a762038117251908e611c83ff053908e611c846f0e1e31646dc875d8c461d0e2fc89468a9f17e44dd423988de1c3c62c86231a4e289c5c084af053a0fd44de867317e261743a187491aa210c4236875d29d64b2c44d889d0a9e06bc0d5873d0e7649ec93b888b119e2334107986502421e944048807030608e43c28370937b0fd43cd495d87ea25724ddc43701751c3e38789af88de5e1c6dc4947886e4d32387c46f0e1e2e0400b8ced07ea55bc45188cb0b7a1d0a387c70f08de2e043f2c67317e111be3f285f708dd23d61f0841c88df11bca8247e5aa1a0a723dec44906e61faa23cc70730450a763b2829c88ef11e423b881c853b0a742fb8b80853b0a7458e86230c6e23c445297cf168a188c31b88f1114a005cbaa83311661161e0b28006859f0b3416784f8853b1ef414e8b8111ea36e22bdcbf7300a36fa14ec7bd053a17dc3f284d319fd0a763de829d002e58940ca85f70af6161c310863711e222942368b211a89161e6b183e9086262d214ec29d0bee161a14ec29d180223d621b83f531211ef64d785f711ea1ef4310863711e22294be7876516891c3e318870e91eb23d45f88b81053b17ec14e48f58bee1d942c3429d8c4210d431b829d11e1161e2c38b06911b409428491ea8f7b567400b478b8e16566238ac3e32ba249c4ab7457b8c5e2e542bd84eb025a04ac1bc8671081e03dc1bb82168af70654b12857b16ee0f645b3457b8af62ddc5b38b8d168a1e2c1a0844b01fa57ac446470f8f7a118a2bdc4370e2913ae30a862f0af603dc9be41958c5e1c4c0ca80f701d61c0c1bb8214832b18bc38981950e1e0ddc38188f4832b111c0ca820088c718bc3e795e30c364b9cb16894709d6118a3dec62f03da1ff43de861b089e4b9cb00962d08c6063c9db84eb112e24e64a38938936f2bbc39c8ac0936b0f8c5a849af8eca2e0247ad283083623d49be425784ae013c0258964935b59b456a47b1926258ccbd187b093571ce49a149a98d4a1b92331c6b30cc526967e790f103b242da3cac79521d1268e054848909dd267e7888fd493371ad424f49978f8249524c9d5d116ed263e08e811910211f863f0871b2ae5262e3c38c709313588c37348158bb25062377c65f0ddd1ec6b198ba5043515bea4794f30fdd09fe2b7827e838712841358080834b070c0d2427f8f620c22128c11f1a7108f611e8251050e4a82128d10304fe445a127c24f04a20a1c146918c8caf195c40a8fab0512472a128c2512369261e8a99127050e44524c1c65b201925fe0f8931692fb17e42fb8b8a92f3047c58e41c18ad2070244cc2cd113125c62a4853f1a591c9e4b8916689b74c2c979965689ab111495842a18bb65ab200bc0170542622c310863511e25abc53f449b891a1a7439342a189b60a8424d864709a925d671a910c89ab16f426a449b89b60a84318880111c6126a3efd5d11afd1d0ec588db089b71d0c21a85fb0c62200426d93ab12ea5414474892d287a1f7c6ee49759ba203146e744db886a17ec31084db143223a4b5e8db68e87005c318874311d224b44ba8bf9287a621460049758e86239c93d82a1002e18c44ba9785175e5d1c5ea8bf10a7e18c45ff855f12de3a4c1f192ab17cd25d600b983f24ea58945f3496d8bea2fe246ac61707611d0e00b98b117f10a8646a85bd002e0a845468ae9159a25d4bb142a1802e2354150854917fe1d0c2de853f1ad225b44bac84d113a5da24b6c6312ec636c4c428dd08e870a842a48d6085431d0c00b863117c227bc60082a10bee62145f842a1802e0a845f048d592da005c46a988b12e7) (q (ReplayFast.packedGroup 6 0x4bc44008eaf0fd61ef40d2931311b20cbc1e386a305864484b91904b05d660040318265226602e401b886d070a20b4404908d02f2039a4a0cbf518be11a465383f1139235046de42e785ce3192430c4492f710b6616c8625180d1e46296852f091613dc014474b8c520b621b7c7711a3d0b9e4308d3485b31dc45ed417d8f221d2a006c17d001907de445884d03ee0dac1b782e305b20b9a49fc2d305a9186e22794050c35235641580e690c318a421987708c37118c6da46058e3e2352231c4fb01e2186cb98893f10c2338461388010f561814ab284632c021ee423f921490c32184bfa8bfc90c3200449f956518ca118c767461b9282200449f84fb01e2309c1fa861b0c0b2f4430289c92a8a340c4718cd48c37186c07b86e9075221824a0c4fb01e224fcbfa97b710021f3c0f695e32aca1a5c395866d0dee319422980f729451b9e21986e6927f13ec078893f2fc65f3c44d862924f61e4e3c98d82927f33ec27d893f10022504bfa8bfd0f9e07b422795e32aca1a5c39586f7034a357a49fccfb086624fa4a0c94106ae25e640089be84af113c30d95e704ad25c63029544928310c449fcd350c521dc46ec492b8f525604aea49218e8e498a448c1e9086a107444e88d911210c0e21a8302914f18a445384350ee2279464383f31121229ebb9879b17b5224631484350c0a1074c2594eb1d8a226c071816524f6001c107446588421192442c6032b652186af190c52ac9088e1118225112520d64bc8b5690371ea492b47db8c4a2e3a3dbcf8316611ebe49595d48eab0fcc22d4405a0a61fd21d5c3e311e625144528941110a24fc44887ab08b6101c202973d10c20eaa373d5e51d8255ba361cb770f5e2e3a30ac7a916b517f63d48ba087bf17f41ef931c8bfb2cac1f38b6087b3100411e43cb88260b44b7d43b7a9de5f3a1afc35f11250ea6223968b031e0edc1034303aec60f9c981428387b20d040ea413da5720dc2078c0f1172104a61a5839481e325c40788b93025204f45aa8b4308665f3c44d888124ee0b1439c94872baa4a2414d8b75170a5a8c58d413d968a0ea4094870b25ce0334b058b5682530a0c5c081290fee2c745a297cf113649ec93b97e72cfe4a1cb1a81a9022e1ccc3d187ab027a2dda094c7f7089e1f3c9738b1d02525f3cbb484612eaa2cf41f18b2708d22cfa094c0cd028607b4183889b113a49ec93b92f12fce59fc943963500c21cd439b87a50f562d1438597ff05d2088c16182c7025220d443d8233046e0cbc59581a516510a0e30a8b8083871814c2340f1972603c437381c32b4a0cea0e1c0f10dce0a0c1818b2f16aa2c14baa83f3086a226c3cd929124ee070a181c92106062514452845f2eaa10d457d4303abaa16fc5c7428381e21b9c4b8844d0c1a4bec3ed86fd165e2d54baa86d91142206439c875481e32e4c3738971089a03c45aa82832b4a29f41858b1b0efe1b0c5ba4283960a10d422f889b24ee4a2482681c391e62c6c5c2962516e903c637389710fb611343db95a503860c0c2a080f1079611341f1828287971134230889b24ee23cc141cb1d0efe2dda078d5a5089a2c543bf8b51136a49b4b168283019a03c406c881b06ee045ca7b430394ea29c43bf86c314f1070e3db95a503860c2c5ab41c38c52113453a873925121e6c3b89757127a25041eb83eb07c6101c0d488d7110a29dc53c8311251a0914181834b04b2045c1c78a81071a0f2c3b987dd0bfa05dc0c7841b256a0c1406c83dd038628044538a7a8f6f0cc453f92d5160d1b9e5c98b8112e20cac19686e707ca2c7422681ed0f9e0b2c4f68461113649dcaea963501b21eac2dd8b7725561eda4f6c3f30ca20f8c4f646e792e21f6c490860d065a16fc06c8a070e420cac37386b90315281e165844d0f9e0cac50386d91d2e280c73c4a05aa920c12390c44d0e421a443f749ed834a2caa490ca0516fa14e450589ed0dae1ce42ae91531242455a505c3310dda1b5c3249152940b0cac19686ed1402281436b855d22a5281e53992d515f5281658192d514f5280e20181a508011f6e4b8958b0fb5280629c854114f51f6e3ed874713d245d23edc971089a183497d87eb05ae2804257832d14063b448a182fb06562344886868d09a213a427391511f02459c14787db01ba2bea501d15d0a8229fa500c60d089a4bec19682fb0656443437680b522ce3e0414789fb8dae2cb24fcc6d91d1527ce1f18b7693db29d496a8afe93d31ce45ab49e782ca22524b8c9711729278e1ee926c92e32e4c0118b80917b06d40d98c4488e325c455f437988665caa176c2ed17be06145f942ed82fe06046a94275819609d44f38631100222f213ac37913ce11c40658631100209d4471983f05d926064739277130109d64f185fb04e90de6238837893cf11c44f38471019636cc7c288e724ee55f44f48d85018a35f24f4c4711f0a23c445288e724ee27a478e89ed1a5e5194b52846d0f4632ac3c28d5893db11c406289e9af0e37224f3c5f91b71167eabe81b50b3d278e17689cb1aa90de60658db284eb62245ef40f78dd209d409583790ce20da420880f7076e0e84ad549e182a64b9a4efc3f92f2d276e2af8e9293ab1114b5b49d3836a06cc54c49cf8c6217124b9d1c1051247e2463c2d1034911c62fb80cb08e2050c29f89cf01b111c62fb82ed08e1) (ReplayFast.packedGroup 6 0x1c460fa978711a1101621e8275080910f6115843c880b032c49787af2d62032c46a8b95080a24f449687108f5f2c145888afd0f5e2c2a497d787125d234613a80cb17162c445d38ba10a7a10d4468492f97165fd45a749159b9e624c67b48698aaa04b438180ef10d1235630f8b8e91a3187c9a7488588665eba3c5c53d0f1521f658797bb160920a616694f090471dc46ee474b8a9234da38ac981125d1c3ebc38bdc838f071c19c859d2c322d9a383c3f512de3582368d7871ac5157e2a48bfe838f0ce40e382398c6217f42af82388bfb185c392886089d710cc5e7446388b6541447888a52f9e117c230843507ea2bf222dc5fb12d9071e48a843d038e005c937827512fa5e1c2fe9464866717d44ae41c78c621ff422396b1139e0ccc065862f04fa18641ce8207038e033410a8117289601b403c91211f024544bc3961d0972536438a8cfe887b19bcbc38c00887318c42e443e78bf2624c667436788662d3a1afc5fb12a10bd69858dce85bb4c2c6ad42278da21cdc2214015802a357a0bdc607312500565058015065a038c3ff97f0802b00541f383e902f60cbc59a417b87d22d745d18b4b266a5d0c44e4015802a038c230889d125a565c0bd832f044e1ffc89983fb01ee3732113c461113a24b4426889b01c60b7411388d085bb10c46878c0d03ce59cc94d941f2f3a0b741af417b9bb234d44148cfa802b00541988cfb255e376200ac01506ce10c4196845b113a0bd4937892d0862376463292c10e95005619a843108be226c44e888b087205ec00a843c82f749dc5368c750f0656dc1b68d8d08060cfc2289568802b0bd40bd81f509f6050c218845f113a07a446c889b24f618a4106820f196233ec44592f10e120054411417b8862117c44d927724f62274aed88d908c631d460697a72fce58d494380610d5605ea231ccfb13fa2ff21b3c43105ea0f9c1b386192ae110f69578c26802b0b1c00a443988c60f9c59a4015939a27d401a801511a90ee62bf84ea86cf2f1c1b3845e85eb357c07180f105ea0ee4196832f2e2231fc65f8ca708c610e444243b981c603c417a887d06620fa40719711077233cc6e3870f1a56116c162882311390ee607183b91a224f9c50343b981c65c4421e42f584fa038c078846305ea35bc6ab84370c0626fcad942f584fa03c423183b901c60bd419697111a2210f467942f584fa0cd4383827d01e2118c07187ff13da483c4f6827d01e2118c07187ff05ea602490849ed84fa100a21ec43d11091c1e13e80f108c610c422d889d125a282cacb87071b8a36f4c0289ec9417038c6ed47078e0e565c3018de32a8a601460643b981c60b5cb88872d04fa03c43ff8463241e0fec1dc91b9046235bc6ab93e711090ee613e956b2ace468485f925b1fb6076414490f70772477a503c45b113a24b407193511bb5279635384cc936b27944da828705223e5a4dad1db050a3f4243ec9b510f9281615d8402940301d49998e6093cb48147d28289238926fe6b787071ad926d665f8ca70e0e32f2231c3f108c524c6008800f2d0523466888d6917a1229e008967c90fb32fc6478ca7086e0fa444240e782d64e52071c0e7310a038a12dc9312daa0582071c0e7065a279440088e310fa26d4b9180e701c65674453840104b617148e5862f260257e413996d500f616e40078fab30ae1e52453c9e51002238c07196250b89096eb9188d1114e096cb9d93b5196d23465ed89c91a75038e071887d16f21004bb648a797d627246c4487d8662039a071c0e7065a038a3f4c4350ee1038e4da880110fa279447180e702860cc4b9191331402229c4df80e311c626d4073844d05e61fa41c2908d03023732071d1331d5e2794073834b136a11343e7802527aa38241da800121aa06bc0d58357089a038c3f483850706423418281d902b23e02071d12104420b5c17d88d1221a038c0688809102221b443382b50486094c72b951d2285229e5fa88a7181928065d889c918d92796073832d13c927e6b678a04859f0b3c2f9413d886204f423649ed93da357c21887710b9a55145fe49e5900226d4c0b80e710fa27e44f687390e8e279490849ed93da34aa4fccdc51ada25c460649ed97b625c468c49e58662100a4dfc9c91b7926d6073988501e12506baa83f313f121f6ace80e688cb49ec23280b72cfe09ac08b80ef0fdb53c401444f389e620323dec3f525211e4e3d487ec87c70f8c3d5861a8f231e9c43f4411882255da30dd7bd0839118e1f48c8e86df03bc3c842d9858a4a3408b959910fa14d4b0341f78e7234d2073cdd919f6186cbbf8b9101ce0b640fb84630f265f3c1b7889c8f272fac1f0957f0f25118e3de97cf113a360c1f084631abd1ef65f58be3030e1e4e2358c0688c7079c23141f785b22e4430d977f03ee5f3c44d889d0f7a0dbe426879283ef5f3c44d889d0f7a079c6af83e902fe55140fb85cd06820dba3decbdb124a2faa173c6170f2e066c24594fe85b32e4407382d9026258ccbc942d981ce186c5c8977f1a6a5f3c44d889d1102213414d81172c660b641738793af5635046e642e79722186c6af8d352efe0b64aa285cd0ee1039e5c880e72f9e226c93d82e718c9118e0bf834103ed0b9e314879281cf0b9c1838b910c36576cbbf84630f9e050c1cc897908920d2c4a086172f9e218444e86fd0e32)))) (q (q (ReplayFast.packedGroup 6 0x623c1be859706ae048c31886b111c602b40e281bf024a0cb4077807d0aaa10e203ec07d0b9104961a5988f06ae048c22a81ef1d625302056c6b10c2215d4c47837d0b2e0d5c0918455134202b42009283087244cc2f184af090a15549aa852922860564afa8f81221a0a2c15b407d832601f40cd40ad86fa165cb7089a10d6215d427d988f04160d5c09183072cb210e47c084af090a450c019847d115220cc056810b05ae25b2056d04b1f02016480280ad02491ac61be8597139d19d646696da8c6f1b8437182d48c2f0df42cb87d28abf09d44be950d0c6e23a449687d704ea2e5226dc8cf121a29f21d6cca3177a32849568c78874318842af988b056718d4474884d11ce49dc4c987df0bea26fc78b82b286fb0df426d86171191066e24293550a5a4c1c27a865b0e51064e24282d126aa14b427a88872fd61ca4c5c865b0d1e066c0c983ad074249e230bc35708d6048a168c2d129e1136e1be8631032a254a1bec37d06ae048c06c86310196240c015862f08aa085c27d81ef2a26136c401915d0c5e085cc1980010b5a4544358867289b718c4bc280cb0c2e2184400915d0f1e16a21bec3570246036431880cb06ce240c01584fb08aa0df4401862f042e18c4c1980010b5a4544358867322ba15142de867510fa188426d46758a92235454646738ac2139c26e84af09d2459c8a18f811c1e5084b28437d8c5e0d5c09184550c62032c1b3821703de1f3c30b88610c62200400b85a90f1e4574310855f0ce62a321b3c4550e265cfc1be80f304350cce41a8a7e827325345c44123866608e40e38123139a04e41b386750c3e1d741af8b108ceb187c3a18b2486cf5ac41b3875d173617d4a18987311e22a14452846106620fcc59c43678c3e19d44a38b248273254409c945b01761b4209cc61f135e3e1447888a5266a0d7c5da41238666187c11c81c7139a04e41b3919308be226c44e88a324f6213449688cb28621d940f496c3041a048c0db89e712ee2c3c44a8ba693cf464c22f88a3119650c444e884d172a17e4c4988d90f422bf23b2c76516450d9e09c83670bf217ec4d7837917a50d9ea2d89e6827327b44f583672d6204e21b3c61f0bea4d343ae836682732e6c5cc8139168d27b64f596b128e249ec473889b28b650c42fc97cf1a0d27ae4f396b10ce9279e7c288f1114a5f324e6c3330b2e25724dfd27517cd1efe39c8c668d0b1a1460d453f8a7e1efa4ddc11f15e126be2fc85fb176925d613a8b9e8fdb09d458f478b956a624c578476595f22c4c9568b248ceb17e42fa8c70866708e406781c7066619d43b2862306be2fea3b2c675038e08e406783330eca59d45ff47658472188c1af878b17f216f45838bed0a861d923c5c5f5135519d60e38c63038e08e406783330f1619d4bc38c768ceb2ebc2fd843518d2117c33a88a318c2232c2de89750c711e2e0e38239019e0ccc06587ed0c8e1e2a3f6c7ed1146232c3c589818b7a25ee31c8c6712eb150c627478b975e31849da8b1c86672604311833312ea08ac13a8b85173e59ac47888a52eaa0cc45994333930225ec311833304ea2e145a4878b173d0cce7598623171e0ccc6e5497b935e032c75986231376228c465897b261637424d7c7490c4626bc6e78333172526be4dd89af113526eebe7846107ea2d124d7d2771e39260663189758456032a3f6d7cf08c20fd458947afa9f22a72238c9bb08e11e8603089e703f1033e2ce8338801b10fcc3b80cf03f200d400642398472345a138c5f90bea34f211cc1c7047209c43d086230e8634e23d0d787186909c63d782710c8e08ac3d08b152cea2bfa3d0c7a10c4602ec1998bd68f4330c49da8ba884e318c46a089810c62185c4308719089220043f583731a823a541c289af04e22cec5ac84330f4109c6311818f2e7e03fc138930b1a6109c631188e711e249ec93b88a524ce27ac10781a912ea045cbc094e907a2106c13887ec935f2c54618862106651e862fa87a0930330bc6988623261623c4452898101765f3c5e54981af9e2cea4bad7cf198125b617c8974848b17d469842398672005c318833b04fa091411c88030872273c88684af0aea0adc8a1848509ba09d45aa915d0a7e29d211cc2390671257631889ae8aff03dc2bf8191042649e40b04951a4de09d249ec7391ac11e563ca81df03ba41d2497cf691f56076c7ad48f58dfa135246acaf111a35b4c574455faa32587c2af487d8abe373cb698ddc89b72bdc54884db15e51f5e5c0935116891f4eb5889ce8da317e4600443d9e3a2ffa202c5ef2e050ace93a8cdc838f0acc68b82b3038e101436880cb04ea2d945b58b6f0bee1ea421e46d18da218c4400960327562c045f28bcd07ea188439c843325951016159867316cd0ace0e3840505661ebe13a8b568e1f1ee43e9800085671c3c11582b30c6235045eb85f50cd210cc2fe8bca8e1f08ac38782b385661c543398b5a856718c415985fd0fad0ace31888010fae1f3c22482b30e321ebcc2896328faf19ccbc38b5e8f5f1f5c47888a516ae23d468d4405880a071a388c3f513e518ce3dc846388c600022bdc7b9000214f63d587a91b0110f639c853d0c65101631884051002238c21e80cb0b89118e3d488aa887b1014318880111c64eacb018462880b10f4202857b0e2209d406586310c422e5421b895310f9) (ReplayFast.packedGroup 6 0x188c09181cd03ae35840918f1d1286232c16e41d78c4610c41f4877130ba0bd20e6c6231726157c5b340cb8196319c10481d7039a152406580d906fa07fc31c88eb10321ddc2de8c2c83ff07fc0e64209839a032c2a4863911ce49dc1be88e083af07342a480cb041216740eb8c31183a17d42694209819607340ff8239162a165461841ff8a924cb478e41d79e3617d463041cd819618845508a972b92250c46587af0c71032e022829f1a6e0a7c0e681d70b3a032c0ff85f91a7107fe2a48857041207fc66240cb853e0cfc2fd8bd5039a1524065835d8c62087219fc1cd0c460a7c19f823883af075c0e6429f853e0734ba3830b06ba185c93d88e70c7237542de8544853f0a7c0e6435db0e6073656081cd15990a462fc8af0839b2bbc31195c91286251442d88a5041e11b419940cb923e0a4423880cb06ba0734694435d8196274406c433f88622862148c0cb023e0d7418595930f52370a128c3e71ac5082612885fc826b17e41f4985d1f09030609a8208815b54642a284850a6a1d2cc0e833f085a0a4405680c13071185e2fa8dce87830f0424c46118f522fa2302d86f2e4917f64dd8ac68bef4f84ab582028b974c3c7c8807904251716b0182748b3f1c949a9457fa80a103c30980ff0afd165630f930b0bea1e1ca54981e8ad3580c2aa4567ac062e522afc4310ee115560658275171e09d44e88b808a7f114c4d0450388721fba274c7a90ed9137621b95b484bb00c412e436f8c220dba26dd54b13f10fb61f783ec894318942cf43c19cf60f0223ec625256511e600287d888df09d4281412386ae048a07ac0f5105110e63e787e0880b12d42b343c188420f021d6c1f1112d0e8626e89b083ff188c0ff437fa58235220cdd27b03d259fc0cd889286fb1efc61742d98e720b621bdccd7018a33621aec5f70a7d0d1eba5820e862f30fc78e8238859311bc57540fb81f615540538160856710cc3aa42a7af9e3b04442429f823e5e7a148c5f108090a362a18bec851749ec0f4820f04461e82129c34b2c9903860b280e0847715246e7419b931e0b2209cc139133e3eaa09cc13925c6467209cc28b1e2246d2097c1f3118d0116022835702460cb405d835702460114318812f02725e1495584db13b5059e00090cb0b324512097c045002e0d5c09186312f0a04e49558eaf008a18c40974139808a07142ce412f9006191c2e240bb84ea0114222835702460b2c31885fd0ff202ec2ce9785038a3abc0d240bb86ae048c196804481331144136890e80fb09bc4874045808a01f404c827512fa02ec7c288e911e224b445281392f9e2d3c23c8b42817709d406587ed170a25d45a48ba10c46275a04cc07d0196257203ed88f013201f41ab8123065e1bb48b384391d5e3ac411580450c62172c30888e30ad202ec0978f8102be0564146937722664434200825306963cbc153931306fe165205dc167017624d4465895b12f504be757829105120a3c8999121221a0c6c1a340bb97820eb41d080bb06f90266c47807d095e050c1ab8123060e02640ac815509da1364802904b22ce598c8a84099b11e01f42aa84af09f601141ab81231f0208ec2ba88e3090a16f48a1803308fa22a49b78099025e054c18e819b22424ea48a840999f0200cc25784fb08fa22cc41388a926de0cbc2aa81432096058402c80fb12b2026414f835d22ce5c0426b8e5722a20c7c9ad9174853f10040e8913303ba435211dd88f1f0201f41ab81230aaa45742578eaf1d6208ac0a183070476054c18e8317064a4014890917500ba1abc1598399034a099443988251d6a23dc886828506f644ca11dcf81065e15548ae84af028613ec825816101f60acc14f835d22ce5c04270900b221a395c8a1917511f208ec8b7435d865e3abc1468289051e44cc890910d04da0d7214fc4a122ce5c0426b900b221a454414f9174894338448a191a7099644348a8803113c90df636b8b368567116c31082b2856f15549aa425d80ba0a04b6e825c84d3196c32e860481df18ec3a0407d84d201f4471857506ae048c183837d087212bc242914309420cf413e8267056e448488682af056203ba250c1c502990df62de837c80fb18c403e8268874330643428c1284d30cf43188801139e165c27d83570246172c13484a10742114427444a18c321cc41d94269895e09f42cb830704d212848908eeb22a113a613387850b5e277a268c1c501b10e8631883a106fa457426884e709ba13a48a8916722863e0435380330ce5140e2fd85f716090e1eaa49842868f0c541a3437d8c6215842a2915c851b0a34148910d1f0205649bb42ad8f2a24ba14ccdcf03022ffa124c2490a0507162cb846e80fb35043fe404586ae048c318988f00fa04c433a86170d6215d427d8357024601f418b831d064a04d40998131311e0df42cb845503de0c1c31885c9095e1214758914322ea448435781c505ae4aa471a8045221907161ab833d04fa0adc88696ff055e0ab41c390051f0244cc846803903be249a0c9d0f12406076c85b407db11e1ac4471807d06fa187c1ab812303260cb42af419384ea0496c47863109b65b6a03ec617311e0df42cb835702460c1c03e827d0872273c2578575090a450c15b910d05320ac4157912101df459c7c08e5d10d614ca03ec3570246115403e8212815b14d49aa854480fb)) (q (ReplayFast.packedGroup 6 0x21cc050882505824c8caaa98d30a36143c7f99535265e3e444cc40cb8d5201741309417060e1d1c89640a19d0e3a244169321019643ec01880a111ca44ac16b851d0ac6593c34c8df50e56162400786f508f5032ec5091a726463fcc16b84fb028a00b471140a19d0e3a24018823f11ca3fcc16b815d1236013428f86c0813b443c1cb865b0d8a633c86f8001218e0f444cc9362803b3dbc87d803104fa443c16086b5003a448c04e9039019602849c2409da1f63dbc0eb809d224d075e00b81170d6a00c474284b927524e1471b94d9116e22e40a1814b2642230c7f9804d017e07ac895868726da090416b82c505c20d049e1888309f61d3c2a540cb899a0514893952b1fe502861608f6f21f6443c00e91230d2609f425784b9224e54ac04e81d71fe640e4992851d132a0cc4050912c813b055c26f932503ad007635a805f006209f425a80cb20720074a8f88a911664a4c9b7882704c250cc9ce8eb5013a0c1c1cc8597028601a4bbe949b218d007613e80cb20721ad473884b50d1a017c018881f10be22a475a809d1c92090424080df05ae06147f9801d20f5032e25a868d00be00c4065848126e213ec0ff881f10be3ad404e949f1c9209040a18ff305ae0614c2d907b0092436a0ffc6b51ce1032e35a8e74803b012425a85b5003a13ec863951f019601a445441d7a1f644ac343821f2a563fccb71823f10be075c89786930dca4fa435c912d00021bc43af89c083af54ac7f9823f10c6242c34396552532162c27d86b7305244b43ea8716839b349cabc8c58838f3bfc3d68292832f4a9c9604015802e00520c3c18718761e0462041878f06262a09ac0171961049600b8d9c8247048c65c87831919048e3c0878719210436511845e81af005c11740cb85021012062c0171bb5030600b8e668177005c576401f8c4a007a045c627295d011639c8ddc802f0114337801701162f82056c3370ad5022e056863112f2022a056c62106be02b400b86d1139502b631080bb015a17ec31a88e911e22134452962f019502b605680bb002e03041f4896f17fd030600b8afd0dd62c3a05dd887002e11bc4e540ad802e622c4e54017818a030400b80ad0176043406b85f904a235c2086c0c50182005c05680bb06f5035e2198668818302b42e280c1002e02b405d8706819f1f3c13c40c1802e02b405d8acc802f033c05683e904ea022c31880d7002e03043ff810d08da228c4658981015a11b445188cb011609d41f480d7002e18c406087ff021a033c63189b318d1043607b861322660cbcb1b40c1815a09d4b01801781ae02b4086846d1146232c0608017024651b42de8545101636ba091c9ef15ed005e056846d1146232c330801681e704cc0794017802e0a443c540c1821a035c056827503da022c31887cf032e03040568275019e18c43d7821c818311543179329100213dcaf1821b0a320302086d88901b1035e06780ad01160434310846d1146232c98580d708d6318206bc621015a0fa421892cb0e66043405d8275011618c409187ff024a11540988213280a184c899816b082620fc06b81d2824b048c056862108da228c465930b019e31c409a8c6a824715a4086c0ad0c4211b445188cb261618e411d8ae8819f02b41f4843108ba226c93b86230fea1e8c96587330116603c08b94eb035202ec3188801137a44ccbf283fc818b2544056c0ad018a5e1c5d340c5815a03145ca40cbaf9e032c22f40ad815a050ca89835d015a050c09240cb88622cf2056c0ad008a032cbc38b70819727bc5ca40ad8ad229fa045c0ad0196022c0e3846d113a2134b178bd5019609d4056808b038e18c43a3810d0c42033cb0187ff22ea2f0c1dc827103fd033e067810d819609d4056808b038e187c0c3810d2c06501421783e9316a153c13880f71a41043606580ad0116071c560874b039a18e2065cb57015b048c310808b038e0434056855f17fd02b604581c70c42032c09181cd2616075c0a1827503de18d431c85d10bf215246ee846d0f9e113cc43889d19fa02b414184531b09075e2af8dce839b073447840cb8246022c0e380cb021a075c21e410d8bf65512065c747024609d404581c70c62032cb01926f0ffe45d439c8ddd19fa17e42be84d3122a14d408641d7928a0736452846c8247022c0e3862108621dc45c9410d877215fa065c6210116071c218877115dd022e091808b039a032c0868316839b032c310808b08620fa41be92ca81972c74045c08b0196073411c862303ae08242de843108da0fa445192cb11962ee431c85431a6d082611c843107d22f0c96541d78a6e08e20e6c2450c4607fc11c40cb96ae022e3ae808b0246032c0eb85fb0399075e38a85fb171e2e4c9a285430b7a2df2065c1230bf6032c0e6c7f113563582065c8ef16ce2e3442997628117022c06581cd17fe10f45fd8943119618e42de828c839b5f0458340cb88b626ac5ff408b83ae188c09181cd04120a7c2de80cb0862022c41140cb9ac2352478e85432659022e065855501fe25940c88177032e188c0f481230c6210c423683e90ee23c8444d985d29d64b2cc078d851b3e292c0d781ab0e7a1cec090830d1126212431c8345012a022c26185351966204c2c984650cb2095c67e8a05046e20048da429f9baa157c6ae4209824614dc0d9893d2ead07fe218890883af) (q (ReplayFast.packedGroup 6 0x7bc198832d000a0be417d82ef05ee1a8402991a9277617e4b5b864b04b617142928161025604b4381911304221d1c1a684932a92132c48e87fb0f721b2c1d84175866203c4080860b0aae09cc00282fb05de0bdca5b93530a5e570c02991a90bd217c428d846f0b8a05840968703233e444c1088175071616d2237c0f10c16155c13982fb020214bc28d83310bea11bc2da45f98b7616fc24945f5865a0cc407885570c16040413982fb0a5e146c59893530a4a52dc3fd92c528120584b3b86528bbb25cc7d0453f8ff6146a1e9d8cf07a61512295c00f261e15140aa942d0a7e0852139c0f10aae09cc1a1c60b020214ac28d859f0ff509ce078855702020cc419683430c5a14942e28161025604b42ee84890ada09cc20087b68bbb03c41988343166217462ab8101066218b42e28161296217241088525065a1fec962858b0b8e07243d8824e8b93040410b87fb0e4a16722e2c1550b7b52b410a434386860cc4292434386622cc407885c50686093e1988401049e3e0c3fd940925890d0e2e280f10aae182c08095a506620cb42e492d90ff616f4598844d258a52dc2ce83050ee6162ca0484210a9e05841a185bf1cc22e3c1ea87a328262be431395f08b9303c42ab81012b8616f6078872505fe17142de83310ff62cc4127824b08064dfca04834b1c85171607885570c160404198832d04b617142ef851b25b214bc2f382f305fe38245988139008e138c76a45c5865a03c408085570c161fec9628725281252dcb3b81608b7b03c42ab860b02021c8c9a9852f0d3a146c2dad2c50ff51676207976483bf196c8d486990b1a077c4cc973930f63e0c737912911f6449a2cac60d0e41153604e854d194107fe0d081fe8b27100c07885930ca217042df81a1092a10ac4cc4593880603c4a96848d092219444cc85bb085515162a28a1d12c63c12121d13d0486441a2c4d0cf1ef20764842457fa19a0764841457d8ea61d348ab456b8ad6442434490fc8ad71a34345913e849b0934a294569888a5954b27952d26465bb2239c6ed218e44a462181b108e513a63dc84e90001158e8f491fb0a0240820a2c1452645157e86393fb0ca507ae45e81b118b904561fa8401022a07ac1c6c401071906b62ff81ac8ab71a742db455587e622422a8c7391a4d153e22681010b3e0584453809e8a9b327c60a8bbd1906189c3f4454b9eee454c25f91388a93155c08094b102c2229c2724545943a151425f84b11f7915167d884b9242d150e38194f68a6f113438d88ae815b02b416a42cf884e0b3a04fd5bf091e4a5c04f451b8bba545a272c60b25b2570c2f195c0807b00f4af74337866e302214fcb23053e5b4c63784a18b76509c6394337ac3212840789603066d101e2038bff09bf10d4269d2732ba91286b0c8b0e88fb11f4aea4485ac061fea203cdcf2c3208bc00f8d60866f37745ff823f045e358407885570c2605dc7958b990b1a62a437e92a4845f08ac07841f79ac206146024135802a038c0e6840703ee0cb43ff8337045608ec062832f0c0e08bc13a813507e21102203c4070e8e038c235c7ff22e9101e23585c8866f0e84396855b249e14e419b43db99c636841ad8d48839b0f6c09281cd019d0f6e0928453285a045cb1280cf1b36189494584070ee107361d58d72819f55e40678d310b820734abc8b5707ea34cc2428d24875b19248a841cd819e55e42dd8d30819f55e45ab80cf2af2073425096251a360f844e48bd4819f073425096250aea55e40ca80cf1a3634e41ed8d16819f0654307862d0f9e580cc0c80cf25ce24e41d644a1aaf234ca0e6c13f094255e45ab95790416073469c9603284e2f52250c4fb01e21594abc84a109be346c229942709a5137eabc8d3889a7257c5ea44cdaf5603c216ed42705b90a0e3d187332fc90436228862918f211a41338ccb08620fa4236810d29d6226c18c81a924ee4efcbf2427984f2038c14144c981c61cb43ff83a122dd121636b807688fb237423e425387f2094a240c65b2fbd03be98880ee83bf44ac7bc81df210911ee14093a688e30fd411740d781ae02ea237c3830805119627280470925116e3e798672f4205ca1e7c7cf08925adc229862d03de18341a5866d0cca1bdc37c87b530ce5e842f981730ae60f3c487801b07f209da03ec4510f6601f221ec1f5300d0dbe2ab836e882710d4b954017802e30f2202c017301107de00b81f681c7005c07140f1802e03c21f3c01709910ee600b85508743005cb88437b802e2d2a1afc01719910d7600b854c8683005c6e3433f802e303a19bc0171b690c5e00b8da2861b005c6de42f5802e2e5a170c0171bc90b7600b8d088583005c62a429f802e31d2149c01716d90a4600b8d66851b005c5864283802e2ae213cc0171a2109d600b8cfa84e3005c6814257802e2f8a128c0171805091600b854a847f005c6ec423b802e2ff211cc01717b508be00b8b90843b005c6d6421b802e2b72104c01719d107fe201898d03d7261483d41d78c9213ba099c1330ad905162e0954881bf3e0406ec1d92119032e0658bb701be2efa065c0db01ba31ea050d07b1dc2162c897409d9cde502c7b791290982448c26191271cde3a1c7448653014240e403c8397013a196c98782c10b4e014c1d040a18ca6443c7b791290982448c26191271cde3a1c74480cb10da) (ReplayFast.packedGroup 6 0x36da03dce5500f619444c2980a80f71114bc6933903a501560f7802f00a65694198832d0b5e1ee40df84530dd20ef41e1942d06b211e40aa870300aa01ec2e084ef049a068203dcbb90dda151202fc50107fd00be196874700a60cc416b8143227a3a8401780a1225a017c8ab815f02ae15647bd9045319e01648a584b501d2446caf7807b077e0f1499e847927ca040202fd12d1d420cc419682d70286039c7bd84bf01d2446ca4695ef00f60efc1e2933d229611e49f2805f02035a2488340e980660b5c02e828501365a24410910725f20be417d8fff093a45a2073c14302b205540378fff208a00e428080b901d220ac417936f115a53848b0918f267a0402050c02f00a60cb43a3913d05ae050c0509157025a05640aa88891ffe411488d80390a0202e4074882b105e4dbc45694e122c2463c073412d865a1d1c1988053005e02848ab8ea31d4244f47bd8403080252841d783b522360e8c178805d220e11ec7ff40a18e8e0282017c053065a1d1c89e817505ae4344096802f225904b60a181db03ba421c7bd815f02b205548ab8fff208a00e428080b901d220ac417936f115a53848b082ab231e040688d80e7a29612c49d4402f865a1d1c01780a18c9245d2017c32d0e8e43448ba832d0e8e455c029913d06620b5c0a184010ff6100c226859f06ae00bc2dd85bf0dda458425e80a10b6e0c0417d8fff220e090c97691ae8143455c25e8383064e441c8b4803f0afa0ee2017c357227a0b5c01783830f2e0c9c88382430b8e45a443384af11625d72017c44d1d463a8416b91710b6e1a2418082f305f63ffc9ea8e09220e000488d802f0cc6452c7bd806989b25352029c1752b4a0cc407380690b82138c02981a10806077a029c06909c6170409680532b4a0cb409c80a1272a5fe478a802102025a0a050c0a100d2138c073817507ea266209cc0a1088a01a427185bf0b82039c096805302ea56941988139133257141fb84e88273111419693952ff200840b68141071e0be40b040a1888a01a427084e309961704257812d00a65694198832d08020e64050838100a24e541c297f9004205040b08101060212542db865b0ff609dc17740a1866204e415480690b820cb4029812d09c610040508161114e61d434e839909c2132c25781ff27561e649fa82ee83ff01a42e0832d00a604b42718331080202840b088a7027261d43a3891d0d3a4eec3b983d709c2132c3fd9361076252dcb3b86cb0f461f2209cc0690b820cc420080a1088a04b409482fb2a92570c2db87fb25b1028608080f905f261d4094406981ce04b40298175066204e40ac8155008e502476a81ff0c1216ec2c680690802100c09482fb264614bcc33853e80d31bb42c68047016601cca048069088a571405083f7130e157c8949125096e310a050c3f508e6324a034c6ed008e02cc03991a90ca2000c12791272252449488780a1218e12dc034885e849f1bb411e41ff8272011ca048159025a123c96287fb09c904e60968053065a04e413985490a9e1fea09cc0e702ea0cc4304858d0b16160c09c932303fe1004094840283ff60d40efc651133104e62c5858d025a16ec30480e700a605d4ad28331065a4b143fd864b0272100415640e7825a014c0ba95a506620cb4a5680e703fe093c376864505fa16ec0e8842b059e162c99184910252100c32881de85fb09cc0808161114e3984adf94b683ff56940738331295a04b40298175065a17042df84e103a210ac0ff82cf820228040b041ffaa9261d424a81290cb607fc20197391f05093e19894ad025a014cad2832d049e1524139c48f2a9624c2127c0e7295a18242dd858b0c96074409cc24f05f604e2127c13905f2570c99141398dda04a4201865102721532094c445025104b6029833102ba155c2ac8649025a093c2dd842b0ad226f2127c5570c921564198849b137904b631e85590aae59543218649264605740af805302ea5694198832d025a1234247849b0792196c0078277116a07fa096d52d2646160c09682ff0d32164c1c98173872a0d2c200412d9c5e0ab416789f70805014e316805302ba055c2ab8559285a085410c93230836167422984db291e16ec4d040ed8d0e4e32029c12d01da07bc198824f0802114c201844506965d2427c862d042e5284029856d00a20e540239625073209cc719948902e612bc26584e10c8a0bbe125915129b24482127c12d00a618b40ba95a506620cb4076824f05fa056407c81530efa50b410a82732bde1064aa584e11f060452127c0ed025a014c31681752b4a0cc4127815504e60bbc322860d069a167410b80e72d4226f21a6cef5264e0e1c4de42ef84e618b40f7864b0ff61f3c29b84f90be60bbc17986992d9e0c9c24a85bf070e004c02885730ca21dbc4cc821100490bbe22687cf0c5a07bc2ce85b7042e16a40b942738c5a07bc304858b0b06192c3fd844d0a05093e31685bd02c103b61988011004203b40958543295a0582073c58d01cd04b6196874702020cc431685c502c252c4292805302ea56942e487fb042211349628725060a162c21080e7025a171c2e898cf03921ec4200838d131a261484f909d2136428484b8907211d04b6ad280530c5a52c42e487fb258a162c0808725089a0c1421083310b8a0584095852502ea0cb4244856d04b6093c08a40538c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x56941048ceb1b3e07341fa87bd08ba227449683db01fa3682104c1252b4a367cb0184572bb226a48ba916717721b641978c9a823f047c09240fd84ae609c1ab828507ce0c5cb6680fd04be0822142c43704ae117444d9827050a5694b58822b19ca5aec6c9428581b20a142dd8c50850b09dc6cc425787ae11c41fa83f3082e20c4596822f06962c6453d975914622d4a10dc45d2ed210cc665411f823e097c27d85bb04ae0d5c10d95a517da25c4078425784be047c12b8bed0b76050c27d80f1284e0fd40538da884af5694b588cca8437332cc448ce6823f13ec08f8d73033359b4078411f8436097c13b889b04ae5da413b889b1096047c5588ac92eaa2aa407d8177033227fc5f6411f823e564c139c7a904e5095e10d825f04ee226c12b8abd25aa330cbb4975517da3454641819901f5095e10d825f04ee226c4258285051638bcbaa976104ae2fb423481ed255631e2145c39915622b24195824d15510a1610d827711365da213bd2772c0a09ce2dd80d88437030410d425f84be575409285bb1b35096e2d185c6849b0fcc126832d01ad09366b98e2f255607b45f6825b083a226c32786fd088a04bc22897410596093407884d5005209b464b424d9ae638bc95581ed17da096c20e889b24f6193c37e827d28e2272412697a1065a1bb456d8da5016a210a126c2731ae60b2c71789d504ee09346d54277913a38bc95581ed17da193c37e85f10bc2111416582770b76369a13bc84d283e008c2dd80cd1b264ebc18242739b5216ec6d2425b9ae638bc95581ed17da193c37e82cb13aa0b0458c83f113923144bd08c570b76093414f42579a2a322c1958cca848710d40fa845f113a21345f697611b210876be08ce6821b17dc20192de81d310dc22e889b24ee4a1c314927b041e53ac44e892d109a609cbce86072ce64a6c6b4941f0d061dd401a861b051606bc0d580b90f4e1bc440e4017802e0a34149818905e9005e00b80e904ad021e1218023043a03c41fa8461113649ecbf3808725aa2fb407883f508c2226c93d97e72cfe045c185844f0f9e349413e81b11ae60cac96a8bed03da096c08640878a820fd423088a110321b5441c889b24ee49ec96a8bed035609cc0478087137218a4b3f87f5250e1cd43d2898f0f2109ce2a093c08487050c96a8bed01e20fd4230889b24f651c406c92770a82008c2ae8da1142616ec314967f2fce1fd4943844f0b02090c6cc425b8c5215040a182d708661c2cbe786f324fe1d5c44e81170e664bc47b082c31181093e62b802318990936627824d049e096c33f889b113a49ec49694711dd22fbc6ca95a519ce08ac38492a51a95096e581822f2b4a2d8c9578b40849f03649dc8b7c849b093406c841316f909360bd824d005e2d02126c17b086e0fd4b94802f19cd090e08c811d03561cdc39a87a508ee44da11dc5bb091d08e6abc80ab047d084e3079407040a5c94036821883a7074c6b04211818a038c05d40c9819210b20ffc3ef1ac107de15f86ec83d706cc0da8c4683bf07ac45e8d7883bb197cc6441d38f061e1c6f341958c1a038a0bac6af294905b6c138a92827335840bf81f6803b007489241358c8616a2098c79d0342253c56890a2825b47948f784b51f41040613e838881d3060414840e78e3e174a055c0e7015605ec055812d005e0b741bd40ab802a00bc07480e301562f3c11583a1027102ae08085cd01ce1c240988437005e03a409a833501560b62080c0e70e1210dc080413181ce005401780e901c60d7c3848131047208ac09cc72d0ffe1014490413181d200bc1af817b01cd04b607380f9002a065408ac17b0475040623895b281f70fe46a140e981d203e6017827481d3039c0bd82d7047611540988213132213242f181350c2608ac07f82b701f64f1a073c0e30189029e3cd8890814348148fc8507203d027687a8fd503b242f203dd3cb00f648343a9920680f74f2c03d8751240901ee3a793ca80eb27a45c9405380a62ffa02fc723090e4f7a02cc059202a12e41ae402f865a00bc07184050e8e11aa029c43508b200f644e884d2f56373a017c331013a1bb402f803d065a05d4029802f06fa01d42df80a100f5027602f803d065a0cc40ba8053005e0df403a807b013a2ee42df80a1978651c493d889b2ea9027605086dd22a644e42a5850102b23fea03dc0a106fa32cc1fa8461113649eca388bc30b7616fc5dc873908ea321203ac05f00a60d0a02fc32d066205d4029802f02be05742ab85590dda2ee44aa948d0142017c45a809505f63dc47a185091ef1017e65986d700ab19248b3403d865a0cc40ba802f007a057c0ab8559285a2ee4376845308020fd404e403d8c5a0cb4198817500a6050c01e8215042e054c0aa845301ce100412d83f505f63fcc89191271ede443c02f90fa807b0cb4017803d0b5a2f0c256818a807b18b4196802f066205d4029803d17721bb41e9852b2c4a10041fa85c2807b015419681ef066256940ba80530b8201d4277815902aa029c0738219285a0bcc17d8419083e114c01e83d9022901d62e0832d03de0cc4ad2817509da01d410c942d02c2106420d841f08a603e417c803d0802395408a407589da16fc2e0832d066256940ba815300ea0844c4180e705e60bec17f807b08061004b5b87c50bbd039e0178053065a4d4c12a80a18aa2) (ReplayFast.packedGroup 6 0x30a42aa8bce818b03143e7844901c60cbcbfa870b08660d5c1cc80f903d218a408a819f1782193c15986d9044e568c0d2889b113a110c161927704464bc439a980111265ffcb1a82330ec6141427e88790bae05a4407419f9226246493b88a52baa0acc5e241158e1610cc08a830d2d72246208ac5bf002903e611c8bae81c70d2c2288239060e00bc0a18bcf184610d407140c58696114411c8307005e050c8c980c518562f3c071c45f1136271c44840c5afea300200ac01501f2038c062823f0bfe624a00ac01501c600bc11f8271022a08ac128411581c6031411f802f002a5ac408a814304f2067c5e74271847e0054071802f02860e8413896b1064e09e4b8693f8864f038c193833f2fea0d02193d70d31250c360fc82e1841e1d6a138c0e305c2008c186425185c209c40bd8250862f083c577431384be0002181c02506790bf65fc982718010bd630184dc813712bc04d42f3895e1b7a178c4af26e10bbe25793a4848b12bc1224087898e021a175c6db010d0ba626080868127024c043408d811a021a044c089010d0b7e29d808685bb151c04342d9897e021a167c4bd010d02160428086858312ec04342bf8972021a15bc4b7010d0aae25a8086855312cc043429f8962021a14ac4c3010d0a4e21183c081af0f3c06b405989720162148c2cb07950a3601782de82eb018c0ba428b857a4022142c02f087506560ca83b0819f1a4c23240ab819e02aa141c19530cd0036300800c846b087c11a42758e4a10e2139c3f107d20f84644424f8c1e501c0218922833f05ec13a4141914e05040cf424d866a00bc19d42479eee454c0a49040848723f42f940918122021a099d803026639647f2412d810e194420180b50259086e2f685e90b6216cc1ea40b38026006c059420f8dae021a104d62326190506010801b028107e629c8086839b58646ef41ad880e22aa0cdc5072ea10666a47855b0921035e07180d6832b065430680d68303021c393914282ff05fc0c08cd0829f1ea457541338292051c7a2412d825a58447ce84b923c5001e0b28037000d025604a8086824b158c80d84ff2039047e2778545010d04161f481b103c103f6b48977081e709ac05b40a7a6264b4a043cd9f01e6021c05380fd02662fb421a845f113a213444d927704e64b143b9894081fb03f421b8da081fb021c079827d01fa04141898bec820b03cc22f889b24ee368405381ef1c5e03f43038247020a0364abe904d1ae634949558b7d2a8a3522082c1250b7606b46cc40a781fa2b640538bed010e49bc07e92c701e5029e07981e7086a117c44d889d24f649dc111884d189e18a41858105041e083494381190e6a029c6cc95230c020c0c671984703f2352406a8165049a0e940cd40a781fa09dc0924087814e082405381cd01e603c4b5283f1011e226c450927b24ee21dc0438c4d0c520c2cb3697a7041a58d49438d231ae6045c0d487a30e664b4c12c86d90529021e07980a7024a03f407896a51142206441c808f04fa02d430781cd010e1504127814f089e033437689650db2568c2b785091f61029e0e680f31c5e03f40928ad71536008c3148ae10c1a047c0cc8adb07e65d5436c8d730f365e9c053889b113e086c08b8bed24f649dc40b844f041a58d494380f103521e8c39983ed11b62b2409783b2839b03f456c80f301fa04940e6820984862fb20e6c27d06760f9419e40f3993608240798bed2de2226c44e9277109a0734139c0fd024a2b6467195232c2636642e682730fe9097e3d480d8848f36840bd8ce2839b2fb40e696f1113a24b44268da1283e5e74b39929b019a05dc37e8773312a0dfa0e6cbed2de2226c93b889d109a073407e844d0e4a575406c825f001e091c19593bd189e3494b1988f31ae5097e09293ab0c921c942268bed0b76366404f8601309214b20e6c435020a18a4b78889b24f649dc107820d2c6a4a1c08b81a90f461cccbf281cc820b18a43b88d2481e70824079926f04be0414671425f989e04ce07e87610249041608297cf113649dc93d862906162df46c7820f041a58d49438d25050635ca082c0fd15b103ce07e8ad91b4204941428d73051620c412f93dd292a04cc079810516fa35243388e651b310a2e1428d73266a226c93b927b189e18a4518820f041a58d49438d250507045c0d48282850b4cd444d9277086e03f4abe80d9050a313c7908b7c850b049412f85bb06ce2df46cc8e651a91097e93780fd067108261048d9100463682104c0fd04be08245f6824315b108260928d7304121fdc1d58d2484130824627425f841203f4078961901b2097cb128a9a84bf0494104824317da113c3bf8c4e841303f40cc8d730412086c3cd825787ea03c210dcabd010e348a104c32b0c52114423482670412086c44d927b24ee325c106963508424a7a104c0fd07ae0fac3798cca839b0f8c6b940fd81fa00bc67140fdaf9e226c93b95d501fa04946cd85bb16fa4ed46cc40fd96fa2fb407e81cd024a569467141cd824a5804b0182090b760fd497380cd02ee5f3c44f884703c206a40e6421d85d20bac01882c7203220320e6cd9f2f9e226c93b83f5024a183c0e68c4f1b223664b36879b2f4e58d4943870b2bc235cc69281170f461ccc6a488db0751082609295a51b3e0734104821d183d082621987bd1b3503f63fd8bed024a)) (q (ReplayFast.packedGroup 6 0x16ec0068461113a213465697ab17810a2e89382bb22a509a6c67812684a344e416c82508473183c1d4423787ea0032117d619001907fe218972882f733e40bd8dd6839f4a246994115a4a63f7492e82bf311a4902006cb93046e00340ff8b94801b00bc0789603067600340e7862924e61fd2006c02f168a08bc11c8433039e07a431484670f52117c44d889d24f6088c426967f2fce0184583800d022908e62b380f0845f08bc5c94237805e2d12117c02f168a07fe0bd81ff045e2c1a0ffd2af16cd045608a8014839f009c58e41cdab1e53747c892d2837f318460b813f1835067e0cf81ad835a0a7c15f8fb8835b3f0c16c921a833f3f3c1709136807b00f49198fcb0556487a0c6c28b061105c692382d91fa1055e16782e91f8d049e7c0914302270aac8a840f79fb648fc1559228819303242f940aba20261f401f8fae807b00f490c82bf1f6900f616c8268804f005408985bb007a03c407b80ab1b6e00bc01393b51a09044e00a803d01e2044c2e080f7024e0fd44e48db0824f03dc01e80f1015600bcbfa818c8227044c05580150c5a055c94184530c65044e01e80f7015600540178db7022605c422986e9261e50b40aa812701ca33f2089c03d01ee07d400a862d005e054ca7b928308a6044a095d61919f1049e7fb8ff9057e3d0a01ec0ab002a04ac5c985bb01ee049c21f803d08bd04ae09581718f7202ac231412b835a005431692d90aae03dc055802f2c4a114c0cf942d17260f1c0aa8153025615b40df85c10912073497f87fb0bde1f8cb5b817103fe10f20dfcb93285a172c2e3848b25fe047c27a82b128c20aec77382e703fe00720d6c2390499067e1a681be824f02ac0cf40f7802a18b40f7812701ee182c2ab8e2f035a0d74309822b01fe580cc678c530b0a0d04c5484f5108106fe31684530dd2085c2e381bf06dd06b60558bfe81ef049c0558bff06ba00540e7869b0c1e00bc3fd80f72c5a113c973960102b203ac0b583772f920d0a07bd62501ee171a089d6e11342044a0cdc3f107c22eea093c0150b82156405585bf066e1a6c3fd895f08a606b4262412585823dd2031c56303360492004c433058a1ce4ab7889b113a49dc440892525e21fccae4829b06221acc2ea80630442098c206886d10de1d8c41b8127001202e41a486e705ca08dc37f887a815702ac11c824d002a1d1c1af8367053a10cc162862d04fa0fd41d5956f2522226c93b88810fe60a6c18886b3022e018c13194f7250621cc22988bb0a7a127c2df85ad23ea083c15d923a853b02ac00a802f07ea0eac66e962508a633e4a168625053a4a421b3c35f015600540178b4507562ddcb1284530fb61434a16434186ba0054a02861304560d0410c435f8e7202aa1aec01529ee270c0a985ce86b31ee43088000869b18b4229942d042e06fc4344171802a18b40f784530dd250b40b882168687171c2b7858f023e56242db434182aa314c08f433f841e459a19dc43509d50bb61288f7482ff100c3768fa2802f0bb4b678017067602444a7802f067e05fcbbb813886770bb419d833f83f204e20bfc17f179d0cee79480171ee904de917987b21dd005e00b8649026e3ca47c04137891a197432d865f091e003c00883c9002e068498684f9026e0b041d641378c7a190c2bf8e991d2e04da0bec17d1fa10cd68a1915d053e4542198d14322ce0b3c8ae430986120cc489c829f228d0cc616782b722690cb604881e2864f005405d4309a28a44dc154915285c30aac91b41a38596114495581a281d303c493793ab12d62c745ca8b070f7603a430387c3126d0b4e4f4915685670d2c3c282670eb25fdc0549503250109fe16e8a7e83071e240c1881284f319247ea4271a44248d41558fcc84a3454c1749136846708cc12842699f820a7c7e542519ee23ddc1548f7283171dac0c54233846644e4155914684670b041749134844f087c35781750de221b443a8779232907ee315932883cf003c24941cf802a183c316815d02ae4df20cfc02f19f90636a138d0a82fb3f142838f4882d32b444a7879d211103e6215986f039d038616e82e0814f00bc00a823901f2029c21a81e7060e050c0b4845f022a226c44e860124f6088c42681fb30d25f9c070967e82d308e40538b1c822b10d422f889b24ee58d45c687a90b762e3a053c02f002a08e407c826908921f3c1a597cf1136227493d9277109a5eac08a97e72cfe58d494381a9022e1e8c399818d014e0b4c16a85ed06e60c2208acc61284e16ec63140e784fe039a07ccb4501c710d422f889b113a2134bd58c2324f651c467b85bb19f102b6062832f002a00bc6db80e31a262f3c21a80ac81c703146db801504720cbc21980ad18ee304422f889b113a21345d3927b28e25eac6f585bb1bcd02b61a5823904d202b45e4833717662c3c1f8862929d6038c2d240ad815a09a41a58b3716460fcc94886290c362e7ca7580e381c64b2a056c3f508c2272444d927b24ee09a41a580ad18de0734bf39635250e038e0d487a30e6606340be893e815b09a41a597a10e321284bf3963503521e8c0c680ac818b050c0178307065e08e406280e301f25fd460840f988921f3c219834b04720cbcbfa8bc9066e2ecc15983f30c52226c93b9635250e1e8c399896929d6045c0d4807d014e109c2f8864f0dfa1bec0ca40e39902) (q (ReplayFast.packedGroup 6 0x226c93b92870d5649ecbf381af035607a411197a7113a4bc416281d502421cec1a28235110a6004066820302ee04f4341887f102200b4424403380465ac4003822f001a009c01792e72c020334075823706d2015c02a8d0b18e6358421986290b4a5e9c01994eb25961e943d38cbb03560cbc69f82a702421cec11a40558046580497380eb06d25ac411b89e1000e08bc0068027005e01546128cd3086218a4b3685a50f3653ac9658cdf0f46331c0d4873311b5015602a80232d62001c1178d5c80ab008cb0092e701d60da4b58823702ee0334003822f004e00bc01980550012305a02ac007045e08dcab7889f108e226c93b800d020a015419781ce80ab09342018c9504da02da019c27d0462100c3804023804e08bc003802318c500260178007045e009c612814304fa0cbc63980091865008e030801500aa00cca15815902a6057406684470472183cb45822b001a07b4003822f004e00bc0a185c7046e02046858cf118fa008c4a086d91a1a1dcc3e78579138a3c1c701912906c2047a040c24d02ee10cc22e889d113e4bc442381e103ca06a40d581b1013232ec6c5826d29a202041c084d7116902660d48433060e015c1ab809b04da534404c808107020e1473993d509ae132c2b582c306320b94bff857d04ba445a04dc40103be282481c870b043901861978007045e00bc11b8061015a342a030c0550066001c1178dd50866117444d832f002a08e4003879b0e1e0fe40794033800e08bc6ae80a100c2003400a80550c1e001c0178143030a0fa4236889d113e4bc444588d7108e07840f281af006617dc2e384030ab2449c87d80310462026c410850b0e0a4be49d3840b1e065ffa019c32f04fa0034030818507d211b444f884703c206bc0d581e5113a235c44592f1114202842198007045e050c2e387870a161c141b880330d1a102c112809b10424be440482f109e2034cbff80bd0e16048469f40a180c20034003822f005e342c66983e9014231f419780ad8f36331a050c78712810186003822f1bbe00346b2846d113e211c44e92f1113649dc93d83e9005e34042198a5900aa050c9578de125ce580cb009819019a36ec0bb81630e1659fcbf3928903ca018410e40558142003411b8007045e0152050c22f000e372a02ac9c917f5014e2c888b4807317fc220401782e6100a003c0150b76001c00b815d007250ac006823700a500e600a85bb000e08dc0068053002a001c00b82370aae36dc324815d02be14d42dd85bf005e20f4973872d0f3a074c01c86551fbe28b4174925e807322348b54017846e00340038015002e00e411585bb00a500e600a8039002e18ac30584850c9500e600380150b7616fc00681a1027200e483d8a050572028201cc40320f500ae07f8fab24060afc14a91f7289e482a00bc237000e00542dd85bf005e01540158db70e5a1f5400b82b9007252e420080c50499005e00a85bf005e00acac48017010b0bb40568f71059e3dda015c055002e021401580d1002a18ac307884e81a300542df8007001a5804bd98177140a35841768431109202b614a82508057021402a802b002a001c05682bb0b7616fc00680d107fa0a0c23f8299014103461fc81a102720282056c7d50802100c056824c8057005c0158007005e0954066833b08b22274426892d03862f3c9a88c10810b00ac00b815904a900ae0038db6802f001c6db80150b7e16ec24696cf002e54eca968357107a196c33c848f0056552c79483c9000e0034017814102aa44040b08095010a0764120885f2642240409b8363205603449234137826e03447f685ad2051034610f82e3179e03440bc880482c33ca47ba4155802a16fc0068155052a0adc0b085ad1e86141c2c441619e8e141c7df4155802a16fc006815502f9050600a85bf0143420484182951ead005e00a85bf0b7620f4246869d2a5a54ec79483c9000e00346b080170142420c14a93e28143005ca96908080ab001c00a85bb0b7e00340a083c91e5254b4b67954b1b6e02840b08fa11eb20b0402a4161852a3d142838fa4828300542df8141224e448c167829f2252463c8924141802a16fc0a040b382c202cc16c82cf1f4505868f28fa105d247e20a0cf6f0282449a059cf9d052a479a02ac5ad23dd001e00a85bf000e093411b8055057602cc15882a5057a083c00e944505163dbc0a0c2d9224503fe7d591ed05b2480a059c0150c9244ca02ac0ff002a16fc2dd800700aa02cc041820f1c5e18ac006825102aa4e54a1181410ae2515c9a44141804e05040b04155a2a615fc15f85ad228d03fe00a85bf0b76001c02a80b30106083c0138251107a08ac07f86130e6220fcb4140b3802a192419f4055802a16fc10782372252001c12682b9002a16fc1078f76807300540ac80b3049d001e00a85bf065e1bb402a82eb001a025418385bb005e050c1f88279007205fc2308f77113e05540ac80b326ee5f0c42390411ff6440c84181e3043e001a0bfc22b0c2605fc41f948a8073003402a83f1002a16fc19786ed05d6025418385bb028611847bb88a1113e05540ac8f2910ee211c8208ffb22720a5c0f281e30072087c2c34279802a057c13c4055802a16fc19786ed041e015400a85bf041e00542df832f0dda454c00a85bf065e16ec0fc829b195a3294b0196fd19690a6e11b8015065e) (ReplayFast.packedGroup 6 0x112cad640e581ca0304ad2832b016a3adc2e0981881cb0a1407580e50656030407385c10af203cc07e872e81e703042e0844b0c1e07b408f81d70c7a56bcaf18851040d039e06095a501ce171c09686491de5039606080eb2b4a031c1fe8917050a112c31585bb0b7e25242bc832b025a1bb432480e503821f940d385b881d7030407580f30b8203f6b1197ac81ef1ea44e990e681e7030407585c10b7e4c1c00d981881d70304ad280c707fa245c14280e701e626a407540f38182039cad283fd122e1aec075c55d0165039e060844b0af2351c0cc40e58182183c0728649040a15bc05940e5818256bc7799622818f031cb1681ed018e1f3c22580e50346163cbd640e5ac02031a071c0e30a8235840ff8c6681c736e49dc8c58817700cc05d8ae281a749b406040d1911e27c470c40c78656031a066c5c1018103262dd80c0818f1fec4de40c181820c9a062c143012250ea05fd2dd052502f60da81b31896190462440bb83f200cc57740b783e607c401440ada81e039a055ca950c362a1a006c6ed001a4b8204fc047013d029e46982f28143509c5e7409b91fe33b406d8bf081332a940728a86803f007c5cd8b69032e2c2200fc13f003e2dc2043c577010d022630485c10b1a160c2c598348103032412140678c1652da02ad41b05dd00fe376800d0dc900ce16e82df1b6d0036152800c804f005489b400d8d2a0034019910105761a4c34786910dc6196c13e805523f6487492691d1007e545442f9293004e12a41cb906325b60202013c00d00661a3c02a86930dc60af40134055a5b60152022d1e523de0af402240558d2a0034019910105761a4c34886e30cb619e413e805509520e5ca9280ab00ce0224040905920ca38ec8194089a38247549f58098810305d47e491fd1cee4fac928406790da4c84120808123fe47048fe905921ca1bc4187806727d64802040c36522b1015634a800d05761a4c34886e304fa01544369321057a022202ac2bb001a1a4c371827d057a015404d808080ab01547c9409b81423eec918805d1cee1abc1318271283a0e6404d90ec814301ac4769433275a0e6413896ef0b5e3d8c15590ea813716bcb7740998f86475a044d101015600f4a8a8081a3ca47bc022c2ab1f4100ce4ab82a50dc6001c2b086490cb60aec37180070ac2157430586950d261a3c348827d00660e5c040809b01323ee47e18fab1f1a3e6c01f951510be4a4c476955f01123da2019c2bb0dc6001c2b086950d261a4413e80450066026e0508fde806700cc04cc113107500ce7dc8fc31f563e347aa8f9b007e54540198098808b1a4432d82bb0dc6001c2b0988d0b764c34022868f0fce157434a94551222001c1c9971930c65fe41949448808b011404d82a52241026e371827a81130c1cb7240458dc609ec0224081818e02fc29840458cb61b8c040839728aa050c2b0868f0d221f9c110855d09f60aec34a86930cf209f4044809b12ae03dc7d58fdd1f723e347e186f1007e545442f88672526270445880452abd026e15e8fde8113020c04480f70136028691582ab2485026e02e8679013647b48d2921b2a2a217c94993ad286648b41cc86ee8137017411082ab248247dc8d886af0de2545442f88672526201c4588261008b120c3bd804481031b8ca2a868f0d220aec34a86930cf209f44ab808081333eac7ee8fdf1f723e340ba803f1c81020604c809b1fba3f7c7ed8fb901023e3204dc08922f245d48b78227221902667aa905d20be41b415587c320c24fac8374081807e089a030c42b26d500ce42f92930065015e035899a804f009c90e4055a39a0aac8e74033aabe0c1c9e6402f8b4e1292013d22f05563f1a00acf7505564512006c6e3001a00546db82df000e2bba00ac00d0d261b8c32d800715de005401384a91ee202445c940278d26005437182bd00473dc415f9134802b1b8c14f82d90d1e1a4c29a800d09f61a54348865b0cf2008c00a82bd1f0d008e16c823f09521294a0595250b76373c15d80231ac21e1c7d483ef1725008e141986313be37746c287811f523e641cd8f66802b00fc13e82bb057a3e7c01e83652a2a35844338283116237743c08482801b001c37181f905ba2b8c37182dd017600343ea85350d261a3c40a860b109d003637182dd04221b8c0fc82dd1c5e14d4349868f0d22196c003800d102a0a84809852d0be213dc57892c505061a94085986f01fa2b34020930d15d21e1c01e400d8d1e1a44573860d0e420a0c3528ab315962a2c1f598892ade036444e85bb109a1334572400987d61174761889b0b9a5b02003c009045e001c6ea4009805e009c1178007001208dc0118c63045e001c0048bfb001a08bc0038009005e0cec22c889b24ee4a1c39996350f4649ecbf381a92f4e045cb368015114221dcb338d81039e36cc969832f014e09640e3402382f62fea00ac02f00122f3c013800d01c60052004c00d005e001c095823700465ac4003822f1aba00240198007045e4abc6eb400980465ac4003822f1aba001c013822f002a008cb588609005e0154004810d182d01560f48461113a222c44d927724f600bc00a80232d6200cc9f38609001a18a42d297e7250e088c0d581af0d56015402b92a50de21c340308893068a1cfa030c40b058e0b6c1b6818306d5015e003822f1bd5015631485a508c2)))) (q (q (ReplayFast.packedGroup 6 0xadc7e8405d80ba0a5415f923880bb491c160922e806f038c07e952d0b1a147c28780370139016e4ee916e806f01440b7892330ad00b60168145006e27747ed82e913ba496a01bc145005a055c0b8402d82c600dc08d805b281644ec0cb91db04420174016827d011a08b44da953b012e628406490b9205a12947c8933129ba563c35190f320ce073c8b683a702ca02e40e3402da816476c74d98cf27d643cc8b683a7056a21b44389321108a06f42cb81030b420324a3194572a7642e481691b321be00b433c865b04824c341ab883e837b4fac8b6940b23b6633c87982b510e6209474d818d248e079c998858d20ce42e40a4959e832f44ec0bcd88d2632003c064984482c744ec2cd8179001e4c3432d80c90919046e7918efd0d26046a0a3d2951dc1016e01b8fb31fa21a4c35d805b1d7a124202dc6bb0d26386c74d988d2632502c1cb800f1f2e3d4c24981970a1e145c7e38f4b028e5924a2780b91fae09f49fb403780b63ecc0b185ad006e54b42c480f0806f058c064953b1f161a042d68f650b5645b42d081031c361b3474d94571e96502c01b8f97045a0ad4436932104820d5c3e08fd9284a08220b1c1e70b1607fc7ec405b83f6016c0038091062d016e14a8e9b01e206341028597019216ac2d6953b22da43bc880987d2816016c340828f23a20e9c15a886d10e24c84422824128c606f41ab90b302c63cc2102ce9b01e206340f3858b249a07fe9f58e5a83cf4c3c252865b03cd063607180fd0a1e063404e85a1261e129400d982e83f70a5490e89dd245107ce24b80b504fa0af415182af057242548589099213e07cc35a9409008e4dac1c990bb314a41cc1b2941d10e622ec02b8113187206cc5b341f985520adc8549409285242d43e3909c83e707cc15b82cf214d07ce856829f215507c60039428821f03bc0f6894b28d6515c08741d983b2593a0f1d22d248a0aac7f041e1a47a0a547e141df8806243c200418d81de03f42c1809c828b1aec01f4083810648f490d82e91f85020e04182a905823ee204ec9670be5020e7ea82ab244d011606392fa807b020c4d2829501390056003818d319e00540c6936b0176523c4ee811f0d1e4b8401f86ed04e2260c3ee803d023e0aec3e18044802b001c0c698cf13ba063405d801512c202d415e8308802b45147ba8015058244dc8a981452d9e162cac4803f0d7a4404064915905ae1a8c88a868b13420e649c641d98022583a0ebcac70cee2b0a0c6c0070176075c4ee90cb03b225840c641d9802a3dd489b952d2102076407841d7800e4fac4ee81d701b2166ca6a988d0f5200920ebc0bb13ba0324b6781d700e6128c01f82ec83af0324b6785a1017603fc4ee9319261a260c6fa8e9305da5f6c13a407983de044c10b807926621154a55953483ab001c2ae41d3825a1fea0e7d1db20ce0c3c92c40b1808e01cc26780b0838f2024436826483870c0c3fd41c1850e59a2061c10b0222030c0bd416b8d2605aa0d8c0c503e64b220d7c2dd196506ae00394c08183001c19e406780ce03020d3c5950181068e97e80c083331f9c0604089811203020cbc1fb0181064642e80c08307093c060417f84ee03020bed2ff018105ee80980c0826b04d40604179847603020bac213018105160a280c082e75774060416b8bf203020b0c51b0181017e02f80c082bf075c060415d875603020acc3e5018105563fb80c082a720ec06041438efa03020a0c77f018104f634d80c0826f15b4060412d92be0302095c5df0181048ec5e80c0824350b40604113a9ee0302086d4070181042610c80c0820b4f7c06041038c56030207fc63f018103f631e80c081e716fc06040ef8c120302075c62d0181039e2a980c081cb192c06040e38c860302069c60f0181031e30680c0818b182c060407f968a2d9c9578b9480c7030430586b701dd009601280631f9a0b3c7e9406385d20b649244025a44a3edc14a922080270304307844b040a0304012801308960b2c031845112fe278a031c0250656004c225800b03da5144333955d26250096195844b03da109420f802480630f740694013a4de0304ad280e7107e0cac005826d01d60fec038807f0036004c1f280f11e621704096803100c5004e060844b0c1e081406080130b7620fa009c0c10026278a012c4030596009421687fb0ca23bc2009c32b0016112c0f68013003615c40c8816b018a030431586c70d9216e2062d4511c5e068a03dc7fb01d1013ead680c0806302447b7400b8182112c307800b040e569493780f101e6039406383e505ae0c1c48b83fd009e018c7b780910b82139c19582f90061018e06081d101b20ff448b864913a643a2027c0c12b4a031c1fe89170896183c0058207020649bc07882050c9203942dd85bf0f3a20fc0628ad12425002e19580e50016039c3fd84ab01820f9406395a50656002c37685bf03a2036407583fb01e60394225804f021203c489380e30f7203da027c2cb060a424435c80e9204e03da005c0c1018e0cac07583fb01e6112c307804f0b82002c059404f8182031c19580eb07f603cc072844b05960b5c1838031000a46a417d82f90a5a625c031883f3036013c6db802900f60c8c4bf40318f3a3e0c09191991f5248248e480311c2e14ca079c0c12b4a112c307832b016a1704204820481d709cc1ef40e78182) (q (ReplayFast.packedGroup 6 0x2cc8d18df305ee46a429785f12de9014e13e80c100161f440288007049a22d417b865f23460b2c3368667018a03cc06c8053091246a4afa834f032a5c3c2f88a03034a11e438887b903a20c8403d813301ed014e05988b4803f100c9f2400b8016039c08089dd003e014c0d7400b8016015600f810100a6004200fc27d0dda002e13e800b0802100c1a580e702020934060845100b601540d5801f0bde05f4180817a80ab040406285f10c9e1bf46fd852f05f237fa00fc27d049a11441a581ab0a4a0342005c10104fa016412680c100b6002c2928def04fa3e0c06892ab2351002e02c827d049a030402d8055000e040402980cd01ce047c05180f307220364955800b0ca2055c098808f003d016e22880e7063e0c74137826d123a03d438e82d500b6121c08380a302f600a42f788c480ab0fcc02c83990202014c13e8f9f00d63e7c13e824d063e0c1c0328f8f0d6a01541324059820209f4388824d018204147b7827d02020c7c02c900b1f0501660298101063e04ac13e80e701e60c9400384fb05f202cc17d805f03be04cc29292d70d462bbc2ee89b5029e01643a99068825709f47cf91bf05020a248c8955323e1041613e80c1000e1c44073810100a604147cf91ef23ea04ac5c9808f15dd04ae3a8874f23e247cc17d88f923220a048df410584fa001c38880e7020201ac0828b93025647f453f814b02921b64811905b240e5c04a258228825709f406080cd01ce04ac5c9827d0e222ddc36c91f92d961eac900412b8e22519c5bb8b8d08c21a7c44e8b95109a0a34baf8b0680d7030412680e709f63e847d386ad00ca0bbc45c88c3048a1d3c7d281991f55019603580651f1e0c747a84105800e023c13e80c10e22033457489c924de2a32080c10103b102fe1e893d3082202fa080c27d000e02d427184ed020a0404020919b018202cc11e410184fa001c05a84e3020205f40b0827d0202001c05a84e302fa17bc2969305014613b400281051d6e060c06089292f861c7417f823d072609bc1aa9312820b09f40808007016a138c0518401080604ac08240a38be2028c0bd412b85960d2c22880072552070c0954101800e039c05a40b1800e02d2029c0b109ae02c426c8101016203cc02940d181a2397c43282811da5077e06282d50e3a629a082c27d01810406058827d0996001c059833c8097039c025810481670bec17c81048097012c06140b1800e04040a280b1281609f47f181df27d6633c1e887110166277432b41dfb19e09f4200940b27d6077a080c145281609f49f598cf000e040420081df83be09320f0c1ab0805077e22881de83b309f412640b184fa513c13e80b1000a54ea058d40b04fa22d400380b0839f073c19d825708c2227442693891b61073e0038ae32fea2ada0e3d6f1257e5d7a0dec00d000106be7c09167058245420d3c007026d066639287fa832f03ac5154085807e1aec0934023804605140424109a4a2277493240518cbe5fea01bc0d303da001c01b8051009e252c1018e8d021101e6c67807882eb05d40218a57314a044a0b8c3b3002505b60038a9c82c703247944157834e2624962413fae52061a092c13f153d04460b68a8e804f001c088401180220492011c023004d050e9229257057e3f8209cd7c115d504de07880bb2c3203cc06c412984fe2e4a008c011057e0a548a34125a28a04948a9411b9f720a54913410da2ba459c15b91508143001c06c862517262e548ae9167086e1d449654099a84600da04bc0eb1df5025600380d88127011c4824067826e050c0334051809a0144086408d800202242cc9125228a451c1cf82951ee6011c057807107a207ac5bb4089a192433415b90ca805704e416e894e802f171c002c0070192033400b80050002053c04880930f522cca002c005019a001c05a80c928d24fac1194017819a001c05a80051ee2025c7bb82cf05da27747c04005819a00144ee8007016a005c07880bb1eea1bb4048831722a5005e00380cd002e00ac18b8091012627ec5c9402b802e001406686ed13ba00ac04981af22a500ae00b8007019a2aac04a8a7e802f001c06686ed016a3ddc00280ff000e033471789dd016a0c5c2c1858d0362122c08780c9019a37ec7ba8017056e3d3c9988f72802f160c07785f313b25422008cf77056e3dca002c58d0b06162c0668007016a032407780d9000a03f4008808901e24c8c01584030802005cb588129082a044408d809d03b200b47b58f4305c60282044c00512ce03f475789a6805702244de401181fa160c2c580ef271e06643f5964f082a0044b07809c800b001c06680050806194405a802a800b033400380b5000a1004388802a800b023424580970b1a162c1a58099072a57d48d38005049a628495585f12675026600380cd016a103c04c80cb819607840ab82bf1fa9032e925923705823f3a04cc0c9019a4af49f58f91121d023604b80c9000e16342c580cd016a03c4991808d0806100400b88e30252111c088811b01323d340b180ca813303c408d8111016a2b8c04c816384963f547e792bd02af0adc0f0409981323d3208dc09501222abc5718ab514be2a1a046c0cd000e02d4044808c812f0334376408d8ca200aa011c023053e0b647b9405b890e0412016c02d00b63de415f9154805b00b48a4405d80b600b402e8fbf1f8e) (ReplayFast.packedGroup 6 0xd2c3e7807d25564e2c0568194804b019c0438069028a61c43628024810f06f402c4067800a07bc24585830a46019a042c0f30005020e3e783cc80f30fe4159405d88a20172039c5970a79017e2f5805e80e3039c4d1406b92ce04d2032c0c50c75017e2ed821a80bb099c22389df07f20d2c097976b0395015600381d680a7001c088402f8aca07a4b7892d5086a180444d889d24fe2364a37927b0bae213408e8119250e0834baf8735036e03542794005800e040c2688007005e040c06c97c100be019402a8053005e001430e96351286251442d88a5041a5d540d4805d04ce2cc2032c007005e040c06c80eb2f820cca02fc02f00aa5c74003802f02065b0c06c405d820602fa029c0070206045c017979f01b100be003810301b203acaea819d12890016002802f00a600bc0758b1c80a703ac5d780070206509c06c402f800e040c06c83d7000a03fc07592912f8203a419d4005820600142e38007005e014c07f80fd00ba120408188870f6a0c4a02ec0070206036493781372ada260c3da881a80a7001c07f802f000a040c07597d72aca4b9c1fe84030fca6064b119383262250dcbf29824805f00bc075810303a20ebc1da85e70bca014c1fc81e080a70014017805301fe176408180eb08560f5c9e3804f129610bc02e807f17250176003879d02060364075813f22f1014ebd987e4805f03fc02995e3000e17642f180e70a52138c270800502060364075801921aa017401781b302ee56540df80bd07f2061c8bc405d87ae040c050405381fa001c09b80ff22b9001602980ff019a001202ac0070206097a029c00701d6040c0e883bd0625013600383388093001cbb740478ea619ec05382448087001c5409427151d00f61ce84028077034c0b8401f834205a200dc0070bde17c42f4945730b601343a2401981ce007a008c0f30069003e1fa84611142227c45f8847102e024416e820f03ca021c3e6400b800e5594af18697089e07b400180c70f9e03242d685a90d7e1bd439585110a32067c52b8200800700448b38003007900160078a610009000e007800514c20044007800700060014005804302760602005c00b21a90046a888004801f000c002800f01e203140b980690669003e00380050006435419a833100e64fb4a3b800ba266076c8464003800e001405a82b9000a011c05780710852002c00790d50036000c2cb80c9019e4a5c00c801103e64774b34920a8023001486a82b703f2480c0e091d88007006c0028047015e01c4c5284290022002c00790d5000650242e380d90aea00ec0c981b5009242bc15b81f28093076c8fb921300a6472a01dc129216e00ec92a401baa5a002c06281731e7900668fb923d0f8e490a008c005055e02d2007c27d0169002e002804701fa10a4049800b02c6546c008400b800a502471789571dee3abc28780e301fa269c12d809c800b4354002800701fa038c00786670cb6006c04c891b005e080c0788b93001601248b393e9028a003435e805513d228ac53f8b0701d2006202ad0c123c2490493293ef1fb90126002801b013200bc01ec20f1725006e00d808522cd006e00280551f01003e00280e3000e38bc01f803d01060124017916700aa38942ae84a5261a0324091801b001e5fe4289892280ab0ba40a94049867e2e4a01ec005007e026401780f1035e3abc0c6402f81be4352002c0050d9a032c01780551f9e0b3c7dc86cd019601242e385ab1fc24c34a12803c80ab0ba414a922327d6495c3e08ebb24a9012606484a4805f001436680cb1c5e1b1402482e9052a488c78f9257005e265a024c6cd01961b147178fcf1c4a3f841678fb9005e00f63e08fde805f196c333858b2c461e642e3848d018e068c28a9534800b435401e8fcf1faa00bc35e86bb0d7201247cd81ad1f86050c1e48599074e001413e8056805f00f401781a71f9d00be01e8fd500aa3f3c01781ad285e513415d82ac805f03140174055807a3f5486a80f1007e012633386bd0d761ae40058f9b1f86050c1d3859900ad00f686a803d24960174a1790b7134a03c40bc9237001a495c46f86670d7a01549f791d8807b00f4024805d828a067a024c04900b7001c094402f805e0392024d0d5285e037201ec2d902360124078952d0079012616c811b0196435402492bd1e7a477401e93312b1e53748359261022a0c3c36181cd0c29012679680cb1c5e040c06485ab0b42515ca9d92610a4640bc8da940b00ba477434382e30cc500de0249879021500d601a8175019227743fd86bf004500d671781750206034c09e8037006a01e4041403582ea021200ccf0916890046003805b1c5e171c02c858d0b06004402380af0032017c08680ff021e00d202fce8f1d2e0adc74940358b8e016c02c8e2f01b200440308047015e006402f8089002e09f42c6858b0b065dc401a81f1011900d6c5280af00e203643d192dd006a04a40d98baf18ce0fd421a820f0f9500d68a29115210240fc7fc915702ca00d405c830f094d017e2e380ef0b0602ec248915d1d26197407f957280b7171c7178059000e03f44ee8eaf134e157202cc30913ba060202bd4332836015a029c147286501460c2818915f1007e029827d0016014412680c106360c5402c801f088a5bd432788f500b5007e13e801e80b709f49e883bb04da100202cc65f018a))) (q (ReplayFast.packedGroup 6 0x8600e8005160d007600c80f3000a00745ff80c9001e2fe200ec01901e6024421983f52f8a212200cc3b70129005e2198b952e5602540798ddd001e03246e8401581220792002c017000a001e0798094800b005c00280e701e207d400a8793019a073a002c005002a07d4003809b034e3fe2003c017000a005407980070102013406082b9014a0b44054807d00521c441a89758800f02543138117068d001600b801503ea082c013808700d213ec06280e701e6033401e8095017a1f1404580070912138c27084cb0a4e012400280b7003202cc01080cb0d9e1dac2b9800102ce017c3e0804722d5001e00a81f5004e031400b80e7007a1f1410580f3017a0254066808700d2001c02080450042062c0654007804e033401b80f3012a0314073803d010e01340608007281e0074984893b00025f94039401d8182013408f806305760a94b808499072600749e98916800f009c07380c1009a03cc04a80870186001c032802300e20aec1528637003a1c441a9964c8047164449d930925a6071200bc01503ea005c0ea8023010e147c0ad89dd04d2000a011c017002a082c4ee803113ba0754287802300063abc019806b00c100ce00198cf035d008e0ea850f13ba031401f866700063abc1ba809c802f023400a81f50416005c01980c90116019c0b5899d019e02840404017804602ec2968016811b00540fa808d0126009c00bc09b002d024e062803d0a3a1484018c09319fa2e4c02a809107ea00c47f94093841e000c8b398cf2a22049a046c01513ba00cc064940f0116083c05a806722b21bb400680010f860a2a045c01519fa373c02a81c680cf083c05a91528067137c04a40178066005c802403183e23d0a00bc9dd1ff1005600a80f1086a0fd404693b508ba36c405c889a802b005c07980cd012a189c0188b93002a2e32018c01701e6104c04a401780ce277400b80950192022c9da83f51b9e02d4107828b0061022e4ee805b1726083c8a986ed28aa0cac16940178b2e005c21a972b01160cac5ab4067a75610d4b7884d31136024c93d81fd0109012e0d480d0805f1e8c03397e50805006e1268039018100560178014800b001400d400f801e0052003c007009500de003803681a30cb400a4061800e0182065c005036100ae003802a8187001c061409d800a027204dc09b002900ce0198014817f038400a40bd800e03e205dc0070c0902e6003817e816b0b7400a40b3848e0052048c091002902be00289a6815b001422d408b81160052055c0070de5029e003971e8147001cb9240a1800e5b5a04cc0072ef9024e003814c811f19ac00a408da96a0052044c00730b5021e003986e81033d3c00a407da306005203dc30b002901be00380052dcd01b6003833280d3001c9d8405f800a1da202ec007015d015606d801480a7150400a4045800e042a021c0050be500f600280e480770014036806f042900e60f68038806b001401a4031802a001c04880b5003f3e044ee8f74802b014c00a801f006100560038053002900e69558012802b1f5400a8ae88063001c00a8af4803f001c00f80f107ea2bbc17a8ae2802b15d401c816d000e007c0788139000e005400f80f12cda2b4a00ac03b003e03c401e83f5002a1dcc0218045000e0fd457786290f3657c43d18031157610c44db92ca80630fd41fc804d01f605dc0c7885903520f441358030808b001c577879b154d010e01e8043000e0014228803d003e03c401d801500aa113c2bc87cf03da034c1fa8aef15c6099c02e832b218a118455a80451136228438586f3192e20641868a05057210840af805f0101015600383f5155e0154234879c802b001c01d801f01e200f41fa80150ff62abc02a84691221005600f9565138a03cc00a4055800e2bbc3cd80548077001c00f80f1007a2bbc13e96a51282226c3b9803a808707b406082cb0896004c71781a48077001c1fa80c1049a5eb44d6800701a6007c14884512f4e325c08b826d0182226401d4039807200f6003801f00fa03c201cc00700722ad40ac81910022053c3dc8007003e04dc4db8747021100e600f80f107ea10cc01c80072522004406c4039800e007c57197f5151900d69988f91042900460038010803f001c029803915d2001c00f80f3007a00d403e401f800e2bac029801f007a0b242298097025a06a423e804280a7001c01c80c92c322baa01cc00714fd007e0038a7f000e00e455a926f003e014c21b80c90f7a2baa029c00701922bac54294271525007e0038039156a49bc00f8a8515ea4ed4549401f800e00e455a926f003e2bbc0298a6f150221543c0869f02ee250453c80fb14e5007e003801e80a7001c1fa8039156a49bc029800711a100e60038aef14fe2bc41fa89fd299e00e4546889d15d25ac4496835b159900f60038a7f000e05b4314806915de083c03d80d901920fd4b36879b010e2ad4219959b2f4e1f2c9658ae915a62b040d481170f461ccc9da86f311b65f9401e8a8c810f001c03d80d9019249bc574807da76a2a3203dc00700d22bbc107807b14e20fd403b407b800e57544a197bf14fd01a600380f315d60edc55a80cd00d229c409283f515461b4c4954069800e03cc57583b7156a1ea4aea988903725e7cbe0894514ee29e4199807b114a11a4142975526d202aa012c5c70f9e009404b40678892) (q (ReplayFast.packedGroup 5 0x2e4a008c007002200fc35e86a328aa003407886ed172602d44f4925123a6494c02682b12a221eac3fd82d70e4a44047e480ed00590046002800701e2031401e87fb1726083c0cb8011012a01dc3d480250e21004600681c90376001c5bb4005800e001458e4007800e032400b400b8f520252003c00b07ea001c0a880d103521fec001400f8ff600f2005c00b0892004c0078141002215ea007c00518ce00140078c608027004c5fc8013001e2ffa005c0050016004c00a8c6100322eb40d08bb31756014c028908113ba423200cc00b03da1f3c06392e72c026064c0d808902de252427c8042802b00540aa87e5303202640894015803a005c1fa96251265002e00580150036006400ec00703420fd4b0c80952c4a0ff483d89dd0056449a00dc005002a004c6308bb3001f003c003d619000d00663e7801500320074224800b0026008404f803b00ba028c5ff8009003607dc124402180160054048801313ba3dd405a8bfe803b024400980b1003a10040cd8f6e803b07bc229834b035500660f780150f9e03cc00e8453069600640d5401d80260d6200cc0f303de11243e780c708a6025c041801d0242029c05680d70e4a5b4200ac44f07ea118444f88472c32025402780f302ee005200bd6190129002e9d5800b06760fd4b0c801708bd004e0098018803f1f3c229808325560b34037401d80f2094a009c0f3002602d4048801f01620af4004801280371f744ee852c8027004c9da8dce802710d40648012803310d4009c7bd0129002e06995ff00790026107916713ba019a002c0050012002c3ea80132dfa006403f96b11719004e004800b19fa2e4c1bc8677012a03246e740058012002c0028bff179e1c24be796fd11422fe440c80cd017d00260028009160e0014004800b0faa0fd4b0c82fd01920252004c00b0416006407884372dfa2e34b55801316ce01b4004401980161f541fa96190cfa1fec00bc095113e211c079804b0109002e00b800518022e540058cff1bba49bcb36807b034e361c69c8edb0071005e005800500320254be0801680331f3c00c8021004600741fa84612cda18a44b4889b19ba045c93d92772fce1fd494381a90f461cccbf2801a803b1f3c01c80130e92009cb36801d1afd009eb368d848047006410586290046023c1fa8968804701ec1fa8461113602e400e8d30804300640028bff07ea118444d80b917f20076079800e8033001400bcb07041603c45a2828500ea01b4ac8400b85ae005c00c80f3003a00840f6800b01e22e4c02d84332f9e083c44d862908ce01ec05c864d24f649dc93f820d16ee2d5c39987f5022e06a4228802f0155) (ReplayFast.packedGroup 3 0x2001c0784001800a004400480e71c5e277400080950b8e00d40578059001a1ea44ab81e280030014003800901ce2e4c10780012c4a1c445bb815d0f562d5c0aa8b07086a1f2a000c0070012039c5c9820f0ff6000c8b398cf0dda003401f915104fa000435e87a90f56015c8904009818a003c00280110026002407980cd00164b143dc81dd0ece007c3cf4013800a0024079800b0f72114c00981d30279004e00480cd000e2d140038b0700aa001c21a845f113a1e345c6400b80160002008c1ef0009002e00480f30015002600380110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36134 : (runProg 6 (evenMask 217) (s36134,get4 s36134 0) p36134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h60 h63 h64 h76 h80 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z6943 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z4478,Z7710,(R Z718 u80 80)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z5170 u39 39) u103 103),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2336 45),Z5976,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z139,Z3536,(R (R Z7194 u16 16) u80 80),Z139⟩,⟨Z992,(R Z4744 u76 76),Z992,Z992⟩,⟨Z1736,(R Z5323 u120 120),Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,Z3794,(R (R Z7403 u16 16) u80 80),Z289⟩,⟨(R u88 Z1137 88),(R Z4908 u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1937,Z5488,Z1937,Z1937⟩,⟨Z2743,Z6560,Z2743,Z2743⟩⟩,⟨⟨Z472,Z4138,Z7492,Z472⟩,⟨Z1347,(R (R (R Z5021 u39 39) u76 76) u103 103),Z1347,Z1347⟩,⟨(R Z2162 u44 44),(R (R Z5681 u39 39) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2958 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z6987,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4573 u120 120),Z7746,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5213,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6020,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z167,Z3617,Z7244,Z167⟩,⟨(R u88 Z1020 88),(R Z4780 u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1800,(R Z5378 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z314,Z3860,(R (R (R Z7422 u16 16) u64 64) u80 80),Z314⟩,⟨(R u88 Z1182 88),(R Z4932 u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1966,Z5530,Z1966,Z1966⟩,⟨Z2778,(R Z6628 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z508 u76 76),Z4198,Z7525,(R Z508 u76 76)⟩,⟨Z1374,(R Z5045 u76 76),Z1374,Z1374⟩,⟨(R u108 Z2217 108),(R (R Z5766 u39 39) u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2998 u124 124),Z6831,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R (R Z7076 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z907,(R (R Z4627 u39 39) u103 103),(R Z7793 u64 64),Z907⟩,⟨(R u29 Z1509 29),Z5245,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2469,Z6096,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z226 65),Z3660,(R Z7289 u64 64),(R u65 Z226 65)⟩,⟨Z1039,(R (R Z4818 u39 39) u103 103),Z1039,Z1039⟩,⟨Z1834,Z5419,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3884,(R (R Z7451 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R Z4956 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2046,(R Z5577 u120 120),Z2046,Z2046⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6712 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z551,(R (R Z4283 u39 39) u103 103),Z7580,Z551⟩,⟨Z1401,(R (R Z5080 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u108 Z2279 108),Z5802,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u60 Z3054 60),Z6853,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R Z7144 u64 64),(R u1 Z99 1)⟩,⟨Z959,(R Z4660 u120 120),(R Z7842 u64 64),Z959⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R Z5285 u39 39) u103 103),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2509 113),Z6210,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z264,Z3735,Z7318,Z264⟩,⟨Z1113,Z4866,Z1113,Z1113⟩,⟨(R u108 Z1858 108),Z5449,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,Z6502,Z2664,Z2664⟩⟩,⟨⟨(R Z401 u80 80),(R Z4070 u76 76),(R (R Z7475 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1318,(R Z4979 u76 76),Z1318,Z1318⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z5628 u39 39) u103 103) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u49 Z2902 49),Z6770,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4391 u39 39) u103 103),(R Z7629 u64 64),(R (R Z588 u16 16) u44 44)⟩,⟨(R u32 Z1419 32),(R (R Z5119 u39 39) u103 103),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 Z2317 109),Z5841,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3198,(R Z6883 u64 64),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z6948,(R u1 Z12 1)⟩,⟨Z722,Z4489,Z7720,Z722⟩,⟨(R u29 Z1471 29),(R Z5179 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2356 109),Z5988,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z154,Z3559,(R (R Z7199 u16 16) u80 80),Z154⟩,⟨Z999,Z4755,Z999,Z999⟩,⟨Z1751,Z5340,Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3811,(R (R Z7408 u16 16) u80 80),Z293⟩,⟨Z1160,(R Z4914 u76 76),Z1160,Z1160⟩,⟨Z1943,Z5494,Z1943,Z1943⟩,⟨Z2749,Z6580,Z2749,Z2749⟩⟩,⟨⟨Z478,(R (R Z4158 u39 39) u103 103),Z7498,Z478⟩,⟨Z1351,(R (R Z5025 u76 76) u120 120),Z1351,Z1351⟩,⟨(R u108 Z2173 108),Z5688,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2964,Z6800,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3366,Z7001,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4591 u39 39) u103 103),(R Z7762 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5218 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6036,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z183,Z3632,Z7249,Z183⟩,⟨Z1024,Z4789,Z1024,Z1024⟩,⟨(R Z1814 u103 103),(R Z5386 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3868,(R (R Z7438 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1200,(R Z4939 u76 76),Z1200,Z1200⟩,⟨Z1971,Z5553,Z1971,Z1971⟩,⟨(R Z2782 u120 120),Z6664,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z512,(R (R Z4222 u39 39) u103 103),Z7534,Z512⟩,⟨(R Z1382 u31 31),Z5059,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u108 Z2222 108),(R Z5775 u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6836,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R (R Z7080 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z923,(R (R Z4632 u39 39) u103 103),Z7806,Z923⟩,⟨(R u93 Z1533 93),Z5251,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2478 108),Z6126,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R (R Z7298 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1065,Z4828,Z1065,Z1065⟩,⟨Z1845,Z5426,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,(R Z3959 u120 120),(R (R Z7456 u16 16) u80 80),Z360⟩,⟨Z1278,(R Z4960 u76 76),Z1278,Z1278⟩,⟨Z2050,(R (R Z5609 u39 39) u103 103),Z2050,Z2050⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6725,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z557,Z4318,Z7585,Z557⟩,⟨Z1406,(R Z5084 u120 120),Z1406,Z1406⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R Z5812 u120 120),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6859,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3496,Z7161,(R u1 Z103 1)⟩,⟨Z968,Z4687,Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5290 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6228,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,Z3759,(R Z7352 u64 64),Z270⟩,⟨(R Z1118 u24 24),(R (R Z4876 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1862 108),Z5468,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2677 u120 120),Z6516,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4086 u76 76),(R (R Z7479 u16 16) u80 80),(R u1 Z426 1)⟩,⟨Z1327,(R Z4984 u76 76),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z6778 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4414,Z7692,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u32 Z1425 32),Z5132,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u109 Z2322 109),(R Z5853 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3206,Z6903,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z6954,(R u65 Z20 65)⟩,⟨Z767,Z4506,(R Z7729 u64 64),Z767⟩,⟨(R u93 Z1485 93),(R Z5188 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z5996,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z159,Z3575,Z7205,Z159⟩,⟨Z1009,(R Z4764 u120 120),Z1009,Z1009⟩,⟨Z1761,Z5350,Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z297,Z3823,(R (R Z7413 u16 16) u80 80),Z297⟩,⟨(R (R Z1170 u24 24) u31 31),(R Z4919 u76 76),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z1953,Z5501,Z1953,Z1953⟩,⟨Z2754,Z6596,Z2754,Z2754⟩⟩,⟨⟨Z492,Z4164,Z7513,Z492⟩,⟨Z1356,(R (R (R Z5031 u39 39) u76 76) u103 103),Z1356,Z1356⟩,⟨Z2180,(R (R Z5753 u39 39) u103 103),Z2180,Z2180⟩,⟨Z2979,Z6809,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R (R Z7053 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z894,Z4604,Z7772,Z894⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5228,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨Z2435,Z6058,Z2435,Z2435⟩⟩,⟨⟨Z190,Z3639,Z7266,Z190⟩,⟨(R u88 Z1028 88),Z4803,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1819,(R (R Z5392 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,Z3876,(R (R Z7442 u16 16) u80 80),Z334⟩,⟨(R u88 Z1239 88),(R (R (R Z4944 u39 39) u76 76) u103 103),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1975,(R (R Z5559 u39 39) u103 103),Z1975,Z1975⟩,⟨(R Z2786 u120 120),Z6676,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z518,(R Z4238 u120 120),(R Z7538 u64 64),Z518⟩,⟨Z1390,Z5068,Z1390,Z1390⟩,⟨Z2229,(R (R Z5789 u39 39) u103 103),Z2229,Z2229⟩,⟨Z3041,Z6842,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,Z7085,(R u65 Z70 65)⟩,⟨Z931,(R (R (R Z4636 u39 39) u103 103) u120 120),Z7813,Z931⟩,⟨(R u93 Z1590 93),Z5270,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6140,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z256,Z3691,(R (R Z7303 u16 16) u80 80),Z256⟩,⟨(R u93 Z1082 93),Z4836,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1849 108),Z5436,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2635,Z6426,Z2635,Z2635⟩⟩,⟨⟨Z380,(R (R Z4020 u39 39) u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),Z380⟩,⟨(R u93 Z1292 93),(R Z4967 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2056,(R (R Z5617 u39 39) u103 103),Z2056,Z2056⟩,⟨Z2846,Z6737,Z2846,Z2846⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4339 u39 39) u103 103),Z7607,(R Z561 u76 76)⟩,⟨Z1410,Z5097,Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6869,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,Z7180,(R u65 Z117 65)⟩,⟨Z982,(R Z4734 u76 76),Z982,Z982⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5296,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6256,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3764,(R Z7376 u64 64),Z281⟩,⟨(R u88 Z1124 88),(R (R Z4881 u39 39) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u45 Z1880 45),Z5475,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),(R Z6532 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4094 u76 76),(R (R Z7483 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1333,(R Z4989 u76 76),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R Z5648 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z6783 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4438 u39 39) u103 103),Z7699,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 Z1430 32),(R (R Z5157 u39 39) u103 103),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u109 Z2326 109),Z5956,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6933 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R Z6958 u64 64),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R (R Z4560 u39 39) u103 103),Z7738,(R Z774 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5204 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6008,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z163,Z3613,Z7221,Z163⟩,⟨(R u88 Z1016 88),Z4772,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1787 u39 39),(R Z5359 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,Z3832,(R (R Z7418 u16 16) u80 80),Z302⟩,⟨(R u88 Z1178 88),(R Z4927 u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1960,Z5516,Z1960,Z1960⟩,⟨Z2768,Z6616,Z2768,Z2768⟩⟩,⟨⟨Z504,(R Z4176 u120 120),Z7519,Z504⟩,⟨Z1360,(R (R Z5038 u76 76) u120 120),Z1360,Z1360⟩,⟨Z2209,(R (R Z5761 u39 39) u103 103),Z2209,Z2209⟩,⟨(R Z2993 u124 124),Z6815,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R (R Z7071 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z903,(R (R Z4623 u39 39) u103 103),Z7782,Z903⟩,⟨(R u29 Z1505 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6078,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,Z7278,(R u1 Z195 1)⟩,⟨(R u88 Z1032 88),Z4808,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1825,Z5401,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6362,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3880,(R (R Z7447 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R Z4950 u76 76),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z2042,(R (R Z5564 u39 39) u103 103),Z2042,Z2042⟩,⟨(R u63 Z2796 63),Z6696,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z531,Z4273,(R Z7560 u64 64),Z531⟩,⟨Z1394,Z5075,Z1394,Z1394⟩,⟨Z2241,(R (R Z5794 u39 39) u103 103),Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6847 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,Z7120,(R u1 Z89 1)⟩,⟨Z936,Z4649,Z7833,Z936⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R (R Z5277 u39 39) u103 103),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u24 24) u31 31) 32)⟩,⟨(R u49 Z2505 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z260,Z3710,Z7309,Z260⟩,⟨Z1101,(R (R Z4860 u39 39) u103 103),Z1101,Z1101⟩,⟨(R u108 Z1853 108),Z5441,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u60 Z2646 60),Z6444,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4052 u76 76),(R (R Z7465 u16 16) u80 80),(R u88 Z391 88)⟩,⟨Z1309,(R Z4972 u76 76),Z1309,Z1309⟩,⟨Z2074,Z5623,Z2074,Z2074⟩,⟨(R (R Z2865 u24 24) u64 64),Z6756,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z567,Z4370,(R Z7611 u64 64),Z567⟩,⟨(R u32 Z1414 32),Z5109,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u109 Z2313 109),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6875,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R (R Z7189 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z986,(R Z4739 u76 76),Z986,Z986⟩,⟨Z1730,Z5317,Z1730,Z1730⟩,⟨Z2522,Z6284,Z2522,Z2522⟩⟩,⟨⟨Z285,Z3771,(R (R Z7398 u16 16) u80 80),Z285⟩,⟨(R u88 Z1133 88),(R Z4904 u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1920 u103 103),(R (R Z5482 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),Z6546,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z460,(R (R Z4106 u76 76) u120 120),(R (R (R Z7487 u16 16) u64 64) u80 80),Z460⟩,⟨Z1342,(R Z4997 u76 76),Z1342,Z1342⟩,⟨(R Z2157 u44 44),Z5674,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2950 60),(R (R Z6788 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4446,Z7706,(R Z694 u16 16)⟩,⟨Z1441,(R (R Z5165 u39 39) u103 103),Z1441,Z1441⟩,⟨(R u45 Z2332 45),Z5968,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6938 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z6944 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z719 u80 80),(R (R Z4482 u39 39) u103 103),(R Z7711 u64 64),(R Z719 u80 80)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5173,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2337 45),Z5978,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z141,Z3538,(R (R Z7196 u16 16) u80 80),Z141⟩,⟨Z993,(R (R Z4747 u76 76) u120 120),Z993,Z993⟩,⟨Z1737,Z5330,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3799,(R (R Z7405 u16 16) u80 80),Z290⟩,⟨Z1140,(R Z4911 u76 76),Z1140,Z1140⟩,⟨Z1938,Z5489,Z1938,Z1938⟩,⟨Z2744,Z6564,Z2744,Z2744⟩⟩,⟨⟨Z473,Z4151,Z7495,Z473⟩,⟨Z1348,(R Z5022 u76 76),Z1348,Z1348⟩,⟨(R u108 Z2164 108),(R (R Z5682 u39 39) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z2959 60),Z6793,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,Z6988,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4574 u120 120),(R Z7747 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6024,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z174,Z3618,Z7245,Z174⟩,⟨(R u88 Z1021 88),Z4782,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1811,Z5380,Z1811,Z1811⟩,⟨Z2575,(R (R Z6336 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z317,Z3861,(R (R Z7434 u16 16) u80 80),Z317⟩,⟨(R u88 Z1183 88),(R (R Z4933 u76 76) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1967,Z5542,Z1967,Z1967⟩,⟨Z2779,Z6656,Z2779,Z2779⟩⟩,⟨⟨(R Z509 u76 76),Z4202,Z7529,(R Z509 u76 76)⟩,⟨Z1375,(R (R Z5047 u76 76) u120 120),Z1375,Z1375⟩,⟨(R u108 Z2218 108),Z5769,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2999,Z6833,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R (R Z7077 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4628 u39 39) u103 103),(R Z7795 u64 64),Z908⟩,⟨(R u29 Z1510 29),Z5248,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u108 Z2472 108),(R Z6100 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3665,(R (R Z7293 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1042,Z4819,Z1042,Z1042⟩,⟨Z1837,Z5421,Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z6406,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z3885,(R (R (R Z7452 u16 16) u64 64) u80 80),Z353⟩,⟨(R u29 Z1260 29),(R Z4957 u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2047,Z5579,Z2047,Z2047⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z554,Z4290,Z7582,Z554⟩,⟨Z1402,Z5081,Z1402,Z1402⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5803 u120 120),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u60 Z3056 60),(R Z6855 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,Z7147,(R u1 Z100 1)⟩,⟨Z960,Z4666,(R Z7845 u64 64),Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5286 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z265,Z3739,Z7323,Z265⟩,⟨Z1114,(R (R Z4868 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u108 Z1859 108),(R (R Z5465 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2670,Z6504,Z2670,Z2670⟩⟩,⟨⟨Z406,(R Z4074 u76 76),(R (R Z7476 u16 16) u80 80),Z406⟩,⟨Z1321,(R Z4981 u76 76),Z1321,Z1321⟩,⟨(R Z2082 u120 120),(R (R Z5630 u39 39) u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u49 Z2908 49),Z6771,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4398,Z7688,(R (R Z590 u16 16) u44 44)⟩,⟨(R u60 (R u32 Z1420 32) 60),Z5122,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨(R u109 Z2319 109),(R Z5843 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,(R (R Z6886 u16 16) u80 80),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3320,Z6949,(R u1 Z15 1)⟩,⟨Z724,Z4490,(R Z7722 u64 64),Z724⟩,⟨(R u29 Z1477 29),Z5181,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z5990,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z156,Z3564,(R (R Z7200 u16 16) u80 80),Z156⟩,⟨Z1003,Z4759,Z1003,Z1003⟩,⟨Z1756,Z5342,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z294,Z3813,(R (R Z7409 u16 16) u80 80),Z294⟩,⟨Z1161,(R Z4915 u76 76),Z1161,Z1161⟩,⟨Z1945,(R Z5495 u120 120),Z1945,Z1945⟩,⟨Z2750,Z6584,Z2750,Z2750⟩⟩,⟨⟨Z483,(R (R Z4159 u39 39) u103 103),Z7499,Z483⟩,⟨Z1353,(R Z5027 u76 76),Z1353,Z1353⟩,⟨(R u108 Z2176 108),(R Z5694 u120 120),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2965,Z6801,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z7010,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4592 u39 39) u103 103),(R Z7767 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5220,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z186,Z3633,Z7251,Z186⟩,⟨Z1025,(R (R Z4791 u39 39) u103 103),Z1025,Z1025⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z328,Z3873,(R (R Z7439 u16 16) u80 80),Z328⟩,⟨(R u88 Z1228 88),(R Z4940 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1972,Z5554,Z1972,Z1972⟩,⟨(R Z2783 u120 120),Z6668,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z513,(R (R Z4223 u39 39) u103 103),Z7535,Z513⟩,⟨(R Z1383 u31 31),Z5060,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u108 Z2223 108),Z5777,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6838 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z926,(R (R (R Z4633 u39 39) u103 103) u120 120),(R Z7807 u64 64),Z926⟩,⟨(R u93 Z1534 93),Z5256,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),Z6132,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z244,Z3677,(R (R Z7299 u16 16) u80 80),Z244⟩,⟨(R u93 Z1070 93),Z4829,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1846 108),Z5433,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2626,Z6416,Z2626,Z2626⟩⟩,⟨⟨Z366,Z4011,(R (R Z7457 u16 16) u80 80),Z366⟩,⟨(R u93 Z1281 93),(R Z4961 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2051 u39 39),Z5611,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6726,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z558,Z4331,(R Z7587 u64 64),Z558⟩,⟨Z1407,Z5088,Z1407,Z1407⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R Z5817 u39 39) u103 103),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6860,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R Z7162 u64 64),(R u1 Z104 1)⟩,⟨Z970,(R Z4693 u120 120),Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5292,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z275,Z3761,Z7354,Z275⟩,⟨(R Z1119 u24 24),(R (R Z4877 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z5471,Z1863,Z1863⟩,⟨(R Z2678 u124 124),Z6520,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4089 u39 39) u76 76) u103 103),(R (R Z7480 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1328,(R Z4985 u76 76),Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R Z5639 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2933 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4422,Z7694,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 (R u32 Z1426 32) 60),Z5133,(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨(R u109 Z2323 109),(R Z5858 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,Z6907,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z6955,(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z4557 u39 39) u103 103),(R Z7731 u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5193,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z5998,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z160,Z3589,Z7206,Z160⟩,⟨(R Z1011 u24 24),Z4766,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1762,(R (R Z5355 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3826,(R (R Z7414 u16 16) u80 80),Z298⟩,⟨(R (R Z1172 u24 24) u31 31),(R Z4922 u76 76),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z1954,(R Z5504 u120 120),Z1954,Z1954⟩,⟨Z2755,(R Z6600 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z495,Z4167,Z7516,Z495⟩,⟨Z1357,(R (R (R (R Z5032 u39 39) u76 76) u103 103) u120 120),Z1357,Z1357⟩,⟨Z2182,Z5754,Z2182,Z2182⟩,⟨Z2989,Z6810,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,Z7060,(R u1 Z39 1)⟩,⟨Z896,(R Z4606 u120 120),Z7773,Z896⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5229,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6060,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R Z191 u76 76),Z3641,Z7267,(R Z191 u76 76)⟩,⟨Z1029,Z4804,Z1029,Z1029⟩,⟨Z1821,(R (R (R Z5393 u39 39) u103 103) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6350,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3877,(R (R (R Z7443 u16 16) u64 64) u80 80),Z340⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z4946 u76 76),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z1976,(R (R Z5560 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨Z519,Z4246,Z7552,Z519⟩,⟨Z1391,(R Z5069 u120 120),Z1391,Z1391⟩,⟨Z2230,(R (R Z5790 u39 39) u103 103),Z2230,Z2230⟩,⟨Z3045,Z6843,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z7086,(R u65 Z71 65)⟩,⟨Z932,(R (R Z4642 u39 39) u103 103),(R Z7814 u64 64),Z932⟩,⟨(R u93 Z1591 93),Z5271,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2495 49),Z6146,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z257,Z3694,(R (R Z7305 u16 16) u80 80),Z257⟩,⟨(R u93 Z1083 93),(R (R Z4841 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5437,Z1850,Z1850⟩,⟨(R u60 Z2637 60),Z6428,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u88 Z382 88),Z4030,(R (R Z7462 u16 16) u80 80),(R u88 Z382 88)⟩,⟨(R u93 Z1293 93),(R Z4969 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z5618,Z2067,Z2067⟩,⟨Z2852,Z6743,Z2852,Z2852⟩⟩,⟨⟨(R Z562 u76 76),Z4350,Z7608,(R Z562 u76 76)⟩,⟨Z1411,Z5100,Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6872,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z7182,(R u65 Z118 65)⟩,⟨Z983,(R Z4735 u76 76),Z983,Z983⟩,⟨Z1712,(R Z5299 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6260,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z282,Z3765,Z7383,Z282⟩,⟨(R u88 Z1125 88),(R Z4885 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1894 u39 39),Z5476,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2708 113),Z6536,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4095 u76 76),(R (R Z7484 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1335,(R Z4992 u76 76),Z1335,Z1335⟩,⟨Z2133,(R (R Z5664 u39 39) u103 103),Z2133,Z2133⟩,⟨Z2946,(R (R Z6784 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4439 u39 39) u103 103),Z7700,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 (R u32 Z1431 32) 60),Z5158,(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,⟨(R u109 Z2328 109),Z5958,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6935 u16 16) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z6982,(R u65 Z25 65)⟩,⟨Z776,Z4563,(R Z7740 u64 64),Z776⟩,⟨(R u93 Z1490 93),Z5206,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6012,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z164,Z3614,Z7239,Z164⟩,⟨Z1017,Z4774,Z1017,Z1017⟩,⟨(R Z1788 u39 39),(R (R Z5374 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z303,Z3841,(R (R Z7419 u16 16) u80 80),Z303⟩,⟨(R u88 Z1179 88),(R Z4928 u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1961,(R (R Z5524 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2769,Z6620,Z2769,Z2769⟩⟩,⟨⟨Z505,Z4182,Z7520,Z505⟩,⟨Z1368,(R Z5040 u76 76),Z1368,Z1368⟩,⟨(R Z2210 u44 44),(R (R Z5762 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2994 u124 124),(R Z6817 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R (R Z7072 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z904,(R (R Z4624 u39 39) u103 103),Z7783,Z904⟩,⟨(R u29 Z1506 29),Z5240,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6080,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,Z7280,(R u1 Z200 1)⟩,⟨(R u88 Z1033 88),Z4813,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1828,(R Z5404 u120 120),Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6366,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3881,(R (R Z7448 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R (R (R u88 Z1252 88) u96 96) u120 120),(R Z4952 u76 76),(R (R (R u88 Z1252 88) u96 96) u120 120),(R (R (R u88 Z1252 88) u96 96) u120 120)⟩,⟨Z2043,Z5567,Z2043,Z2043⟩,⟨(R u63 Z2802 63),(R Z6700 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z533,Z4274,Z7564,Z533⟩,⟨Z1395,Z5076,Z1395,Z1395⟩,⟨(R u108 Z2269 108),Z5796,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3049 u124 124),Z6848,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,Z7124,(R u1 Z90 1)⟩,⟨Z941,Z4650,(R Z7836 u64 64),Z941⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),Z5278,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2506 113),Z6184,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3719,Z7311,Z261⟩,⟨Z1102,Z4861,Z1102,Z1102⟩,⟨Z1854,Z5445,Z1854,Z1854⟩,⟨Z2647,(R Z6448 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z392,(R Z4054 u76 76),(R (R Z7466 u16 16) u80 80),Z392⟩,⟨Z1315,(R Z4973 u76 76),Z1315,Z1315⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5625 u39 39) u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6763 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z568,Z4383,Z7618,Z568⟩,⟨Z1416,Z5110,Z1416,Z1416⟩,⟨(R u109 Z2314 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6877 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R (R Z7191 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z988,(R Z4741 u76 76),Z988,Z988⟩,⟨Z1733,Z5318,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6288,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,Z3773,(R (R Z7400 u16 16) u80 80),Z286⟩,⟨(R u88 Z1134 88),(R Z4905 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1924,(R (R Z5483 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2731,Z6548,Z2731,Z2731⟩⟩,⟨⟨Z465,(R Z4114 u76 76),(R (R (R Z7488 u16 16) u64 64) u80 80),Z465⟩,⟨Z1344,(R Z5000 u76 76),Z1344,Z1344⟩,⟨(R Z2158 u44 44),Z5675,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2952,(R (R Z6789 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z695 u16 16),Z4450,Z7707,(R Z695 u16 16)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5166 u39 39) u103 103),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2333 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R Z6940 u16 16) u80 80),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨(R Z720 u80 80),(R (R Z4483 u39 39) u103 103),Z7718,(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5174 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),Z5980,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z150,Z3540,(R (R Z7197 u16 16) u80 80),Z150⟩,⟨Z997,(R Z4749 u76 76),Z997,Z997⟩,⟨Z1749,Z5333,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R (R Z6305 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3800,(R (R Z7406 u16 16) u80 80),Z291⟩,⟨Z1146,(R Z4912 u76 76),Z1146,Z1146⟩,⟨Z1939,(R Z5490 u120 120),Z1939,Z1939⟩,⟨Z2746,Z6572,Z2746,Z2746⟩⟩,⟨⟨Z475,Z4152,Z7496,Z475⟩,⟨Z1349,(R Z5023 u76 76),Z1349,Z1349⟩,⟨Z2171,(R (R (R Z5683 u39 39) u103 103) u120 120),Z2171,Z2171⟩,⟨(R u60 Z2961 60),Z6795,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,Z6989,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4582,Z7757,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),Z5216,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6026 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z177,Z3619,(R Z7247 u64 64),Z177⟩,⟨(R u88 Z1022 88),Z4784,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1812 u103 103),(R (R Z5382 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z3864,(R (R Z7435 u16 16) u80 80),Z321⟩,⟨(R u88 Z1184 88),(R Z4935 u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1968,(R (R Z5543 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2780,Z6658,Z2780,Z2780⟩⟩,⟨⟨Z510,Z4206,(R Z7530 u64 64),Z510⟩,⟨Z1376,(R Z5049 u76 76),Z1376,Z1376⟩,⟨(R u108 Z2219 108),(R Z5770 u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6834,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R (R Z7078 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z920,(R (R Z4630 u39 39) u103 103),(R Z7796 u64 64),Z920⟩,⟨(R u93 Z1531 93),Z5249,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2473 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3671,(R (R Z7294 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R Z4822 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1839 u44 44),(R (R Z5423 u39 39) u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2615 113),Z6408,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z3886,(R (R Z7453 u16 16) u80 80),Z354⟩,⟨(R u29 Z1261 29),(R (R (R Z4958 u39 39) u76 76) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2048,(R (R Z5590 u39 39) u103 103),Z2048,Z2048⟩,⟨(R (R Z2836 u103 103) u120 120),Z6720,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z555,(R Z4298 u120 120),Z7583,Z555⟩,⟨Z1403,Z5082,Z1403,Z1403⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z5807 u120 120),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R u60 Z3061 60),Z6857,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,Z7148,(R u1 Z101 1)⟩,⟨Z962,(R Z4678 u120 120),(R Z7851 u64 64),Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5287 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6216,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3756,Z7345,Z267⟩,⟨(R Z1116 u24 24),Z4869,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,Z5466,Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z6510,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4082 u76 76),(R (R Z7477 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1322,(R Z4982 u76 76),Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z5632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2916 u61 61),Z6774,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4401,Z7689,(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1423 60),(R Z5123 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2320 109),Z5845,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3202,Z6890,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z6950,(R u1 Z18 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4491,Z7723,(R (R Z747 u16 16) u31 31)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5183 u120 120),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u109 Z2358 109),Z5992,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z157,Z3566,(R (R (R Z7201 u16 16) u64 64) u80 80),Z157⟩,⟨Z1004,(R (R Z4760 u39 39) u103 103),Z1004,Z1004⟩,⟨Z1759,Z5345,Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z295,Z3816,(R (R (R Z7410 u16 16) u64 64) u80 80),Z295⟩,⟨Z1164,(R Z4916 u76 76),Z1164,Z1164⟩,⟨Z1946,Z5497,Z1946,Z1946⟩,⟨Z2752,Z6588,Z2752,Z2752⟩⟩,⟨⟨Z484,(R (R Z4160 u39 39) u103 103),(R Z7500 u64 64),Z484⟩,⟨Z1354,(R (R (R Z5029 u39 39) u76 76) u103 103),Z1354,Z1354⟩,⟨(R u108 Z2177 108),(R Z5698 u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2971,(R Z6805 u64 64),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7022,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4596,(R Z7768 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5225,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3635,Z7259,(R Z188 u76 76)⟩,⟨(R u88 Z1026 88),Z4793,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1817 u103 103),(R (R Z5390 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,Z3874,(R (R Z7440 u16 16) u80 80),Z331⟩,⟨(R u88 Z1230 88),(R Z4942 u76 76),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1973,(R Z5555 u120 120),Z1973,Z1973⟩,⟨(R Z2784 u120 120),(R Z6670 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z515,(R (R Z4224 u39 39) u103 103),Z7536,Z515⟩,⟨Z1388,Z5064,Z1388,Z1388⟩,⟨(R u108 Z2224 108),Z5781,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u60 Z3009 60),Z6839,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z7082,(R u65 Z68 65)⟩,⟨Z927,(R (R (R Z4634 u39 39) u103 103) u120 120),Z7809,Z927⟩,⟨(R u93 Z1535 93),Z5268,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6136,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3689,(R (R Z7301 u16 16) u80 80),Z247⟩,⟨(R u93 Z1076 93),(R (R Z4830 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5434,Z1847,Z1847⟩,⟨Z2628,Z6418,Z2628,Z2628⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4018 u39 39) u103 103),(R (R Z7458 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z4962 u76 76) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u39 39),Z5612,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2841,(R Z6730 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u76 76),Z4334,Z7589,(R Z559 u76 76)⟩,⟨Z1408,Z5089,Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R (R Z5818 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6861,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R Z7171 u64 64),(R u65 Z115 65)⟩,⟨Z979,(R Z4695 u120 120),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6244,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3762,Z7362,Z276⟩,⟨(R Z1121 u24 24),(R (R Z4878 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1864 108),(R (R Z5473 u39 39) u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6524,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4091 u39 39) u76 76) u103 103),(R (R Z7481 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1329,(R Z4986 u76 76),Z1329,Z1329⟩,⟨(R u109 Z2116 109),(R Z5643 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4430,(R Z7696 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1428 60),(R (R Z5149 u39 39) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),(R Z5864 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3208,Z6924,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,Z6956,(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R (R Z4558 u39 39) u103 103),(R Z7732 u64 64),(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),Z5198,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6000,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z161,Z3591,Z7209,Z161⟩,⟨(R Z1014 u24 24),Z4768,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1763,Z5357,Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z299,Z3829,(R (R Z7415 u16 16) u80 80),Z299⟩,⟨(R u88 Z1175 88),(R Z4923 u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1956,Z5511,Z1956,Z1956⟩,⟨Z2757,Z6606,Z2757,Z2757⟩⟩,⟨⟨Z502,Z4170,Z7517,Z502⟩,⟨Z1358,(R (R (R Z5034 u39 39) u76 76) u103 103),Z1358,Z1358⟩,⟨Z2187,Z5755,Z2187,Z2187⟩,⟨Z2990,Z6812,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R (R Z7068 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z900,(R Z4608 u120 120),Z7774,Z900⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5233,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6068,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z192 u76 76),Z3642,Z7269,(R Z192 u76 76)⟩,⟨Z1030,(R (R Z4805 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1822,(R (R Z5395 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6352,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z3878,(R (R Z7444 u16 16) u80 80),Z343⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R Z4947 u76 76),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z2030,(R (R Z5561 u39 39) u103 103),Z2030,Z2030⟩,⟨(R u63 Z2789 63),(R Z6688 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z522,Z4254,(R Z7556 u64 64),Z522⟩,⟨Z1392,Z5071,Z1392,Z1392⟩,⟨Z2232,(R (R Z5791 u39 39) u103 103),Z2232,Z2232⟩,⟨(R (R Z3046 u124 124) u127 127),Z6845,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z7089,Z87⟩,⟨Z933,(R (R Z4643 u39 39) u103 103),(R Z7816 u64 64),Z933⟩,⟨(R u93 Z1593 93),Z5272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z6148,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z258,Z3707,(R (R (R Z7306 u16 16) u64 64) u80 80),Z258⟩,⟨Z1091,Z4847,Z1091,Z1091⟩,⟨Z1851,Z5438,Z1851,Z1851⟩,⟨(R u60 Z2639 60),Z6432,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4034 u120 120),(R (R Z7463 u16 16) u80 80),(R u88 Z385 88)⟩,⟨Z1304,(R Z4970 u76 76),Z1304,Z1304⟩,⟨Z2069,Z5619,Z2069,Z2069⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6747 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4354 u120 120),Z7609,(R Z563 u76 76)⟩,⟨Z1412,(R (R Z5107 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2305 45),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3158,(R Z6873 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R Z7187 u64 64),(R u65 Z125 65)⟩,⟨Z984,(R Z4737 u76 76),Z984,Z984⟩,⟨Z1723,(R Z5303 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6264,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3767,(R Z7387 u64 64),Z283⟩,⟨Z1131,Z4887,Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z5479,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6538,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,(R Z4099 u76 76),(R (R (R Z7485 u16 16) u64 64) u80 80),Z455⟩,⟨Z1337,(R Z4993 u76 76),Z1337,Z1337⟩,⟨Z2136,Z5666,Z2136,Z2136⟩,⟨(R u60 Z2947 60),(R (R Z6785 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z671,(R (R Z4440 u39 39) u103 103),Z7701,Z671⟩,⟨(R u60 (R u32 Z1432 32) 60),Z5160,(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨(R u45 Z2330 45),Z5960,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z6936 u16 16) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z6984,(R u65 Z26 65)⟩,⟨Z830,Z4566,Z7743,Z830⟩,⟨(R u93 Z1491 93),Z5208,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6014,Z2382,Z2382⟩⟩,⟨⟨Z165,Z3615,Z7240,Z165⟩,⟨Z1018,(R (R Z4776 u39 39) u103 103),Z1018,Z1018⟩,⟨Z1789,Z5375,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3847,(R (R Z7420 u16 16) u80 80),Z305⟩,⟨(R u88 Z1180 88),(R (R (R Z4929 u39 39) u76 76) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1962,Z5526,Z1962,Z1962⟩,⟨Z2770,Z6624,Z2770,Z2770⟩⟩,⟨⟨(R Z506 u76 76),Z4184,(R Z7521 u64 64),(R Z506 u76 76)⟩,⟨Z1369,(R Z5042 u76 76),Z1369,Z1369⟩,⟨(R Z2211 u44 44),(R (R Z5763 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2995 u124 124),Z6829,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R (R Z7073 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z905,(R (R Z4625 u39 39) u103 103),(R Z7786 u64 64),Z905⟩,⟨(R u29 Z1507 29),Z5242,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 Z2466 108),Z6084,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z218,Z3651,(R Z7282 u64 64),Z218⟩,⟨(R u88 Z1034 88),Z4816,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1830,(R Z5408 u120 120),Z1830,Z1830⟩,⟨(R u113 Z2605 113),Z6378,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3882,(R (R Z7449 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z4953 u76 76),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨Z2044,Z5570,Z2044,Z2044⟩,⟨(R u63 Z2805 63),Z6704,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z536,Z4275,(R Z7566 u64 64),Z536⟩,⟨Z1396,Z5078,Z1396,Z1396⟩,⟨(R u108 Z2270 108),Z5797,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6850,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z7127 u64 64),(R u1 Z91 1)⟩,⟨Z957,Z4651,(R Z7839 u64 64),Z957⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z5279,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3722,Z7314,Z262⟩,⟨Z1105,Z4863,Z1105,Z1105⟩,⟨(R u108 Z1855 108),(R (R Z5446 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u60 Z2648 60),Z6496,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4062 u76 76),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u88 Z395 88)⟩,⟨Z1316,(R Z4974 u76 76),Z1316,Z1316⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5626 u39 39) u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2893,(R (R Z6764 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z573,Z4386,(R Z7622 u64 64),Z573⟩,⟨(R u60 Z1417 60),Z5113,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,(R Z6880 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R (R Z7192 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z989,(R Z4742 u76 76),Z989,Z989⟩,⟨Z1734,Z5321,Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z287,Z3774,(R (R Z7401 u16 16) u80 80),Z287⟩,⟨(R u88 Z1135 88),(R Z4906 u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1928,(R (R (R Z5484 u39 39) u103 103) u120 120),Z1928,Z1928⟩,⟨Z2734,Z6552,Z2734,Z2734⟩⟩,⟨⟨Z466,Z4130,Z7490,Z466⟩,⟨Z1345,(R (R (R Z5013 u39 39) u76 76) u103 103),Z1345,Z1345⟩,⟨(R Z2159 u44 44),Z5678,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2953,(R (R Z6790 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z714,(R Z4454 u120 120),Z7708,Z714⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5167 u39 39) u103 103),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R Z6941 u16 16) u80 80),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z6946,(R u1 Z6 1)⟩,⟨(R Z721 u80 80),Z4486,Z7719,(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),Z5178,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),Z5986,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z152,Z3555,(R (R Z7198 u16 16) u80 80),Z152⟩,⟨Z998,Z4752,Z998,Z998⟩,⟨Z1750,Z5335,Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3810,(R (R Z7407 u16 16) u80 80),Z292⟩,⟨Z1148,(R (R (R Z4913 u39 39) u76 76) u103 103),Z1148,Z1148⟩,⟨Z1940,Z5492,Z1940,Z1940⟩,⟨Z2748,Z6578,Z2748,Z2748⟩⟩,⟨⟨Z476,Z4154,Z7497,Z476⟩,⟨Z1350,(R Z5024 u76 76),Z1350,Z1350⟩,⟨Z2172,(R (R Z5685 u39 39) u103 103),Z2172,Z2172⟩,⟨(R u60 Z2962 60),Z6797,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z6991 u64 64),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4589 u39 39) u103 103),(R Z7758 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5217,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6030,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z180,Z3620,Z7248,Z180⟩,⟨Z1023,Z4785,Z1023,Z1023⟩,⟨(R Z1813 u103 103),Z5385,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3866,(R (R Z7436 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1193,(R Z4937 u76 76),Z1193,Z1193⟩,⟨Z1969,(R (R Z5551 u39 39) u103 103),Z1969,Z1969⟩,⟨(R Z2781 u120 120),Z6660,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z511 u76 76),Z4218,Z7533,(R Z511 u76 76)⟩,⟨Z1380,(R (R Z5052 u76 76) u120 120),Z1380,Z1380⟩,⟨(R u108 Z2220 108),Z5772,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6835,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R (R Z7079 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z921,(R (R Z4631 u39 39) u103 103),Z7803,Z921⟩,⟨(R u93 Z1532 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z6114,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R (R Z7296 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u29 Z1050 29),Z4824,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1844 u44 44),Z5425,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2616 113),Z6412,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z3923,(R (R Z7455 u16 16) u80 80),Z357⟩,⟨(R u29 Z1273 29),(R Z4959 u76 76),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2049,Z5593,Z2049,Z2049⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6722,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z556,Z4314,Z7584,Z556⟩,⟨Z1404,Z5083,Z1404,Z1404⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z5809,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R u60 Z3067 60),Z6858,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3495,Z7158,(R u1 Z102 1)⟩,⟨Z967,Z4686,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5288 u39 39) u103 103) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6224,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z269,Z3758,Z7351,Z269⟩,⟨(R Z1117 u24 24),Z4874,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1861 108),Z5467,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6512,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4084 u76 76),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z414 1)⟩,⟨Z1323,(R (R (R Z4983 u39 39) u76 76) u103 103),Z1323,Z1323⟩,⟨(R u45 Z2089 45),Z5633,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2921 113),Z6776,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4406 u120 120),Z7691,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u32 Z1424 32),(R (R Z5130 u39 39) u103 103),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2321 109),(R Z5848 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3205,(R (R Z6902 u16 16) u80 80),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,Z6953,(R u65 Z19 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4492,(R Z7726 u64 64),(R (R Z748 u16 16) u31 31)⟩,⟨(R u93 Z1484 93),Z5185,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z5994,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z158,Z3572,Z7204,Z158⟩,⟨Z1005,Z4761,Z1005,Z1005⟩,⟨Z1760,Z5347,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z3821,(R (R Z7412 u16 16) u80 80),Z296⟩,⟨Z1167,(R (R Z4917 u76 76) u120 120),Z1167,Z1167⟩,⟨Z1951,(R Z5499 u120 120),Z1951,Z1951⟩,⟨Z2753,Z6592,Z2753,Z2753⟩⟩,⟨⟨Z491,Z4162,Z7512,Z491⟩,⟨Z1355,(R (R (R Z5030 u39 39) u76 76) u103 103),Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z5700,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2978,Z6807,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R Z7026 u64 64),(R u1 Z37 1)⟩,⟨Z883,Z4602,Z7771,Z883⟩,⟨Z1500,(R (R Z5227 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z6052,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3637,(R Z7264 u64 64),(R Z189 u76 76)⟩,⟨(R u88 Z1027 88),Z4797,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1818,(R (R Z5391 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3875,(R (R Z7441 u16 16) u80 80),Z332⟩,⟨(R u88 Z1233 88),(R Z4943 u76 76),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨Z2785,(R Z6672 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z517,Z4231,Z7537,Z517⟩,⟨Z1389,(R (R Z5065 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u108 Z2225 108),(R Z5784 u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3018 63),Z6840,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,Z7084,(R u65 Z69 65)⟩,⟨Z930,(R (R (R Z4635 u39 39) u103 103) u120 120),(R Z7811 u64 64),Z930⟩,⟨(R u93 Z1536 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z6138,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z255,Z3690,(R (R Z7302 u16 16) u80 80),Z255⟩,⟨(R u93 Z1077 93),Z4831,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z5435 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u60 Z2633 60),Z6420,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4019 u39 39) u103 103),(R (R Z7459 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R Z4964 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u39 39),(R Z5613 u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2843,(R (R Z6733 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4338 u39 39) u103 103),Z7597,(R Z560 u76 76)⟩,⟨Z1409,(R (R Z5094 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u45 Z2298 45),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6862 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R Z7172 u64 64),(R u65 Z116 65)⟩,⟨Z980,(R Z4733 u76 76),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5294 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6252,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3763,Z7372,Z277⟩,⟨(R u88 Z1122 88),(R (R (R Z4879 u39 39) u103 103) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1867,Z5474,Z1867,Z1867⟩,⟨(R (R Z2680 u120 120) u124 124),Z6528,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4092 u39 39) u76 76) u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z4987 u76 76) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5645,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4434,Z7697,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1429 60),Z5151,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),Z5954,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,(R (R Z6932 u16 16) u80 80),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,Z6957,(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R (R Z4559 u39 39) u103 103),Z7735,(R Z773 u80 80)⟩,⟨(R u93 Z1488 93),Z5202,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6006,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z162,Z3596,Z7216,Z162⟩,⟨(R Z1015 u24 24),Z4770,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1765,Z5358,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3830,(R (R Z7417 u16 16) u80 80),Z300⟩,⟨(R u88 Z1177 88),(R Z4924 u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1957,(R (R Z5513 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2759,Z6608,Z2759,Z2759⟩⟩,⟨⟨Z503,(R Z4174 u120 120),Z7518,Z503⟩,⟨Z1359,(R Z5037 u76 76),Z1359,Z1359⟩,⟨Z2189,(R Z5757 u120 120),Z2189,Z2189⟩,⟨Z2991,Z6813,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R (R Z7069 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z901,(R (R Z4622 u39 39) u103 103),(R Z7775 u64 64),Z901⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5238,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6070,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u76 76),Z3644,(R Z7271 u64 64),(R Z193 u76 76)⟩,⟨Z1031,Z4806,Z1031,Z1031⟩,⟨Z1824,Z5398,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6358,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z3879,(R (R Z7445 u16 16) u80 80),Z347⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z4948 u76 76) u120 120),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2041,(R (R (R Z5562 u39 39) u103 103) u120 120),Z2041,Z2041⟩,⟨(R u63 Z2792 63),Z6692,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z525,Z4258,Z7559,Z525⟩,⟨Z1393,Z5073,Z1393,Z1393⟩,⟨Z2235,(R (R (R Z5792 u39 39) u103 103) u120 120),Z2235,Z2235⟩,⟨(R (R Z3047 u124 124) u127 127),Z6846,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z7092,Z88⟩,⟨Z934,(R (R Z4644 u39 39) u103 103),(R Z7817 u64 64),Z934⟩,⟨(R (R Z1604 u96 96) u127 127),Z5275,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2500 49),Z6152,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z259,Z3708,Z7307,Z259⟩,⟨Z1095,Z4859,Z1095,Z1095⟩,⟨(R u108 Z1852 108),(R Z5439 u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u60 Z2645 60),Z6440,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4050 u76 76),(R (R Z7464 u16 16) u80 80),(R u88 Z389 88)⟩,⟨Z1307,(R (R (R Z4971 u39 39) u76 76) u103 103),Z1307,Z1307⟩,⟨Z2071,Z5620,Z2071,Z2071⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z4362,Z7610,Z564⟩,⟨Z1413,Z5108,Z1413,Z1413⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5826 u39 39) u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6874,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R (R Z7188 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z985,(R Z4738 u76 76),Z985,Z985⟩,⟨Z1729,(R Z5308 u120 120),Z1729,Z1729⟩,⟨(R u113 Z2521 113),Z6272,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z284,Z3769,(R Z7391 u64 64),Z284⟩,⟨(R u88 Z1132 88),(R Z4899 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1906 109),(R (R Z5481 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6540,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,(R (R Z4105 u76 76) u120 120),(R (R Z7486 u16 16) u80 80),Z459⟩,⟨Z1341,(R (R (R Z4994 u39 39) u76 76) u103 103),Z1341,Z1341⟩,⟨Z2156,(R (R Z5672 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u60 Z2949 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4442,(R Z7704 u64 64),(R Z692 u16 16)⟩,⟨(R u60 Z1433 60),Z5163,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2331 45),Z5964,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z6986,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4567,Z7745,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5212,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6016,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z166,Z3616,Z7242,Z166⟩,⟨Z1019,Z4777,Z1019,Z1019⟩,⟨(R Z1791 u39 39),Z5376,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3854,(R (R Z7421 u16 16) u80 80),Z308⟩,⟨(R u88 Z1181 88),(R Z4931 u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1963,Z5527,Z1963,Z1963⟩,⟨Z2777,(R Z6626 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z507 u76 76),Z4194,Z7522,(R Z507 u76 76)⟩,⟨Z1370,(R (R Z5043 u76 76) u120 120),Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R (R (R Z5764 u39 39) u103 103) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2996 u124 124),Z6830,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R (R Z7074 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z906,(R (R Z4626 u39 39) u103 103),(R Z7790 u64 64),Z906⟩,⟨(R u29 Z1508 29),(R Z5243 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2467 108),Z6092,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R Z7286 u64 64),(R u65 Z221 65)⟩,⟨Z1035,Z4817,Z1035,Z1035⟩,⟨Z1831,Z5410,Z1831,Z1831⟩,⟨(R u113 Z2612 113),Z6380,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3883,(R (R Z7450 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1254,(R Z4954 u76 76),Z1254,Z1254⟩,⟨Z2045,(R Z5573 u120 120),Z2045,Z2045⟩,⟨(R Z2810 u39 39),(R Z6708 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z550,(R (R Z4282 u39 39) u103 103),Z7579,Z550⟩,⟨Z1400,Z5079,Z1400,Z1400⟩,⟨(R u108 Z2273 108),Z5800,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3051 u127 127),Z6851,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R Z7136 u64 64),(R u1 Z92 1)⟩,⟨Z958,Z4656,(R Z7841 u64 64),Z958⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),Z5280,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u113 Z2508 113),Z6200,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3733,Z7316,Z263⟩,⟨Z1112,(R Z4864 u120 120),Z1112,Z1112⟩,⟨Z1856,Z5448,Z1856,Z1856⟩,⟨Z2651,Z6500,Z2651,Z2651⟩⟩,⟨⟨(R u88 Z398 88),(R Z4066 u76 76),(R (R Z7474 u16 16) u80 80),(R u88 Z398 88)⟩,⟨Z1317,(R Z4977 u76 76),Z1317,Z1317⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5627 u39 39) u103 103),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u49 Z2895 49),Z6766,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,(R (R Z4390 u39 39) u103 103),(R Z7626 u64 64),Z579⟩,⟨(R u32 Z1418 32),Z5118,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u109 Z2316 109),(R Z5839 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3197,(R Z6882 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R (R Z7193 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z991,(R (R (R Z4743 u39 39) u76 76) u103 103),Z991,Z991⟩,⟨Z1735,Z5322,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z288,Z3793,(R (R Z7402 u16 16) u80 80),Z288⟩,⟨(R u88 Z1136 88),(R Z4907 u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1936,(R (R Z5486 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2738,Z6556,Z2738,Z2738⟩⟩,⟨⟨Z471,Z4134,Z7491,Z471⟩,⟨Z1346,(R (R Z5017 u76 76) u120 120),Z1346,Z1346⟩,⟨(R Z2160 u44 44),(R (R Z5680 u39 39) u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2956,(R (R Z6791 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z715,Z4462,Z7709,Z715⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R (R Z5168 u39 39) u103 103) u120 120),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),Z5974,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R Z6942 u16 16) u80 80),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36134 ok36134)
