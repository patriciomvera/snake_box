import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s39089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 8560117987306438590472) (lf 57349)) (node (lf 15771984011) (lf 963870381587324982) (lf 129754720993336) (lf 15771984011)) (node (lf 44535120453701) (lf 1144037459110920232) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 9372026963314640552008) (lf 16577847527) (lf 16577847527))) (node (node (lf 13356032135) (lf 3440961) (lf 8560226075896518934540) (lf 13356032135)) (node (lf 64324987412501) (lf 15033983072) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886822541) (lf 9298239971626505338924) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 747682759421771784) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3556941843) (lf 3228021) (lf 90169885884436) (lf 3556941843)) (node (lf 66524279119913) (lf 95668115193886) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553951382) (lf 9371765743541136310324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329415221) (lf 738675561106538518) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15033958558) (lf 123158389325864) (lf 101166076067876) (lf 15033958558)) (node (lf 4228309023) (lf 900814488306286632) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 8265105215404137693238) (lf 15101321425) (lf 15101321425)) (node (lf 8121131113) (lf 13288824902) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1335435) (lf 3473693) (lf 9076734907762302648328) (lf 1335435)) (node (lf 15906349229) (lf 963875884313002048) (lf 134153572876356) (lf 15906349229)) (node (lf 57729796874249) (lf 7084360466799689891884) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 9298167931624653324364) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624254603) (lf 3342663) (lf 8559964868217642598414) (lf 13624254603)) (node (lf 134702591025317) (lf 1008923977362178134) (lf 134702591025317) (lf 134702591025317)) (node (lf 7584096337) (lf 8855256906177794457646) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574823) (lf 1130537656016338952) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256632915856606773254) (lf 3359103) (lf 8560027923010472411158) (lf 10256632915856606773254)) (node (lf 499763) (lf 7379517371482252951582) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 8265060178308352278580) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 882795697320525860) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414891845003001860) (lf 1008900880973791267) (lf 7231952430489609371686) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 900818886352863272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 8855337980866691924032) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 15838961772) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 6051207673089068548108) (lf 9463472261)) (node (lf 11745419407) (lf 963880277192015907) (lf 129756331606096) (lf 11745419407)) (node (lf 1044949476249747592) (lf 105564659515436) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425608) (lf 139653010145376) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112161729912970) (lf 3539291) (lf 8560036925811680657422) (lf 112161729912970)) (node (lf 65424633159703) (lf 1144050653250650179) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 9371846805035894243374) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 1130533258238197772) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782210711) (lf 900806791725080606) (lf 8560117995003019984918) (lf 118209782210711)) (node (lf 2056383) (lf 9150485867354883948574) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 9371954894725486215220) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 1044926383417786406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88859811120685952352403462) (lf 13087653934) (lf 8707755006783841157158) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 918839882200645672) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 139650862661696) (lf 7852630117) (lf 7852630117)) (node (lf 1139548160517701820) (lf 9076428662987640897544) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 91268860657676) (lf 1543626759)) (node (lf 16107700396) (lf 1080976071694614604) (lf 16107700396) (lf 16107700396)) (node (lf 100344237589254090412032012) (lf 9298077842039919706156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 9298240000213807661152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739465) (lf 3309929) (lf 9076689875064563744782) (lf 1006739465)) (node (lf 135801968320663) (lf 1116979577059868702) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667603) (lf 9150548926545760272430) (lf 7986667603) (lf 7986667603)) (node (lf 16175194321) (lf 936833944174329870) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093812749) (lf 94568939094056) (lf 129752439291926) (lf 4093812749)) (node (lf 499757) (lf 8265105202209998159902) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 8855337975369133785142) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 1130534360702631992) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 31338833158153) (lf 963869287243235380) (lf 7305793459875714990136) (lf 31338833158153)) (node (lf 56630687883271) (lf 1117004865827602472) (lf 56630687883271) (lf 56630687883271)) (node (lf 9003074085041038983332) (lf 9371864833728054919240) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 82472499068936) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 101164197019656) (lf 548871)) (node (lf 59926403915789) (lf 1080963977066709046) (lf 135252279214136) (lf 59926403915789)) (node (lf 5436416071) (lf 1135043453861691432) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 117661435084876) (lf 16577781927) (lf 16577781927))) (node (node (lf 4899020807) (lf 3547567) (lf 127552744914956) (lf 4899020807)) (node (lf 64324987297813) (lf 16107724912) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 6715425586424339398702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 1130504670667014152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220755) (lf 3277175) (lf 8781397857995132813332) (lf 1220755)) (node (lf 11511308769138242404392) (lf 9150368773764572102686) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510272585) (lf 8265006135112823734324) (lf 6510272585) (lf 6510272585)) (node (lf 112434676557187077582389300) (lf 1130504671606538262) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 352291) (lf 139648916504616) (lf 8560181053094384680996) (lf 352291)) (node (lf 8523341855) (lf 1116987273641295912) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 8855446061760190873654) (lf 876645) (lf 876645)) (node (lf 13872496543863466164280) (lf 1130533262801600592) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 129751499767816) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1135012670153392192) (lf 9076734941847163109446) (lf 1433647)) (node (lf 110514274869385) (lf 9150395803058917769260) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 9372026965513663807564) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155085) (lf 3342667) (lf 6125057700878335901710) (lf 1155085)) (node (lf 6936804533563976614036) (lf 1135024762163740739) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353741) (lf 7527136368864564609070) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567834670) (lf 698136016963354636) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282159251) (lf 3539327) (lf 9076536757075279380502) (lf 12282159251)) (node (lf 516139) (lf 8855256897381701435422) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 123157382692916) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 1130531060825522212) (lf 16980549861) (lf 16980549861))) (node (node (lf 810742502000967812) (lf 1080958479508570156) (lf 8781478932684030279718) (lf 810742502000967812)) (node (lf 175926223028280) (lf 1080962874132037672) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 112163071557696) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 1130538762373087342) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3244331) (lf 82472767504396) (lf 10000375941)) (node (lf 16040452239) (lf 1135017070347386952) (lf 9076897090125446414440) (lf 16040452239)) (node (lf 15772262603) (lf 9371810775139363586092) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 138555109113976) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497675) (lf 3473761) (lf 91268994875406) (lf 2080497675)) (node (lf 93696104730988573316399126) (lf 1144052856904466556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443400341) (lf 8855355985369596788782) (lf 16443400341) (lf 16443400341)) (node (lf 62129856946281) (lf 10403020812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416376981) (lf 10940039198) (lf 7674728322658879438870) (lf 12416376981)) (node (lf 1400987) (lf 7896125284738862252062) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 9372080995515052818484) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538391) (lf 1130534359494672422) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005875298439) (lf 1008913530592428078) (lf 8560226090190170095654) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 1144019866924613672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9298167925027583557696) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902529086) (lf 6789041405042750504968) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 8560117989505461846028) (lf 4764917767)) (node (lf 12282405043) (lf 1135019264605519939) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 131952938975276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 9372081019704308629600) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 149534520999944) (lf 3244397) (lf 114358739402766) (lf 149534520999944)) (node (lf 9076626847213796245654) (lf 7084324430306089467934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667543) (lf 9298167915131978907694) (lf 7986667543) (lf 7986667543)) (node (lf 16175145169) (lf 1130534357884059662) (lf 16175145169) (lf 16175145169))) (node (node (lf 156136825651212) (lf 98966985670696) (lf 135249997512726) (lf 156136825651212)) (node (lf 12953559213) (lf 8855446048566051340318) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 112162400469046) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 16845832248) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10920724715757726105608) (lf 1008913530995081268) (lf 7674737348549831868472) (lf 10920724715757726105608)) (node (lf 98531217821732469624815622) (lf 15033172008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 136352864600136) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 8560027915313891016712) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 9076680864566774104072) (lf 1204357)) (node (lf 11068532865973856010252) (lf 1144014371850010678) (lf 9076689904751377694788) (lf 11068532865973856010252)) (node (lf 5436416069) (lf 7527055302971760164908) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 138552156323916) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13490004101) (lf 3260741) (lf 6789068429939049660430) (lf 13490004101)) (node (lf 101716973740197) (lf 16644595832) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 8855247898978539700270) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 1130512367248523272) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1482901) (lf 3187075) (lf 108861583835156) (lf 1482901)) (node (lf 136901614297269) (lf 98966650126366) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549304248956272712) (lf 109963242962996) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139104933028083) (lf 1130538756467507222) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1400995) (lf 819749701120606252) (lf 108862657576996) (lf 1400995)) (node (lf 17114341567) (lf 918829986595848232) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 9298239977124063477814) (lf 942187) (lf 942187)) (node (lf 136905641238713) (lf 13959913552) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 5460875833932270125068) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 1144019866924638272) (lf 127556637229126) (lf 11142328850567594852390)) (node (lf 128107132035269) (lf 7527091331768779194412) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 123159664394326) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 630797) (lf 3178841) (lf 8560027918612425900046) (lf 630797)) (node (lf 9002857884217955877012) (lf 1144037459110920227) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430988) (lf 9298023799943902789678) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203907735783) (lf 1130504670935449612) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 89620801191966) (lf 7305658333195195957270) (lf 14429708439)) (node (lf 1564861) (lf 7527136360068471586846) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 139650057355316) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 16845668388) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526040113556504708) (lf 1144008871808360492) (lf 7674728331454972461094) (lf 8412526040113556504708)) (node (lf 1581241) (lf 918834384642424872) (lf 1581241) (lf 1581241)) (node (lf 1990819) (lf 9150503900445091135552) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 16510050422) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 7305649320498383061004) (lf 13221666949)) (node (lf 12953444525) (lf 13690830915) (lf 135255768875116) (lf 12953444525)) (node (lf 1679437) (lf 9150485875051465343020) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 9150593984532266614870) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3162467) (lf 8560117990604973473806) (lf 96217938911371)) (node (lf 135802505339063) (lf 819741997224230942) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443285653) (lf 117659421818926) (lf 16443285653) (lf 16443285653)) (node (lf 13577312605488510992464) (lf 747682759824424974) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220745) (lf 1080953531370700830) (lf 8560181045397803286550) (lf 1220745)) (node (lf 1548349) (lf 9298077834343338311710) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 8265006136212335362102) (lf 1024093) (lf 1024093)) (node (lf 140204444672183) (lf 891813891691561016) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1035927981061849222) (lf 1144009973803499566) (lf 8707908129171172032550) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 1080973869248479272) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 9298276011418640646208) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388959) (lf 7305577260705321746440) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 101164465455116) (lf 10134560903)) (node (lf 16308953267) (lf 1144026468625399884) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 8265105209906579554348) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 9372081032898448162936) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675923) (lf 3162479) (lf 6051207677487115059220) (lf 1543675923)) (node (lf 35737953558581) (lf 8264916051025648255006) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 9372026949020989390894) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852679251) (lf 738675560972320788) (lf 7852679251) (lf 7852679251))) (node (node (lf 1288081174635470870) (lf 105564055535656) (lf 8560036937906308562980) (lf 1288081174635470870)) (node (lf 16980091053) (lf 9150666011339979096094) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 9298077847537477845046) (lf 15101321375) (lf 15101321375)) (node (lf 9372058511608756486326) (lf 1130531062973005892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3154485291) (lf 1144013272338382900) (lf 108863999754296) (lf 3154485291)) (node (lf 127007083520135) (lf 17046683688) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 8855401035659521736776) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 9002902895471056437256) (lf 1204359)) (node (lf 12684992677) (lf 12885426211) (lf 9076734940747651481668) (lf 12684992677)) (node (lf 4899512329) (lf 8855220876281263800364) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642313) (lf 9298122895628379537484) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885787659) (lf 3211591) (lf 6789077437138304417806) (lf 2885787659)) (node (lf 134702322573461) (lf 17046986878) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965261) (lf 7527091332868290822190) (lf 7583965261) (lf 7583965261)) (node (lf 9298226494919463764140) (lf 1130531058946473992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830836371475) (lf 3416479) (lf 6125057705276382412822) (lf 47830836371475)) (node (lf 16711622837) (lf 9150395795362336374814) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248956272712) (lf 9150485879449511854132) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 139104664576181) (lf 747687708499165220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139809902597) (lf 918828887084392492) (lf 8781713118765142343716) (lf 29139809902597)) (node (lf 12819226783) (lf 1080959575597105192) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 9372080996614564446262) (lf 1925349) (lf 1925349)) (node (lf 1121531563521933496) (lf 1130534363923857512) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 7231763265011608305676) (lf 4630618117)) (node (lf 11745452199) (lf 13422362659) (lf 134153707094086) (lf 11745452199)) (node (lf 1044949476249747652) (lf 9150404810258172526636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 139652339056726) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835717) (lf 3342681) (lf 6789149494732342476814) (lf 112711552835717)) (node (lf 31339772698647) (lf 1144046257687216240) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151123) (lf 7896107279136445759534) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 936833944040112140) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 810737553727979550) (lf 8781397859094644441110) (lf 100615985488019)) (node (lf 2056381) (lf 9371810767442782191646) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 9371909858729212428340) (lf 1826971) (lf 1826971)) (node (lf 66528440148023) (lf 891803996086911014) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628540153895) (lf 900815587817930787) (lf 9076680881059448520742) (lf 56628540153895)) (node (lf 680003) (lf 1080963973643681832) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 123158187999296) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 6124949611188743929864) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006706695) (lf 3359023) (lf 90169349013516) (lf 1006706695)) (node (lf 12886327468) (lf 963882483530252364) (lf 12886327468) (lf 12886327468)) (node (lf 44535388872717) (lf 7896125292435443646508) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 9372026971011221946454) (lf 1941613) (lf 1941613))) (node (node (lf 95667109314694) (lf 3342691) (lf 7674737325460087685134) (lf 95667109314694)) (node (lf 100617327796375) (lf 10603528222) (lf 100617327796375) (lf 100617327796375)) (node (lf 134154513055892) (lf 138550143057966) (lf 134154513055892) (lf 134154513055892)) (node (lf 132507192107241) (lf 1130504671069667342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101165137297544) (lf 1134993975838007326) (lf 9076734915458884042774) (lf 101165137297544)) (node (lf 8389140541) (lf 131951999451166) (lf 8389140541) (lf 8389140541)) (node (lf 1810637) (lf 9371810780636921724982) (lf 1810637) (lf 1810637)) (node (lf 140204310421719) (lf 1044936279022436408) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727112241189) (lf 918833290969448500) (lf 129753513033766) (lf 57727112241189)) (node (lf 15369609413) (lf 13690830888) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 7896125307828606435400) (lf 15906676901) (lf 15906676901)) (node (lf 1148555359906676926) (lf 7231799291609604079624) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 7674737324360576057356) (lf 11208351879)) (node (lf 31339638579221) (lf 14362894422) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960662733) (lf 9150593961442522431532) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639725) (lf 698139315229851656) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 3408241) (lf 6789140490831622602772) (lf 14161207443)) (node (lf 66524816023607) (lf 9371720695450234617886) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068439) (lf 7896026217641687826484) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577880275) (lf 1130531059751780372) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 548904) (lf 7305739405685070168100) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 9372062969021915398174) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 131953610063926) (lf 1843297) (lf 1843297)) (node (lf 66528440393785) (lf 16845930564) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11611234443) (lf 918834384642531382) (lf 9003056044246666379320) (lf 11611234443)) (node (lf 1035937878814244998) (lf 1144031961552699432) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 9298167929425630068808) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 91268592222216) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 8707691939896383438856) (lf 155653)) (node (lf 8633859947400709554314) (lf 1008906378532012067) (lf 130854232637496) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 1117024657037197352) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 9298276015816687157320) (lf 16040911047) (lf 16040911047))) (node (node (lf 7305658333200028598407) (lf 3473729) (lf 9002947933666353479692) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 16107044899) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 9298276000423524368428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 1130494775062216712) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3556941829) (lf 3277173) (lf 7231871355800711905300) (lf 3556941829)) (node (lf 66524816023593) (lf 7895990176750040891422) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108003719927611542) (lf 7379562419573154644020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727597867061) (lf 747682760361295894) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1335331) (lf 131952334995496) (lf 7305793448880598712356) (lf 1335331)) (node (lf 8523341879) (lf 11543085096) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 9150548930943806783542) (lf 15101305041) (lf 15101305041)) (node (lf 66528306077753) (lf 16845946950) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1597579) (lf 3490077) (lf 114358336749576) (lf 1597579)) (node (lf 15906218125) (lf 1008911880586788928) (lf 135253084520516) (lf 15906218125)) (node (lf 7047028745) (lf 7527082324569524437036) (lf 7047028745) (lf 7047028745)) (node (lf 108807751488355205487820840) (lf 9371954907919625748556) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3162443) (lf 8781325797102559870990) (lf 11476787339)) (node (lf 134702859460773) (lf 1117010366271782998) (lf 134702859460773) (lf 134702859460773)) (node (lf 12396716473473078755400) (lf 9297978763947629002798) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 1130538755527983112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256777044238822162438) (lf 3383707) (lf 8707601875600417259542) (lf 10256777044238822162438)) (node (lf 499755) (lf 100066161770526) (lf 499755) (lf 499755)) (node (lf 778315) (lf 8855355988668131672116) (lf 778315) (lf 778315)) (node (lf 16712114405) (lf 891802896575283236) (lf 16712114405) (lf 16712114405))) (node (node (lf 88255274414894044026257412) (lf 1008900885470511148) (lf 7305739406784581795878) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 918833285130780712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 9150485886046581620800) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 16846258284) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 7305586270103599759372) (lf 10000343173)) (node (lf 16040452263) (lf 963880282359513160) (lf 130855843250256) (lf 16040452263)) (node (lf 1044949476249731208) (lf 8265006130714777223212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117024664621465800) (lf 136355548954736) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 918828891447050372) (lf 3318163) (lf 8707610878401625505806) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 1144050657881211000) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 112161863598126) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 1071941932861472780) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026205551422750854) (lf 918823944785068062) (lf 9076626829067826954262) (lf 7896026205551422750854)) (node (lf 1466539) (lf 9298059819944828796958) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 9150666023434607001652) (lf 1663131) (lf 1663131)) (node (lf 65427854778423) (lf 1130531060959739942) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 100617059360903) (lf 963865983540641827) (lf 8781541983078813581350) (lf 100617059360903)) (node (lf 1613893) (lf 12885426216) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 8855401031261475225664) (lf 7315693637) (lf 7315693637)) (node (lf 9335178535360133824700) (lf 76974940848136) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 7231952416195958210572) (lf 2617368583)) (node (lf 1466419) (lf 1080976068271767619) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 9371864818334892130348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 9372026976508780085344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435940877) (lf 3342697) (lf 108861181181966) (lf 5435940877)) (node (lf 7010591510958326464662) (lf 1134993975837786142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151127) (lf 9371909855430677545006) (lf 5839151127) (lf 5839151127)) (node (lf 132507057856721) (lf 1044920335231418382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6241296397) (lf 107213926793256) (lf 130851950936086) (lf 6241296397)) (node (lf 8389107757) (lf 8855401012569777553438) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 9150485880549023481910) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 1107986671658254392) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57728185999397) (lf 963869282075697204) (lf 7674728341350577111096) (lf 57728185999397)) (node (lf 12027736550504451858498) (lf 1135019264605519912) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 117661166649416) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 6125057697579801018376) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293455) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 1116992774085738550) (lf 7674737355146901635140) (lf 11068316684945203691532)) (node (lf 7047028807) (lf 1144050653250650152) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 123158993305676) (lf 15503777959) (lf 15503777959))) (node (node (lf 4899282953) (lf 3178821) (lf 129751768203276) (lf 4899282953)) (node (lf 93089501971846011145191444) (lf 16643981347) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854107422429315212) (lf 98967723868206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 882790748243132424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925139) (lf 3309943) (lf 91269397528596) (lf 12147925139)) (node (lf 11511308769138242388008) (lf 9297942726354516951070) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120967255) (lf 8855301945472603127860) (lf 8120967255) (lf 8120967255)) (node (lf 13724936103172250681396) (lf 891797948437413910) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 417827) (lf 139646432993320) (lf 8707755005684329529380) (lf 417827)) (node (lf 12953575607) (lf 1135001672419213352) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 9150593966940080570422) (lf 942181) (lf 942181)) (node (lf 136905775554793) (lf 1130534362313244752) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1089541) (lf 3440927) (lf 130851011411976) (lf 1089541)) (node (lf 61026049810471) (lf 1135012667535679552) (lf 114362497499206) (lf 61026049810471)) (node (lf 128107132035271) (lf 9297969755648862617644) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 9298276018015710412876) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 106507) (lf 3457357) (lf 6789140487533087719438) (lf 106507)) (node (lf 9002857885867424759972) (lf 1135024766928781398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353737) (lf 105564793733166) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995246) (lf 738675560435449868) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429642899) (lf 98966985793588) (lf 90170020102166) (lf 14429642899)) (node (lf 1007679) (lf 9150404802561591132190) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 131953475846196) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 1071946881670430756) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682631049378) (lf 1080971124496269356) (lf 9076626837863919976486) (lf 1026919682631049378)) (node (lf 175926223011896) (lf 1116991671687872552) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 7896125303430559924288) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 16846274670) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 6125057699778824273932) (lf 11074117765)) (node (lf 131403384971407) (lf 1144024264971190307) (lf 134155988795496) (lf 131403384971407)) (node (lf 13758980235) (lf 7527172396562072010796) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 139654620758136) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080497671) (lf 3490145) (lf 7231952417295469838350) (lf 2080497671)) (node (lf 101717107957927) (lf 774706000279437342) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482309) (lf 9150503890549486485550) (lf 16443482309) (lf 16443482309)) (node (lf 62129856946257) (lf 16845471756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237129) (lf 10603749406) (lf 9076680872263355498518) (lf 1237129)) (node (lf 2056363) (lf 8265060166213724373022) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 7379562420672666271798) (lf 794717) (lf 794717)) (node (lf 136905775538359) (lf 1130538757541249062) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 819750800901554310) (lf 1080971124630487086) (lf 9002947947960004640806) (lf 819750800901554310)) (node (lf 11953940559313576148996) (lf 918844280247222312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 9371954901322555981888) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902398014) (lf 7674485120582419595272) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 8707691942095406694412) (lf 4765048839)) (node (lf 12148170899) (lf 1135019269370642508) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 136350985551916) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 9298276037806919712880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 149538950201356) (lf 3260781) (lf 127552879132686) (lf 149538950201356)) (node (lf 9076653869361651826838) (lf 7379472335485979164702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 9371954891426951331886) (lf 65426781003799) (lf 65426781003799)) (node (lf 1085498367919587536) (lf 1107970730014720014) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1279072875734794252) (lf 100059182333987) (lf 6789149506826970382372) (lf 1279072875734794252)) (node (lf 16980123837) (lf 9150593953745941037086) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 7896125297933001785398) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968232630) (lf 1130512371275055172) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10920940896786378440712) (lf 1116991674574110772) (lf 8560181064089500958776) (lf 10920940896786378440712)) (node (lf 12027736550504384708614) (lf 16107044904) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 138551887888456) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 9076536749378697986056) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 107761266884616) (lf 1335429)) (node (lf 11611234469) (lf 918839888039215168) (lf 108864805060676) (lf 11611234469)) (node (lf 57729796874309) (lf 95669054717996) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227529) (lf 139651667968076) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 109960357789828) (lf 3293509) (lf 7305577264003856629774) (lf 109960357789828)) (node (lf 134702591025331) (lf 16912769148) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 9371756733043346669614) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167084) (lf 936833943771676680) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147925125) (lf 3219847) (lf 114359142055956) (lf 12147925125)) (node (lf 12953526455) (lf 7896017198347805163550) (lf 12953526455) (lf 12953526455)) (node (lf 189122443133000) (lf 7896107282434980642868) (lf 189122443133000) (lf 189122443133000)) (node (lf 16712114419) (lf 10403102742) (lf 16712114419) (lf 16712114419))) (node (node (lf 1466531) (lf 864785697394393132) (lf 114360215797796) (lf 1466531)) (node (lf 12819292335) (lf 11677319208) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 9372026953419035902006) (lf 942147) (lf 942147)) (node (lf 136905708437736) (lf 16846028880) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 6051171644292049518604) (lf 4630585349)) (node (lf 11142328842320922066958) (lf 918844280247222307) (lf 129755660517446) (lf 11142328842320922066958)) (node (lf 114912455598217) (lf 100067101294636) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 131955757547606) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5167751181) (lf 3211609) (lf 8781388847497343172622) (lf 5167751181)) (node (lf 9002857885867424645268) (lf 1144037463741677664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131956429430984) (lf 9371810776238875213870) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507192058031) (lf 882790748511567884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159239) (lf 107212987236382) (lf 7674593214670058078230) (lf 12282159239)) (node (lf 1548467) (lf 105563719991326) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 8265105214304626065460) (lf 1827027) (lf 1827027)) (node (lf 2023543) (lf 828753601303609382) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 1144021519279570988) (lf 8560172046994641551398) (lf 1368103)) (node (lf 565315) (lf 12214255656) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 9298077853035035983936) (lf 1597603) (lf 1597603)) (node (lf 14020088513050138345532) (lf 16846340214) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 8781388846397831544844) (lf 13221798021)) (node (lf 16174669997) (lf 13691805772) (lf 135255903092846) (lf 16174669997)) (node (lf 59928820162635) (lf 9298059827641410191404) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 9371954913417183887446) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 3195235) (lf 9002839848374808018958) (lf 96217938911367)) (node (lf 101717107859607) (lf 864777994169024542) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184259268) (lf 123156980039726) (lf 134155184259268) (lf 134155184259268)) (node (lf 1657386792662171728) (lf 747675611723776014) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1515669) (lf 1116979577059827742) (lf 9002902903167637831702) (lf 1515669)) (node (lf 4362575925) (lf 9371864810638310735902) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 8855301946572114755638) (lf 1843421) (lf 1843421)) (node (lf 136905775440087) (lf 1130512370469748792) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 9076843010646034153510) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 1117002666804314152) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 9372062987713613070400) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443678942) (lf 8559955857719852957704) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 7305793435686459179020) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 14362001443) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510062301381) (lf 8855401020266358947884) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873101) (lf 698134917183275016) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013707411) (lf 3211631) (lf 6124994653782087483412) (lf 12013707411)) (node (lf 31339772813353) (lf 8855211861385427648542) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 9372080992216517935150) (lf 135804116164759) (lf 135804116164759)) (node (lf 7718199347) (lf 747682760227078164) (lf 7718199347) (lf 7718199347))) (node (node (lf 1288081174635470862) (lf 109962102112296) (lf 8781397866791225835556) (lf 1288081174635470862)) (node (lf 1135012671898681516) (lf 9298239963929923944478) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114587351) (lf 9371864823832450269238) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 1071964473856475204) (lf 2039929) (lf 2039929))) (node (node (lf 7181033515) (lf 1144013269854871604) (lf 8560226100085774745656) (lf 7181033515)) (node (lf 127008023044231) (lf 1008923970718318632) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 9150548940839411433544) (lf 7986798663) (lf 7986798663)) (node (lf 3416479) (lf 7674593206973476683784) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 9076689871766028861448) (lf 1335431)) (node (lf 11611185293) (lf 12886237248) (lf 114362363281476) (lf 11611185293)) (node (lf 57729259970569) (lf 9150368781461153497132) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 9371909871923351961676) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3227975) (lf 7231799294908138962958) (lf 2885804043)) (node (lf 103916265447589) (lf 17046683715) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 100067235512366) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 1130533257969762312) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 30238650327047) (lf 3473789) (lf 6789140491931134230550) (lf 30238650327047)) (node (lf 16711688377) (lf 9297969747952281223198) (lf 16711688377) (lf 16711688377)) (node (lf 189124053827656) (lf 9298059832039456702516) (lf 189124053827656) (lf 189124053827656)) (node (lf 16443662517) (lf 1130494776941264932) (lf 16443662517) (lf 16443662517))) (node (node (lf 29140078338053) (lf 918841537910636588) (lf 129753378816036) (lf 29140078338053)) (node (lf 17114325167) (lf 1116988373152940072) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 7527172407557188288576) (lf 1990885) (lf 1990885)) (node (lf 136905708339384) (lf 1130538761970434152) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 8559928838321111941132) (lf 2483200005)) (node (lf 11745452175) (lf 13423108168) (lf 135253218738246) (lf 11745452175)) (node (lf 936859236700815496) (lf 9297978762848117375020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579048063176) (lf 131956428636256) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 94567463469188) (lf 3359067) (lf 7231871352502177021966) (lf 94567463469188)) (node (lf 65424767508519) (lf 1144046255204073539) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761491) (lf 8855337970971087274030) (lf 1761491) (lf 1761491)) (node (lf 1144046262788374758) (lf 1130517865075179532) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 118208171532435) (lf 810734798842003486) (lf 9076545764274534137878) (lf 118208171532435)) (node (lf 1564851) (lf 7527172388865490616350) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 8855446060660679245876) (lf 1728715) (lf 1728715)) (node (lf 69826975260759) (lf 1130512369261789222) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 56628003266567) (lf 918829986596020270) (lf 107763280150566) (lf 56628003266567)) (node (lf 1614019) (lf 1116992771199516712) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 131954281152576) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 7305541231908302716936) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1543577607) (lf 3408175) (lf 6789149493632830849036) (lf 1543577607)) (node (lf 16107552940) (lf 1008918477656555596) (lf 16107552940) (lf 16107552940)) (node (lf 59928820162573) (lf 8265060173910305767468) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 9372062999808240975958) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95668115988618) (lf 3178857) (lf 8560181040999756775438) (lf 95668115988618)) (node (lf 135801968418983) (lf 963857187447570462) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269451923604) (lf 139649654702126) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507192107217) (lf 882790748645785614) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 1135014319085289502) (lf 114359276273686) (lf 1302683)) (node (lf 4094074925) (lf 136350046027806) (lf 4094074925) (lf 4094074925)) (node (lf 2072797) (lf 109963377180726) (lf 2072797) (lf 2072797)) (node (lf 140204310421687) (lf 1130531062167699512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31338833174537) (lf 918833285130903604) (lf 130853024677926) (lf 31338833174537)) (node (lf 13758931077) (lf 963882476215304232) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 8265060189303468556360) (lf 16443547845) (lf 16443547845)) (node (lf 9408965512754617893054) (lf 7305586267904576503816) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8560181039900245147660) (lf 13355835527)) (node (lf 64325255864371) (lf 15033172003) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323533) (lf 9298167914032467279916) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1130484879457419272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161436819) (lf 3457393) (lf 7231862348601457147924) (lf 14161436819)) (node (lf 66524279136297) (lf 6715398556030482104350) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 8264961099116549947444) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 10403086356) (lf 16577880243) (lf 16577880243))) (node (node (lf 1581215) (lf 1597480) (lf 8560118002699601379364) (lf 1581215)) (node (lf 4362592287) (lf 9372080983420424912926) (lf 4362592287) (lf 4362592287)) (node (lf 6510338129) (lf 136351656640566) (lf 6510338129) (lf 6510338129)) (node (lf 8121147497) (lf 1130517868967493702) (lf 8121147497) (lf 8121147497))) (node (node (lf 15772000427) (lf 12215148598) (lf 9076843020541638803512) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 1080987063388209192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 9371954905720602493000) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 7231952413996934955016) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3260681) (lf 9002839845076273135624) (lf 155655)) (node (lf 1417261) (lf 1008906383028650038) (lf 9076897063737167347768) (lf 1417261)) (node (lf 57729259987013) (lf 1135039055815114792) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 9372062992111659581512) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122313) (lf 3506497) (lf 9076734909961325903884) (lf 1122313)) (node (lf 64325255864357) (lf 16107462768) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 9372062976718496792620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 828747552714588168) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1243022085866012676) (lf 3309941) (lf 7674593213570546450452) (lf 1243022085866012676)) (node (lf 11511308769138242404404) (lf 8264925058224903012382) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1108007568553853078) (lf 7527136372163099492404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329300533) (lf 1130494776001740822) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 303139) (lf 136350381572136) (lf 8560172045895129923620) (lf 303139)) (node (lf 4228243487) (lf 963864884028997672) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 9298122883533751631926) (lf 123709958095056) (lf 123709958095056)) (node (lf 8121131065) (lf 1044949473161969744) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1335443) (lf 3522845) (lf 9076842994153359736840) (lf 1335443)) (node (lf 130303739076749) (lf 1080969474624847936) (lf 8560226107782356140102) (lf 130303739076749)) (node (lf 114912455614661) (lf 98967589650476) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 9150666036628746534988) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3244363) (lf 9076473702282449567758) (lf 13624270987)) (node (lf 134702859460757) (lf 1117010363385823299) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085556937) (lf 9371765740242601426990) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324271) (lf 10402988040) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044239291965446) (lf 3408255) (lf 8781388851895389683734) (lf 10256777044239291965446)) (node (lf 1007677) (lf 7896026205547059920926) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 9371864822732938641460) (lf 1007711) (lf 1007711)) (node (lf 136905641205941) (lf 1130512369127571492) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517413499013) (lf 1008900880973979692) (lf 7674674288259443916838) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 12080021544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 9298059838636526469184) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 1099009161364930670) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 7674521151578461880332) (lf 11074084997)) (node (lf 12819226767) (lf 963880277192015939) (lf 134154378182736) (lf 12819226767)) (node (lf 1663051) (lf 9150449846254446313516) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 138554572243056) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 112161729912964) (lf 3375457) (lf 8781397854696597929998) (lf 112161729912964)) (node (lf 93696104730989123407855654) (lf 1144052854756982908) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443400389) (lf 7896125293534955274286) (lf 16443400389) (lf 16443400389)) (node (lf 1144045712696983726) (lf 1107970729880502284) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237141) (lf 918821190502998046) (lf 101165136543766) (lf 1237141)) (node (lf 1466523) (lf 9371846796239801221150) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 9298239976024551850036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113038991888536552793096246) (lf 1130533259983028262) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127005875364007) (lf 1008901980485435427) (lf 9076689888258703278118) (lf 127005875364007)) (node (lf 11953940561512800755778) (lf 1008911876090232872) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315693605) (lf 9150548936441364922432) (lf 7315693605) (lf 7315693605)) (node (lf 2089087) (lf 6051171642093026263048) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 7305739392490930634764) (lf 4764852231)) (node (lf 3691421747) (lf 1117004870861127756) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947084) (lf 117659287601196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 9298276029010826690656) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435940873) (lf 3178861) (lf 8560226076996030562318) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 1144001175226744862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986667591) (lf 8855446057362144362542) (lf 7986667591) (lf 7986667591)) (node (lf 16175177961) (lf 1130531059349127182) (lf 16175177961) (lf 16175177961))) (node (node (lf 156134677839884) (lf 95668450738216) (lf 9076897045045469675542) (lf 156134677839884)) (node (lf 1024061) (lf 9298122870339612098590) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 9298059833138968330294) (lf 6510338079) (lf 6510338079)) (node (lf 135805189939383) (lf 1130538758749208632) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112224777) (lf 963877534721294388) (lf 9002893914660080746552) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 1144026463994478632) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 123158724870216) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 6789140484234552836104) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 7674728314962298044424) (lf 1106053)) (node (lf 11068532857727317475340) (lf 1135007172595253302) (lf 8560181070686570725444) (lf 11068532857727317475340)) (node (lf 4899528713) (lf 7084333445201925619756) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 131955086458956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205152082650513412) (lf 3195205) (lf 6051198666989325418510) (lf 9740205152082650513412)) (node (lf 93091568025198314593337380) (lf 16644333688) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 7896017207143898185774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 1130511267736879112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925125) (lf 3424633) (lf 101165002326036) (lf 12147925125)) (node (lf 106115288719541) (lf 9371729702649489375262) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120885321) (lf 9298023803242437673012) (lf 8120885321) (lf 8120885321)) (node (lf 13724918087124272316468) (lf 1130512368188047382) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1351843) (lf 878297596391964716) (lf 8781541981979301953572) (lf 1351843)) (node (lf 12953575599) (lf 1144008871808172072) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 9298167919530025418806) (lf 827427) (lf 827427)) (node (lf 136905775554745) (lf 1130537660848177232) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 872488965) (lf 3473695) (lf 134149546344456) (lf 872488965)) (node (lf 61026049777679) (lf 1135014321366990912) (lf 9003056051943247773766) (lf 61026049777679)) (node (lf 114912455614601) (lf 9371756731943835041836) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 9372062994310682837068) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 106501) (lf 3539277) (lf 7231862345302922264590) (lf 106501)) (node (lf 9002857885867424759956) (lf 1144031966183538774) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 8265006131814288850990) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203907735787) (lf 1130494775330652172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546503) (lf 112161125400643) (lf 6789149499130388987926) (lf 10671546503)) (node (lf 417835) (lf 9371765731446508404766) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 136351522422836) (lf 1810635) (lf 1810635)) (node (lf 16980549813) (lf 1107975678689460260) (lf 16980549813) (lf 16980549813))) (node (node (lf 1026915284114751620) (lf 1116987276527599660) (lf 101166210285606) (lf 1026915284114751620)) (node (lf 1581247) (lf 864791188308672552) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 8265060184905422045248) (lf 1925283) (lf 1925283)) (node (lf 68727329366109) (lf 16375832692) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 6789140486433576091660) (lf 13221601413)) (node (lf 131403384938639) (lf 1144024264971190339) (lf 135255500439656) (lf 131403384938639)) (node (lf 15772246155) (lf 109962706092076) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 139654889193596) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154370575) (lf 3514795) (lf 7305739393590442262542) (lf 3154370575)) (node (lf 135802102669491) (lf 783713199668396062) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832672917) (lf 9298077843139431333934) (lf 14832672917) (lf 14832672917)) (node (lf 62129856913489) (lf 698139315632504846) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1515671) (lf 13087522846) (lf 107762206408726) (lf 1515671)) (node (lf 2056347) (lf 8855355976573503766558) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 7527136373262611120182) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672231) (lf 11141341222) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1035927981531652258) (lf 1135002774548742190) (lf 9076734924254977064998) (lf 1035927981531652258)) (node (lf 11953940561512599404548) (lf 13422362664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 9150666030031676768320) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544365527102) (lf 8559928836122088685576) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 79187223900077411688054791) (lf 3178809) (lf 9002839847275296391180) (lf 79187223900077411688054791)) (node (lf 16308936883) (lf 1144026466477916236) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 138550008840236) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 9372063014101892137072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 149538950201352) (lf 3309933) (lf 129751902421006) (lf 149538950201352)) (node (lf 9076653868811560468630) (lf 94568603549726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 9150666020136072118318) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 10403037198) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 100066497314856) (lf 7231871364596804927524) (lf 1302559)) (node (lf 12685058221) (lf 9298167906335885885470) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 8265060179407863906358) (lf 15101321431) (lf 15101321431)) (node (lf 9150697582724241866934) (lf 936856485035114564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10920940896786378424328) (lf 1135006073083625524) (lf 9002902921859335503928) (lf 10920940896786378424328)) (node (lf 127008023060679) (lf 16643981352) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 139651399532616) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 90169080578056) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 7674737322161552801800) (lf 1597573)) (node (lf 11611234445) (lf 918839882200670272) (lf 8560226106682844512324) (lf 11611234445)) (node (lf 44535120437257) (lf 7895990184446622285868) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 8265105227498765598796) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1138699) (lf 3342661) (lf 6051207674188580175886) (lf 1138699)) (node (lf 99517816152213) (lf 16912449603) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 7084369475098456277038) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1130517864806744072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 3375485) (lf 127553281785876) (lf 1237015)) (node (lf 16711622839) (lf 8264952079822667284510) (lf 16711622839) (lf 16711622839)) (node (lf 189124053827670) (lf 8265042163909842763828) (lf 189124053827670) (lf 189124053827670)) (node (lf 136905641320629) (lf 10067337238) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1351717) (lf 900827139401121836) (lf 9076843009546522525732) (lf 1351717)) (node (lf 12819292319) (lf 963865983540641832) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 9298276005921082507318) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 1130533264412213352) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 6124958620587021942796) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 918844280247222339) (lf 130855172161606) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 7896026213243641315372) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 136353804124246) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167751181) (lf 3277145) (lf 9076536752677232869390) (lf 5167751181)) (node (lf 1499191) (lf 1117024659922944112) (lf 1499191) (lf 1499191)) (node (lf 1080987069898653896) (lf 7527172397661583638574) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735727) (lf 891797947766325260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 774708756708950046) (lf 8560036930209727168534) (lf 14429642887)) (node (lf 1548459) (lf 9150449838557864919070) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 8855401024664405458996) (lf 1827019) (lf 1827019)) (node (lf 69827109511255) (lf 1130504672680280102) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 30239724216359) (lf 819750800632234030) (lf 8707745999584586399782) (lf 30239724216359)) (node (lf 581699) (lf 963870381587218472) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 9371864829330008408128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852565098911132447113276) (lf 5239505895649074839560) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7231862348606289805445) (lf 3506477) (lf 9002749775282748817420) (lf 7231862348606289805445)) (node (lf 16174817455) (lf 963882476215304227) (lf 135256305746036) (lf 16174817455)) (node (lf 59928551710733) (lf 9371846803936382615596) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 9150666042126304673878) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 3228003) (lf 101164599672846) (lf 783713206178758790)) (node (lf 135802102669479) (lf 900806791724859422) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960373522580) (lf 131953073193006) (lf 120960373522580) (lf 120960373522580)) (node (lf 1657386792662138960) (lf 1130494775464869902) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12416360585) (lf 1116982328389730334) (lf 9076689879462610255894) (lf 12416360585)) (node (lf 4362575917) (lf 117658348077086) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 9150449851752004452406) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440055) (lf 936849887965347896) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 31338833174565) (lf 864790095440904244) (lf 127554489745446) (lf 31338833174565)) (node (lf 15369576645) (lf 1135017065582231592) (lf 15369576645) (lf 15369576645)) (node (lf 16443613413) (lf 9372081002112122585152) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678910) (lf 6051207670890045292552) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 9002893890470824935436) (lf 13355786375)) (node (lf 1482805) (lf 14362632278) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 9371909854331165917228) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 1130480481410842632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 3244399) (lf 82473304375316) (lf 14161191059)) (node (lf 66524279136309) (lf 9150359766565317345310) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 7379517383576880857140) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 828747553519894548) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546511) (lf 112161125400616) (lf 91270471270436) (lf 10671546511)) (node (lf 1564735) (lf 9372026940224896368670) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 117659958689846) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393833) (lf 13154607172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 90068884478223274941366282) (lf 864791194952532022) (lf 9002947957855609290808) (lf 90068884478223274941366282)) (node (lf 1035945575462789314) (lf 1080981565829988392) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 9298122893429356281928) (lf 7986798631) (lf 7986798631)) (node (lf 3449251) (lf 8560036922513145774088) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 108860778528776) (lf 1597575)) (node (lf 15906218149) (lf 12885450816) (lf 127556503011396) (lf 15906218149)) (node (lf 7047094345) (lf 9297942734051098345516) (lf 7047094345) (lf 7047094345)) (node (lf 62129453998121) (lf 8855446073854818779212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033287691) (lf 3260743) (lf 7305586271203111387150) (lf 5033287691)) (node (lf 134702859493557) (lf 17047249022) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 7896026214343152943150) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 1071941932593037320) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371463) (lf 3506557) (lf 7231862349700968775702) (lf 47830836371463)) (node (lf 1116998273120780468) (lf 9371756724247253647390) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 9371846808334429126708) (lf 778333) (lf 778333)) (node (lf 139104933028069) (lf 828752501791981604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274414894044227608610) (lf 11544059948) (lf 134151425392676) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 1135002771930857512) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 109964048269376) (lf 1876163) (lf 1876163)) (node (lf 136905574121656) (lf 15570526312) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 78074720927756) (lf 4630683653)) (node (lf 16040452267) (lf 13422362691) (lf 9003056057440805912656) (lf 16040452267)) (node (lf 8560226109437932765320) (lf 7379562415175108132908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 136354475212896) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112159649513604) (lf 3391835) (lf 7305658328797149446158) (lf 112159649513604)) (node (lf 65424767508503) (lf 1135043456478969976) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990867) (lf 9150485876150976970798) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017710) (lf 1044920335097200652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488007) (lf 819744752982736926) (lf 91269531746326) (lf 100615985488007)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 9150593965840568942644) (lf 2056403) (lf 2056403)) (node (lf 69826975260727) (lf 936839992360697894) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88859811084653856798556166) (lf 11678277678) (lf 7674737338654227218470) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1135007169977434152) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 136352327729216) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703804) (lf 7674476113383164837896) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 7674593209172499939340) (lf 2617319431)) (node (lf 131954281660588) (lf 1008918479804039244) (lf 131954281660588) (lf 131954281660588)) (node (lf 59928551661581) (lf 8855355984270085161004) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 9372081014206750490710) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95668115988614) (lf 3211625) (lf 8707754993589701623822) (lf 95668115988614)) (node (lf 135801968418967) (lf 1008893184392364062) (lf 135801968418967) (lf 135801968418967)) (node (lf 134155184144532) (lf 8265105211006091182126) (lf 134155184144532) (lf 134155184144532)) (node (lf 16175194349) (lf 891797947900542990) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 1144003926154002462) (lf 9076843001849941131286) (lf 1269907)) (node (lf 499765) (lf 138549069316126) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 7896107283534492270646) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 1130533261190987832) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57728185999399) (lf 12080930868) (lf 134151559610406) (lf 57728185999399)) (node (lf 8412634141899923931268) (lf 1008918473160097832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8855355999663247949896) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 7674521149379438624776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 9076689873965052117004) (lf 11208417415)) (node (lf 29140480991253) (lf 15033720928) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 9371954890327439704108) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 738675560167014408) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7305649324896429572116) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 7379481342685233922078) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951430) (lf 8855256909476329340980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 9933119508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843359) (lf 117658683621416) (lf 9002839860469435924516) (lf 1843359)) (node (lf 8523358271) (lf 819749693805658152) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 138550679928886) (lf 6510321745) (lf 6510321745)) (node (lf 66528440295481) (lf 1130531063107223622) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745452171) (lf 12214362166) (lf 127555697705016) (lf 11745452171)) (node (lf 1035945575395639430) (lf 1117015860944044072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 9150666034429723279432) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 7305739390291907379208) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3293449) (lf 9076626821371245559816) (lf 286727)) (node (lf 59926403964965) (lf 1008913531129298998) (lf 134152767569976) (lf 59926403964965)) (node (lf 40136939708425) (lf 1144046255204073512) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 9372081006510169096264) (lf 16577781959) (lf 16577781959))) (node (node (lf 2751537159) (lf 3522881) (lf 114358605185036) (lf 2751537159)) (node (lf 64325255864341) (lf 16107044931) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 9372080991117006307372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 828737106481709064) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147925139) (lf 3252619) (lf 8560036929110215540756) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 8855220868584682405918) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798001593970114710) (lf 105565196386356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936103172250681444) (lf 828747553654112278) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 319523) (lf 138549404860456) (lf 107763145932836) (lf 319523)) (node (lf 8523341871) (lf 1008900880973791272) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 9371909859828724056118) (lf 843877) (lf 843877)) (node (lf 8121032761) (lf 1130531063778312272) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597587) (lf 3359007) (lf 127552476479496) (lf 1597587)) (node (lf 8707709974640019669132) (lf 1116998271643877440) (lf 8707800060372300988486) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 8264952087519248678956) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 9298239989218691383372) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 82472901722126) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 1135024764781297750) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579145) (lf 7379562416274619760686) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438291503) (lf 16845438984) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3506559) (lf 9002749780780306956310) (lf 10671546515)) (node (lf 516147) (lf 8264961087021922041886) (lf 516147) (lf 516147)) (node (lf 12765696389844770111562) (lf 117659824472116) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16712114357) (lf 1044925283906158628) (lf 16712114357) (lf 16712114357))) (node (node (lf 125906229502117) (lf 1008913530458210348) (lf 8560118003799113007142) (lf 125906229502117)) (node (lf 175926223028284) (lf 1008905279020367912) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 9371846814931498893376) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 1108016360619688046) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 9076473701182937939980) (lf 13221568645)) (node (lf 16040583343) (lf 1135017065582231619) (lf 135253889826896) (lf 16040583343)) (node (lf 12175328511995280900106) (lf 9298023798844391161900) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1925227) (lf 139654083887216) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3408225) (lf 9076545759876487626766) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1144052852273938499) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14161584277) (lf 8265060175009817395246) (lf 14161584277) (lf 14161584277)) (node (lf 1974385) (lf 1130538755796418572) (lf 1974385) (lf 1974385))) (node (node (lf 10134659209) (lf 918841536971112478) (lf 7305793441184017317910) (lf 10134659209)) (node (lf 2056371) (lf 112160789856286) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 9372026952319524274228) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672243) (lf 1071947981182058534) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005338427527) (lf 1008901980485607470) (lf 108862791794726) (lf 127005338427527)) (node (lf 11953832472922519257092) (lf 1080969471201902632) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852564549) (lf 8855446067257749012544) (lf 7852564549) (lf 7852564549)) (node (lf 69826975227967) (lf 6124958618387998687240) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617434119) (lf 3359031) (lf 7674674273965792755724) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 1135019267223158860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939107644646129676) (lf 123156845821996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429645) (lf 9372063005305799114848) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5435924489) (lf 3195245) (lf 9076734911060837531662) (lf 5435924489)) (node (lf 9076653869361651925142) (lf 6641602572536254922782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839052823) (lf 9150593962542034059310) (lf 5839052823) (lf 5839052823)) (node (lf 16175177937) (lf 1071941932995690510) (lf 16175177937) (lf 16175177937))) (node (node (lf 156136825651220) (lf 107214061027368) (lf 134150485868566) (lf 156136825651220)) (node (lf 12953559221) (lf 9371909846634584522782) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 9371846809433940754486) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 12349300792) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 57728185999369) (lf 1008905283517022260) (lf 107764488110136) (lf 57728185999369)) (node (lf 12027736542807803314182) (lf 14362001448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986815079) (lf 131954818023496) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 8560172030501967134728) (lf 1138821)) (node (lf 11068532865973856059404) (lf 1135007169977540662) (lf 8707755023276515573828) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 7379481350381815316524) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 136353133035596) (lf 1908841) (lf 1908841))) (node (node (lf 13490004103) (lf 3227973) (lf 6124985643284297842702) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 16643981379) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 8264952088618760306734) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 891797947497889800) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220741) (lf 3449251) (lf 8560181044298291658772) (lf 1220741)) (node (lf 12416639157) (lf 7379508364282998194206) (lf 12416639157) (lf 12416639157)) (node (lf 8120967241) (lf 9371810779537410097204) (lf 8120967241) (lf 8120967241)) (node (lf 13724936103172250566708) (lf 1130531059885998102) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1368227) (lf 810742501865848876) (lf 9076689887159191650340) (lf 1368227)) (node (lf 12953575583) (lf 900815587817930792) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 9371954895824997842998) (lf 942183) (lf 942183)) (node (lf 136905775456441) (lf 1130538760359821392) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 135249057988616) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 1144019869408149568) (lf 9076843028238220197958) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 7379517379178834346028) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 9372081008709192351820) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 368653) (lf 3244369) (lf 7305649321597894688782) (lf 368653)) (node (lf 9002839869819446395028) (lf 1117015865977405536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131955422757064) (lf 8855301942174068244526) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192090799) (lf 828747552983023628) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282224791) (lf 136350381572163) (lf 7231871356900223533078) (lf 12282224791)) (node (lf 11585104751533025017898) (lf 7379562407478526738462) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056413) (lf 138550545711156) (lf 2056413) (lf 2056413)) (node (lf 16443547829) (lf 11007123492) (lf 16443547829) (lf 16443547829))) (node (node (lf 1026919682161262724) (lf 1144008874291871788) (lf 7305793449980110340134) (lf 1026919682161262724)) (node (lf 1581245) (lf 900819985864507432) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 8855355995265201438784) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347516) (lf 16846323828) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 7231862344203410636812) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 13691543628) (lf 134156257230956) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 7896107278036934131756) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 8855446079352376918102) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3539297) (lf 7674674275065304383502) (lf 9961448981879698046982)) (node (lf 105015777091751) (lf 810734797835272222) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482261) (lf 9371864819434403758126) (lf 16443482261) (lf 16443482261)) (node (lf 62129722695761) (lf 738675560569667598) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416376969) (lf 963857187447791646) (lf 7674737329858134196246) (lf 12416376969)) (node (lf 9224227824150015983770) (lf 9150503881753393463326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 105565330604086) (lf 761933) (lf 761933)) (node (lf 140204444672215) (lf 16845684774) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1035923583015338118) (lf 1135014320159031342) (lf 114360350015526) (lf 1035923583015338118)) (node (lf 13758963909) (lf 963880277192015912) (lf 13758963909) (lf 13758963909)) (node (lf 16443580645) (lf 9298239982621621616704) (lf 16443580645) (lf 16443580645)) (node (lf 115457101795695841518534718) (lf 78074452492296) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 9076626823570268815372) (lf 9597689991)) (node (lf 12282388627) (lf 1144026463994478659) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 139649520484396) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824868412175078228012) (lf 9372081028500401651824) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 149538950184968) (lf 3342701) (lf 135249460641806) (lf 149538950184968)) (node (lf 1515577) (lf 7895981169550786134046) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 9298239972726016966702) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 16845488142) (lf 7986913395) (lf 7986913395))) (node (node (lf 1288063580368977934) (lf 100060054863912) (lf 7305658340891777351716) (lf 1288063580368977934)) (node (lf 16980091061) (lf 9371954882630858309662) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 8855355989767643299894) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 1130517868833275972) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400875) (lf 1135006070465912884) (lf 9076689898154307928120) (lf 1400875)) (node (lf 118210990497927) (lf 16912449576) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 8265105225299742343240) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 6789149491433807593480) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 8560181037701221892104) (lf 1138823)) (node (lf 15906218155) (lf 918841539252813888) (lf 8707800059272789360708) (lf 15906218155)) (node (lf 7047028805) (lf 8264925065921484406828) (lf 7047028805) (lf 7047028805)) (node (lf 57731139051561) (lf 8855401037858544992332) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1006739467) (lf 3162439) (lf 6124994650483552600078) (lf 1006739467)) (node (lf 134702322573477) (lf 16913031292) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 7379517380278345973806) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368015970476) (lf 1044920334828765192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 30238650327059) (lf 3391869) (lf 129752305074196) (lf 30238650327059)) (node (lf 12953526453) (lf 8855247890182446678046) (lf 12953526453) (lf 12953526453)) (node (lf 189124053745736) (lf 8855337974269622157364) (lf 189124053745736) (lf 189124053745736)) (node (lf 16980549875) (lf 16845553686) (lf 16980549875) (lf 16980549875))) (node (node (lf 29140078370853) (lf 918828892922937388) (lf 127554355527716) (lf 29140078370853)) (node (lf 17114325175) (lf 1008901980485435432) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 9372062982216054931510) (lf 1892581) (lf 1892581)) (node (lf 136905708437688) (lf 1071984265065775208) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 6789041407241773760524) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 918844288233209928) (lf 9076897071433748742214) (lf 11142328850567594819598)) (node (lf 128107132035209) (lf 8264961094718503436332) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 138552827412566) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3293529) (lf 90169483231246) (lf 112711552835723)) (node (lf 31339772796967) (lf 1135039058432458864) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 109962840309806) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 1130512367516958732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429905047) (lf 783715955963707422) (lf 8707610882799672016918) (lf 14429905047)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 9298122882434240004148) (lf 2056415) (lf 2056415)) (node (lf 69827109511223) (lf 1130511269750145062) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239321546759) (lf 864786796906020910) (lf 8781532975879558823974) (lf 30239321546759)) (node (lf 614467) (lf 1008906378532012072) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 117660629778496) (lf 1876069) (lf 1876069)) (node (lf 139104664527069) (lf 5534653800828964536328) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1105927) (lf 3522861) (lf 9076536751577721241612) (lf 1105927)) (node (lf 16174817453) (lf 963882476215304259) (lf 16174817453) (lf 16174817453)) (node (lf 59928820162629) (lf 112161729380396) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 9298239994716249522262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86871016292486) (lf 3309923) (lf 7305793436785970806798) (lf 86871016292486)) (node (lf 135802102669463) (lf 918821190502776862) (lf 135802102669463) (lf 135802102669463)) (node (lf 134155184259220) (lf 136351119769646) (lf 134155184259220) (lf 134155184259220)) (node (lf 1657386792527921232) (lf 828747553117241358) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1515657) (lf 1116979577060089886) (lf 108861718052886) (lf 1515657)) (node (lf 532541) (lf 123155906297886) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 9298023804341949300790) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 1130517868027969592) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 22542605918217) (lf 900818892459933748) (lf 9076861025044543668262) (lf 22542605918217)) (node (lf 13490495621) (lf 1144024264971190312) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 112163608428616) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443547838) (lf 6124994647185017716744) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 107761535320076) (lf 10134610055)) (node (lf 31339638579237) (lf 14362001475) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 8855446056262632734764) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 698136016694919176) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013723795) (lf 3285391) (lf 6125057704176870785044) (lf 12013723795)) (node (lf 35737953558569) (lf 9297933719155262193694) (lf 35737953558569) (lf 35737953558569)) (node (lf 122609976533143) (lf 100067638165556) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 1130504671472320532) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579343) (lf 1335336) (lf 7231952429390097743908) (lf 14966579343)) (node (lf 4362592311) (lf 9298275992726942973982) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 123157516910646) (lf 17114587295) (lf 17114587295)) (node (lf 8121147509) (lf 13154345028) (lf 8121147509) (lf 8121147509))) (node (node (lf 11745468587) (lf 900819991971561526) (lf 114361557975096) (lf 11745468587)) (node (lf 963880284776317062) (lf 1117010363385823272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 9371909869724328706120) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 9076545756577952743432) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3440925) (lf 8560226073697495678984) (lf 1204363)) (node (lf 12684992653) (lf 13087801408) (lf 129755526299716) (lf 12684992653)) (node (lf 5436416009) (lf 9371729710346070769708) (lf 5436416009) (lf 5436416009)) (node (lf 66527500509225) (lf 9150593979034708475980) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9597722763) (lf 3293511) (lf 7674521152677973508110) (lf 9597722763)) (node (lf 101716973625493) (lf 1008923975214694486) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 8264961095818015064110) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574827) (lf 1130534357481406472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47832447049751) (lf 3539325) (lf 7305649325995941199894) (lf 47832447049751)) (node (lf 516157) (lf 7084369466302363254814) (lf 516157) (lf 516157)) (node (lf 761931) (lf 112162266251316) (lf 761931) (lf 761931)) (node (lf 16980582645) (lf 828752499644497956) (lf 16980582645) (lf 16980582645))) (node (node (lf 88255274378863047984037892) (lf 13087637548) (lf 135250937036836) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1144009971319816232) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 7896107289032050409536) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 16846225512) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 7674512144379207122956) (lf 4630814725)) (node (lf 12819226791) (lf 13423370312) (lf 127557308317776) (lf 12819226791)) (node (lf 1044945627757707400) (lf 7527136367765052981292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 138553498501216) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 3490139) (lf 7674593210272011567118) (lf 918828891447050372)) (node (lf 30239992635415) (lf 1144050655733727352) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 9298059828740921819182) (lf 1728659) (lf 1728659)) (node (lf 1080995317913796782) (lf 1130531059214909452) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532423) (lf 864780749256523806) (lf 7305739397988488773654) (lf 118208171532423)) (node (lf 1564827) (lf 7896107270340352737310) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 9298167918430513791028) (lf 1728667) (lf 1728667)) (node (lf 69826975162455) (lf 1130517866820010022) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88859811120682653817520134) (lf 11677491246) (lf 8560181054193896308774) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1144014369366392872) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 138551351017536) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054572732) (lf 8559919828922833928200) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 8560036924712169029644) (lf 4764803079)) (node (lf 16107700398) (lf 1080976068271767587) (lf 16107700398) (lf 16107700398)) (node (lf 100344827939109294114947140) (lf 9150503889449974857772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930661) (lf 9150666047623862812768) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 783713206178758790) (lf 3260777) (lf 8781541969884674048014) (lf 783713206178758790)) (node (lf 105015642742935) (lf 1080950779504033822) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 8855401021365870575662) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 1130512367651176462) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269899) (lf 1144021518340046878) (lf 127553416003606) (lf 1269899)) (node (lf 8389107765) (lf 139648580960286) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 8265042165009354391606) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 1071957876786708536) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112241161) (lf 12080144436) (lf 135251071254566) (lf 57727112241161)) (node (lf 1630279) (lf 1080976068271767592) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 9298077857433082495048) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 8559964864919107715080) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 108861046964236) (lf 13355901063)) (node (lf 64324987412517) (lf 15033172035) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793800333) (lf 9150666019036560490540) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 1130493675550572552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 3195253) (lf 8560027921910960783380) (lf 1220629)) (node (lf 66524816023605) (lf 7527055295275178770462) (lf 66524816023605) (lf 66524816023605)) (node (lf 999917328870719638) (lf 9297978767246163886132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 16845537300) (lf 2007157) (lf 2007157))) (node (node (lf 1843393) (lf 123156241842216) (lf 9076626836764408348708) (lf 1843393)) (node (lf 4228309039) (lf 864785690750451752) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 139650191573046) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8121147449) (lf 1130538759688732742) (lf 8121147449) (lf 8121147449))) (node (node (lf 15772016811) (lf 963870386754863158) (lf 9003074058645175894072) (lf 15772016811)) (node (lf 1646665) (lf 1135030259721961512) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9298239987019668127816) (lf 15638257831) (lf 15638257831)) (node (lf 3490055) (lf 7674674271766769500168) (lf 3490055) (lf 3490055)))))))
set_option maxRecDepth 524288 in
private def p39089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9c0c047ed8fda2412478cee91dce1512468c627034220d446e4815884a4c5a3efc5df00a60f72354c5ed0012001c2dc86c90c92189c46d87df11a223c42ca873d0d510586461889281f303e415a80e700b6017402f805702c220548a792ed22652056073805d00be015c0a688150ffa46f240ac0e70112017402c805725da42fc8d2817501aa007c0a184df09f6475a0b0c0f9056a016c02e805f00ae4ca40b091310ffb063c0e54161856a03e4994805b00ba016402b92ed212e036c0bd931d226a05840a9912d264644e4370825e82c3015c15a92ed00b6017498e91350b7a4bec0438089010a0024002800102b243cc17783cb11221fa440a810504ca02c40b082c32616219c89d87fd0c0e21f412f93170742129c5e05329829a4ca4993932aa65b041440e8516906b244c41a532b810e022402e805f00b2015c85e90cd031e074c30285ff21be2b2c86d532980ae4bb41de80870112017402c80570012000498e9327217243042de878715960f2c862888d0c061f8c1fe88b309be145a993c17501b54c9637a876ca647021c0448acaa63b10ac973c5fd262d20ee2f285bd000e000497386270166238c0cf87f18fe220ea98ac0870112017c02c8057031e090c12090df219a2b2c86d85ff03a14c4e0af80a6a59f2b2c86252c9847e08e41a74acb801200042de85e50f0e4c7207cc3c3056a017402c808500ae4c5496780f902fa12b42588acb0dce05d4964931308ba430a967c0e7010e022402d805d00be016484f814d259e4c8c86c824123794c8e02b800900020ef41fb931709f6178c30585fd239a47243bd931f8b7a4c7631392c707954b3e1e180e7011201740428057088610ec2fe83bd07fa137c27d9313234a475e8e6877f23a302c496740f981f22b2e02c805b214e016c02e8241227903e698a8acb010e02240a691d10b06160407c931d095d03e61e182b500ba017c02c808500ae03e48eb93132179475e02e805f0482471a07cc3c3056a017402c808500ae0ef421591d7263e050c98983fd003e057407c8ed50b42113c2a2531f80ae017415a91d7010e022402c84fb263e430486380b126154c7e1e182b5010a015c98951d7a58a090406b92d3003e050c2788f4f0a8947461e182b5010e017402c808500ae12b425886e704a61ba4989843f21920ad406b801f028613ec3cd931f08ba02cc8eb91d10ef62e2298fcbc117c20be48d6531b91ee22d2969c0a501ad209e9698826a62b0f0c15a80e700b6017402f8059010a015c98a931b213e05d4098931f21b24c861de83f6a13f427c1209132a63f05d498990bea63705f40438089263612cc98ec253015e2e0298dc4510786016c02e808500ae4b24989913ca5930f0c043808900ba017c02c808500ae05d4098814d262642f485c83bd08560ff486085e30f0e4b2298bc3bd07f14c5615a80e701524c542aa83c3010e022402e805f00b2015c98b84850896035c86c90bf2633063c96e5317894a2f3298acacb03014c4e0c79312a60b0ef49824acb82f6021c07392fb015e016402d817f15954c4e0e885ff0c1610fa988c5510a9631ea987c01f02854bfe97f8826959709445658b8702de152c2b292d9a5b2209a986c64f0d754c2e3bd85e725914c26120909aa60f1e940e986050c121f6a982c60b07f14c0e30481d0a603063c0e952fba5f6021c1bb8bc2a5ff248c46252fd8212043c01452fb810e02bc1c0837f02f62c041c08acaa5f316a439852f78ab2135297ac60725e70ef41fe52f1a5aa15fa565c25115954bbe1de860b07f94bb60c7860b03a54bae446891310dd4ba62aa84a509094b9e2f292c8a5cb23dc40a48e9920e23a2971c5550909207640e8812a5c31e8c3e052df9226223296ec60b03a14b6e95488c690a3246442852d98ffa4b5e462857ea5ab245c46352d392462452968c893118620e2967c00900020f1c966c5172597223440ec91311651fce3f9881d02cd1f563d287d4a593002400085bd0792189c963c88d12262372962c15b02be035a938c59524e22392322c70306be1ec2321c6430b2e1912961c5a30b521aea960c5970b321aea95fc7f912394af6300876891f7044c1ed84dc8fef1fdc47d529b86c24a6a95dc92112294abe1ae92aea5730bb495bc343049d4ad60c88193069d4ace2258544a5631e8c1b8868f0f854a3e3cf928ea55f1e7c2a887030f614a461bb9290a55b1fdc40880eaa55721fc954c91910394a9e94983a2a54b21fc430c91910c14a8e1df83c10a894a861b1855124c94a0e94186d6a53f03fc37f84d6a53b198c107529b8aa2198c3d9529984d24a5e0fb836d069d4a562a88166a527245c43f529184ca0b1a947c5510f611b0e488883c8d831b042d086c281b7036c00b80dca51b21f41d1528b9252221e1d187fb8ff6221a944c7df11a2165242ec8fd10b921664918858a50f12ec26b52858da61ecc941c8f9122f246448b528180de035a93fc37b074e49f60b9927b90fa49e64918826a4ef05cc93ac927105f2334417492192462482939c59511b649c648888d0a4df0e9c936c921124621f2935c56516b549a61bc926786ae0e9c057888502d21fe63fc8822a4cb02bc0b4926381d6498640e8919101d0eae05780b118bd0ea61d5831f0751497e2a5835702cd49762b2925b86f605c292cc4490905495e72184951c1d) (ReplayFast.packedGroup 6 0x67a3d7c79f0f5d44ce1d985bd08260f2210bc217069d44c614185bf00760682897c5bd082e189a884c307107b20f4488886ca20f1cb43df5105826215d40bc40c58aee0e743ec40c18182003c0625103892e03aa879c559079e121286fc7a50ae61d8c3eb48b586f222d286ec7290e2e16d286bc3630cd21eca866c3590a92158485ec57f074e1f0646588cd1109147e3d283910ade1f5c300836b0aae1f04327909288d315bc84f446388c6147c23450a38f46156c38f87c2a14315343309284a13f1e941c887d8a13715743e050938f461efc3e086f50baa16d279bc18d008a177415081ae8fc7200c3f0c00b0fc61f8276fc653089d0ff603f83fc95971e943a387d70a661bf2468c57f0f9a21c649088c487fb0ef427d860707f91f6e1cd847889ef16fc0cf4007831e0b4c0e84001800e016c000805f22ad132e18a879a81bb0e5c3ea4001800e039c02d805d00b2015c0009133213e1312000c05d0002001c02d913c8003001c000805700b2016c06e84c58c1609160c781ce847f1b8436040dd8482090c85140018c16063c02b81cf000e016c02c8057048200043b99319011242843c3909905aa1dec85240898dd210ac32140018482001c30580870112016c02c8057263a4c5c85084250bca000484d400781ce017402f805900ae091400390d901ba46f2003c24500ba017c00391c683971314265854481f315e40c04007848a017c02c8057031e3cdc00390df048618140e74007800e091402f80591e6e03e416982e1219a1dfc87040f9800e091479b818f00be016402b814d219a1dfc98190e0800f091402f80591e6e063c02b80f91076436c0e781cb0b2e0b4c16f82d9219a017c02c8edf1dba021c044814521262b2c438800721ae0d3c85788d1042606b207cc05f048a016479b8edf1dba063c07c823f217a0b4c16c90cd25920ebc02f80591dbe3b740438089028a424c43890db0dd2098494c8219215e13dc14187db21ad21c6043808900be0164565800721ae42bc46885df10e142f61228f3701f2063c043808900be016402b814d262a435c5d78bbb03a210c4304879a9e6f015c06ec17501b920ee0c785ff039d1f6e2188ba081bb090406e44f1803e035a000c00900024c7a122c7db01ce017412291ce87ef15642444245829a1f6c02e805900ae091485c83f70efe1e1c86390c109f620ea1fbc7db00b20174122814d21720fdc2784ee98e4e1e6241dc3bd085617f41fd44f180b201747688ed5077a021c0448057263a13c41fe90c12176180c96743f78fb6016402e82451da23b54044805709be474427890ba848b05343ed83bd01f2021c02e8057263a09141fb83fd0c0e20ec8d3877b235520ee3c3877f23a50fde09b8bb2848b015c0ba80d70042007c00793270492091498e814d028a1f6c1de80f9010e022402e8ee907fa0fdc0a185970c0e10941728269035e3cdc8d091a7235220ec8b54f37a17a3cdc8d9910709ee45c285ed1b7221213dc8b94f379e6e440c41d90f69e6f001c565916c9dd3015c98e814d09f604dc3cd8bba9dcf09a417248b586b20e9a438c2190359205641a886e8fd31fa445a85168fb7015c773860b077a04dc1fe46a9831e074227bc5cb0012000414183cb25d60c1a23cc7a50fb511ce47b887081f30ad4073805b00ba017c02c805701f211cc23c909d09ee44c223cc2b500b6017402c805708f244cc84f92ec88f30ef415a805b00ba016402b8479225e3c0c84b8f05084a0fdc77493170c06181c89c913b1e6e44dc35480dd01b205dc0528f3c8d53017402d8057263a44d4043808904521dec354447980b6016402b860b25da20549844473856a039c02e805f00b2015c23c847321b246f427bc2410ff911ce23c805d00be016427b90bd264e017402f847909ee03e423991ae89f30eec0c68053005111ce02e805f00b242f412491c3045205d415a80870112015c06b814d003e468c0a184730b0213e48e2877f21ba470435491bf0dd210c425950dd88ea1b9c2584473856a015c02e805f00b242f40ba80d7003e050c9698f3b1e7212ec2a2858308e612c47a5c25503013cf625d854489ef0ad402b818f039611e407c805f00b2090486b822900b2017c12184f721bd2346043808900be01640298051215e001c84944f7831e0ad4043808900be016402b8145029a424c86681d10b2e168430485ff21c2436c3bf86a921ba11d43738695043a42bc003c283000e00042f287870b7e234223cc0f9056a039c02e805900ae11e497684f7264e42fa27bc2b525da4c9c85d8ed51da213c621283bd262e0fdc2cb85a109ee13c4774854508d6113c00783dc9dd3160c23984ac88f33ba407c80e70112017402c8145029a11e48d890bf220a46940ba8f3f1e7a0ad402b80d725a6007c0a184df09ee13ec27891cd0a8a1dfc7a550c5884e4b9a7a5c4cb000a0a1c8e54479829a08a4043808900ba016423c90bb21721094043808900ba016402b931d262e430430186070f0e431486386a921863cde23a86e7095d11e60a68229077a0ad402b81750492035c969931d258a003c00f814309ee13ec2788479084a4c5c2cb83dd08ea11cc2a28f491e6a3d0c7a58f450f0e1aa223cd1b71e6e46848d991b90a8a1e1c3548583236a1b9c23c84b09dd30ad4773c0572631001600280012659204e4898812920b)) (q (ReplayFast.packedGroup 6 0x4d162b79344a20b056c8824edf877e3b7a84dc7a3213544c60f19130800f01f400340fd82ba03f237ec7a70df9080e0c882028fa71e943e947d78f4a1f5a3ecc7a50fb107360c781cc889f0efc22741b1831a06c20d7c18d035d06ae0c681aa835b06340d646578f52195a3dfc7a30f7d1ef63d187bc8f771e8c3dd43fb877a0fea139c19304e506a60c681a882f3056c0bc47c38f461f0a947c365251d0f761dd83dca60701f498144fb8c0e13ea9c2c07d27094ece03c93b2a1bf0e5c86f40c58f4a0312976c08125d91f7e1dd87dea56315749585421a2de460c2f59404a83f019403590a8a6e311dc1ee43e38bd20ed49b883e2a83b12ec27e541b824e00a2a02c4172809500637a8770837f17ac0c39401037d506614c834e839f01cc0c78241039d505e2149316a82b4eec9b654138d9218829aac067030e4edc9a893548797105c1e554118c0e4c5aa07c075262d503601e83caa817180c98b53ab8bae4eaa94cc25f252e098243cc3932531208e411832f119a21e2a04c0732729211643d8844a78307749e040a788960eec0c781c5048608e412085b5014e120432b54078c02193c2da5405807a44bc96383caa80707743be92fb280346f43135303831e0b8498147e18fc222629ffc18f05aa18240e641d1831e07440e782cb25914e560c7939487970ecc2de83caa7fb00cc04653fb82da06029fcd2ab07414f261da93c8a6a7182416a9352a677088c13044cd899a4cea9fbc4e71bc54fd60c3822d03794fce1d983caa7e3061c0df53c1830e17ac9e05383830e4e9c116938283a701f40c782e103a54cfe2dd8781267d0b4e0c782d2a5bb00bc04642d385a64b729f7c07b25e54e563049394a7db02049775331a66220229d4c4f5275113ee1de807f09f60fea9f5c55909ad23462b188d092271b7c31f48e79226239a9f4c04701254f9e2e3870ca7cb076c15d910925f523d648388f490e7248c439832ea7c70ec413053e181e200f408253df847a0d3a9eec36d05614f6e37a8766a7b3173432786d90d290f961da83e4a7af166431e53d586de0aa29e9c2b9270d22361d9888c87f30ef42fe842f07f1242e0c792dc89bb1d5c17444d989b214ac26e488d807a145c45988b71226230c446890b0796162c3a253bd80d64ef29e8c7570a054f3e2cc86bea79b17ec31e53cb8a7614d427e53c989ce0fa29e3c59b0ecd4f1621a939ca78700f407883cb0246222c40bc911102d4c3e98780d48b1b16342c393c1857206fa9d5c3bb009a4eaa9dfc2b502454ef69c0937925f7061c97d53bb911a244c459851aa773192433653b781e2048a9dac17501ad4ece120883aa76316942d38028a6f34de444f53af80ba02329d6c88d1226200c04653ab89020f7223fc47f08e215129d4c4ef0a894e9e2f783e6a74b1d1c2da53a380be4e029d0c4270c7d234e48988d30b29224e34886950f72085a3f6c7ed11254e7e2fe8427273b1744320539b813e03629ccc5cd0c794e5e0c3805d25f717d497d539585aa07429c9c64f0d7d4e4636c85f90d7d4c3636c930ca71f4aa4414538d83fe0d3a8e0d1c111194e2e019936ca713061c2fa82c1037d4e1e0c385f7037d4e162ff8006a707227c9bc81bca7030ed42f984e507d14dfe121883a91c7238c422535b8bd60ae43c3935b237a4dd29bec21f042a0d3a9bdd2df11314de64618842a6ef14d424140bf8446120405f53758b72189a9b9c6010ee216a436253718c4e4dbe8b988daa6db0ecc2e383ca8a0b1da435b85b48a07140c2998504a60b0204982536b897614029b4c6f50bb616d29b3c049263d4d96160935a91c721ec4718622a6c7206444e53618be613b41f4535fa67e017c470808d100f230c40342eb8c0e01d41fd42e985d20cec175535d8b9e1e443205131830a44c29adc18726a94d660c382bb03ba06fc8de8628a6af1f5c36251cb830e076c0de91cb01194d562f58067037d4d4e37a878d0ed90fd61de83f4a6a3210440cc8f710310ace03d83f8855f0acc19982aea69f1e842b183890f964d3693a8170a5bb020496e534b826215d42805349a69234341b18c20a6930d641a9835518554d1e3a880dc8d37063402581a88d2f1a6c2cc8696a68b0ce419887d8a68712942aa848ca6831e7c2a680b321ae19a4107891b10a723f442948579112215a99fc5e90c4d4cf62ef81b0a677131c2a25339813e02ea99bc6f50e614cd637a85db0e610b4616882cd069d4cbe1c982e2a47b4cbc91e932f23e548f63c2923ca667128424c8e0aa66321ec471419f830a00dc104819ea65f1e1c3c091f48edf4ad41a786fb04e51dae3b585a30edd46be19791af12294cb60c781d38c12074a995c0d903f2027c113486b921e21aa994c7690ece0b8427f532385ae13fa98fc09f01794c660af80bca62b12f437e48ff922623fa985c09f01ad4c260c881f900514bee15d81bea5d7006c2da52cf8bee0f9e1da83e6a40b1e043c39204a50b0ed403583e8a3af20dc481c8f712054746134834ea39b063c30285b4a3971b0c40051c3866e15128e0c913100546f636188da912f225c4888800a373006427851b78f3e4a128dac5b50f4e1be42a251b18bf218f28d7c92310e546ae0c292d1034546a61bc83a2921b0d5c1d247f58fea24321e4c3b3079145ce4888896a27714c42a18484a2730aec5d75137830a) (q (ReplayFast.packedGroup 6 0x4e042728f1ea5874b0c3b84a338c5602741ff8a3322e245bc03285e907ce227498d814b223250c627385169467055c51953838aae1eea519c09d0c560ffc9c1917b23124b3c44e881900c6052c0a8912121fe139c519542d8b721b3c3105383813a18ac0a5904123020ffc0ee912b05724e0a78fc89d2636146204ed1750c5610a404e90b1215a3c7c8bec157215544be30192f29e3f17ac0ee912f280a236c84686c3028e42542bdc067278102760ab9197232618ac1ff917d085250b40a58063030e07740a8911b1e3e0ecc87c80f1007a222444588910fba4b9498d809d012e4f8428d851706ba152c0b4857b09c650be451881aa7774eec444542da30a07748bb517d82ae45f2a13d11d057245da8bec62b08520ffc0a58063232e17aca1388db0d8605442f5917d27824474a0290f0a857154c26a542982321f72a13c6270b7a461a9c1c06327e2210c44f92cf232145f68bd85eb22ee43e49c18889280a181c44587730f021b0c8be93f10dea0ad43b65425a5960f12a10c5bd0f0e06fa899c5352625042e08580fc807300e489953f7808e4d8e2e883dca08317ac2fb9188920f17ec3c786408c574fa4820862b0082052c4839095215e139c034815102ae423493290ab21520ae42fb93b726c60fa2519c2b9276d241e0a5904127d2241c0a8862b02ae01049328a3327ee052c89551278ba2173c88e9127007a4db2519d11f22f245bc15c942111aa46341168d5b196e0e4c51954218ba24dc62e784d8920f241c039862b26c30104049512389ca44a2483c15727d24104315814b02a2241c84a908d215642c48549425215d241e483911b27ee45e2483d1231bc6241c273916e920f018415c890703ba462487f92cf09ce43f644e8819276d241e15c9361231243f43c3890726e25082891d11f21e2448488c878703ba17ac967940522e6447446d93ab26ea448a9c1d17721f245ec9a09404a0834fa4820529b99a2047c64d4a339466093a932c073012541068c98409232137662fd878b27b528ce1a182e2922709bc07e462b8c56052c8c9929b122640cc856909508b228cc85784e71bb205449c14a3380ea4994a1590b09227464c315929b0296244ca118151208201848c993f72306414487e83b30072025c22c80f1078e222c3ee8a3327071564983c4d50a761212820c0e32081244e8c9862b2536052c4899426a0af01cc994504f89ce13a48c74913a32618ac94d814b00ea0bac948815705d2244c030938301c6413c8269057260e412a9c1d19522e20b04a144913a242446c88e9129223216f40318912a60f16f4489529ba60e01d493293828c57052c3159095253650b4858942327ee42baa16d095285642bc03484e70bd20fa444e931b02ae42ac3c38516a857425403a82eb252242d485482c109d21dec6ae8df3062a0ba2a14c4e91ab918ae9f4929b0296509c8c946298c56161c31454279bc6509c07184e72081509e0719050a84b077415c84e726a92c8656a8b2105f62d029f4c07526414d069a0917f0ef645ea883c77d220d4a6e8c9929b27d2508c20490aea84701d493253e9a7d201d48c980e308124142a06c76d0ece0e549e9c57702f14a6e8c993d300ea4a6aa01c44b26254f967918f250a894ae61c992b8a7a7464c990929aa6d34b1c9b45383883a10448c25379814211c476f5371a756462a9b4c5bd0c494d86967935fa6f24e1a899c45922654d6e3ce86f50f354d662eb83dca6831dfc3c39194a67f14cc26b5329848618141225307882210248c1529da5ca002a94dc41d08124622948c60b07f549962fe83fa814f057c05348938baa224a282c6010a09472e3049328a20f17ac9ac50d780ba472a850c40f26bd248e3cf90a092330d8493249138bd6500a488c5ef2705243e2f786aa921301749f2490783ba4d6a47ec363268123ee0c7930691ef0d8c94e48d987764dc246bc40b267d23562fc89128b1b019c2c648cd87764da2465c3b526c1230e03593d289ef061427b48c18f3e435a28fc7a3220d11a628f8468917f156447d47b58f3e1ed20cec1850339068e0c281a2834306140d043c587660f121e3c3b3078d0f361d983cc917b0bc494841c1830e07021f4c3b507d106f60c381bc8f931e843e447cf8f421f3a3e5c7a10f9522ee3cf929a8c8b1e7c32247b18f3e1ec21f5c3b507d51ece3cf87b28f9b1e843e64889882e5032418c88910612096444882490ef233443b406d919a01b243dc8cd11951f9e43d87e68fdf21ec3f7480990f62022425c8c310951fae46187ea916f230c45b489f9186227a405c8c3101522ae47e88aa908f23f4423481191fa2042431c90f10c521d648c88749093246442448a39246228a433c92310cd099e47b8266915f23dc484485f920e217a3ffc9070ffd22a648388ae909b244442647dd92221f722cac8d90b29229e46b8594914b23542ca45279182149a451c8bb0a4d21de45f852690eb22f429344479152111a42fc8a5088d213645184469097229c223432f90ee0cba424c875065d099e42f826683eb212c0fa47ff909207d23f3c84d03e901b63ff806c80171f9c00547e58fca002a3eec7dd00151fae3f5800a8fdf1fbc00553a78c060fd29d1c065274d4e1e035938685d70ef4175533d881a4e8a159c3bd05654c560c6933c8b8b1e9c98a419f8b8a067a967c06b259d) (ReplayFast.packedGroup 6 0x52b634086750b6952ae1be94838ace520aa54c6ff251d529e1be87caa3530bf48d454a58d46248aa43c55706e215bc1cb92e10fae1f6433c9486a91b0dc4a4643a385fa0e8aa51c6a30f99528613482aca93f1c7ca49549d8a6a1222a4dd2a70f6151962b59464a9330e8ca4bd2930f65525626b853b0911524e1b885570f7d524608884d6a91f21ac415548d8aae51d2a45c5db07b9522630281cca90f18048495485897e03f2a41c7350f95520630d86d6a8ff19643d9547d8fee1b52a3dc4bb09fd51e637f82aca8ef06d416254578b36515aa3ac68525c14b0e30092c2865f09940da832f10ba08c2a39c38707122bf293bc38924ee1f2aa38c60707e951be3f38594a8db12ec269546ba5761ec2a34c877124d519e3a087caa8cb0e0ca30c7370f951186a308460a8c74b04a18546191562082a2fc607281d51762ee81aaa8b7113c2a25459923622ac232535980a24d62a2bc5a90d21515602781a8a8a7045439982e6a8a3174c0d5544f835606a42cb800d0489513603f9320a20702cc06681732206512e408882c912f017420685f7011a225c1f452cd807a4b349f954498ba6511e02281aca84710bca115445a31e0a1440a54438bee06f22c3c0790b0d4c3e03b930ea8830004046543f90ba0cbaa1ec39d0fad50b624c942ca75b15bc3eb51c180664eb49b643cb805e4b748e083caa87720048b992cea86f08a411f543590fa0e9aa18c5f90c7d4e862e893a0a85b0f24a0fd37b259d4f8637b8272a793091443c86a8a783195410153bf8482096a9dac04f054e43fa9bfc2a1035d4da610d9338a68301dc9da53018ba210c446cc04d11b144962e89124a58f0a7c0d750c5810243128c7c285231d49ce03f92e6a333172c1e442cf8bfa0b3a8c7c5c90341463637484310c7d462e08882aca2db112432b51298bfa18fa893c26905cd205640a8306859f10ac15941d1a24e07442cb81af035a0a4410992c9069e0b3c3fe512784320a6c0d45125884e0f72891c213069d447e1e492c70c49447601e82830341446e03382b927e143fe2ee81aea1fb044494350fb825603f2878c04500e643c287cc5d303590c2e40a830aa1ef172c89b92d127e543c62ff85d3216b1aa412281af10f206b2859c5df035d42be21b90ad8dd218fa84ac0470866024a846c5df0359413e10d81ac87f301d41fc4f25908a139c3f447e181e2025c01a83b50fc22112487c0450351226e03a92e6911b01d4217809290d3011c21a80929007092406c462b9006200441a86c3034244dc0de93f106b609f40f8837f109221a4163448d80ba077c96e4487890e14b42464587849a181498040a789ce448a01cd3690071027604e8073014e161c97790ae8b0f029c04e862b07fe161c85985ef0296425403484e7108a227440c807302a2055c84690ab276e0ad415e86a90c1242d22c3c3b500e60ffc30286a9056a05440a5908d212a01a427393b71032227442285870bd24f0c85884352159211603493c88b131c442da43e58efe2232053c09d014e01cc2ff86a9056a0914114862b086a05440a5884526fe0ffc03283e51e4a01941ff904f1132226c44e92df11ea20642c484e7276e44022c4d12521e2243c01e858927e53c968c984a10d8e413c7928899113a4b7c98d91270a314146273911a87cb447487d83e509ce4472053c157014d22be429832e87cb43f41f2412584d20aa2053c09d00e6054405383df2652464c31583ff0872052c09247458c120912092c065209e227440c812522f6448487f84e7276e0ad415e86a90c124652092d04f113a2064032812526821e1c30490f922361aa407884e7277d049607190510bd2413c8b988db113a22bc98d8819113623d431085890b16049411486ab28624492092c065048a1ff430482b50e8a139c0929053819a33423a2d12922461d12828c4990d9e1b348cc912520a612042738e089e4b139c8954a8b84e21712409c1ff0b691bb62ea879c814f055c053809d00e64bbca0f40a7a326038c04e8073265218ac1ff814b10263c8c79291890872463488f9051008e179487b918f0c120914354839305b64df406080bb07a21204053918b0dda1d2c2dc942d0c922a3c5459272a1ef1ccc274879b1c69413e03293a307ca139c89248a18b421a42409c09d00e64bba36cd04f223d128e2fc85cd0db218f204ed0b7013a18ac1ff88a1085e10d4251916f22da01940a5911909ce0f9444c889d102620640ab815122d643dc9f082f5276d22a627391188947228404e80630c560ffca1b92cf1132226c44e92df1152206498d862b086a0ffc8c9814b02a24f0489386c70dca50eca1a84a2a877125c880803d078d449e3b99193224e144ca1cc4a11c65449e273912321e217ec893863ca86f211431553258bf64c92450c8a1013950d622b919aa83f46243c391789143055c8cb87872301027631583ff013a10bc45090a9215e507c2fb814b212a139c3f483e8a84f146c96583c6914318ac04e842f07fe22848b780650296446427383e50fd31fa444e48a18c560ffca1388a0a8671b7c8d8542782964b3c44e931b286244aa9e0c15702960544a13911d21f645f627393b6a08308a412d4a338b9e17ec3c5863c914318ac04e8845885e464204ec09d0c560ffc51990a9216242bc820941f0296425427383e9114221149e0917c9e3f)))) (q (q (ReplayFast.packedGroup 6 0x38475546479dae038475743b581be150c29c82b50bfe073412186a9001a531478383ff1d1e1b942e6833f0a6214fc3998479076a23c40708ef51d850ed62ff82b50d5201f402b801d12163b8c39e8f130bda1ccc15e8f81076a232c44c8f670bfe063c1a2853f2a6e1bf47978fad0b6a06142e4864711a53b8e29c853f09fe3b8c7c084ed1c713b8e29c853f09fe3c2c2728e389d3b014ca624e858fc20cdc1a28e7d055a0874a284e779f423a142ec821d1cee546ca6280531d2f013c26c4e859d0a3a3e3f08ea49d0b1f847938e851d1e003403c8ee301c23bd475e4e938dba3cca747c7e11e4e3a147818ee301c2039475e8f851d17088c23d80c09d0b07943f08f271cee3a14745800d009a3aac0708f031d9d3a2e0f287e11e4e39dc74283bb031e05740af802900f23b8c0708ef51d553a160f28f271e423a140a98ef09d0b108c0f285430a7214c429f8889111622448b9931b1d0a3cb49ca93ff010201e412193e51dc64e8c7494e8588464cf43bd8f230a2e0b4c2748f009cef1f8473b8e799cf23ce47a04e799d0a3d4474b4e778fc23a040ca94c5043a013c025800d26523c6437393bf1e3a3a2c73b8e851cf23a7474b85bd11121e1c20b92cd1116137c8b993a325de3a3a78ecf9d03ce3d9a78cce8101be39ca740cf1d1d2e3a040ee8e848d2f08742ec86e52a6a1a5a73ecf191cfa3a040ea8e849deb057c77a53c59e8e075c7954f599e5e075c7a64f279e4e4f1474b4f558ec60bb23f6c7ed27cd3b8e77181e51d9d3cce302824327253c767aa953e9e333c740f081db1e313c7679981d71e393d067ac81e51e393ce60f38f389e4f55247a081d71e4d55260ef81e51e3154fe7ac81df1e654f1674081d91cf93d560f381db1e813d460f181e71cf93ce674b81e11e4d3c1e37285ff2a913c0e0af815b0482035277ac223017508962ec822503591f860a581510fc254fa779c5fb27891f8677a81572ac61f8419b8539068a14fc932809300de01d427f8f031e0e3bcc79c84e72ac20aa478c82831a4d3c1e78185390a7e13fc0ab8345067e0b8c0ea85cd06920cfc0ad956111aa3b3c127929b1e553c0e78181d52ac23c023f0cef524ca1f847994ef58a6214fc21a84d48fc33c1c03381871dea024c03780751dae3d442fb95412a524eac7aa8eaf08121f82ab3cf591e4e07547a05565aaca078c0ee8f18aacb3c740ec8f32aac7011caa0c5310a7e1352a9fc1570a6214fca9f8f592ac23c9c0ea95631e8154fe0ab95612aca078c0ec8f33031e01cca9f9540aacb14c429f8f1d03ba3c64ab1c18f00e654fc26a529b845a4a6c58053cd8f1e4f32ab0c0452989557e37285cd2251557630086bea98b0874a62555b8efe1fa29bfc5dd26fd5566127825aaaaf05740af818f010200a2aaac0410179554e12480daaaa3150c298815f018202ec0268482aa9f01ec22040df8482037a5c1cbd9016a2e0a754d3850bfe14e429f80811d5155369bf81af053f0a7c26b54998ad605ca06fc15f02b601e406f4f978aa20d943d944c581021312770c5510f653ae62a894989d534bcc9ca85009d273cac0f28f969ce73aa473980e101c63a4a739ce7301ca3ae2754ce771d52039c770554b82b60602a9dc825123e1eca94ed29d020947363278605067e0d142e6953b094647343a582e6aa93173431f55478e9e13f2aa2c4e7112d550e59280cd193954a62eb8047086654a2aa0c5310a7e054426a53918c9e4e42a9fc15d02be0eec0238028aa7b3dcc7af936d2a363e92a9dc18f0b9a0d1429f864f094616d43c8878f0df954e675a8ec500be1fa297cd2f90d2554de3c8863caa3b0cdc1a294512a3a013c1565535866e0d142ff863d28a254743548721009e0c4415655338fae1aeaa20c02d288154c602f83e8aa5f0eec1de843eaa5b175ca94552b8bce1dec313552988ea0f72a93c05f2a4b0784046552383b602329d8c15d02be4ec234cc5a10d3154862728896aa3f46ac1e44e8b9d16014c0238e7c9d173a2c0228f20aa3b05740af81ad031a16740144f6d86f60e92759cf6d08b6115c7594f6d9d7211747b6451f8ab60dbc28f47e989ca1fa49c0551b854206aaa8cc0b502d1545e339867f0b6954561e083bd09fd544e2eb85d509a554462ba875702821402a87c3a52a1b21ac440550b8f5204fe3298544827704ec09f8028aa13129c341855d09760f3c19184d324b24372a83c5630f42152c43a550589761352a81c3bb077e120aa80c67d0ce216d2a7fc7190e5616d2a7ec443087617f497954fb8d06122aa7cc54b29dd52de1c194b6a9ef152ca7ad4ef29e74b6c2bf54f1811603ba191c62f07da10e2108c53b0a6a1402106c21106460832a77c361015e05a2a76c4b3090d105620a8413204d53ae90d901308424872a74c651089d539e1cd94e58e9e538e2b987d6a9c31a0c24154df8d6a5362a66c76329995376a6e8d1905f233d2a6ec2ff05e2358aa6dc56f29b30e6c3ec54d7a4da1f2aa6ac6090399534e0f888fca9a30dac97054cf80f21ff2a66c13705cd532e1c4856b0f995326431828ca98f15cc84f54c58bb206b2a3cc0ff28f1530e2a687b2a98317640d554bf8ea21f5aa5ec7a10f3e381aa5dc32d051952e60d585dd0bb21f0aa5bc56328c152d6334854d0f6923062a688c0a9671ad49a354b18e421efaa57c1c3265d) (q (ReplayFast.packedGroup 6 0x1212770c7612aed0a467208d291dc20a44ad98258ab8f11242258202aaa314c42a19551091157161cd87a50ec21d6c40955b38d6a0d6417794d9018a14a429a830f2b860e8443f92a92b66129caac8488ab670bbcad94813a56a204c1a755c386f60ddc59355c1809643e2ad8c3792b6156fe1ac8c3718b656f61bb953eab7701ec21f55b980f24e52adbc0790d5156d695583a8ab670d641d4887f255254e4a218c5a85230a4436e9596ab630ddc64f55af8d2e16d4ad6c02301b156ae0a6847cab5309b41a755a7819a05caad2c11f02dd568e67380cd16d556862cd85970ed90a46acb82530dbe1b840c0836d0f4a056c2bb839d052205348918178ab3f0d3c95a81fb0b69567603e88faab37565466955999dba2f72acbc0c5030156560668b56ab2707e406c559183be2fa2aa7c14b0881448e995954f00de4caa148c36d0522448aac7c6f90b693b867708db8ab1b110c21c958b80ea4bcaac4c0730ff9561e408884701de07b494cc0a9032a089a770c2ef06b24a6432c8ee0aadf1964ab75585879e120a94cd29904c1560e0518202a5330bbc1d4887f25524a6412f55819e16557406252998f4a0e6c0fb836d2a964a64148957faab2089aabec291069d55ee2bb839d08f155e635c85b4aaef1d6c2da5575897a134aab9c66927ed55c60fd916caadf0bbcab6c3591dc33b841d452a786ee4a9aab5d28f2ad303fc37f84d8aac7121caacc0a91dd5555e2b48172aa930dec0b9553f874a54f643f9539a5523b72a9bc6b722d923f61ac88c111fa247c19495358ff60e9aa99c395069d54b60fd8656aa4f0bbc1d4504f8096413aa91c11f2a3b15a40b852838cc2126494194c2aa3714ec2415519879e15440b394fb81fe1362a61c661298553361e794bb82221362a5ac37729470e9ca48c87f2552510aa3cc74b0d5d519e63e94438aa253baa1ec269025e0b9aa16c3cf09b122ee45d8551257e53ba770c87f122e3b82a10c5b527fe0714172541381fe4a52a03c22703ee097a9ffc74b0eaa16d29fbc0b3041d1ace42c887c8d5f1abc35985b4a2070e1488153e5893e50b2468c7a111a1470e2ae91c2a7a70174a9153cd881a549a1e5c417079500e62098038a777105c9dd4eab882e3aaa9e2c38729453b0e2f28ec29d0b172474253bf872e53329d2c55d29f549de2b59276891b108c246518d8ba2463287bc03f21ed02fe02680be84cf062c13341f5831207d23f3c1890fcd1ffe0c487fe90bf0edc42f4447876e111a425c3b7109521361db884ca7430d847d24f738ad63dca7acc3831eb13bc61b78ef09dd70d947754ec580ea3b128ccc03f23314e2e0359442a62b1774a8d52f18bfa4e82977c419271548161b194b485331dec90240f3853203ca846c05321194bae21a93f6a523020494852cd80a64c5294ec391213e501c3eb51c38f4611d423591c325c147361c49279124215ac7b981710e660454280511d8a8e12542bf4fa7a976082a7d2c54f2a313e162a783a5255654627b9c3890f953d7e1b285512552245c0b39479251d3d662b394669ea31d2c3aa95169e8f15bc1cb87d69e83155425485849e730d541d04f338ad649e44908171057a1f2a76ec54f1db93cb639384d69e5709a4097830f1dea093623e824d01893c8e35a80c49e430bdc1d44f1f82e6512c0764f1d812e00d494e4f1990e21f2a785c57728793c0e29485331e031c9ca4847c18f8215fa77ac12f072a0b8a778c7210f793bae2a881689dc71a3c84d4edd816205a276bc74d27493b3e1ce8577018a1f5c35893a488fb0e749e9446f88de11f42a24ecd806216fc85040f381e64f82762c42d26c13b0e2dc94129d5f10d444d4eab83ba5082754c539067e1f62747c15f02b603547394e858512068273bc2b9037d259e38f87be922301dc0a143c98b9600fc1e448f180d62442465c03f0b9644da3f6c15d02be25944b380288d2f007497543c987924b4489b4647886254b223dc5cb22390f96212952c844b109411243b5a5e21eca112c4750fbd06ae025822481bf3e8473b8e8f01be3d641da81ab0d3a037c10e94c5001a1b941a4833f258a55621dac0df0dca17343f085fb279a18f473e878b298a013c74241ab8dca14e419f81ab0c9e17e4a9941ab81be3a3c2e68f47278a3e9c0ed94c5043a3a747af802b03563dcca8d827508323e94a9e86ef0eee1fb206fce8f0a8614c478383b50c8e037c1de8081084e10acaab8ea91ebe0784795804b090a1a5a06fc3b50c8e1f84783847b0a86037c29885390a7e23c41f28e8e8c8f17fc9948243003a01f48e681cc87cb038476143b5876a173437285ff0c7a1dcc78383ff01be3a3c32394c5043a013c0258e9d001a06ac3548697062244eca8e842b0f1654e40708ed71dd63b7476d8ecd0bda13941f246478b9a1b942ff863d1e0e037c7478647279a232c040890b0eae4bca465c7e108f6232a323cf2f0a7217fc29f86470102242c97981370a01191e7c085cd0dca17fc31e8e8f01be3c1c0f087e10ee63bb402f83ff02b6038423d8ec50c8e3c7c1d880f888f7088c77a80c1009a11ec21d43b58bfe037c74782b50d5200341da8eab1dd6038477a8ec49d5717343728e8f0bfe0ad40e682430d520034a6285390a7e242c03e84ff0c7a037c19b833f0a624f343c587bf0fb21dc42d486930446232e32381e11d9e) (ReplayFast.packedGroup 6 0x591406286b90d6e572aa51c5770736536478586b9049244143b647af84a60262115d54b10f106ceaf78ce48133097c0d9822b01320d64a51837d074e21fc954963b06fa0d641d3887d24f2569c43f92a92c7a0d641be83a710fa248413483951dea04bc17387330c121f2c2af87af02f1528e67588b510fe4aa4a3340998d8e06cc1ac94a319d60df404c54a3a94608aaaecc7a903f60d3aae4c36d034e1c9415554a386f20db413494a2aadf49e442c956f10e556beacd9498a8cb31e4a328af0ab4f15acad3422b845658da3ccc915123e3ccc44347758c721e62115c18104561dd2a0dc12d28351dd6ad886c706b20262115c8b510fe4aa41ac9413116a21fc48b822b018e0db40d98e4129520ab4157833b032a44146bb88b51106211c43f92a910fa24847ac8bf31dd60bdc0da80e103d108aead886c706b208ac04cc3a70aa20db4102887f2c3e4aa448b8eeb1dba4a3c3d980990b825882115c359116a21fc9549413116a220c423887f122e21f4490836d036608aca549617055a0abc19d81952b5e57246bb8f5917e606d43ba55c9a20a04c40ac8def80de024a3bacdef17e60bdc3ba55af9b1e37ec60082f7036a1dd604581e8845722d443f891710fa24841b695b106b21eac3cf8275049a1dd431c94a9055a1e6413187330f9221cc1158d7710ce57a41624775916a56c41ac960121aa05d4a679145235a1dd4115961e8eeb21fc48b887d12421f3490187c90a3a1b7c16087b123fa1dd46c5559790ba08daa51c3592c820e9a98fd5f119c92606aff92948d67576443f41b38366097a118c151055d06ceacb869d046206041348ef5025e06cc23e80c719a60de411b86b3116908c6ad889812b2e1a741ac8d770462528c60b42b790fe0e9a118c3590f3e58ac633881b255207c442c887310fe08c415b83a093030db44c08269263d26060c095972b5e260466955af873a0db43d2815b256a565c2bb86b10d5a031c5408179220a5724ae88127286a09b4b2196450b6950d61b6834f055206949844981873a1e940ad95b10d621ab434e8359130244141d3935786da4ad443e887f10b24aa411a81ef069e09b4ad795592c112606ad88359286a0e741b687a502b64ad42bb95b10d621ab434e8859046a07bc1a7826d2c864d5c39989810b6a591e39286330f3926065039613130159160d38725055d590e13686b10eda3c2ab20cf5f10fd4ab6956882cac7f5814718563da8862bc2b1dd443182d58e6a218c36ac6f56c4b1ac3592c670e9cb18c87f255258aab17c127290958b627d8158ac57510c6335629823e15a4b13c3a124f605c2b09c86710b206d417b9612ac4b2b74b028bf2ac4702a41fb56218c9a1f9c477866cac3f21fc43e879f1ebe098c439561d870a05cab0dc15d04d64a5ab0cc55106ca0a440b342c9845e0cb416455e381a6578ab0bc1a5021a0abab0ad1cf22b60ae48fb5605819a0e14aab531f83020e5c3d2815b1dea04bc1a7847d03f201e406c5123849a36e2148d2bf251d09361488d291c824c7c126960522460602adfc853104156b6063847ca24756b489195b106b20e9c43f92a9288656fab00d6152c022ff2b0ac30305ee362ab09d477065a08bab08cedd1c15583e76e8d6cac1b3b746635123873a056c3d2836d256a56b40628f0b0d5a1ac436f86dd0dc2448c13686f5069e084c15551238eda44141b695af034e448aaecd2a9252956b631c879d2b5a0db412c55ad9e161d3c06286b1073a576439286ad0d2e4bcc31c857702b61e9495a95ad119a05e40a5843eac170f3ca82560986da1a040d38226ab5b031435886ad1d9e1a5cad65605ac0a0602b03cf5f105158161348ef5072e04bc173876108fa1ebe03c8244849b09343d7931f1a520d6412995bf2c0a52d4a2192a910fe0ea41818bb6ac0b0d64a5a8d8aab7f0d6461b8c7906ee0be41d395bf2c0721fca6689172951580617c8bb6849b3904148824d1a5157fe95583a6abfb1564ac2424d849a0602afdd279286957e61e78486849b09a477a812f049957de15795f5a11a1362af9c6b52b2d1ebe98f8e4105221ebc35a8f23268e570c1ac891f0ff657a41d047af84a61ad431c83590f3a1bfcaf995f50dd619643d755f5894e382aaf9d20518cd57c60668b6891f7074c47d807908f94f3e2cb93cea63f4c7c12f45878b0e23ec03e8178abdf22ec60b55ed8c0a01f412255eb84d23d7aaf4cd7705ee2fa2af3ce5f117631e2af2c3d12b19204e1a183350692204aaf1c0d10051578613686fcabbf3c2c0c0531f9c8234a4148931eabbb0aac156804f0359576e7958180a63f4c7c13055d984da1c54565531fa63e565aaebc7b32bab54d448f55d3a5263c82ae7c26b00514c7e98f81f706da0e6cae7859d0b3e1a340d38227049202e405b81810aee05e4a0d95d18aee04b40bc55cf8d6e1ae41cd87a52a96572e54095cca63f1adc1cd8249263e1a4410e85d5055e0604ae4c5772b914c7e54081f706da572cae781a70b9e089c98f82aeab9f1adc35c839b0f4a552cae655cb849212c4ae58180ab9b0db494b92b504da16d2ae5c39b0aee3c2c0bc83fd2a9d4c7e0c08049073615dc98f95c9828a05e2148c2911b7156ce2ac83cf2a36134aab7c22f057e05baa9dc3630aa254eca214fa586c6153433487b3123a1fe47d24291aade0a42abbc0a5013e))) (q (ReplayFast.packedGroup 6 0x5724b36873305c60db40a58145055a0aa43c5818d1d02576455093fe9e6706d48d641b797d206dcb3f966904ae38fc6bb836d1e66504c6728ce705f6186c1b2928323fa331c32191b10b9e53328d8c63d236217ec3ea5413836a46b417d95a32cc93cce7998ce519d6339c58283890e6e15ac17d861b2cde48248fe826d221717ec3b44f33ad160dfc8d682fb1cbe2dacb2e8e669223186436a481dad0e327a0dbd67f2cd2095c71f8be9036e334ca7287a5057e244440e8b27019a599240ed13d1e9a1e941b6881d2216056240ed1ad057a477c3a694e502a22074273958b238d24467a6836d02963fe44889676857f06d46bb42959dd6498407441b7852a137c13a96892ce627144e38c9f19d62c141c48365036e44f48d682bd1e66477c40d9413103906de1b28389036e59f416082b9057e045c93b962f10363bac78e9294acfb15ac1c4914502e20aec41789271ee559ce1b696872d1644f47a791ad1e9a0af48ef881d02a2442eb3e9676903b1dcc13a910b2ce603c410d9061006a041440e8514ad1304540a596892d1633ac58283890ad605c4414882f122e249ca5480cf1ee55a267fc9677043641840709664852b5a34b4496872d1644f48d68f4d057a477cb4796772d020a540ac568f9e9a3d3c1b681512ce6084c1a7826d052e1dc42fd879cad1b052cb464ed19daa3b441a7568d86da5a24b458ff91e9e59dc7a689118436084c830834f01c209ac48890c8ad1706d4b435689993e33746758b05269b15a41c48f59023e4d32b43cd89164e363cb42c3852cb95a0e5cb8bfb176e2b74600837f2cb95a061b68ab3069e084c15596771bb207740ed902695673a9c0ed8f4e95432acc55083870ace59bab3fc17b2cd159f61098295069d59ee433881aacf3052c1735677a35a3fe40f09174aceb1fe47755673a35a45d415781e30f164752b38d5c927fd59be3e58f5f124959b6134875105c959ae34e87d8acd302646dc5597819a569c3519597105950d61b6834f286a04349845667a91253543ea566581b64322b31c0730e89598603986a8ac235844804565f87fe189a04cc39f0131597635195a724ea532ab2dc7511e1559662b393c4acaf1d5cb2ac14105cd594e2a6845b0f654bb6a6a92ed0ffa01f428156019fda0764813487984d2572443c87a72c015946ad38b6cac8303fcb20564f8ab252522c3c577073a161a126c24d1b1959361ac87b0ac972bc4ad38c16ac5f219c4908f732c5e0b12b24cedd29de316ab21c6851de11fce3f9887eac8302a40b25637a71e569ab1ac3572a7d58ce39692b0ac5f2c140da8adcac0309a443c83930f525082a78cbff18f60c641578195211a083432c879d0c7243e46fc804b2c0253c4710848f090d58ae393962182220abab0fc0e120115846ac491aca7b34f643ce56098c721102767c0c50d5a3b3ab01c4991c29580624994f0abe3566c86a55e9a1aa533c8d655dba4f20334292d56f0a4a05caae8c35706f2570eaff8edca4ff15a493f53f7a546424a47dc66527ed161e47d85872af5561e396942caa7b54f41d454b5896247daa3fc0b124c5026604c947ea9470cf41134f8586ae3e12a3fc51f1c7d4d5e341909a9e570d5c76e47af86de1a0c2ae872d0f8509365ff81b519d1026604c87af049a0c3c6bb835905de0df41d2887f122e52a49ab82ef06b20df41d2887d12423d6443f89171c7638c4a6184bb27d6382a3d7c099049a1ebc177835906fa0e9443f92a904a658aa3d7c2ef061e0c643d7835906fa0e94441884717d235dc66981b51bca38f430f808b03d51ebe177835906fa0e9443f92a92c220bbc1ac837d2c060e92126c7af01320c64130836d04be07dcaa5830f049a1e941cd834f04da528c0c047af81323cac17787aea6af4aa41ac94129e57094c04c8e41030203141ce87a502b60d64177830f2b620e8434e86ad0d62053423e80c726ae334a067c7330f2d02660678359296a0262405d5cb15e10266a3f80cf10160264ac395c32b963cacae7c8bb1cc5572e45d8b68ab870d641bd9632ab0f576c63e54b586fa58caa3fc80b06b251fc0678c66a8ff52d445d8d88a8cb519461b5453826a0fbc28152059236481294bc11505c546de7b9945302e137ee295853b0915357e1cc91049017202c067837d2c69281e088826b2c5d28161058195055d202e06780991016390435a934717d258ac954887f07520c0c71e480babe630046c7946725563c823d7d631075108ae0a5847d030107a60c995ce819f08ac1be836d06b20e9c43f95eb045602640c0835906fa0e9c43f836d1ebe0d645f4837d074e21fc48b94a92c2e220c42392a903ee0db41028229032609ac2a8961f1dd61ecc32680a90156196411381f5032a202c540816d0452578caf490d501c2033c03181e88f330df43cc422b81321ebc115824d9cc61eac13a824d1bf6127c0fb836d0aa2281c6c78c010c3a022c5024a07aa9621e42598f92940b0d6479082f710fe220cac3891728fd248e3d992bf1dd508ae3d787ab04ea093404c822b2bb60ddc1cd87a52c3607dc1b683592b8636245028a071abe056c2a880c5093e4a5c34e86b90d6e09b449191b70b6a35b432c81a7044e02e405b82492ba200a2115c0990f4a08ac1ac83a710fe572c0c055ef8a525272ae5d2a906b2504c04c839b0f4a056c94b826d2946) (q (ReplayFast.packedGroup 6 0xdf41d34ed3815e28160f8820a91ef15d40bc41b3836636e2182c75105cd06ce0db8ed303660d9c182817b10160e14ac1836103e2462c50282692bb623dc6c64ed5819a08d247bc8f72b9506ce0d98ce89da70d9c1828ed5072205ec06d959b1da6334c8c582691aee599c8484ed3ab360c140db96b104c609a46698d772cce0dfc85d81b51da6319c1b081f110e62812818c6390f393b561b396b71daa05ec8184a05815e0d844278111140940c618281b7207240c41b081f12316098c1349467218f07c41b087a110e6212440d882928865942818c1b7218e09a4a324ed5ad6e0d9c18281b702f65ac481c8ed50326098c1a1826d04d240c41b081f12622519e734946716de56bc40d5311815e0d840db87a110e6206c4279443022253c2818d03918f6269c9888c7d2c960d9441492a90f3a59243199030ad6f06dc0bd9590ad630aac156810d21f21e72182c3052cd15abe949928eacab09a4b2a567f88ae4662b35c559090558f62ba814102f158de3038768ac0f0dfc1c38d8e860b1cb41824235870a49e442c8173046a157cb3555afa4f2576cad38d8eab0706dc63355418dfe0a4247bc3630f3e0e1406681f1015e510c40d88212ade214c47b8d888fc71f8c04642918522510aa32cc7d2c9649d4a325325abb6206a865d5bf0415431e0db8c7b18fa581cb254305836e0c1412d50c3904a59fa405c80b16d90c160bd8304907702bc14a430590760c141b38269212f0444154503bac6e510a81cc385070e2dba41dd03b060a06dc41d83912cce566c06d8cd31aee0dfc81c90ba9077036c41d4ff5ab060d3a7f1cfef1fc6078c7fa4aa1815e2bc241dd03b060a06dcacd883b2d7a0dfc85d9039039a17fcac48aa0a07306d481c90b9215240d47e382fb03c6052c86090970dca0af486190c704121e2c63c50bb97fe2e1c56e879f06c607c4b5c9442a07705ec0db830506ce0eb481d82690552043405d8017028a5a1c3a282e6a0770eb405483052b3640ecb3380db19a635dc85d8be9212240e4a72963f052a2db285dc829105a4aa440880e920723bac5ff509197d238f40da82fb2171423e35887d4a0770c14acd81b7015220ecb5e837f1daa03a4847800f001a035481d508f815206dc41d96bd06fe3b5407493390176005c81dc7fd17d240e60da90b903c242a2818c6e50c5a1b7c8b685b49dab203493c8ed52ca239a276ac80f2552203493c963d2b4e519a41dcc9f19d60e0c6748ceb160a58ec9c79498860b05ec0db85dd054e06b400683ad002a0a5c846818d264a0c1412d883b048a18143b087d490770b9477086ad213e14cc29484d4860b4c942ee81b7035a003c00680d5054e011402583ad052e42340ca83672b225ad4182883b048a16841018dd92a820d3a6ecc53d0a5e135241dc1b72d0e0b9409b86f50ece37642d0820317d23a0441d8ed9069d20ee740903b1daa0d3a182c39f060a091441d87550f350c163b982b504ea0b943c5830521a242449dd90ca860b0c1443792df206240e481d80af170d40ee0ee81db1f9940e684790bb11124302818d0312076222481c559199d62c141c495aea64b17740db81ad001e003406a804500960eb40ca87fd04b61c9cb57959b2d624c946bb96b721a23f24ac890b8ad6f5adc5f453258dbe427c3ea857326495ac65cb8c9f182e339c05782fb206d5abe12d8be92d5e5ad4b5e81b521725ac437496b6ad7f2084429820cad7b3634b1c8d8f164e5aee40d838724f2569ab5cd56f10355ade0da90c103ce3f1ab5ac0cd16da58f457883652d67208405781f110a6082ab58d035217e039c7e356af993e33ac1c195af99d233ac58295af2c755ab62bb92a2ac0317e4b0056ab8c121e52930d26101dd5aa60eb905cad4f0e0478f54af826652bab52c7a31e1603142bb860127ed5a8e2d285ab0d755a860589070836f147c0db569f8bfe18f2b4ec3651db95a6e48f87b0ad330aa4a54d697104a247ca54569781fe5a561b29294836f06dcb3456938c5a1e6aad7c81b24f256bab48c4c10e921c54af0568f8ffe1f92b46c14b0a0506de1d681b6ad174c0cabd55ab818a0924ad541b7813206dc6dc56899b161cd46c041b784a206dab43c26905c559d6054967492470d942a88922ad030a44775567f923e1ed2b37c9211eb158062fd84788ef30e1406695a724ee20a43bc8917251d504eb008ff8836f06dc73cc099076236e20dbd66904ae06dc0c7941304d22fa4b3f966f05ce1824122801d00f201cc73c56719f8a3f240f18fcc9cf309a41b68e792ce218f40d385cf055559c673c826906da59c43c595d90556086cb32d6811dd939e6134836d1cf25764b38966515420d3c98f95a30426186c81391fd03c2465ab38c2692ce139e673c821b15425a0675280e11d9159be0db941317d209a403e883b048a052cb3756739ed23e7c0f18f30acdf0db40a282a9034a084c9d8834f2ccb3da47cf961f83ce3a9aa09c1b72cd2095c0e6948929aa5624a6785ff2cfe504cac5d59b1541504e3ea968295433f3c87581e721a906deb3482571c7e59fc0db8be91542504aa1ad61f20e1504e13482e305ca0db40998129026e052c0a282ad05521bd40d381a50426504c3d291b11d020d3aa09c7670b4a4ec4a1a96811ed12a8613482e50e660db4b368aa1160a33ac1c4856b2cdd2a8613482e50eae) (ReplayFast.packedGroup 6 0x581441492a92c1e4a5407f942d09b20f6431f5299993e2c9c06680db21a546be04c8cfb06be0c046c594e51b025814891c8291a2b4aa448b9295050e4a3a126c17b049a3452863c11f0ad20b1ca4781709a2b334c0da9611235a02140e694cf29491bdead196ab0399093604c86f681f71bfc07d95cb049a03ec37f80991a2a33ec61b8d8d2c720d7c0cb80af1042207c861885310c6198c7d38d8904aa0cba68ac09901f6517412686ff224606041978d151a7e31ec6e48265032e0d6c1bb83a1254a0a3268ac099065e1bfc863835f04ca345462195d3251d431e04c91af1e46431a891c6ff04aa431c17995db18f6065c8c04d15832e3454a2150c7813234fc69d8c27015e198c861424d81f642e41268258a17302645d38b87172e2ffc5db826503e20d8ca21837f0f3e208a126c3ad10c2093415fd66702f6036c669959b057e42e2126c86102f6093281dc1972d653cce04c8d28849b03ec04c824d287e27241328f3318f633a47349039218d3cce13286ff1e660d7c60b963b032e3456a64881e9393026469f8c8f162a309c6a090392075218604c8d770def0bcc694424dad7a327a07dc6ff013203ec0c0824d0dee2e9c5e28bff176e0d7c17883771d1d1bde04c832f073207dc0ad8f69069e1bdc9f080f7002200648a290ff230227248d688611aed27261cc890b04821aa430491f1220a48242768e3090c30b040ec920923fa1e2c3e2c5cf0e61093607d86ff0132097c1268ba7178a2ffc5db835f2b620bc41d0879f04ca21f443f8873255221840f795991dd60a343439298849b026407d943f04be06040ad86ff049a562c3d280c51e164ad435686dd0dc21b7c35887330dea233471f87c501320cbc68a835f13923544ad883a110fe4aa4ab1960e93930d7c04c832f04ca27241bf947710d622041d08db893931e7c4e48cad0b6a56c41d085dd10fa21fc43992a903de55fa68ac099065e33ec6479123036a34548d291a708264682ac5ce3f01320cbc8d7835f253a581cac5529d995a56c494e51af9a8234241be91ae849b02641979595049a46b2acac37501320cbc8d7835f253a562e7998e8f1aa150fea6a81cd0bfe168c2cb879b0e614a767478caca35f3424768c3591d1f5abc1d0432f865e33ec17e8d50865f0bcc17b8d0881f709440bd83ad01f62fa40f782570dfe0cbcb338cd31aee036c0da8e8f05e6565485c4e8f836a026458a80cd21910cbe04c95970f3e20747479039036a3b4458a8b6f16d20d7c351832e9da31e7c066967d045e0d7c132943e9d1f1e7c6478ceb06be09941c191af251d03ee1d682571d1e562c1138be90baa196404c80df1da21e94b3392b5069e1bdc07993e101f603dc00f80270022006406a929d2b360564294809309aa5bbcb6095292666433c87281dd217d3b4604c9597103a3b443fe962f036a5a84066967d05e63cd485c834f01aa007c9f0567d81323504b428d3aac5f1bfc6478ceb160a5a6c179826507064a3c1a791ad122a4f8407b967d058258ba768c81d013200649f0834f2d363b440da806f299e59dab4dcc8f05e63da2ac5c6ff013202a4ac58ba72d362ffaac5ce8f19a638fcac5966701521bfc04c96f52dee33ecb4dc35f0aa23bac412969aadef06d4b3b56f581520214acd8294ade71c8c2da558b81521bfcb4095969da3207404c801927c23b44ac481cd294b17fcac54e8f8132086c87f8053008a08740078011001a1ff406a93e11d1e52943d2834f0a62150c24554a5ad06026440e94a51da306d4b5080cd1da15a8658a82f32359529664782f31ed259941a74e8f8ffa52943d2834f09623a3aa52d683294a565e6748e69070e565aa52c099103a5a840da8ed1263e03341b28b4b16de1264a5256a1991e331c17996a0ade302a4861c55106ca430c775559799d209347348b6d2b2e3982b77c15110d21352b76c021002602f2b75c53509095a261e083bb09a51c3e38796891b1d1c3e3878e670e72394a387c7370e823942385c0af1885162e387858b0e155ba68338fff01c2433aabcc6b72af15b9e985807b00de10f2b72c2ad009e0aaab71c023002a02eab70c56b071205c2b6fc36f0e5a1ef2b6bc1512dad5b760209264adb70e24a4c40998a3e0262999d3331c75044e1ed811325ed5b662ac848b0a76136ab6bd657008a0aa2b6ac3ff23315b4e45d8bfaada3168c31e56cf80fa093ab66c1dd1ff14f7e0ad87a527be0312b65c81b28855b261f68440ad8f0ddc1d05669a36206de2e985cf055d0266b348e3f036e0264aedc2552bb6319aae7d5cf18f95b162d485a10ed95b0e25d96c1879e4bdab5cc5d50d255adea6c87d50ae618243b656ab8c5a5aaab58d28b0f9911e62b984788587523c16156578552519c0d6565180de4c2ab25c5d90d25508613487250e2a50829c6c7a92719592625d95dd8ab20f3c26955db917638ea09ec921299504e609e8139005156a63d395a88097012402582aeab972e1c1488bfeab8f0dbca584f3d8ab23cf29e0c0a3278139e62ae909b0cee5a9204cce79013156be2618544ab070d541d35533872a595a52eca5b14ba00a2a78d26d1eb146de2b5838924f224848db54bf872e52faa33c2a90bba0ab2a32c2692a65512e15585d92bb94c460598669041942eeae3834e841f512c07440998a3e02620d9d5bf041d026604c81b2a123))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc25e82728497092c9e047ef90362084439885304ef0cb413b820a8c23040408187ee858f175497c427b97d204f60bd813c846f174c0d7416f84e21c4c2e2413d9c7e209c0b780fb0716026412883af027a08dc69d8197103908de63b8c271346269c11b861104f631e211bc7a50ea24d1c3eb823d0a720d3c13895790f2e173c3cd413d81f6202c114813d0132319c05791af032e34ea09ec13d046e078441d8c7d058e49e4b6d413d8aa204f4a21881b104a248448f8d3b2b9e0a447b986450dfe1ccc3cb95e6827b032406583650f3e026463b8c27134a268463e82c7027a434c1c491b70d3e4a54131810102065a3c439481d903a198c71d483ba886207440d866324f25b6c7314237846e49e4163413d858e04f4ae7482784aa05ba308cc27060231e2163c3650132206c48a9443252a4a3c1438c26846f08dcb6d883b18f908de550829482df05ec71f80fb1e6605bc669823701b657c211bd0df0aa20d7c5ab963f10524aa448b9295050e1ec2119c237065208ca13dc7030c36481c8fe85cf236105be163816f19a638ec13d8b6f0d461b04901427b819a036c86a416f81f60e2c1638f3304b6081413d861120720d7c6738e67252a0a1c0b78827251d1ace3ab813709ba1314281427b86be1e7c4e289c7160a3394675827b0ad60e2405680ab0d66434e1c4855106be1e7c40d8825124246dc48f94cb04c61ecc3d886a10d3e21cc32f870128dd42e61ec96d89a77026461388bb1a753b4e1808e3c9ccf40e440d927902de2dbc7338b6882df03340b74ce7a0720d945b78b690d46399c94a8287251e339c48a4e678d46206c673c921278a59643e4855f16c21ccc09b936a82df5814ad3817302de394c2af81150eae4daa359d295020209e4143928f122a49e4490887302e6532c065869f2d1d09ee67583890ad6271c4e283650aa21e7c775968110362094380870504f649e4490891f10e605cc7b994cb0f66193404d87ff0bda2292163c09904ae0b1c69f8ce918f60d740cb86b3109e215493c87f929de14740bd8b6d2d6a5872163c25701f60e2c0bd80fb01320b1c7698ce701b6566c7338e3d0e06434ca2e90ab032e319a81dc4a72bf13b4e16383011c7a03ec6738e678ea24d1c36f879a9ccb07848584ce7858e0d94ac88c672076510a4e4d6c10a7643ca163c099191e309c4e48b15058e510a3bcc6ff0f2d1ace0cb8ed28c2302640bd86111a7e0c04732461186ca18441808ce72b462dac733903922465262308c099191e350469e8779162903ee5f48e3f1aee03ec1a886b30c22026419783731e6609943cf8205045215446dc83772d8e21f443f888310e64aa448b884703125a7494a8eeb251e1ecc080810301561c04382864d0fce1ffc477866d14fe07aa76ac4b323253546a8788bc8def1c8c38995788d6738fc07d80990c220dcc197835104321bdc3598d512b620e8443f92a9122e363694a9181172f0a2494748618e461e72359c0fb06a218440c0833101320dcc12f86f704320ce419b833326fa0cbc838918110c206d40ec86b323fa243636f80c490c357a407096108d6733ac656929d07060e8414486b28def02641978d0919f6323cad881b510c118461d780fa858f07c476a881a83d722943f286110372021c0f5424dad3a4afca6141ef8702548a07dc099049a2e9c5ff8bb703de0b1c5e282f106ee03ec4869491170d03ee04c824d174e2edc5ff81ef058e2f14178818101f64f7c95242c784aa0944b698b8683df093404c8ba7176e09945ff879f06be03ec85c8b9706fe0b1c5e282f1074221f443f8873255207bcacc92951dd603fc054825f0d0e1bda163c17b1b1a09345cb90b9176e2ffc04c8ba701f60eb412b9683058e2ff43819206858f2b741bf8099174e0994a728bf3058e58926c6c24d172e42e45ff855101322e9c1af8bb701f60bd45fe817b075a095cb4194e52c4a20a495489172b324a5477580ff050e02a43da8659285a5b643cb879d07b21c2e3a6863e849b38fc04c8d8d065e0934a28870b291e0ea49559638a91f58c4790470b98861c2c0cb91aea8a302646848cfb184e5244790424d813236341978181049a03ec9ef92a51aed4f7e1cc93df018a3c2c12486fb08fa049c13952a584a60264694835f240e1c0c71e943f252a5a7414492a5230150fe954887f075236e2952ce4107064a666dc8e0b074221fc3cb879d255217ec2e995190c7d36366c68e3ea35f41c434d9180a16717ec3b84d8d849a0944aed42c7823e20ac43580cf058d207605796bf2885093607d8099049a0604197881d1a7e33a46c68dc904ca0dfc1ab83a110fa219ca3b87331e1639a439b87971cc920766bb824d04b20264126832f01f6097c40e81b5049a026419791ad065e07343fe85ff0b2e00340d791812c22305e0f291fc90c302646848359074221fcaf4961125520384775481d8f3e02646478cad04ca0d7cad883a110fa21fc43992a903de583494a8eeb0d0e03fc05486f7844e5b6415fc0532165093671f8099049a0afc67d8c37193e58e41af903a857f093407d83ad10c20afc430817b0ded0a2e40f886305151bde12d89c9240e1c0c40e81b52bd21bdc8d6481d8e06026460b8ce7032e1e74a289180849b03ec1268257075a05ec04c8cfb06be327c593881d235e4a643818d8b29ca1e5c3ce8d810e9a) (q (ReplayFast.packedGroup 6 0x12746ef531f90f615fa949d29307514aae2b2857ea53301dc0378158a52b1bfc945c3592baa593259ac57f25fe05ca595c30305ee2caa58fcad3166a0bec58f51b1893a125c65a511386fe51da876c5af0b4a1db2867d38f03dd431e38996f2a17f4e8495595829da70df4945948296970e745a549c58ab6271273cc0b50cca5afc9d04e6586fa0dec5b7476f82b61dbc0bc4ce78a62339c06f4e638ab643743df41338266070c1744e1d8bba1cc26e3d0eb0f0e43526c4d5e91cca16d23b7c0f7069d0cbe125876e85bb0cbc5db8ba705e22f1207bc2dd01ed354684580e121d9323ea1a90d4934f0ddc6a844f180ee13c40a147ff801e269a13dc00f001a035a07dc5d32361021e04380fb04f639e412f47d18ae61f6213dc3b101f50916951958f0a8903ee7698087048a087413d825f01f6060213dc7d104f5091685f8181217e2fa476980870722094413d963b048a1f5c3ea852929a2566caa984b12666371c7498d88848b42fc04383911da62fa413d963b04a20914b3387ff2b3638723ffced304a242fc06d42459da609ec86382450c9e1f462ad94d0848b021c1c88be91da60da413d87a50ec2398c85f82512c761ffc12290c70fa2156ca688c8f0cb2037c95a50c7810e0da41c887a50fb214a429c94d1256a2a04aed4e658d2e008c06a4c8fa7ee53443f08e7c848b2fa404c8245002e00340398079017a431c73295a306022c540668c8e9ccb59c40f38e64a18f431c98f95a30c3641a40709000a18f42ac86881e52ce142fe769808702f6097c07dce6701f5398e043968304be398c73cd5ab0301398e04396832bbe021cb41825f1da61d440c080fb813203ec1b893de9cbf09cc1a74e1d89624ccc6c48dc68e3b1a2c38e87bc9b8f566c2589333219d36268c981d5217d2dae21f84b296d35174a6087ba9697056c3d292b51cf11ffe1c8836b2362173c2e687bc81ef03dc37dc6fb04e51fbe1328381218d17d60cb8bc4859b156c26942cba5163d6213cc727231507b63f7827902d5021e0438e4083d705349b5413d811607b2090c37d2a1d021e04c8d29027a060409e954b1da602645a581f7073207ac3d1963b06e20d3c3ff80870242259c18e41218962569a043c22902da2fa415a812f09624ccc8ad91f702a6055c16682cb2226408c92391cf01e2021c2fa812126a207023ffc13d1b122fa20f5cb69169608a45f4813d1da6081404c8b6b065e35dca1f8db9070609945f487a106a60e9c43e887f110638fc53d8a7f122e211c2a892951dd61ecc3d888730202040c055865f0cb61c043ff81ea96d72da409e8dc7062a2dac5f484b1266647dc17e96071b91371e09e8db906fa533a5b5c13d17d22dac6c4c2fd1b712dae228813d16d60df41a983a710fe38fc95489170aa21ec43228b970dfe38f494c918096d704f46dc4b6997d204f404c8dc71cc22da41be8353074e0bf4a4c855110fe4aa448b8559252a3bac3d987b10c8a2e5c07f80a90cb21bfc72f92872db2398c1ed83d91b1206bc18a918096d3371c70e837d06a6570a5a5c25f027b3b4c1288ed302f604f4b1d8b692d062d2c669849917d21a8c1c3965d16d60d7476e861b28fa2082672c0b124c23b725a5cce516955a0e769836912ce04f2ad3d33323ed3396b428cc696d33b4cad3963b1c3a0d7476e881b24f20944672838716d1569e76995a704a23392ad3c3871cc25a0c72f92af122a49e45b4d5a702f62da2b41d68317f55a6e0ab879aa59b076480f4f33870e569a34dd45d29821a6c96694552db13b4e799969b04c2319c5f48099032e04f41b5968f07623b4c8c0569b84c25a0409e568fa8ba53043de413d97d20ec409e5683863604f2b40c36b12cd0a3e1a9828eacfb0d4c1aa8c26acb3115c6ee563f8e92130427e51b58c0e46d2b1ec1f106b62122b1dc3711dc50b1613283772d8e5434162563986e21c443df5631a4f65b1ab17c371069d589632c96118dfe583e9f5853b2b9558364138828972f2e5c94a5607849a36b26a8c2f11aa1572e2ac848b2b961222af8c5d90d2157a6010801b01a9579e052844eabb719e43458ee0ab5b0e743d2815b256a56b497055d3803e006406c55cf8e9e4daaae5c3cf096556b633c96a4ab334cd426b55978baa122a126c365049956561be96b0a8031e6ca00879cab2352643e6558b8b4e16b435d557f8ace38c2ab1c3532781548e1ab83a6aa3304bc2ae815b0aea12ec9b587650a8a112486e550f86ae570aa67c357074e21fc48b8e3d255e38faa64c71f2561268694a928f01fe2682a52d28f0e661de2a4cc365124a24a4443c827110d52463ab879aa91f209c43f49678ab6259aa37c0d902f151462f593f0a7830df49d2c2ff07494be639b94a6a57f15d49b54e639cc63d6472752a586ee0df46c75039a4f22484b6d94cb018e40e294ec12f2b5946be63b8ed6a1af10342fb90d6a2470eec1df96e3274931de2ae8c768f9f40e43e750d38e3e1e5a81cc69d049d399e0628249849234ee097847c8c1b1dac3064d158dea1da2673c65929a131e61b587be98ef1a2438e87ba8b13157484d87bf0cee1a242c44aa18bfa16d24e3c71f0f39271638f87ba934f003406c48af872a58f213cc28304f222bc10547ef86b61fba13ec27d0415269693d81ee93431bfc943483b85e2363a413c3651a2920761bc8f389017) (ReplayFast.packedGroup 6 0x18cc3c5878f0c6e173418581a30592127c415886b896647da415c78b0c6e174c2e681a30c660c2c164849f1daa1e2c3c786370ba617442e681a30c660c2c164808b093e0754435882b2e560a1425a902d170a4772435c367055608c413492d12cee100c485901c90571e2c31b85cd2e4e068c319830b0592021c24f873302f62c6c2a5887085935c9c399817f02f637e45a184a10a9621c470387510e9e35946fa8381023e07bc414882d10564aa442e886b29f2314c1288cbf019a06d416448718aca15fc4388f72985f11741048c228347068c18585d10b9a18cc2e986370f1e1e2c5e58c2eacb3123cb3584112cb14b46b989012985f13648d580ff2c5605fc043854925a2345c1af81672552231c617857f0ac615846f8ce010e9e37c2617c48f2cd630ba968c17f010e022cb4b91d91fda1d5c25d84d30a52156427f84b5185e242c968569789f64c0c8c191d91fda12ec2698559096a30bc968cff303aa3ffa8c1c419081a47840f09182a3b347647f681d520114766b3b90132522100c80e51ab8a7614b4269519d8ada51ea880c55309a637762998584985f127424b8ddc979717443c591d88fe35bd49b041a38f1e174c2e6830b03462f2c81492d1170a2f6a1e6c1610799068e3c7863325a21e2c2db86370ba617342e8830b0cc630bc0bf825108a2021c8d5849b2e665a5cb978b850766100c0a8814b284a0b3c762888d00560f3444a87f122024604903910d0512068a880d737225642dc8ba9059233a44040338187050e5ce60788f1cae6f068c0ea828523b95096b9491c703aa47c28d5c78b0b6e18cc2e892d108a21dcc8d59697284a145ab4bc30b0ba2174c3c7918723ce07540f091bb170a404a8d5c0870ac2128404385490afe231c954969709b130be331817f010e15248d584a1185e313c2b094ed01520d94a798168985f1ccc3ab874f185e5ce462a51ab88a25cdc8d5573987065ac62b196b0ae6f136408794ed2dea024ab9ac55909a546ae331808b20263fb4804902d007e0a148d55733ae661064b98d18703c2479a968c5d10c66174c31b85b70f1e1e2cb9892d0ae67404c7f690090806075480e84c51ff15cc6331866102fe12d404384a12e5f464c90d972b007e46ae8d583ccae57464c922828523ed4b5e0219264a5a31e2c3c785d30b9a17441858bcb205247660a884d897b748048cd81d523b12f2e8cd81e124012e162e885cd0c6618dcb6e8487170305fc259430b82fe183c3c5878f0c6e174c31985cd0ba25cbc5e58bdb0ee60e7c1858663010e2e042a4825129da02a42ac84d909a603fc299853b097659ac2478b850ac215fc1b292db02d52e165ca836502d620843fb86d50d3a1a8c84f8bf897032e04284855928da2e125edc78b0f1e18dc2e986330b9a1744b978bcb17a22f6c5fd524fa5a20f325edc5092e562fd25e5c17f179615345ed8bd117f612442848bf502f61d3c25d96fd15be4b5c6034bdb979619841cf87730617493c900919b243e0a1401f830b231d2f2eb938bcb17be2f745f1849b0a122f6c0bd874f09765bf456b8be525af134c29492d68b17475c2c5572f8f161734b938beeae5b15549bb8584ae571564a365729a322100c8c3572786d61ef2b92c553250d5c8e18d9030ae4309a4187918aa92f0d6433194972b055c7e34189c4a35f27147858677235d5c761b59356ae370e6c3ea57198bfa0fd2b8bc35305fe3b4ab8ac67722d95c4e34487290f855c461c49482ae1f0d4c9d2570d86ba059ab85c7fb075159b6188966cab0f0444ac34ecd83ca3b329e6c03127995a0e1ab96828e3b0dc438e55a587025692abfc5632afd54de0ff95369d0b00ec74257098062464a315c03b0c553e9e1ad8fa6a7870ecc9e143b58a920ed264ac38319295bee1ab96faae0f2f245d6934d15a55c161be837906ee3292b81c2ab09a20aa2b80c3630f615bfe1b08168a7a304dc9e855f582221c9cafa962aadfb158c2b28ae4ad070d84b41562b863258aab7dd3f902d1130e08384c2adf3158c2b2856116cd5876066961cadef231c2bf56f5802e003405d52d7a39a4b5a8b5d16b0afd5bce30585b4addf4c0c27e56d383ca075c8e442018402195ab5fc56321795af61ab90bcad6b14ec29684d6ad670dbc3e1531fa63e249ab58cf190afd5abe2b194a6a20f017488356ab8ac60df485e56a186fa23425f1c5490a8e2f8ab41c365188d042e25f810aace312fc0a1546582b65192b2ec6852dbd581e2a58918abbf302c2878bd6abb7158c2bf55d586ae05a287dc3592121130e26190faab871fe49d055a7826e5a1aad1c5cf0ba60aaa6e2c7370e823712acfc0b11b69566e1be928aab1f4b543d8557d86de53fc3e154cf9b3e143c6e24a2183de28822ecc5d9288d43ee13590fa8d33165c34c54c186f60e9a654cedd195151f619d85c4854f423426a82a709a50356007800d01a9366e24b8d9aa8ef0abc156836d03594bfe1b6959e96574aa49d04b1f963e2cac57082f915a1469e0868054a2f701d48b8c045012545ae97f8170a0030dec93e4fe9808a37ba14dc29b2af93f8e7f4916b200207640f28fe2a2d73fa40f381dd1fc540067f281df22d53fa67f4900103aa07847f15001a34e075c8004fe9a2f645c40ed8fe8a87f05d40ac543582ae0aba085c26b02154f7e09884fea6a301dc03c9686a667))) (q (ReplayFast.packedGroup 6 0x97c1308229040a162c201803f119612d491c458ba4264884142819d106620dc361847327160c1c2c591ba8b1f486c201922a8b170ad4b3041b98342026c2e885cd0372487c2019232896b12d441c866107990f26386858f223509fe2fd81a10c6e503a0d0c215013608c42e885cd0ba618dc2db878f0f161dcc13f81a1079240b47f69009096b00fc142858b231d0f263c5878f0b6e18dc2e985d10462026c10a85cd04fe404c0d0c40d0832461c91091e70ee600c414281a1288a20cc41b82b50d86240c384858f242613ec48591bb22364532164d1d7034109fe13f90290832487a13fc77304fe103420c91e7242648848c384fb00624534a2282b50572242c8dd427f8cc619847f69013119600fc9274215813617442e986370f1e17ec13f821525a2106420191d91fda1d5c0ea9677203a0204354427f8592026a10ac78b0f1e18dc04d81b90ba2174cb94821500864994a12886b080607548f342158ba213620dcc63711350666102826081eb065c73c409b8346173431b809b01ea27146d240f58136173431b80f5138a2f5207ac78f0c6e174c2e6809b01ea0bf48c087730f161e3c2db86370ba618cc2e685d10462026c07a81b905fa06642e8878f0f161dcc903941523cd06e617e8579240e479c9009181007e065c9f9888f112223a448187070b2219bc2288495096a5caa07ad62b138a346a04dc231034617442e685d30c6e16dc3c7962b1b3a026c07a8ba111de0bdc67a40f581361e2c3c786370ba617342e881a3046236741ac85b70e6606e417e80f523ce481c900918106fa0ecc38086610cb606141d1919910fa222c49092890d421f220dccbaf05e2479c90091810cc2198c1e440f5813608c42fd878b0f1e18dc2e985cd0ba2068c6ce85b705fa479c903920123020ecc38086610cb606148cc888b22e64a2410a91ad037203d426f87ac842b56dc48594d521aa47c412193a3240503d60eb85f72012508c8f8409b84621e2c3c786370ba618cc2e685d1034658ac6ce859f0b3a1ccc3ab875101360e5413f8a4117ae0bf490392011ed2460433086630512378462a910d2356156424584d30092085410f825f0a6603d4af1876e94831ccc3c5878f0b6e18dc2e985cd0ba208c40d1962b1b3a1d5c3a8827f06b20df45258bcf1482291417e83a323ce481c900918110fa1c04330865b124246643e4888b0d424a22525c63703463674399830a81371d443ab86370ba6068cb158d9d0e66026c13fcd1d0616344a04dc6370ea20ad43c5878f0ba617342e881a3046236741ac879f170a2f5c3d68a4d14962d1417e837b0ad20ea48f392072402460443e887f0cc2066413f9279233221240b881731116026c08e9428970b136407f837d105523be8f3920123021984331803f2a3d20ae1ac89808fcf57fc92f47ad8f5a1d5c3a88df68f5b35743a78d6686170df42b394d721f50b263c786370ba223ba118c5d32c561e2c31985cd0ba2068c4e282310592342c5d4830b09b203fc39982f719fa1d5c3a88d351a8e159ca5389250a234aa4b4a430b8f1617448d586330c6e0b2468b878f0b9a479c2088403083248048fb91f1061640247628d230ab2122a164c78b0f1e18dc2e986330b9a17440d189c504620b245e88da105fa481c8d582fd170a1f9c3d69659230206649b68891263620ac39987731be214445c0c563263e529a415c4d901fe20ac2b094f324bd20ae3b994148fcf0bf490042c98f161e3c31b85d30c6617342e881a30fce2e04164878f0ba6174431b8b850bf619ac31981a305e60a146a9875710552e168f38285230d0b2626c82c905e6354c3ab8b8502a24b425c2c4d9083205448ec42c9a3560b248f28daf080610642ac966b23da4014762848a97031e3c31b85d10fce0bf4477c5fb11dd1f9e2e8878f0c6e18cc0d185fb178e1f9c5c08bb905e223ba5c0c78f0c6e17442fd875710560a14477c66b23cd20ae2e885d3230e5ca420c94231fd91f9e31981a3178e17344e282310e661f9c1788bb90eae1d445fa8c070ace4a3c95d94a68fcf17443c7878b23ca100c20c87e68cd7100c20c866a8fcf1e2c3c786370bf647b4a0790048cd74024a0791f08617117480491f723e23b1483842c9a3fe47942088403083211748fa91ed200a3b148364231834617442e686330ba618dc2db878f0bf6373c6028dff179658ac6a282fd046236443ab808b07ea20aa118cc0505fa0d4c6ff82b506ee0994118882b1ff6400c7f28e87121610440cb8fef1ffe06d41d082cf10fa21fc7e488732552193404d87e71dba23bc3354231a3061064485917703ae46820d1c1a30c661e2c2e697270c6e0b246ff85d3061608c45c08e570eae3644179962b1a8908c60d186330f161734b938637059237fc18585fb0f1e174c2e8808b1702395c3ab8231170a242c354807310552e167f791a10806468c26c810f11192e06284817f1cc108c6b938dff011636440da8cef04a208c47fd841117023ffa118c2311a8a1fc46408197015e4132438c55309a50b260bf82c890d7471c20191ba90573fec2018ffc85931e2c31b85d30c66173418581a30592127cb93808710561d443a7886b0a123614b1582f31a6d21ae319878f0c6e21aa415c78f0c6e174c31985cd03461e2c18582c9093e021c415886b2e4e142472e962b0eae35241798d989057) (q (ReplayFast.packedGroup 6 0x2f3c74685df17723a0c0c3886b0c063a7c29b83bd0a5e1ea42a0834d236a3a8c2f182bf04ea0ffc0298bcb1d32107474a822517a23a6c47588e90c9211cc45286ef1d424dfc744877d03ba0aec1834bd190d6180c74f87df08a242341028bcb1d32089474d8a4127712f3e20b8bce8b2b18442ca4bcf9796106474c83ff22f52f2e0c685d314952f1e3d487a50c061b8435d4bb98f521e9c1de96f2975f1e9c3d286090ecd2ea63d387a52c6d23c620e8e948c532004403917311c209fc31484df0ee61daa2c7c8f11dca3be401790d70452163a5c2c7a70f4a1d9c3b484df056a2a8244bc4df081a225c478802b005a3b949b48ebe85eb53746a58d0305ea368a550d35f04fd292e3d487a7077a2a82471c77d11c64e5a11fc40f00ba1e9446d88e10d86201c0de8229047e3d844788ed900ee4e6ca208eb092df178c3d286c712de3d7436486cf1ec23d5c3008f650ef64dd446d86c3286e06f2522c77f121125be3d487a312dd29063d487a30d8e1b2474d896f843a592a4b6c41b27f923fe2dc86c90c45101e7bc84071d4d23be4778e8d081a3daa477c40308323a42465c40b1ea5226e3bd87871ec9223e20584171ed5222e7a9806b1e6921be79f806b1ef521b630086c490d71ea43d3818d0776177c2da483d80e645c241bc5db2e4920ce24a86610769205e2f58626902b1e2c99b47c98d4623423d6c4a1019a19ba384c37b0aca42f2383c3630cc60ed2337c5650a922cd2335c5650769026e321809b0bf618fa2e3c36f0aae52c21e2c2f92d8d00de01b83c52039163614283c985720c1c43683c90d8616321e4c86f10da23fc36183c8868b0d1419f82e28b230ae44e944f589ea51c22c7d43f261d06e688493868007000c0dc8051008e1e3c2fd918d07fe58b428bc517081a107c9154517a046102480e4215acee076c0ea8fec8373000c00685fb07fe06e498b8123824648ac20892128373068c2fd83ff2159000e0d185fb07fe18fc00181b90dd208521e2c4192425085610a90130822408a10ac41f0832486a0dcc3ff0bf6000c0dc8215083e068c1ee85590bf618fc05f878f0f161dcc8c686e52456491428b84fb218a12d4b0a91cf2e12464c0ed9444842b068c1ee85590bf618fc05f878b0ee640b480e90c509f63fe47f0806705724634aaf86df0a2e40ac25a85f11fda0a140ea8307107a4fc20dcc037081210348c69022806f100c20690128007068c2fd8003006e42bc091c3df0812163a01bc003034617ec01b9213082242bc2c740378bf60ffca07400387fe000c0918036833b1124244403783460f742fd863f017e1e2c3b9888d24ca21a46f791c721c648e483f805700e2455c15c819d2892085401b81d52889067605f82b9030e41fc2ac81a30f1617ec3b98687033a075410a8237231a06e20ced239033a06bc10a80372889067613a836d02225c84888896f2e71048e0018123096a0852091c3ff0006048c0d183dd090202fc3c58773078a0814446926510d2471c91c923300e217041429157033a0ae440a43c587fe000c09180bf0f16223491c95f5050a2e92118c96d12e20bc44b44123824602fa10aceaf2321048e4469265238e075425a919080070ffc0d180bf0f1e1e2c3b98231260210249228215000612d48c94003a602048c932886900e2456cb0a84e7000508c61ff81a307ba17ec31f878b215e156437281512929048e0ea9265239d000e0348f911f260c1c437886d106a1b0c40b88c30246473c00190f1231e464a10ac275035e5caa0dcc4890a763c0205fc1a30f1e17ec0dc80bf042a402475791f108120f1210ac5fb083e08c205fc78f017e40242c882148b6f0ad436193868b231e3c0dc80bf20123abc8f881a3086a0eec2fd87730c7e16dc03985908b6f1dcc79285f70bde46b4901818f2cc251e43a24591a35a17dc79240bf83721e3c2fd80bf20e2039c118d18d23ed02fe3c781b9260247dc0268231228a16448f884e70f16481c07290d52766027c8d680bf04fe480444c85c1106a12d499c9181040a00c40eb91368b231e3c0dc85fb084e164498091f701ca0acc86a4591810a41c464780e7059e47da28bc1a30bf61224a3892e708921d2434b423183721e3c11891f1084e13ea118c78f260646b40dc878f0bf650ec11844b584364232118c23103ae46048c6908d23ee086c07390708463017c96e8145221906e63c791e70f16481c118900925de22544048033037212d48fb8517228a016c04680e501ce435483893b3235a075c8c0858b8436570228bc78f096a479c3c5920704624024977888b22e606e428b83fd0875145e27d91f126064b3c8d644b5834617ec374863f0f1e479c3c59207046240249778891263606e40d18773085647c428b900900be1ba497788912636222c36184e7228a4c0c8d685f7096a46042c590090066509c2bc85912b8206b4647800f2681164610d8c8f02ea4c9c12881808b17114428d8579096112d60eb90f7037a0814820423183721e2c3c791e7240e068c2fd877304620f1685791f6846308c428b85c711664b7c1e2936d08ae116401f920120e206ac8c0427f8bee4a12118c4df284647c42738215829645120dcc78f23ce17ec1ff866a83471e3c2e8809b04fe068c8f8840323cd068e13f81b90342085404d82310346174431985d30b6e1e2c2fd87732e52) (ReplayFast.packedGroup 6 0xa8402980090a6e0d0429783470a7a10cc7f4883d22f6024c780807117a651ec17188cb02f237cc6b1811f164106e611282bf00a6002429b852f0a7a06e42198bd501263c04038947b1be63e0c2c7c4e71e2d06e62468225057e0c1c150827510d6177c1dd80090f5215041a685370a5e06340dc858f17962ee48da8e991e8624247cd458f9d223df4218877c8373123411282bf060e0a849da886b0bc609d400487271e4a16dc2188ef91d323c3c0028f9b0c0218247cc8f4303b606e444b82b50b1d16de246822510d600245e98f9f0bfe2aca246c225057e0c1c150886b001216dc744848d1eb62f2c2fd85ff08621df47b2888b0fd116de11282bf060e0a8443585e300a60024219917b01263d4c0388f251e11123611282bf060e0a842ef8009031a3a242468f531772109479a81df0e4e2f4a246c307044a0afc1508e890012017c24687e91ec9123602f8307276a089415f82a11dee21ac00487a50c123cd424681df12de16da11fc225057e0c1c15093b510d600243938bd70fbe10cc21884250956240c64088b71dee3d747ad8e891ea600bc02f87e9047e3d9245bc57904ea346c6018e7b1d223a6c002851b1d4622dc30088e11d863a7a601c4ab0f46079c6048be1180619847d14d1b9df23a647be802f00be556c28d8f9b1172182440493d31e8532060048225057e0c1c9da82a10e4e2f5c3ef84ab12061094218843310d61d543d28ef71eba3d6c7448f53113618043048f611e6a1b2424681df0b6d2f5e25284a90c2a37a4522cf690eab1e1c7cf4307844a0c1c2ef861f0c5314bc29e84d6847f178c30086091ec23cd476181df047e55147844307844a0afc19c834723150a7e5228307044a21ac629829f0c1218a474e8c808c53089415f87a517ae0a7c314876b0a7a14bc780462998a60894435829f0c121d543038d1b0c512f5e1128c53148a0c1c5eb8e9d0f0e3d725ebc22510d60a7c3a98bec853f2f5c11282bf148a183c6298ee90c520c1c24785370a7a0a7c74e842924a213f43bd8e3499eb0d9475c4c819e8a07747ae4bd789be2f5c3148225180f10a49f44bd78c522f5c27384e502963c425ebcf7f09d2052c7864a458c520c1c1128bd7086a29125ebc48f1901185630a864297ab0894214917a948b3a747ca4629860e089425a8e9d1d36039c76045b7900216dc3144307948a123c112886b0bbe00243d487a7031a0a7c25a830717aa10d42fc8e751d3e116c36588f097ab08942478307096a2f5c6038bd497af0894846825317ae123c14f886b06820d1c629844119ea1824b3c958899eb123c112829f17ae110462982bf06720d1c67a82791a3714dc1a087a5068e14f40a582e31a2713fc3b54cf5844a123c1838c5317ae12d415f80091dd233d4707845b1d6e3afc7568ec71d6207749de4cf591363e7a5ebc225091e0c1c25a829f148a0afc2ef83bb0f5215041a685370a5e06345dc91b508523a0c6298e751d323a24774845b113607745f04a45891e089443585df077600243d48541069a14dc297818d010a2914363829f096a18bc2208c53177246d40738ebf1d5a3b1c8838eb0948b02142478225057e09d4435829f18a633d43658a450882180c5eb4a458bf217ec2ff8fa91ec229147a44cf5844a123c18384b517a9320614f822498a708942ef80530a5e14f4aa64c078d9e3e7a5ebc6cf0d963e625eacecb08b638325e8c6cb27712f3e0a580fc8efb3d4c1a083470bf617fc7bf877d1e7529063d485f90f4a1aea4c5c1571ed1240e3d487a32be123c67068dd714a618bc2da48ef97e21cd45f3400589ca0014aad48cb9e0a0774784488f8f4e1e9430482d50ed11df617281db2271188e0a78ea68c3f013c9634225844a14f429784d28b17076c9cb4225a76a37620e0cded0d46379a004c3ff0012070411287df11dd08962c58225009e044411b458b844a0ffc30f86430b16164e2a0852f0b26423424286e30915187e0e080090c2a0afc47746158a5e14f479645938a8214bc34386e90911089611281c100123a642068f7c844b0704004842308163a420e0c009008a070411b82bf044a223c7be42258012070415f8045046e100c4478f70838300241ff81c1044a0a7e18387de838300240e0829f0c3e3df214fc61500e2002478680731e760d041a3829f05de077415c82e31765070620581c0853f0024297853d11963cdc14f41c18c2a01bc038807300ae002430f8f431e1e188c11485930bee0ae40e08841103205448be8ef88c473c3c7a18ee5068214dc0bc87a90f4a0d1c29e86230dc21af412f8601062e0bb47cd85071eb613b415d95428c473c3c7a18ee5068214dc0bc83470a7a3e640ab82e309fe4a6a30fc61500e601bc1ff834b0682174c46a86e9049e12cc30bc17f04bd1856022861387fe024a112c2250822100c7bd42259ed610247b7400987fe08948bd80088b27055c7ad43078a8214bc74e84b5091108962118bcb1f3d061e15d8bba80132f3c5e583ff1d323a3484682bf0fbe002430b85b90b76184c30a8e9b1d421a1c3938c0280132f2c74c88f1030e164c5e78e8d10d6180c74f8537077a063429787a90a820d342ef91b51d462ee474183ff0bc60afc13a8bcb1d321e945e888e511d6239c52086c312062374004861f03ba1c3474482a11d41002600493f10c461cdc4c54187831a)))) (q (q (ReplayFast.packedGroup 6 0x9c445495b9382217454e494782f6251a013c9c11b0a270442e80270d3a3a1c2a5812311a228b41c4817b12b51f861be87cd24da43ea013c9c1091e1f840134415882a53aa4e0c5ab0b4a1aec01385c914b237c40c084b10aba27026f8c123152e1724540854b1d222964247869d06d61574b5189c1213619646f8857f11921fdc3698a889d2b54e44634e918b9212c452c4e8782462b22516ca2d2d422b2252ccd1b1d0e2962746d2ad02e53a262d5859d077e0eecb718485090e157434949478a96158c468857f063e0e244639539128d3a1e2d2859d077a0eec31e84389cf70deca914e7985e20d4cb1881ee9cbf080c72f47098a961c2268dc8b7004d1c261ab8708939f048c4e74c0986ee4332182c3150609217673c8d1b10ba0e7c2bc801d00463c8c06c822b1812296273cc85d073e03e273ac8ab119137e61bc83a69b0b58ec8914d6585f20ea268dc85d073e15e40c08f0b1bf204c409790ec9383056c68d497b873a539242ecd851cea39e44a68df10b3a005412b81ad12f6095412b89c1133e03341c281f12206359478f8a53105a022c42e8a3f045e129c0eb91929cf303e473ac17b143d39864148e57a55253e26fcc01d004615dc1ce8f2328dd37c62b2894c9b0b222c50f971d004d256e091895a9acf03344a64d6582e6358e06689c09a6f001485a4d35872a50f268dc7a52d590f061de83c110d532061b886850f79314e1b894748fc315743f04c098c7254ba5eac87f1e71246e1b38bd488c7530c330891b1156118a182c269072e0c12601c35929352ff61dd83c117c7156c26a4bd7a43611748434bd584d20c341564a3787160b8a4caca37016a26525e9c6e101892f2e06683851e3d2c861cb966c9567125c2bf4aaf822a497253cc727297527a639996ae8fc30efc1dd94e08b9327a43f08a59086e009c4f48a59094a007453c85c9258a59922e4c7a30b9129e63d18015263217224f4c037147e0ef41dd843b02a227a2538c55714d715bc2c24027806e009c54b47e187760ef452c84390b0610fc53587a30b920cdc97087e112f529ae1dd83bd14b210e4252843f004655540918a6b01623b2476585c894cb15b427e4a59806e28fa524c123149116de2b684fe806f16dc01b49e987760f04a15496f8aae240e2b6858491cf10342118419241900de1dd83bd006d23562b985449197100c205900e916f1c7c166c3bb07820b32309c417202d17261df83c10c25136e2b2838122d5048e01384db0b920ef445b812308063e0245bc5c9077a100c7c14123877a0efc1dd83c10246184e2c185810a8917261de83bb0b92123c09144db804e136c2dbc015003a184a26dc4db004e0ef41dd85b710de402c204900c90df104420190148b6f136c01384190b6d1eb62b4925a89b7136c01383ff09591df6230969c8eab06240c588488c2b0e143d644db87760f0497b94a9116d009e013877d1501009e01385510eaa136c30a83bb118e4aa448b96951dd64a3c7cb80ff01521bfc32c96d889b7136c43788c72552245c775845d1f2d21be01385510eab15fc2af85650ac20ef41e087548c2b009c2a8886f0c2a15fc2af88ca90df0eec43748cb877a0f042bf85610ac62964aa38a7088c302c423048b78ab25a22437c86f118d1d564a693df14f118562bf855f14ca0ef41e0857f0a16159452c93df128d136e01385c9150215441dd8f751ef21854951855f0afe136c4634615877600540118559017a41dc0588a528b9317242c186148b930eec90d4027947e1df4013445986fa0e92013c48f07760ef421c88cb0c721d543d5859d004e007400a85af00462abc2e48a5d08b222dc05e80b101321c0c39890749197123c2e48a53049a2a2245bc09913d11d5624783bb077a10e43aa86390b9221c23aac755091e172445b849714c922de285849714b11d5624783bb077a10ec44587550a52052ca8a489786ca4aa448b96531dd5222e24b8a5290e3294c24a8a8890df4aa448b956b2d2921ae2ba93de88b3116422b89228efb0eec1e085530efa52a426a477d87760f0443844db87760f0495489172d2a4a3c07f86ff09b51d561df83bb2a06121432c86258152248a30ac3bb1eea3de42c092a28b930efc1dd83c10ab2134cb3584850dfe1964b7845b7877a0eec20f840d24150b2621b86e90c8500fe2e4803f05924f9a246c05b0919164e2df8624891b00c4a9244018e5a5c82183c4d52916135a14fc783288908fe200941f2cfd089621a85d111a906e62ab8c788013181c4664005800a0a7c6298f57044a21ac00481b91f0e2f2c2fd85ff047d06e6002829f18a63d5c112886b001206e47c586030c0a180411fcf7b10de556c7c741b9853e00140dc8225211a081400484b51d3a3aec7c485b90d923b0c46e88e701624ee20dcc29f000a089443582bf047e3d5c1508f8d0f021ddc0dc423f8efe1e1c0dccf8f0bf63e1a002c225057e177c18393b5054200140dc87df11b229142c986148373089418382bf05423da411284310eaa0016112877d084a1df42db81b9091a08fc11282bf060e0a849da829f10d6002400247e98ea613f2002c27506721e8c3d283470e4e0f3c0028bfd181630245f185630afe3d7c463400583ce077473d8e911d0600143048ea28efb16dc0dc848d060e089415f80090e4e587c5e945b78372123411282bf060e) (q (ReplayFast.packedGroup 6 0xe47538f69000a3cc40f080310f521e9c2e781c90b6a292c2ff8f832a423d3a0e4c1a11f6600e47538f6900f205840028f31031e3d3c15d890913ee0a0c20c8eff09a23de20d0c01500f23da40028f310f521e9c19c83470bf60fac0d1878b000616d47d782ab050a275a0b0cf690ee629141f5877f1f6501e60b08a4500723a9c0b08f9f00f2063c0d08f83177200147988f690062078415a829f1f5e176c7bc841b2522137c1a087a30f4a0d1c09b8f1705ce12343ab88051c0a380c239931b061214642a4959a82c301e40c781a11f062ee47b480051e6200e475381e10062173c2e88faf1ef2463c41c816125dd068600a8079031e1ea43d381c91f3e17fc0d085b483930f7c03c80051e6200e475387a70a6e0d043d283470a7a07241738ecd0ee6472a0e4c0051e6200e4753807905c2226c7664079856a3da40028f3100723a9c0f08341068e3d3c17282e309f6072203bcf69000a3cc401c8ea703c20d041a38077056a01e47a782e300fe07267c193870af6210a03cc0771ed2001479880391d4e07843d487a70a6e0d0403c808100fa07240e18eef02f23e0c34b81a11f3e103c5c780cd15a906867b480051e6200e475381e106720d1c2e785d12b463ebc2038285174101de7b480051e6200e475381e10a6e14f403b808100fa3e0c78b81a11f66141c15e84ed176906860408f831d4e001479887a90f4e1e9430486970ed206843b98ecd1f3d01de00a805700363da43d48541069a14dc2978f4f08f63ecc03b8f8300fe2ea48da8f1703461e742ed82b91f3e3aac7bc407788f63ecc7a78f69000a3cc401c8ea703c21ea43d285f71186210c9c5911b04523c5c03b8eef045a21b47d548c39ed2001479880391d4e15ee40393cc88f73da40028f3100723a9c0f08f4f00ae4bec421889f05760d2c1a0847b1f0601ec77780e51f262f1c7d5824f045a326a23dd33d1d4d0fae3d387a522150f3600a818f0f521e9c20584031f3e3de42ff85d10b69067e0028f310812102c2018f931f3e3de498095291d96067c7d140438c021e9c3d292bd0ee2137c1f4840b00063e7a01cc3cd1e9e15ec7b4803900ae01d40388f831e2e17dc4618843113e139c1f540398af600e47b480051e624d840218092879b15ec01c8f69000a3cc4b6e807324ca010e76590950056010c7bc8eff0b9611ec41c80b1079915ee01c8f69000a3cc41a58541067214bc1a381552ce6075477f82a91e9e0a0cb6e80731e0e3b2c84a8fa3044e122c6178f78828f165c3b340399ed200144c689632ce63e7c01c8fb30bce25ca01cc0151f261ea43d381471e9e063cb6e90570c1216d4765895f1f56175c2f286cd00723de20a3c0051e6216fc2f587870c4e237446d88350d8644c42bd8eff028e3c5a4b9c0051e6216fc3c3862711ba20d489881511dfd258e00a898d1ed2001479887a90f4e14bc29e89951e9e07544b9899b1f6617ec2da85cf12c5266e1a083470e660b9489c4995adba3c1c4af498d9f2626342088f78931b3e4c4c68047081222347c1498d883a3e7a0aac0051e6205547b481e103aa3a9c96b8f4e82ab00540028f310f521e9c297853d02aa3a9c0f281d71f3e3d3c0c785ff0b6a4d744b1c5d109a5257e7d18f93000a3cc41a58541067214bc2448ecb044e116c1048c4a916f0dec1ab854b2bfe05a2445c8b524f63cca2e4c4a1217916be3d18ce7069d11e61c8847887830d0c19a82a88747190c2fd81a10c7d08360cb820c859b03fc92f402786060ea200ac5c9004e00540c0412386a60e8a013c88b004e056c2d783570246257c45b83c10f46156c1668bfd25461cb407f857513ca497c3fc888527822ab245bc123116e0f061e08aaa92bf048c2858a97116f16bc0138123116e0df41ab8bfd01fe1f9a45bcac9116e2b0a4adc37d2a4525361ca812f061e449a4a3c735294d24ce177885c804f009c06248f18ade1f4a42ec35708b116be00a8a1e8b570e5c3ec40159a3600545484491871612422d2c30d1dcd1676250801d870e1f2200ac01504a21dcc42e85ab0b4a16742d7817b1b1200741d8863d1ace371a00ec85d002a05fc54089cf13961284b1d84b10039217612b80148b67158c5594491861a449a1ddd41303ae07948ea401582fe2a042a5801502f6253200ac5b302f60054247817f150215942bf88c725520eec478885d092123c6a7789aa87770054247817f150215942bf88c72552231493c85b31e660eec12a8a888b6705ec00a848f02fe2a044788933128e16ca478cd1b0d8e23c430d8a90928f1594a7948f19a3616942ce863d2dc64224057899e8b6753bc4b144919366257c2b294f4877f079c0f18fec877b18e43cd43bba9de2632061c54b0afd00de490946080470e443ea4015802a5b8c1df90f3002a3a2401b80152e3a292200ac17f15020eec24883bb006e005401180c3132a421a1ddc3bb077a10e42d988f107760ef421d9449232616ac2ce8695002a0eec011924101862f5c4ad908691e309542d9817b003b008c00e80d9128e43a2438d02303ae473a2d9c3ff02fe2a041de83bb087221c436385b30b5616742d7849711e1256e104899a928f358c4a64027804e222e2e48a80804f1a744ad888b0a965a8434e802712b6222c4a3854b142e158c468857f063e3a524a3c88b12b6009c34e89468923294c2488a3e9117) (ReplayFast.packedGroup 6 0x205c40988350f161c443eb858b0a724ad241ac7bf0a5214c43eb92b508d1205e34886930442088c89d92b508d21f5c29496ea902708841b5826080bb16f402e81df12da4cc440b4807ab6a53ba402c3712c721c749708679037d070630092e10c9e07023e3c7511e8d1bde03d93208d5f193c30181be8d2f259c4e2833306622b2c3ea86b10799132e3a884ca8c53245448e92790ff205cc313d6951e3a3baa311c56d2839005600a91ae8c0b005497f45f7802a55f20f4c01503d117ce00a8e628b9700548634139802a04e22dac0152a31164e00a941a8b1300542c4458f802a50822c5c0152af115ee00a86f68a5f0054af14507802a5732282c015102513de00a8ece891b005443c447b802a3b82239c0152b8911a600a8ed6881f00547a84407802a52b21fdc0150d5d0fae00a93fe8277005409d43e3802a4bf21e6c0152a010c2600a950885af0054a8b42d3802a53fa160c015290d0a7e00a850484ff0054984422d802a43720e4c01508d1070600a9092837f00542da4029802a00a20ded3170b42113a0d0c6e52675067e2b9874f0fa5061e03a941682c701140d7416180924ce20aac2f12d8d052629b87a50a7a2ea468940798f4e14bc3d1853d0e62176c26a406b9bde027202dc5ff2cc1010e00281df03ca3c6a01fc5512df500e671c8cd10d4638ca018c1c1196d001e02181551bb200540038f8300623e7c02180390ba2241c7d985f302aa3bfc0028f310f521e9c29b853d09fa139402d803f148622742da88190bfe3d3c0eb806b1d4e053c78b82c1276d016e0188f9f008605540038f83007214bc29e840d08123a9c7c984d70f220b22021c0311f3e001c7c180390a6e14f45e680430f1e016c27e8161081a188a021cbcd00623e7c0038f830a6e1e9429e804300f210342048ea71f264bac77986431816577c25484fd0a1a394a03cc4031ef1010e0188f9f000e00e429b853d00860fac99180788087001c29b853d09fa3ecc0218bcd000e3e0c0a481619e2e3ecc1a08347079a3d3c17682c1176905260218bcd00623e7c0038f8300724e147a78bf70e6e4e1c41f8835081a067c753404380623e7c0038f8309be010c03cc7a70f4a01de2fd876680b71e3c021c4e51f6500fe13f83e91e9e01a49c28f168063001c7c180051e6216fc20580311f6613943bd83e30c1e00c40038f831f661394205853d0a6e13f43bd8df30f261bfc0218fab0f4a37dc3e387a31bea00e40028f3102aa07640f28eff1e9e3a9cb6e8ecb02c64a2c1d88d9e806300e40028f31006207640f28f4f28123a9a018c0071f06102c01c87a500b6223c7a78b850b2e00c43b582b505ae163c5504031800e3e0c0218fab0816001479885e9007214dc29e84df09fe09fc0a7803f00623a9a02dc40b0bd2001479885bf0ee61e343138faf11ba236c41a91731d0a211477f81491e2d010e0038f83081617a401c80051e621e9c29b87a50a7a010c7a7860500b6472c16a94090f1a1dc47538faf09be0794a98936f11ad016e00a87a9000e3e0c0218f4f0c0a063c205860f0a6e14f47d984fd09ca1dec6f990c70f25010e20580051e6216fc0ec806b00863ecca95936f2701010e03580051e62076420585e90b7e18045c28773102e06fc46d82b522e6010a01fc0051e621ea43d18899113e20d447084f70b26081436386c90d263e8a003c0051e62001c02d8f9f03b200fa02dc00702aa00e42fe935d0c51001e02d8fb30a6e0d041a3853d000e3de403b8f170a0213a49488f4f05da0b046ae841708323e7ca118ea680ef001c02d8fb300ee49cc7cf40779ef200e42f3877b280a052477f400780b6001c30585fd1f3e01dc03c842302963a9a03cc05b000e182c2fe80771e9e061c0b08ea680ef3ecc7cf877b1e9e14dc1a083470a7a3c5c28082ed09d20b046c1935503421e4a003c05b1f66001479885370a7a01dc7cf85bf00f254ac46d86c3000e3c5c280936525223d3a003c05b00ee01e401c81611d4e061c0038f4e830f00147988fb31f3e16fca95803111c2201c9d74161829e00e203cc05b1f6601dc7cf877b0bce00e429b853d084610747538f9300ea502ca9482b307f63eac7d18eef0a0223fc16988db1e9e1b0c1168063037901de3d487a70ba21a5c98b405b80720bbc3d387a50c0e13ec78b805b1f3e02fc44783eb0ece3d3c26f806700ee4e7c15a8039000a3cc47bc85cb2786054c77f407780b63e7c30394110f521e9c03a86971d4e174420c8f7880b7181c02d940f1d4d016e27d8f1700720014798803103ca016c211808d10021b0c03b8773111e2ea47a782b528a101de27d8f17000a3cc4018842303ca016c046880711c216fc40b803fa60a3d3a01cc0051e623da401c8ea703c201dc03c8161007e3e7c2df818703923e0c27d8f170846016c2468e77100e3d3c470932d0c4e17941218faa839300147668f30830f0014798803f1f3e01e40b080391d4e061c9828ecd1f05061e01f8fb3030e1e547cf8f69000a3cc401c8ea703c23d3c2c5899b107e106c41a8f79226206862688efe830f00fc7cf807902c200e475380051e623b347c1890b02c23da40028f311d4e07840c38f4e807f01e40b08f69000a3cc401c8ea703c20ce41a381a11f6607247d782ab0f2e0a143778d1913d6242401f840d1e9e3de47c185d11771072600a81a11f66))) (q (ReplayFast.packedGroup 6 0xd5cafd493586f60de40be89368f5b1eb44aa8981135a0decab6866302fa24d24d6c551292e26724c0c9550f5a154440389a892ab1eb4546855106ae06440c689551d1e5bec67a870301521964113836d13b925563d6855106ae0dec0be8ac3075221fc48b8abf0f611eb6177898115462ad445d89ad13fe27ac41382f11052282c0be89cf12aa04543d6498185de0c0c17f898112c225a44ffc36d14a5260645d898292bb064c0c693dc925f16542b78a9302fa0af4012801b297e050c18c8ac306ae24bc0ac80ff130124be2a8818d02a24a54157489b9e56299a288c6ff10fe144415745958b2a1fce15e818d2c5516562d385b10ece27fc4ae837d11362a8c2b38ac50ace2af42a8892f06fa0d5c0c1817d12aa3db4b138cf51d1e1fccb7d887d022a04742e0927912422ea40b98f73299627ac04b873f0e7619242ca4ac5957a063c0c982ef05d20b9408a8331072a2a9c4aa89eb2c1a05c244dc95d06fa16c42d38767031e064c44d82ef05fe0ba4172811506620e54553893913c2520c93a96e0954f064c0c69096913725741be8ac511362a9a562c95d06fa0d5c0c68551158a3a3c3f986ff0e0603fc6ae89e0958b0df444d4abf8dfe06340be8a81022235724aec5b10b4e1d9c5628abf12ba2afc0c78193031a0bbc17f82e5174227c24aec551032206346b189af12ba4aa448b8eeb1f2e191405486591a2627c24aec35710fe3db44ae4d638aa2201a6aec30f055d27fe1ab8193031a27fc5628a11157e358c1bb8d651d1e21fc37f8703255227c4b4a80ff05620db4a2189ae93ff0df44ff885d10fa24846ae948314e927fe4ff8abd1546282c3a0830a93ff0be450689ff0e6a0c2a6b1ca1105f22afa6aecaa31eb2282a68dc56f1e8134662b794de9a270db41134c2f83b23a0a5fec2f106b24a9c3d84bd78aca589a5dcc1532e492ea60c78193031a0c3cb438ba18662425a5c7c91f0ff643ea5c2c5492c992a5e0ad8a9695930e540c7819302823d52561c37b06ee24f254fca9f13c22a9c2a487032c992ab6b4a8aab81fe5c92550c35306aa263a54ec54925152a5e3d2839d25692a461d48a899cae21fa536cf8514d92a064aa870312712966253958494a7064c0c6969905551b2e3e686cb0afd293e209911e8b23063c0c6919320ba419c822903f050616421c7c38f149d1b460c7818d0da1293e1b592b48d2316b42cf8191031a5bb4348822693f7063c0c8801b0042562c06b824f072627ea524c56d14a50af60be89491492054c18a814d0db20af41ac82ef06f6293c1d04a538aa612ec943878d0a01293e43e927910fe4aa42d3801b13f627d477581ef015229d4483856d262e51ea15ec2bd1525292e17883a8949305fc15e8a9313ba05f44a48a1b06f60d7c0c683a7148b21fc520c91725520d7c4138d8c92bb05f44ae4a37831e064c51b4a3f9ee627c2516c37b06fa2572510c18f03260e540a0875705d920b62a985848da33f8c4b44647894a161215ec17d057a25221f2c013004202ecb1d96ec857b05f415e86d9002600841f2948d01761b8c51043e582fa277415e882d0db20d4c1bd85a7031e004c2d8819312ce271432390d3138e0cc432c81450c1e0b8c1f287710ade1f64538869d091e0e8444187f70da22a12510c37b13ea527c79c899c905b1b64416837b06a60e844fac87f25523cac527482d8042004cb1d80bb27c61b8e2ab8f4109521a0ca4e46d982fe286a053c0a70db10af64ee82bd02fe24fc17e8930857b277451f817f057a15bc3e394e50fb21a743718a4b14411b8e538848f0f8e05fc177882d0fee27144e386590dc6183c51642bd947e2774a4f82bc8f9f0454b7042bd82fe063c0c88a41148a15ac1c48a4b132627d41ae80af1492206c93c89212dc25b6c79982bd018e1f3c4db4a4b85e227ea524c2ef0026059407f8646948b28bc1788a1094870bcc17e89f49483004c177818f03260b8c0a28646947f0cc44b34a21944227d226ec13709b928b63688d7905e2289250fc569031e064c0f78171252e274a50bc71f250d191e2ab89c50e3e13643ce84d70c8e37724fbcf69256927962b995ce939f169c0c785b103260b8c17483970ecd272e80083a893830cc417149b3815e25824d5c74d0e8e0f344e247ef85e21fba19ac67113561f64294853525c20cd432b49ab86620cf4970899f8a5a195a06ec47b01b9266e3af8842932b1cb487e498d8bfa4fba4b9c4a118d125b62508b5890df239c43789639196402a4afc017001a02f2484ca790fbe58aa483c553079e4ba429d84d491ff0444b9248e184d20c3c15648dd86f657ecb0e48db86f60d5c93748c383fe5c5244fc1c10fad22763af8759037d226ea41926d10b922662b2961c911f02bc0d994f890f30d64aeb47f386ae1fcc42e486da552245c4d0451181fe144222fce7508bd21161e78d60908715cc3e943e58aae15b42c289c50e3e5c94a36947b00a20f9241fd2a9122e5a5494f87b0902f0dbc3df44a38ade155c3eb81c10fb1091e25182250bf2183c01081930026167c2d690af048e290440b8839075e121c1a8826106e22a145279283152520e619b937d0175205e0c8819300420d3c29885431f42120caaa8eb3149d128e11285f90b9a42bc2514247848e097c1c886bc9027024404780288947193c2fc86bb27220e6c52084a30b9a) (q (ReplayFast.packedGroup 6 0x2526058892292871a8c0da91da8fdb0d5c1bd85650e120e9c071927c8b23152c1f2c3572d5500de4de80cd1291009601b87a30026006c012837107ca4ad40ad954b04ae1644128963b19ce1fb44d089751262226e058898087cb0eb41f245af86ae1f9a1f2c5af0732097c01283710322063434283e5044d200e1a985c88d2b0c3c44d40258026008405d8037004a29f21c7c15309a90096012838f091e128424e8a8514761a0cafc438f92860e3c34a83570a96006c01096ab135e2a5c0628f0b06de1ccc4c78977100611f24bbc115025e269c4c8438f8d2a0e3c12c9607018e0e6488294f70ac229d24a1c38f143524be2b194f6920f53e44d4488dab9603fcb5a47ada4ce267234ac5af071f1e8c1b583ad256a339c4bb423f9df63cbc1418f66804b1e8c2d6859f047e00941b5838f075a4ad429894d10d2a1b9c12a95e91ce516be01b818085cb4aa4463911c804b009411f80370f46098412c818102b60e6479192b506de0b944c78961132e264c4d782fd06fa58d2172c7ad05ca25d450989d905fa2a42172c259073209840c781910a8e125c17285af0dc2093c06389188b5f063c0c68fbd2d52464a172c97105ca0df44c44025806e004c00d8025004202644d18a5d13ce02cc2c88a2312fe4e84410885306b6065c17e820b06523e122c8c0370322064c1b583ad0b5e25fa1cbc35d1db908fe0ab8085006e05441cb87ad047e25fc4ba89690a960d7424b892e847f055c0a8839702961e8c11f836b075a339c95a423f831e004c00d8193031a098412c932f0da2416c82681d920d21b94374888d10d241ac2c89065047e418a368ca4313aa0bdc4e94397832606349ea42e592fe25c44b0897513120d542a396be806f1b6417283e5006e0ea443f92a9072e0d5c76e86e312e90e5e17283e5006e0ea40c78013003606341cb91ad2302075c0ec900923fa024c43486e5268627d21cbc03713960f94a4682e5073e096468c83a910fe4aa443e818f032205f428f8aa1063a25f4371839320723b744a142e593960b9428f89ac85cb0bbc01b818f03260e5c19882e513c20b8a1cbc51f1396155c3d192e10dca1b9c4838903256a273c1cb814b0da127864e585a70b6204dc3b3856f0fb21b8453849ad935a282c17889ea930b0df41bc89d092fb00dca4683e5135e05f451686e314d91b460c7818d1fc61b444c289892e2e25f2483c5390dce16120cdc49901bf51fc795403782fa066cb1d803712ea275c498403783360dc40c8818d07ca089c32c839f02fa272c3d1819301be097c1a7839b006e2a120cdc39f0a3e09740be83e51396063c00d818d154225245428a8d133a27741bd8e7b13ea00dc17f80af24ce15bca6c906120b241c428e81570336065c0a996271f865514483940b20fd00de5168949151a2a64b42856b1cf626f443e803713f5275e1bd950e9397171c15e438f82b61e8c1c747c989421f224d0c497094229824c0c899019a4ab24aac54910f124e67f881d9202d1ace18a86b2926718a44ea492b831e0da41d68f4f1e9a4ad244dc193031a0db4154475785ee0e9226ec31509b918a60f589e713da226c4c08629118a231c93c92a9122e497c5c280ff0dfe1d5c4f085611256060c3f9893906f605cc92e80610232189a314c98112aa24cc37f8629170925560c780ff24be0c543f9881b09ba24e493c892113c20dec92e8a1f09d20e5c51f493393021e7c2a58357126605a440d882524f2247c3ab8f9713c215842bf850913ae1fcca16893913b2497422984e3114524ce4c083571266206c4129279123e25543abca2109764a1c3ab89390a522abc280493393020d5c31489331f2d18a6495818f0306245493c83150fe6137449c89e106f615940b9925d00c204643144933862a24ca4c0c54b06ae274c1bb898105de4a2c1d388790fce1bfc43f888501fe4aa448b887b1dd624ce499895592aa27824c0c3770a960d5c74796c719ea5bec37f887f0cb202a4954925f01fe26044ec85592db20f3c43689d70a1227824c0c3772c6925562a585610a1215fc4eb9653285a2762499c54b134214a42ac893313b224e422d92aa913707ac4f38357073e167c2d8873113d6226c4d689d312aa0ddc6b2887d10fe1f9c490891701fe52dc28589f1153e15dc18e89338b4e04c40ac84d9030e51ea44dc1eb13ce063c0c98933072a04bc17687331302226c564887d13e22484b57498193d6142c4f0493383d6279c4f689eb12661e144aac1eb13ce27b44f58933150215941bd854b12560d5c0c18bd72df61f9c4e580f100c23c72499c92b06ae060cb0c8b85122a247c93c87fb0a160f144f089d3113624e41bd856502e6497403080f10c51226e0c7819315920e540a089f112660b8a3f9c18f03260c5477a45958dfe2aaa0f5c5950b4e16c43f9895505de26041878a5311fe1bfc0f587330ed20d5c1d28e8f11022af44c387f50f12186c55b8d1b113507ae2b681ea94a705f4561489b86ae4fe444d49818b3e16c43988bb892ab1fcc4aa8595032605f45498981145a4efc56149ad85fe0be44e949818b3e16c43988357074e21fc9548aac92ab063c2ca8aa70662569c0be8ac3031a2a4c288c55106ae0e9c288928a926b1b9c113492f8f5a49840b447ad815e02c44cb4595925e2a4c2ca87ad02fa346449a8955129226f4b028a7492ab) (ReplayFast.packedGroup 6 0x4c4cb45ad802626aa2d3c0130fb5037600980dc8b3f004c409459380261aba2c7c0131139070600981c08b17004c40244a38026128a004c0130011005600980148b13004c2fb4245802609122bdc0130be514be00985ca8273004c09c44f7802616d2246c0130b2511ee009858888d3004c2c744158026162a207c0130af5101e009852e87f7004c27b43eb802612321f1c01308f50f3600989ae8777004c23443af8026103a184c013080d0bb600983fa85af004c1f5413b802604ea169c01307c50b0600983cc857b004c184429f80260b5a123c01305a508fe00982c08463004c14f422d8026233210fc0130459072600981c8837f004c0df4029802600a210ac067271107ae0888193928e14ecb604191832e3e9a0c7c3532d5506362b692f2830753ac20a923f0836408a0bbc215235a46040eb9008806f07548ea4025a3fa46b40ec91808043153443c401b8776504c8ba81df232d004e010801b004a00dc00982530aa22a641be87ac81af15b47a04021806e004c12a8a1a803700dc0098191031e1ad41cd824f0036008479180d68027004c012c0251525004e0bb8a1b0306009401b85ad0b3e063c009818d00420ec41288693017624f45ed86631339060e0c181eb043e05dc01b818f0322289455c8951075a094481c881b120d060e0bb818302f628920c1c1eb094205ec01b839902b607ac10f81770a92063c51789710ac615fc4638193256a273c0c18f4e8327245c130821f02ee28bc01281eb0af200dc1cc85490026064c0c6802106a20ce441c836d04421ec449982bd0dfe29040a9960e843f05dc10f8a97075e286a10fca8503d615e40c08037004a16b42cf818f0026063401083af12ee09443e48f2f1e9a1a4c05d81d5127905de1cf8261004a07ac2bc839f030200dc0c6823102ee08fc4ff821f126508fe2bc839f031a0bbc0a983a910fe4aa448b8eeb251e3e5c05486ff0cb2257449989ad2d6a572c25889a1232505de1cc839f0b4e167c0c781910b62064c0c68ef50fe604bcac582ef061e054c39882ed049e0ea4499876702ee21fc26c947b09764aa448b8a2d27d64abc4d69257232508c601b81eb0af20e7c0c083992a9600942d3859f031e16c40c987a50c0a56ac77a839f1266063410fc231148a0ea20f5c087004a07aa0c1c1d503ae262a01bc183047e00dc0bf8086806f00dc11f839f0b5a169c0c182470d7a087c49586910a921f2436c89d1131206d450846d98db20aec15c934f02f624dc4a847c987623d9c4fb46d9936a16745044695870e15243e44247804a091c0f5c1eb0db11a4610f8037004a28a44e68a0d125606d44c34247847e060c012818f031a0ec41d683af12ee021c54b85390fb21a4473e9565048e559a348c9870d22259210fc21f047d1a464c18615126108fe0c1825e843f060c01b802507620eb41d78a370d22063c0a5818d028a1a5410f92b51cfa08fc4b4421f8a7a5b040034183806e095c50d8183006e095c01281eb03022a5c1b6821f152607ac53e81eb0302006c01080d913ba08ac23e965b029a08c4647418383062a62314c4972199060e01b81830c510af61b285510322063450996ed1dba02c495488251246231c48f86590b66089c511836d057a27543228a268c53095c50d4183804a2a4c01281eb21f6221443d887f122e4aa443e892106b2009401b89850f421b1c10285512a1e5a549478f9701fe1bfc2e0895d0c521c0414088730c9a19b44728183285a28ec53e849d2bb5060e0c18a5b125a5abc4f885ed251124fe2a984ab0b0900de4de85b10b3e16b42d38d89127e0eb41d780371dda3bbc95a493f937a00942d8859f0b5a169c6c480130042060405d81eb127e264c4db80cd015e40f24c5c98b1d4d26f64de817b143526f64de8a670a9649a44ce4a67804a07ac53e49dd8a9226f44ee8a8d06f21c0c94549f7875a0ebc4fb470789421c1a4d9c2651091258693c8898928751acb88493d92c226cc331908a926f063c49e8931128624da530c39912e929768468e9694b33b74a7c8c6094a73b747174a4392165bba3e1c55d0f8507a60d281e885bf01cc02285dd1a6d0b6616f82d9069d28fe2ef861e945b1094159490191d22402510c06f10d109c63a5827105cd287e29a853321e65904b604a178b0a054c99f4a0b8ab61c7c4e2867d0ce21efc3c983330c5a17140df4861834621824fdc79700061e724fac419238127c61be85632b21053e281814f087d27b63939031121126ae9a383150ea21ab435885cb0f2d1a5e4d5871f0d2d0b161a982c48b1f0c442c74321952e0c824f5c37f2c25251e2ac8a589197158c4a346d1881a232a118c6d10461240e2a989028b4b156c50b438b871616924f3c55328d910061b78400902b1574b8945058b9e205219ec33d0a09058e2e9816293c319ecab849d9800a39fa4e9c0051e51273e0028f3083db0d840f649cb86fe55ba4d7c7a327ed16d63d185b4858b0bc416249ad86ba2e5a4d4c39b2d6d163e1c9858e8643056cb524277864209da1b1c3632ae51236188848c83a300140e8429b800a0a6a13cc31904f1269e18a949093470dc4ad64505869614123edc5730fb6230c44e49978ae622743eb49918ae6227e1b58391113e427a4c7c4a117d525fe1c894e492fb09bc094932e92ef06440c987a507220d3a4bac7a32c5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156c4d7854b07660ee41db816710364aa4451887f06563ddc77e93a509a231e451849459262147c4f9835d039226bcb4085a5146203fc1bd87e692830c740ac493b92622a6a0e4c1c912762a3a327c71f0ab626bc2a58967138a0cc41a8816701fe136426b85d70a661f5c3ec864f077507260b696810392060249dc9af0a1629da498c9af0a960ee41db87a10ac6541c49288c70afe24c44ac893b12a20e244a28aa5296e2804200894113c525161dc83b7135e541c49d85630a96231c2bf838912b2156c3d0899513be25061ae8964927725642ad8931145a26bc2a583b9076e289c4129507118e253c0bd899512ae24ec287970d128203fcb0585b31289253e4988a2d129e05ec4ab494f945a26bc285817b129d25665168a3b02f624c44d785630a960ee41db9507118e15fc3d08877123a289c412895712b2143c1b282331dd64a3cb29894101fe1bfca168944947724c44d785630a960ee41db95070f4221dc48e89251ee62a3c54a8a378eee4a3a517cf97152924c651689af0ac6152c1dc83b72a0e231c2bf848f0f4221dc48e8a27104a5a04517816702d203fc0548a37251e1eccb2986ff0cb25ad449883f702f62512498c9af0ac628bc516831b2d0228dc1c48930946f28ec4ac8389146d28ee0bd8a2c946f26bc2a5856307720edca8388c70afe1e844b24a2f945a5a0418d89af07720edc2b19507124a0c7c1ae83650f9627bc39987270f2d28b650e89af07720edca83887f12b5119e4d7854b07660edc32c868508cd28a62ad821f0f75289e4d7854b07720edc3d085630a4d289697983fd00f611f2511c52f0f2a18cc0b781be94375a44778872106320b043a9879694271e8cae38ef106de1c8429585290cfa19c441a83bb06761bf43e986b10581119e4d880b508ce4e82508c31914f258ac39385df0f2e40c41dd89090d5a2784846446788ce2082506c0130cfa19c4505c7530e9206fa119c3b9076e08ca504c55b0f7e1eec19986890cee0f8c06e85c5082927fe1ab962893ef153c05a837b2df5277626095e093ab1e943ec8ea906620f342a289d18ca24b8219ac6ad0669273e25d85770a0127363bb87b0937f159caca49bd89d248420bcc575027605e23e4c1fb03f2516a35fc3cf0f9112562c785b110860e6c30186be88bf0ecc1db8547092a117c88e49b788fa24b403d80a5080e03624dac39d29ca29da4a8c3b9076e51a41c48950935f072453f49778d62266a3b1c39d0ec659524b8c6b1033d25761ce91048b97156c2e549318f420ee41db855110ea21dc492891d294a1f2a0e4c1c912611df61d983b70ef924de22481be84675a542a8942e839307241198a3c8b2b245c95496950b2a4a3a230d6f5264108ce4ae8461046614340e48a770ada001c25d85550466240c7a0848f150e18644bb8e7b1536220c44089710fee1fd417c86d70daa196434e87d911e23aa419887330a8a426c3c4846b126e2a524bcc56d26d50b9e169802907b61352119c23305ce2a3c2308d1b1e82157c2b8971f12962a5453b879f06f62a6c2a888db12a324cc42cc4e91ee511862308a5085cf08cc2b684611e822942119c17d151e11841738a51046621f2173ce7b129508ce4a5839f07720edc93c8921046627f43e38315153625443d08f332dc2529c45189bf022a1ccc2a8839305ce2a5413083331dc508ce93c894b03de29dc2b68233153612ec8e64233a4f207bc53b8859033e539434e839b137e033411981b512f126ae1fa93210b2e00341ee49a187ba279a230c1c908c1264e1fa9471132511862308a3c933b154c2c285330e3e2714880935909ad265e30382b288c3124c23049938d6223c24c8c39b0945262e95782ff252526261eb9504828305043b192be930f4aa4aac498584d254ca3f9c269061e4efa312c3cf0fe61bfcad991ab0cb2189487941c9839225760be894a915703fc05489c888cf22ac23344638dfe1ecc32c95b28393118c4c2895d039228724c2c46312ba29c424784a514a211861d983b71e56153c230495d92ba2a6a4bbc56b071239ec43e9279124205c47b99483022a1ccc9b58a7692bb25dc4ae8463130a58ec2ab85850ada14d429983cf2d8243cc0a896f529f926164bb8a5093071ccc0094977871205fca878a1c92670ee41db8527106205c2231ca95126224cc2b4855f08c624c24b8ca7721be27f2231c35914ee240c49f848f094a118a323c5550c8d118e1d98a51150e02c42314969a4f221f473d496587720edc2938831104a05cc071816892bb129452849518ad62a6a49bc6ff0e0624da49ec44b05a524de26c89e70222278a499c37b06b21e7c1dc83b70aa254d4293493182fe2872496c57528f524ae66a80cd16b1061e3038186924722bca064907880e05e2466d1fd204e076c8ea489fa666388244ec5b310734b6c1cb4813876e0ee443a480586ca0ed23f9c5592c324a3c07f891d2cea4c1a3edc677037d1f2631c84a708851eb61be83590a920e943bf878528d65aba36cc379217916ce2a385b28d9713a4272913e8d7b1c9c15f46b583fa4c4a357c04f046d1a5e0fb824e8d270cec95b4691910a21ec43e892106fa158c2a486cb12a9008633080208cc71284a7b4605a27e13948a142c98bf642bc0d182c88bef175432881be8027004c50545f380261a5a2e5c013113d16d600989908b63) (ReplayFast.packedGroup 6 0x19be94780a901fe5842245c5490afe4b544604363948a15fa08dca450b6500e61b180391b6e046c0bd848b1ca20264699870304ae0a44638448b84ae122c5818ce1182a1594148953b29ee1bfc32c850f091e56cc65c44db819a28dc44c411b8f3e046c04c8cdd1a660d7c0bd8b61019a095c63881f12886206c93c89cb2c3a3ccc6c0855f297e394a08dc17b0235122e5aa8c651cc2226208dc25709b6046c60a829129ee1bfc24e97231971046e2a4848b093a046a26dc56516a9122e1b285490916226441492a9122e53e43d88c4f0dfe5c8a245cb3f15de5504b91411b8afe53dc462896115dd045e24e94f680730d8c6db817b007238c471981170e0e2d5208bc36916aa045c18984a10a92159430a857f118e245caf58830822f12842a48565126618542bf89c3193a231c1c084db2552245c337811b022e4abc0aa403982f6122c4988695071228f42a480392872234251eccdd2d0a393a245c31b0722021c06d943912b227bc0548a3d21d212cc5269667099652fc9a38631231a14a429a9393091528f651e8bf4949b432486a8a4d03b610dc7e74a5183ce5b32526d0d521920774875489b825e0c121b1c89b06c636da51bd2771052245c51b4959a0a62d521b1c17b04ae293466e8e1518e22564adf8362949b28ec5aa905312ca27ba523d6bb2d39291646392a92d3928ee05880af18b128c62b292d91131226e5188e4f1b86337c70b849702f6226c5b14a31946205ec51d824d1c2928f65f98b950c2a2b6a34ac69516c124c6729893116cd28ee4fc861513ed28d62509602946309346d5454d8ad60dec010854d06b221e494583a70cce197443e8921294e532c2f686ef114923d605889ee914b1aac47a88a4945f248471c94cb16a928b61be83771b0d28ae07e8028944f0df41bd8b66944b0d641d3887f122e38cca618e08916f0dec45b4a1d8cda189e47488a482ab055431347e382aa1f8a308c1550c211f960aa87e48017055400547dd82aa1f72452c1551149229e0aa88a691a705544694a1582aa4a223f5c1550fd5283e1bd83791605280629993ea93fb5b6c71c49f999be093466249f796c609345a4436383e20d8a4f9c555094a29aa4f7d2631dd5278e21c86072b19277e45a90fb19c5276e0aa84970a92331470d8a5506f222d42b1959b12aa21f42e089210f9a1f2c35386a517a21bbc93849d5ad5638e24ddc377193926d6b558e5893630de467149af918e233c413970a933309948894965892e38224acd4432d3a31624abc0a92b95254671988bb18c91dbeaec876f2ba609ca4a7c48f0c49252e71a86451a4d251625084971c2d20ce1af8832927715fc2b18e38920359ec88948b786ee2c92386d3b912021c32231c4630f611fb63f688b68d2b2d945818b630d2a2d9a498c9311cb91c1e2b286150e0e3052499ce550c2a3382498cce30c2a3962418cce10c8a3232409c37109451df618c96448d230df493793c488cf152c85e43b986ca5aaa1dbc87d122a0e943c28b84835306a4a2e8a5c86571a4487d4325866246da18fc829124a3dccb708733022a12420e4c3d729f905564d781550a1629dc49d81c9028212ec4d781550a1e0cac50e89fd06ae0f1417c837710fe58d49548a5124be03fcb608a3c82ab055454742338c0e28920aac931153608cc18f8a9508ce072419589672cb6005428f835113f228540aa89da863f07244d7831f0ac226d218fc9af0a960ee41db831f11460c9474a89af0c9f152c559431f935e152c4628ab28467193c119831f102508ce4d7877d06ca1e7c4d7854b07720edc45182331036231448a80ff1dd615fc94787b30152123c37f86592c9d204e3cf81c9135e152c1dc83b714ae158445182330a12231448a80ff146a15fc94786ff09b20f541fd84a114c5193e4bd81c888cf21fc954887d039226bc2a583b9076e25ec32784670f3e228c3bec56114ed119e442887b10fe4aa419589af0a9628ac55483572baa497c2b08509015203fc2bf8a47091e272476e8a68839307244a5432b839205ec4a5431f935e152c24b877c839307243cf8812839307241db83b9135e152c2b28877123a0cac18f86ff251e2a52195c9af0aca152c1db83b90a4e20940e480ff04665c3408889ee863f26bc2a58565076e0ee429388310656072426c8467063e0d5c1ae8365126628ac4f781151236283c0f78aa9062e12ec2b9936b02b2061c27f446788ce0edc1dc89af0a96159443b891d0cb23e5c409c1c91529119e4d7854b0aca0edc1dc8527104a05a405496b51026231c2bf848f10ee24740e483f7145e26bc2a58565076e0ee4293882502d2204c463857f0392116c5348467142a25141c289bb04a2510c4cc4945935e152c2b28813118e25942bf4467876e0ee44d7854b0aca149c3fd94c0865707244d785651262152c1dc83b7158e1e7c1b282330a4e21dc40980ff104a24744638169251e1ecc2bf80a92ca61bfc32c848f2c9e29ba0e4c1c90976156c1958573027e544c1d987bf0e2e117c421899b13a9117e0e0859309f90ece2b98331066e1f64a8585b0827f15cc25d855b0f461eec970872906620cdc2d8813f0fb10cae28f855b039226bc2b2893113e62514560850f149a0cac07f960b14de0ecca6892e114620dc417f89f713610ece49889af0cb2119c22f8aba865724c428f89f306ba)) (q (ReplayFast.packedGroup 6 0x268e24e8d9a915b04d445649918942348a4b2c26f12e9258624b8e1092b3113c2d485a10ed1252e24b8da8928f125c7074479a912535423c49458976156478048ad825600a234ac69504ae066a34ac19b04a224f42bc80392c761a5425888ac927b05ec0cd493b87761ac4011420f9132033410748ad92b2036c8744695946a2514727419b8072066c34a88ad0d0612a449d83cf2e5924ee01c819b0d2a22b434184a92e5a1b8c026948d2dea4c846f180930a2d22b6456893b1b6e289ca878e08927700e40cd869514e2155c37086e7268a4b82499c9c521a619dc16b46958d2a00e4b1d826091f70b5c3cb46959c6636dc0cd89331c1200e40cd856f1b6e126447d899129b20dc434e8f2b10421fdc34a8c6492673824a87817d144d24c61b8896691f736dc47d8a0f2a1d23ee6db80390336155c12e89a31362543a456c17d0337066c71843518e3a0eea0cdc181115a36dc1a8819a87cb40ec4a381932dea24f21a8c37d0a96252a0cdc8ad07ca36dc0cd80391c724d5c791835118ca24c454483a6915b00e4b1d83e48e1327840df43e59b6e0f944b2859088cb4b6c2d943e59b6e066c23283e52be638e21f2ca3b01820f9438480c512ca1b8484347099c3626c485f8c748a0f0eecb8d446584a600e41f289650a960d5c4ea855b13450f9638484971692141c662419b833638c213ec85106a60de40f8827d2c79066e0cd83e51b8650e42a5835713690f960cd8039094236dc1f288ad125e38e21f2d63b0942152c1f2854b0942386c79592a9118e24ea0cdce3311f600e46db819b0fda2d542a58465126638d42878c651bc6201cac382ff1a4d11962a58357094228ecaea88212552204443f80eb074e031c1bb847d025e30d42328d6a926703147858c7710ad066e6db88fb03020d5c0fb803906e20e6c3d1815b12660d3c0cd868f25622584954887f07520e9c1bb8e351aea0bfca328d2692c3152c0fb95d524be02a407f8227052e0afc4b094ec83373824a87819b06ee031c69d8d7492671c7406288571e1523eea1c8e331b6e23ec632854b24d2334247dcdb7007223ec71a89bb0e1224cc70449bb8d1e33442a5835706f216bc1d380ff10fe4aa4aea80a90a1e378c1e789619bf65b02499d50f03364a744994709941e1c24a878b4892a300043f148fb9b6e00e4b1d8e090302596c499950e91b71c742c59639082a1d34b8d48199032002a45bc37d0a96499a456c59118e9215e3a3841488cb0d5425085470166199446d911d0a46119445687fb10ae22da46dc355118e233c42887fb116f23ec1949582914f1a2c33c81be911b12842a58a30851f1bfc07f828e909718243b8484785f258d23f3c8db1ee51c1e5da8bf70e6e2fe2369c5c113851a5633286d28c9f0d740b445078aca0d5c46e413d913249e446285650c9d00e671b803902fe04f21f5c7970f3a0b241d1409b8f2e27ec04d879c860319646fd424987b6136209ec039049204f46db830106b215440be8a2710f24a2c1d386590b8221f443f92a91dd65a5451780a9015602b432483eb1c663d0425495ee87d7289c1d3887d145e49e471c892116aa1a84b6d96e11ee629cc06580f106571bbc34a430186b215440be8a272a1e21e494583a71c362d2452a85c110fa21fc2b588db24f24aa47b987cd02e605c477596950dde17b432480cb019202b4383413d9a320cac719817d1b6e0fac45d8c6503ee38d44c5813d06f622dc589830f04d20db47af887f004e2b6a09ece35131615441ac928b10f20e9c37f865910fe220c95488471dd602a469394cd06da378c113830117ce0654181813c87d734644fb837b14490cae68c87c729b61a740be8db7116e28942aa89f314d6123c1ac83a711061fdc71986d50603378c30e8be6849300e412f8db70492277c43e927902fa25644fe8b548493346c4258cd0807309241cf803883230c040c842499c6206046db88a704920cac129896106fa38e2195c2491b6e552c2a488a707d60cac93388bb06fa3962195cc73065631d21f5c3590a920faca1c87e72d5624ec5168e5b118e262c69c836d061e57aa1f5c3590a9250e43f396ab127628b446388cf07d61fec69c8827075109264538f2312a21e9445383991b6e552c3f38377111a3c2c06286010d6e09246c195a11316141c67c488dacb635d23f3c35912aa2a741d386590dfe21fc9548e3300421f9c775888d1c11229e4538e30911b02a444649b186fa26c2499c3791375229e01c8359114e24cc50783a710fa49e45aa889919a124ce499893112c315244a5d26718c924ce499837506fa0de41bb8ce3193a252cb2d8960929704bc23e87a506da0c3ca3293512b2524ce102854906b22a744aa83a70dfe196443f92a9122e543c3f38eeb01fe02a44e5894b12660d641d3887f25523bac05487e701fe255432c8a9d0dfe15242ac96b513aa123c244494b92960fec85c8e0893970d641d387e701fe543c442887b12aa19641028549139624cc49d849d03d6378a499c54906b2276c49949cb9c12272c71a81eb0a1e378a4e5c77d07f5270e31393b892c332344c58ce0914f229c01c4933ad56386a453c8a712630de466848a7914e0d6454e89550fce0e9c37f865901fe21fc9548eeb0152583a453c9f9109757447044039807236dc12a825112a120c642588a68e0f03c434ac7eb114d) (q (ReplayFast.packedGroup 6 0x46c5c849cb99b228c45ae414f87da053c3cd401d95ca2b3400e8ade932b282c3cd46a3819a1a8a4a0c5490a8e3332351c6a316bd21c62508497199121ae250849717bd1f0619a858f037e1ac442143f3819a2d6a09dc52f0275061e39095c7030e14ac29487530fd21e4c1f683f325cd1b162ba81310a011a2e24e8d9c8ceb156c4ca463b894236ea2c4c63b16650f3621c804708810f16295951a864f0444b614187914e3bc2004c6070bf61102001c0030af200240c342b18e5e272a0d3c4bb09fa01fc9b540098ab212ec0048180830f15e40c0832704a60c9c0c3800309760444098934b125a13140d383c5056209a41878ef48563181c1b687691a2a16a413682b109b21b140d29125084a087437543c5a696181c2bc84ad1362289498b945f12be277a0d3c4bb269604c4496860709860db44ae86750eb21ffc03d932b04fe26dc0d38a4d037d0c9e19385790302000c2ac84bb0013056c2ba89db09760444098934b25ee4fac004892c864f15e412f8181000615e4517839909623e4cb0d857502b612ec102813126964414496850101a6289430381a507ae02449e483ff2326486c43890f6830f15e40c3818082771d3c3c986390275061e00184bb022229e418c8131269624b40c38158857b0df41bb8b2c851f0df41bc8cda82830ddc1bc8c9a819f15742c440038006033c0a0828f166615942a583272552231c2bf894b094229bc6dd82bd1b7d0c9e1cb970d1b520b3607f96c2851f056c067800302820a3c6de82cd1b7e1e8c25d857507990b369578a6f123a29cc6d4428f8d1636fc5378da9113a25ec6e041419a0e033e00180cf059a128424b81410fda2d645a38b5b1622262c15e8b5c8283000c06782cd078a1f0417f898b10d6207c954886310fe292cab1970f064e0504b24828f2d85050624b8d690282241a435c49724be03fcb618a2f14da38423e0c4a1128e390c15e8a6f1c910f1600182cd0942125c2a58d1f1a561a1c1e2887f25525754054903a878b033c6968357078a33dc0a090911a610b362bc82cd03010bc620a85a6859b15d40ad80cf000627a416684bb13a2152c3e082f11c9a4abc537891d14e6384a3e0ce491c96046c5378e0e85e3158c3e09562859b15d40ad80cf00061e944ae82cd097605042ad8545014a04c443583ef05a654142148940859b27a42a580cf0006050417882ff14ea35f41bb8d652c6a21fc70892a9059a5b0a53ad2af0e0629bc48e8bfd1ad229ce3fc839685e339246bd8a6f06ee0bc4b1a8e0e93d30d5c2a589e92d5634c24f4c0cf1a5a000c4f48d2f028233dc1bb82f92c6a58ec68f49e98a9629bc0a08d1f19ee02c41bb82f92df527463d183cd86e2156c2a2886b2696181c191c9d10799033e00180cf092e0c8c3f68b472c7629bc5ae43238d1629cc24b84a1091e12ec4bd8a7513d20c8c3128e4493d30df4708949913d24d2a53ac4a1091e241c1918e4694e7125c250848f1a56347c191c6870aea056c25d95b3079e15644ed83230a5d033e2bc80cf030129beb2494a92d85033e067800314de1a2e1b881310d1529be2a5818f0a9612eca88897b1c9a35fc1bb8bfd05e21bfcb1a96491c25033e2a587ed1622033c4638a6e819f29cc2a587ed16224aa448b8f2b1a3e58ec53788c5124234bcb2686ff12f634c42b1837d2a4e033c3e54a738a961fb4588888510f629be2bf856312f634c24f2c4bb2a21227e5ad850f167904ee25d85730e9e279409d8842800715e400181808c770334655413b89fa04d4a054003800e056c2ba80030976227c24789b1093a34442ac868713b618ec6ce8545089604ec5308de9131637ac534c37126ad29864ea92be913f12ec001857502b6001c5368a61026228949a5892d12ba22bc88287330c0e517c1cc8d1514d2227a530c00314da12ec2ba815b12f65444512934b220a1ccc1cc8a61113d29b62ad8c5294d31564b9a854514cf11fc23589de94c315644ed89d58ea6275231dc3db0172121a001c579096624a40018131257e24b425d945f0c0e28944ae8a67220a166c1cc90230c7628b4211923e944b04c42ba934b132e13fa001c9290af212cc25d897b02624d2c496875300060acc6af8a2c934707dc5304929893a12846f346858d0a2712480c4971461227e2a5889f134624042b18a24920336d46878d5919662f241cb826505e6240244fc54b14d2158ca538927125221ec3fd889f0afd29a6b828a6d14d258d4ae882fd173d29a66678d7314d22f92536cd252ba2324a534c1b5058928962bf8a251e31227e2bc8497113e22d48d84003800648fc20b84232436061c8114a6792ba22bc3b44a6382ba56ba4ddc9bb016e00a252ec3530db1296e2b28b3494af421481080e121cd295632995e694a3128424b8dae8ceb0e7433a86810b612936356865689bb4f4498284dc930b0c444c2468d8d1a19ec0df4a45845a10fa4ddc9bb005128f611b8a3b857e10fa51bca51119928d639092b0945f128424b8e0c945b1b040189242944f0df4512c3871929283e24e8dec93fb18c431b81be920f125c70945018732241a260c4c10a0127e615f90ff09a51a2e95f868b214527de3a488a693e7323c17a849d13bf408c87480e1210d276ea8589e093ab12ec2978a0b13970f64b9a49bb84fe500a4dac6a31c1926c624e84971bad1a2e34586791415) (ReplayFast.packedGroup 6 0xf6449b493390a64812008c011001a050a496c2432d1523ee1b9834e91b71b7406248c3a03e102c80a47c180a20f722d3c5a715e11ede57885a7162914c60a99599071d0706298853903823aa2395c76b1a2a181c496472986662702137c26f02125212290c3351e1603143008a2883170cd44e5818a87172e9c1328bb6861b0c3413495a30c7a5a7c2fd838a81bb148450486770d121c5c20a80dc8b4f065c56e4521aa6e282451487290d720372178c31518ee24ca13ed2a92dfe0594290827c819f033c33b868905e2163c38c89dc819f1574b599537019e1cac35c85a68e231adc35c857a8a0f15a4718447b873631dc283847b06661c4420a88c3037d1c463888aca8a0f168435c8506838307043eb475f80520b4c3af4665832e2eda2d8c3350cca1f042d8858f0e2e51f20c5c3351452087c33e818b0581067e4bb819e85970df416545258e420c5447d4107820e0434014445fa4f214921a8c39b11b614a4a6c87d70d6e0d4209fc13f0f6e19942d1845f1335199625d8664907720ec6a048a78aa2525a0c3d691030d1ede1b8813f0cf215ea37ec52b0cf2229c3db83510df92a2e17c86a283170f8c54541898312062c43949438e060d7c4a141a5834a00a2251c36f09452a1e9c7961c950b154c26b475786f21d5a41fc365107d298e2a89266949f1c641604851841a0bf44288bd494770b0497047ef8e821fba05ac0b521964e824b2c1f7072625924b1c8e712c528b622185fd087526ce1af89b282ab03c40aa4a0d8e060bfc76849ff8e9e23c24edc11512f127362508d6e9397165c35880dc933f53bc6304989862257aa4b8c33518a6320438e83510a5225c2182d347164257b4182497586de1c84778831104d2512a4b8c7110fa61ac40df483586da1e943908ef10e3a19e441a493b83fa238a09cc269072a056c4ba81f906da576418887212b925b9416b8139224d19c66e287351aa9004e4e280130cfa19c416b47ad8ac238e21dbc35906fa1eb41db887f1242245c4e696ae91fb53bc62e46658ab6544c09f41b38cca0d5485f83290365238e1c991d091830df45bc489396ba3e94576488f95c2065c57a486d94c600a20d9d3a1016a06ca411c82329dd0fce2a383f28fa3158c5af475f8ab62622351c38113fd13160f384c4806f00dc32146958b4224ea124c10f04910af61bd82bc8cd3000c34a45eb86ca21b22eec5bd149d148e1bd9626898b17ac471448b86c2223a0cfc33506de1134123852b0f7a19f4160858f2bc104ee09d819e88f34e84620444d86de091c3df413b92e21ab409d441b999e23f460f43f389162304334852328b10fb650689c484e715241dc42139b7e36a4a698c4084030ddc1bc8ca283d3113410040fb86ba4d22044d68302d1017620d805c803b28ec00d4003800609441f986a3003a0544b61401d87e6000c12b86a32c7617740bd80db0762224c3af801d075a095c1b480fb0d82278404484c525da04dc4ed9648811323340bb8089000a0874109821b0ba6599431e834f0b460fb42fd8137026a04ac9e581e904e503ee86f8479119a03ec0bb401d82f600742b983910fae1f64aae8599064e4cdcb24475f84ae1f441d6875e912712845378e448fa3277c81189cb23ed1d7e0bd898f003a15cc86f87d70fb211e43af955d27ae224a1f9c00304ae24a42bc84b30bba190c91f817b01b643a4495899f0c3618741f98cbc8d47000c0bd80db04ae15e42588a2d0bba0eb41d887d1145e43a492191f7125605e43518b011986335c1c485470efe5ac253ec3f319ad29ce1df9026948b0e442d84a37819603243f54a2d8bba000c2bc825702f61b042588a2f0722437c23c8a2d0b3250cc1d88893a39e48fc8fb81dd0a961e1c44941e9a62607a41134a2d8d825574a7149f78ab64b824edc5030c1228cc52248d58f4a23524eac4bb17c50fb61f685fb0a05274629493769397086c4ed427f868603f413f499f8a96224c30c8bcc91272e6c5188ae090d7125c68f46b3a60a517c17445dd800609442ee4661819a33620bccb5f019a336a00fc01f0022574c0bc45dd800625fc1b4857904ae29cc2ee86c10762267c33086310b161acc3de89f70f2d1ace29687110f6e54b44fe466184ae25fc360899f2c7612c406d871d0f4600dc31f87970b4217f439085030cc2534411183ad02961acc09593e11ce6224a330c52b0a521fa22eec00304ae25fc3608a730af2007433089e10bba21ac259863114f921ae0018a7312fe095c00e86c10cc227842ee89d507621e5c389852f13fa17f4494968d145919862a586608bbb0ec4359879b0f3a4bb450585dd00491986001897f04ae29cc00e80db0d8215e42588a2f13a2490c874857f1256272c1d888c90d461acc8fb87f725da21ac8e7860f03b61b5c81186610296585464c40378ea6068c31f4025804a00dc0ee81e322e923364668a372012077c8d64a81a32629fe53f81e303aa472253fd1f303b24692435d1f7239e21ac0ee923e94fb59244f0852e94ef1b248ed4037806e465a4cfc71d0f364d6c3a98a0b114e162c0fd899e89fb49cc27e4a2d8a2e28b253acf9716e529ce0bd800293a3158c2b28b7516a609345bd486b90d6274200ec98f003922862cb88a0949b166c2d1863e93d344a428149db83c2464a00ec54b003a28c45c949d18a9600745188b9d173e)))) (q (q (ReplayFast.packedGroup 6 0x1aac2bf446782aa096c18c846719b1096e0aa8a1104b5119e39095c7106a3bc438e8529067619e437e83bb0f2a17e43e9415599ae119c00a88eb11b62c042b285490f5605541b2850b0a1e00e460783271822125ca798edc82ab044418b82910dfe57da030c06102aa059a475c51f19b1236e00a80f88f7b1ef4463417589422c1a00ac175002a236a1b7c9410ac221c42bf88c5118e2484954836f11d63d6464c969d194523ae679824d199d236e0bd8caa91a7142c6a1417582ea00540bd8d068edf125c4c841fb8f4a056cac081fb0edd1d662508d2a833f08cc897957a82eb05ec12f801502ea067c0cd8a290427142c6de419f800605ec0cf895d018e152c6dd8c41094224620cfc17b12ba04c426180030aee1e940ad819f0ffe26dc79e82128b1f18d4af243018a921284402857f0cb2231c4c38dfa81773bac7cb80a90601012e3d28f3d0eb2163c22589370e5e012c05d41eba99e142c2848da282eb00540ba817b11a637041c381eb000619a446d8733129a19c246dc54b0a165ac4284848f092e59746d18db10c4a37420f5c56303d631046de819b29ee143c4a583271b3905d60bd801502ea234e6e0854b11a505d600a8dc1002a05d40cd81eb072a590c1c3854b1a9e36fc3a08f5906ca046cb5889251b521424247891708c636720f5c563188207c4a7b848b0a12252c32c81eb1b3905d650d8003128a084a085c1750215234e2ce8dba8a83150485d489babfa088c8794877894e18923dec3671311106e2e08a1c86df33c47ac8ca0848f02a449b41f983f2500a00ac36f19160dbc00a841b048e19a42858cd68ec71cd45c0428fa9e63caa123c28f048e304c355839f0a96499c40394f702820bbc2b087628d57128466a428f851e304a20dc36f002a335c23386ab19b21524609926702821fcc20d46ab8d560a3e2a5828e8ddf53e460d46ab983a152460e83b7183d0dbe1b780151a5a1aac233c50b0cd1106e285803886df1bbc20d8379002a597439692b10cd2142c334856124ae119a123c0c506de0cd4358824711b61ef2377c41b002a1bbc1cf86750eeb142c0cd470d8ac631ba377c54b24d231aa20dc379002a106c33486ef153a433437f849d092e142c6f494cd1c1d1bbe2858e4888370e7c12c4139a9f231b2082d4f91905005600a8669020a1bbc09c85610a960d5c3428c91094209ccb5583771926596c64441398ac2590c51a8139138621c42a5970504e65c14650841b19e11bbe334856106f209cc37786851a551bbe3349643146a04e44e186ef2ba238a2377c3570a965aacae88df929e2273200ac015020a1bbc3868c8a8e971584a7b470d89421c342a583572d561d2a386c72106de0c64386474b8a96307c147c28f24cd1c360628b4b27b23bc2377c379073e152c13992670b3a15840cd897b18dd106e3a096b0802b041420d8c8b073e1bbc0cd870d183253e495488c70ac2152c933857f06fa21c400a8cf08e1b1c8418c89751426157481891b12e0a1584233c35708cd1bbe2a58a1b12f6261460c970524cd106e082841b0d57152c9348c2488370e7c2a595d124d2106c0cd850918d21c8418c855d2062312a20dca1b18d1041608286c70e1909ce2a583570b91098e1be854904e6125c1314105820a322c20d8395000619a42888a2919de32841bb83590a921584a8790bd251625546648509091e1bfc32c95b3197514461b684b8872b0db418c815b072a09a469a95c92bb20b5a20dc41b19de30642a4926706fa0ddc678889b1941106e18c8a0919b21aac01c85110836307ca9d85090cb207ac660451186320df428846ab8a920c644c297050a22499c60f45118ac61524945895521f609cc37f85c110fa127449087cd2d5e192439985ed0dde1aac3ba88f31372234a082c5110cd2041443b416f8e9605ba43bc37910ee35142a490cd25162554247849d092e1bfc32c8d172b66348a43bc77310ee0fec34083791a5e1524866928b091e127424b86ff1a2256cc68f4877840a0de46978549219a4a2c4aa848f093a125c37f865904c63494ad98d1c8e1b0e7c12f44b986321c9c13c97210f3a1e5c13690b284c70d642b083a725162554386887c820b144418c836d0cd208141318a29020a3912131c36d06320814131810509711c36490870c89730de4a8787271c4e1424a668dfe84c70db418c82051512041645a887f255215241bc856106b24a2c4aa85c1219a125c442887d0f3e16bc7af95d504c602b4055887303e619b447288eb109a4b9443b84b902091c362e0830b0f9a1cec3864a8986f22a24546950f1c5d2a362a583190e4e24243ba873312c22e02544c727299a14246f545118a220e7c9a48df910fe4aa4a7c8c248a23144451483571bf221fc95494f918d128a618c8a09ac8e0fea288c5110a9649a463745118632282401c85110ac60de41ab854b1bf242f443e887f092e24849548f592d5e1ccc69a8d71288630c2288c31906f20d5c6fc887d12423d64b5787331a6a28a461d85110e4e22fc87c8ee894532a246fc4a098aea04c41ab8df910fa2484b57873326d5270e1ce88348ec71d8c0cd455d8aba571a3b0c64913851d6e3b0875b053e24da173c55905cd27760ef90a88587047c16195a4939709940da81ef023e0b0a453c37b114d270618a815893371964b114977a91e0e9a49bc48707ee) (q (ReplayFast.packedGroup 6 0x73a011c51f0222008c2bc81c9020e0154482815900fa12ecafb872f021a05dc46682a70c7a28cc29485fd2839043625d8a432d3e14a4153810a80fb0044b2b867904d601f40a140238392044401180552dfa152c5f7898f2bee0d942bf86ff2b1d042e0858a732011042e0858c172301042e0f083bf232d041e2bc8055120a073c0e4811100460c341348055024a056400281372df200e414d88cd26064b249f68fb109ca3e02067c269295e0a4c0834023873601542bc8905053a06dc0c0825504720a5c0868679131e008c06794c7018212c4aa989de804705141cd81c100461e94ad096c5047a427c2948c79089a042c30381fd04761e5214bc1b70af2015414e8181073624140e082550046056414b9669131e0a8406784b117da48fc3c391f685430e6c00895a12cae08f41a1826b0542050a0dbc111039e072414e857900aa24140db829787360a5a0dbc57900aa263c151850b007212ec0db94c70d6e29120dbc72f036e0ac4258923c854749aca7b8b8885434a64b67429d8af2015448287a504d252bc149810711c2519c14e8719082a060484f80230a7211ca14ec57900aa09a4a5789050f4a0a4c0838f4b28ce23843f980390ac203e4186871b082a0a6c75486c48537152c4c7855d2ded0a5e11c96691199008e1c680230fae1ae435b8529089908e612182390e4e3aa4ad4429382be24ea0e7c57900aa06020e4c0550af23d2a0e3c7150db9044e791826080ab05ec1308f2300aa044cafa8269061e0544097932f038a25340e382af008a511c1dc93c6838f09a4187812f265e07144a686f5039e248a089c055061e04bc088815882170a94a0c4055abea05ec08981c9029a055c0a9810b00aa066c3b58a0709b2071c28085330a52135a0e3c57907ae12b44d887d280ab03041cc91050772071c02a84bb07ae28920e3c39902b608ec14d410b8392054c0ab814d05de044c1cc815b05260a8414e938d052e281c397871b021614040df85330a5214dc1c7834f07ba07f401481c707e2020a14bc6ff02f6147c06085790a96003402a829703361dac1eb84ad26421f4c28b89071296125c6ef837d18050a5e2ba872b26d507260e481112bed0726088811303920ee428f817b03361ef437f80c107320a5c397871b021606b417683c1049e0a8cb30805b0d321baa151c90b02b20a8c220812d0c5e1aa214bc11303920ee40bd857903361ef437e876b01820e6424784ad106a281c397871b021606b417683c1049e242c37482970296167c8998500852f323c1df924d09ca48c20e4c6ff0a3e05ec08980c107320434261819b0ed61bf43de82970392052c048857d0fa50726006943f03920a8e2be89de852f04340bd85790182056c24784ad106a02441eb8dd9234e0a8c14b86e90d8b4b2446644c38262441444f84bb1449044eafa81128773130c36242bb8a661402089c113140e044445f93eb09b214cc8468501029a5882089c6ff0a3e05ec15d848f140e044408983b90afb066c28585090afa07ac702959b1c050ee61e796c1139214ccb7a94fd0296024428042bb82f6056c089819b0ed61bf441a82bb029a055c14982a1053a1f4c13084a7000e4b24374801a857705ec28f81130336044413082bb0a1614241dc42bb8ed6129c0c982bb0fa61b94485954e8773152c0f58e030772381241ac54b106a15fa089ca0702261b1244fc09102b1224e6da8f591a9920d646787fb118e4aa4a7c8b7f16fa35945c447bd8ed615e451784b1248e0aec9f684e524550aee3b59247239e47dc15d87bc8fa7456c27492468f2b05443ca81068f7b142c6bd47ada9de2be23cac1c7010508f61cd8415047a56a2393c24313511c9639a8bbe8e4309a4471800505551b462ac97352356120c25e829e8c27258c47386d10c251bf62b187ac8217042c20346dd8e4a105406246ada2b6139c9154679919a43e40bb455da55253e47af8b8a833f01fc0cf41138976044a26dc4a11c8d04e62cd85970ee1012e025851f0071012e025801502aa04f4001851f1125012e33c81550aba236c00a8003009604e428f854b2bea1594b0e88292552267ca7c8c6309b6317a09cc0032e3a12ec2ac854b027220fc414889882731594543813880970c5c1c8897f0ae6427c06d86ad0d621b7c37086dd0fae012c70780cd1b8d012e2b980032aa2012a33cc55d02aa19e42a580030df91c7603081708dfb1594b0e817510524aa447e4679802a05542ae8579064e036c49484b3019a43a22aec0150aba25145a3455d968e0c9c44f45258a961672248c83f118d119e316829e86df2dcc2ce8b7a863f22ec5ae425b894215fa0c3c0af15ed05d62508a3082ab322c04dc155002a236c04d95f504ae05d412d81872bea0d9c334836f13120c7a1b7c7ab269a0dbc39394cd0a12325a182c26904f105d612d81872bea158c2a483670cd205d42bf88c5118e24847ac898915f5096e0c395f5161a33c42b285490cd212842bf88c50f7a49e40f78ca4830f57d42a58305030e19a412d83890ac64d34b58857f0e66231493c96e1022a1244b408ca2830f158c5858b071de2157438e81870cf22bfc88e8b030a4a2314b378afa860b5a04679425b90e212842ae8cee8137236c0aa801504b6095c2338b01060a19a418c86fd1942093453c872719320f3c04d46fd8a9215840f79279118a) (ReplayFast.packedGroup 6 0x36a2069c113011103460bd8089004615e4068897b054e2572068c089127a0e742bb802307da0344247849d01a607f40d883cf07ca19fc78589e3266e580436841b18a1637a2068c02307da0dcc044839d0f4a056c06880d303fa3c2c0d8847d2ba61ffc99c83bf17a61d6a0d8c02301120fb41b980d101a63c2c0fe8015127a15842ac839d0aee1e940ad8579025e049c07b959d2d8a56841df8541069e08ac1228203029a580400781b11fc6152c5e1829d0afd07f61fd87230c660f6433f85e128aa1362069c25d01a3008c1f680890af23c8c785823306e60e742bb87a502b607f423e80d101a60b4c1c783f1266a4cdc16380c525ee568412583d7097e0b4418b933887e3103c06243ed811206dc13043d79bf64bda197c39d0f4a056c2d6832f01890f0643083fa877f5b1437d8ff4871f156426b84d9097e0e361ed850083fb15640ad812d024e03dc0b0938d069e14ec0fe82d3091a0f6c26c85052d72572c241804116d50d060a2810f021214020dbc6830a4105862ac854508960b9a044c17b0112066c2ba813126d60d040b0838d036e125c4a588b718ad06de2a587330ac615fc5c088c7255253dc0db438d8112066c1c783d6868305ec044838d0ab2056c0118579033615d409884bb09fe4dac1dc82a711ee22bc29883410e563cf4b24973528be11fc23589f2854f0a9c1dc84bb0aea04c427f8a2500f603641df96490896027c16395ca877f0a9c25d8575026213fc2ac8a2500f603641e784a72aed0a9e25d8575026213fc1cc9105144a01ec06882a6877312ec2ba813109fe4dac303815b0f463cf4224821f2c925cd4512846f11ee0cc43e1416182f60584044819b120e0f041dc83bf07af15d4098936b097613fc0ad87a30ab64ea41eb88af04de289403d80a50ebd0f5e2ba813126d612ec2ad872b09ae043c084850104b10f0638683268773058448383b9077f02bc70983f31c990ee6044819b071f04c42ba83ed0b4a043c084850104b905860bd8089071a1564011819b0aea04c425d84ff26d60e3c457826f144a01ec1e796c12c920b9c0b084f7266e112cacb438f8112066c2ba813126d612ec27f838d0ab2056c39581492c925cd49d48a25141e517c533438d927a0d9e2ac815b0aea04c425d84ff26d629843d4844927510ac614f83e48537142c4a3408981120a6c158849718ad0ca624b8c6285630a6c04482b1092e22dc0bd8da885630a6c0448906853705ec3a5808905361584011832706520d9c158889d2e2e317a1b3c54b18421d8c61443298a96008c194835d2d560ac2194c54b1846308408d8b81130630aa193c54b0046318c61682ab907215fa044c29b00460aac044848f093a30940bd832718da5c7c34183e5187a3154b8b8c50864f1894626408982f6152c2b0857f119e1fec46289210556008c044832706ba0ca41b3971718810d9eb558c4486533124642802717190c9e6168c21119630a2044c54b0ac215fc463891725522314155855908a20a6c36380232e3e03ec04480ab064e1e7c7cb87b1107e170425b88a30c9619b442688e4864f008c6438c2b031e311a155c17b05361d2c247849d055622dc28583271b460f9431286831ba10c9e247971f1b7e0c96312868a8557008c14d874b05561274247850b064a5c7c34183e51c090c961928dd50c4a369a192d4f91042214c057854b06b6499c40383290416122c14182850cb258641f28e06855734c445b8d0685370aac517856102f6152ca7b857f118e4aa414d82b11e560d0c62e42b1804630fc44e8c2085370a6c1cb8e12855705ec01182ab05620c944698dbb116e5c5c63f43258ac2198c1a18c408563158426d94f70a163212155c561055605ec158812f04de15e418a8317064e0c9400a83671b76152c45b8973031d0d9e2a586630b3a0d0c60643258a0214cc1928dbb0a9622dc1be89732d790c962a5855900461284331857f118e4aa441f8343188e308438f83252e190d0e2508590864f136ca7b8c6e864b03fc9f543178ab2003c006810f07b60b9c0ac853b008202442598484861b181c9f742b19af2198c61942ab82f6158415582b109b60a5c31d42b18a9653dc2bf88cf0ff6292c62042ab8a96008c14d83830e821d64b5840f3901603cc97b42a785a65b02152d15909ce48a2151c5091bf90a866c896811aa50a761a988c7119e4aa43fd83a91bf20bfc377429b804634c214bcf5924da292a11ec33d0cad08e61928988804757d428f829704ea008c0258015053608f45bb8fa5169e08ec11c429784ea008c025809b052e0a6e13a80230096142c63542979cc2581211ec2750046142c025423b8a1614245bb8877168108e62b0850b0cc62dc20e7ce2b0a1638620e4c915123a49e43fc817102e749e43cf817303120182011d5f5004507062bf850b094231fa0dbcc472d3a30fa061ca2f0185050e0138ae2821b25fc0c04105857a0e9a02ac8312a0d008e011805502225b7c39685d9286901f62508e4280ab04440868055039e0c5c03e95f70dfe041401c82910aca53dc24e94f71bd6125c1938e10820b142c1488105219e365202ac10d0222015407c83172bee1bfc1488b5c821b073c18b81112bee1bfc635850b0a1e00e46368c4d251e29bc48e8c570ff25a7203ec31706ce01f4011410785560014067407d84d25b5a011c023062e))) (q (ReplayFast.packedGroup 6 0x8ce1198f0a85eb1d3484741298252244a173ca2719660dfc6ac42e586ae233c16187fb14960e9417e8bbc85a313444e042cd9b9a20cc6e842c79c4a189473542c386ba231c44388ce85630d4c8d4426584ca0bcc158416182c20b9a0a7c631029d033e18780ce85630e0416140b586c202d2151c4df0ce1042629a810885235c7c4ce420f8aa6285a0fec37b054507e62b2850683db05744b241c182b6268a069c20501a5012e13a804a822f02dc0fc409b84ea026a016c02d12a1042629683228113034c00f854b0112042408b8aed0aca064624b8362822f008c57b82c718550426069810918ad02262ad82d101a606442da8c6505a20dac2ad819125c231e438b8391022e5a0408480d3038207b416086b10faa0224247800904aa021462b8c130162083a044c6e7011107b62bc84b1145e02220e0c2d1022e5a0406981090a96070412a850b077d07060848579095a0b44b4089290111064608b80d3021215941938023065230920c3c3cf2e1a193c07f80a9052250b42ea83d6826318941e7848f0afe231c9548917030d042609880dd0212034c62683cf0aca152c0c8857f091e189463641918ab2231c9548917030e31b2098c0dd0212152c2ac801f01a62bdc5758a6f079e189401c848f094e15842bf8af30602124206ec2d12e3a042400f80d3004603746128aed0aca152c4b98c4d0afe231c9548c65059a5c3206ec2d12e3a5a042a5801f01a615840e088c5118e49e49548aed0262142c0f78c392c0a0374377413181a60b4400f854b2e3a5a042b081c1118a24845768c6b2e2231ba084c0d3021207f208bc01f01a62bb2084c2d12d02152c2ac80d30a1200e44bf870d089a231c2f58c6c81a7045c084854b0262034c2b2802329f253dc4358497104a251c19a8e10822f156c168836b021203040698131022e15940c887bf29a21c5c160862f03da142c05794f929ee125c8448e0910361dec2da89211ee6241a0f6c54b07565bfc95488c7128e15fa0c8c10901a6159451794f682130d842a58023022e04c416881ed2e3a0f9433f829101fe059c40f88631042214c08484a70c4a392428580390976592437f933728a60b9c22590f3015234bc0c88bee852350b4b6084bd0e6107b60698131022e159401181ed1c86142c05794f929ee34ac7198821103e592442988630dfe06444c741ed85ea034a098c11705a204c4b9186ff0522045c16881312e461c4c39180d32d0215940f6869505622584a7b41ed85a20c6c08b8131077a1cccb4080d329f2206c93c892111323dcc12a8cf2830f02ec41f413181a60b44b4081170aca04c4a7b848f0c4a28ba098c565065d045e0118117026253e4412891f030e37ac68892af1bd1061e08b80d30aca0b4433194f71bce5c744d84131822e034c1689681063637ac7d294f9052254ec40d86ff0cb249e4490889906421e743cb86330e663dcc6f683bb1bae54dc65b411781a6159408b40d3803e04c4069819715b1034e00f831f03da034c5ae8023035221dc06080af20b1034e168831f01a604c400f80232d025c742d880c1015e06a482c888f032e142c56d40d38262152c0c380d305ca1912069c0d3003e2d720c3c02303da06a418f80d302620b4400f818707822de42b1889d29ee253c5a743c1803e0b4418f81ed004606a40c397230dfe4a3c172c91d0ff253e20c3c18716ee2b8c172831b0c7241641de80252dea09543a240d385a2007c18f971d015e0304069855b06d6008ca5c9059032e2b9444e8ad683db007c59e850f03da007c59e8b5b05a25a044bf8509007107b600f81ed16820f045bc41ed804606a4168801f2d02152c18f831b07e609541f694bd15aa2d1457e80af032e51cc0f881ed23010fb6011801f05a20fcc18f82552d02152c18d835b13f61bfc1f6891d10aa5c040c382e5140a2c2a1f6c01f0a961fe443d83ed089b12742bf43f3963a0f04587431f803e2d6400f831f003e2d6416883f3003e1f4433143f38b96157c33143ed8a3a158c3d643c1893a24ba1dfcc5f1202306a1b9c49729e50ca644e8c56864f0ca4193434f894253ca19ac91f0c890cbe3318e448643379c17ac5650cc5053e3a9814e85cb2c6c0cb8ae285470e241c28cb28457123c151822a85a3007c07c426f825209ba163c5650557125c15542a785ca0e5a151c6251b7d0a7666b85f319b1092e2848b448457126c6ce416182be0582101c50b054507f62878c6a8363142c5ad419fa4f2248442c96e08263007c06940d986fa2d7a069c02316210346054864e814740fc1449082803f05ec00f4089818206c200fc0d301120e742bb87a502b6008c068895d0262437c25d84ff003e1ffc4e7807b136e1bec06c88d50146156c47d40d181a603440448023127a07f41b98203145e067cae9829d0535067e0688203145e123c0448579045611f40cf89b1121a1102101c0d1011224f40fe854b00460dcc07d856101a60054101824b2ba60a742bf88c72552245c1cb94ef14b2317c38187b0853b0cbc785424b811224f410180d10182008c2bc822b08fa04bc0a6819f04962f4c28496e9121a110417a424b87823c2a101c0d304b907f606980d1011215dc3d2815b0ab607f451783350a42031478583210f7219f4358824514aa5ad40a2847c83fb030412e85f30a42031436d81b1a10e142c1d5411388f2) (q (ReplayFast.packedGroup 6 0x249c03e87ab0a92185401c8a311c52348c52f927729960d7c069873b0e7e1a943d887b3018b1c143138bd080fb033409e807d2d0a49dc7138e170e6a02244988e2480fb04f4000888d1c510006062807d0002008c135825300290006062807d00020a8400a400180fa00043f68b10824b0dc44fb41179aa63cac6b740c58f4a045c09380230736586c067800303ee0db4135815b0aee56a40628319038e585c2038501028a1df420a892d049d031678580c52b4208c2067c36d061e0a4c0678269024a52bc0d24127811201f40968669024e351400087590282302467e4141822e01f409680010fda399c58b412d811204b4000807d0a9619a42b087590afe231c48b8b8504d6233c3fd88c90fee43341d483770282596c67b414180fa1d64062869d0daa1e0c696412d84d601f409386690ac2045c000827306ee399c67f4127822e01f40448351065234b2000c07d0002341a08bc07d002a09aa03ec26b073a01f404480030cd2158408b83fb2cb63c8c17a8f0b0466166c3408127025a152443082ef02ae26bc2bf848f02825824b7d8247136104b6399808900fa25c41ae86690ac21dcc2a5886105de080417296fb074a15fc071887d1afa0a744f58bee824f01f41fd80891e46596c2c38f0b000225c41ae86330cd215842a58dbf0322218439182ef02ae049c463857f091e1a2c312894a824f4aa448b970d0f6203fc14084d9032a0f6400d8bc0822f0224334856104d601f413a8579025a0d4c0d8854b0376596c08b8e4503220fc4193857f118e0b0c954891706ee5c3432787b31ade03fc0548362822f01f40dd8275011206c43348561042601f4b2d854b011219a42b08577094215fc46388cf25521fecb868a4b01fe049c08b41bb8a9609d403e8089036219a42b081bb045639121b1c6592c1d0b5e1938249858615fa0ddc54b011219a42b081bb04570c9c0f941bb8a9609d403e808903620d4c334856109421b642bf88c7119e09cc95487fb06ee5c341d48ca301fe0bbc3a880c5025e0ba482b89c0825b0004044826b00fa09d40d8812d06ba152c6dd80890cd215842bc82490ab208ac1da81bb0afd092604486690ac220cc6d4412d800209d403e8089036236fa093c3f1071e09240968127080e26ea0d8c39d2cb60dc41a88f0b0e8e06c2156c2d71615084e2a484a103e506ee4638659255220fc32781b78a76255a03ec08904d606ec1b181b7055a390c13583630426152c0dd81b70d1e0dc4156807d0cd215841a985790afe172436c88c7119e0ddc95487fb07520bf432780a92b9611245dd881507c655ec3888cd686c7022400082ad055609940cd854b0376156c62981fb118e233c95487fb07520bf47958be0855709940cd85610a960aac6d843359e563322197cca70a965c3432783cf01fe02a41eb4329800209943ba432186ba32a2156c50b044d09ae00080f884cb000c04441bb84ca000404480030336142c2b08213037615244a381f3935e15fa0ddc2130112099400080030336142c4d780e78ac21524284857f129e37a2036c3790c5215841af85490f3e0de445a85c910fa21fc44288792516433495487050e0216bc0b481890206040414080ab01ce038c42481f30cda23944268a150fba228c1f081bb09c601b2109c0010112000c109819a84cb0224724800100061dd2000c08904a200020fdc5610a16495c2bf400180025a040bd81fb044f19a404441fb83f609942bc8a2f0962036c874850b14f907ee00080ddac7603720d8c57703f500060bd8000822f0e5c6b8400181120c8408b80030072055404d85490ac206c418d8001094215fc46392a9122e2904b4a928f057e55a2000c1b10636026c0aa800306d209941c8839f0f4a2c1c000892b044d06c600180390ac215240c881550a16026c1328ccb19da12842bf88c72552061c2848cbc82eb15842a481910c2a28c4247850b04061894712411781120c8406d8549000600e42b0836904ca0e442bc836503220ca40ba84a10afe231c95489171dd6059c94780ff0dfe0cbc0d8831b066a0ab448d826b2cce2d1c56c8b23022e06d48e790c9096603842cf8ff8866b05d458841b18a9205d40d8432f8ac21524250857f118e245c94786ff06ca4aa40b380ff02ea09d42858827135a2d6c18d9181057e1362194c003007215842a4819106ca0994194896d169a15fc46392a9122e3bac0b38a75251e02a407f86590dfe15e4b0743298a9228c4193c48f145e1894494432199b20c842a5817516b90c861328e4485af03345ae42a184a60222132c2570111085e0588c3e823f13a47ea912103be4462079c31505ae1e6a016c673075e5a4c51140018cd2036c49580010d56263c1908d788003158413a832700022e6465082f304ca047cb5381d703be426485590d1002208da000c0ab016202b4054835d0a96158413a8bcb11320e1400088290a124aa4b8680ff02020a843cf87550c2200b444a8321078e35bc6b083cf285a03cc1eb8edb042d0a8615083211809089ea5f85350ea24d1c2658797272217e429787230caa18fc194822701520c9c247889b145d0ca62948533057e1abc26a4327930227bc677428b83e2208a0cac35d04ea065415f94fb05150c8e2cb84a70b1d0a2e145970c86430bcc19040b583e202d2190c38513950a8e1518dd30e72356218fc31913d9) (ReplayFast.packedGroup 6 0x24840cf92a91eb22cdcb868d5701fe0c54137812f2d820c5c15d406d81120054128807d0062007c00a808904a601b41138561018622742a582270ac200042bc8a510afe23144638921104e224c18a94b481870df416180c280db0224036854b113a36cc4b0818e80fb01f406882270a1200046f680dd8ab2152c1138561026101f6068854b044e14242b080150112007c01880011c0e0f3c1298e6f094215fc46388cf25521fec327970d015203fca1683d70e461c4c33d89fd00da03cc03e40d186ba152c1138561011200c400a80d101ba094409340dd8a96089c2b08001120e07ca068c0011c5e0dcc529401f8096152c018835d0112089c001850b0a12007c06880dd025a039c46388cf2552209c3fd818708b207aa096c0890d0e089c284850b002a374470187ed079e129c0c9823b13a20d0206ec2270a16158404480030a960aac1be889d039e0b0c14d857e81a300047028e7110ee034200fc2270a16158404480030a9600c400f845101ba04b46e68e6b04060b1c1be848f049104b611385610a9600c41a184a103d615fc96d818681bb00046e98e6d042639c200fc5610a9607ec00f80d106fa0b0c1a18e6a81a300040ad8e708063012c018409b87061d0425096b0806300c449880888063089c28580890062005404d963b04a60df42a5856324ae5af204dc2270a160224b1d82aa8063089c28580d10a16158406e835d0a960054044812d04a6026c0e0880b0ab61c7c26b80ff02ce00c4a79412d8a9600046cb8dd306ee200c1298e6c81a31584068808929921fb409340dd844e03742b0850902aa152c00a808904a6026c018857f118e4aa4b1d8315025e152cb8680ff02b2193c0548015011207b40fb835d00023b746f0871f0122167cb5a84072625026e00a825300022dd4a64825b25b6026a06ec56501121fb4b1d812681a300043f68dd280fb00046ea8a4b1b3101b6128801480ab094c00a404b802a094404440318002136a00fc2cd1b610056113804b02f601b400f804b0ac200c400a805506fa5c5c03e80d10a960374161857f0a12123c3128cb681bb00c466c40d18062037466b407d80960054018889d198501560188caa803f012c03680550ac200c400a80892c76007c1be86ab0a96092466c401f803e01b6018800119b5007e02a804b0062007cb1d80150ac632c42a58caf094215fc40288c70cb24aa4284832e80ab152c2b1803100960054438857f118e4aa4190837d10060cd2018c13d00da158c025801501a60224334805506a61a4403e888510f616cc06880890cd2012c00a807d110a21ec284806d0b66158c1c3887d12421f2c3e6887f25525c5c000812d0a965af42d7864f09c2123c07f80a92a0e272422280310d0e0fda096ce11136a1a147074055811219a450c854b113a16742858da91b7636f42ac971f1b7e0154247832480db012c0bd80890cd2034c0258015025a01b40a0415b80021eac13280390ac215240c88e2c825b04b4025801500020224334856102b60de41a98df910fe4aa428481751c0e152cb5e85af0c9e123c45541758cd253240aa415b809605ec0a041558002142c725414180023702096c04b002a00042a580890cd2158409683790a16297440184971c5e38b43428e28827b05ec025412d811219a42b0804b002a05ec093c0012b3e36d42a583730c9d03461c3850b0f3e22d4185826310fe1cec39f84e113e2541c352891725520d94775928f1f2e1d5406840dd8d0a0222068c0ab0b8220c2062c5ed114902eeb8e81808097012c044857904ae0602025c04b01762d6202ac3650a920e1c2b1857f11a25ac446386a70d4a1cec9548917107e05a494784b701561c1402a40bb844e03142b080bb0942012c2bc80d10a9616742bf81551616231c40292a9122e1964b86866f0c9d034604494c90a4a142c58440c58ac202ec250804b0002031458e80232c662dec2a5857f118e245c94786ff299a092a062c0010096158405d84a10af2152c2bf88c72552245cb86864f01fe02a40628b7b251e58947cb40c58002012c05d80892992142c5bc40bb80020994b7c804b01762d4c58680d10a8e447446488cf0fee1fec06284a100021004b6f8b2d15ca1964790948116725a045bc40bb8a4a02ec0aa40d180022c741538b52818b09341b740bb913a2bfa04dc39716a501f61a98df8809701f4011836d0136012c1c280c5113204f4414882f2552245c493850901764d34a4180d12c66037413c8a7904d2211206ec1751cd50346011836d1ade0c1471240bb804600047148e01022258cc1e796c1017639ba062c07d111a026a03ec0c519aa089c06880c500fa11442a584a107121e840aa85650afe5ac452d88d1118a231c06580c90d3e49e4b7084eb1146111c954835d2e1a1d5430840d1818a000403e80d119e600040aa8cf1094215242b2857f06be231c954866b0cb215642bc8eeb036e20fa068c0dd00f903162a58899105e249c09394cb019a49dcb42882900fa28c424e848f0d4a1a9c3d0856501a60224334873b09c221d422280c50d1e57f46f340c5891e245c0628d451a2e0d9423140c5891e245c954838508a203441af87b11f2e1d5406240d19bfe03448794127911a0004723407d80fa049c661889d02a9049e0aa85650002333c1538cf080fb09940008899027a0334414882f122e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c42090c46505fa04840d982128243119403682fd05ba118c1b494b3024208aa232c06d04f20d549d092a910fe09e416e83690302596c848826a88c7081412c4459889a268222ac5f127e9085e0578216889b279c0289724870f40a4364902a83f711340fd838703d911361be83790381071e3d0879f038d111e34487da888b0d4c3ab950d1331101e48886d50c361f8a1fbc55314d639321f0c63d145a190a1e3c3c707c10fd61fa8fcd2182075c85843f587ea3f1c0ec8fc487eb07944ee43f387e646fc0eb918887e707940ef916e87e343ac0f290b687db464cb6992cd1fe50f8e1f1841f083a102480b4083810626ea1f1c8c30846103491243e182b61c2c47843c7a866056ca1843c1aa1612521dfc6cb23dd0ef627284e722b90ede19894a2876b1ce439243af8f2e0e8c3ce434986921f221cec59510fd05d62a8837d10ba3b4443f86ff122e05d21ccc3f528e2180c478417582ea1e721cac557102d0e462b4871c871b52643e585ed0aa20d943cf959b074e21e4382887f0c922854954883f11ca3bac25b866d08aa21d211cc23921f50e2e026936285e73704a418db6854f13cc4ac854484d312940c74239862209a443e823910fd041e1348107294109d615382f304e90e0e08b8255010d0e0624c8ce486e71e1c163436fa38e44f427691de868f05fc09842a9868e0014154436980da039c04482ff01f10d8e2a8894286a31e1c192434f882e222496582e4868719243694001800220ea1a0c00107150cd600085a685bb000416e432f80023992194c00125490c9e00095b0864b00049dd43218002280a18bc00116090c160008ce88603000455842f58002387a172c0010a250b5e0008514859b000428c42c78002146a161c001193d0aee0008cfa855700046b642a78002362a150c0011b1d0a760008b26853700046e44299800236b2149c001184d0a3e0008d2084f300046844275800234f2139c0011a7d09ae0008d4084cb000461b4263800231ea12dc00118b509460008c42849700045d3424980022e1a123c00115b908ee0008bb6846700045e2423180022ffa115c0011801089e0008bdc842700045fd4203800229ea100c001198d07ee0008cac83e700045b641ed8002372a0f5c00116dd073e0008e22838f000473441c1800233aa0ddc00118f906de0008dda83630e242b58595124a20a47b981710e66276a0cac1110e5a135a0c8c191032a07648a084e723d5069678784e71ef906568d184e722590646828917880df01bcadd403f86fa00fa0c7c5570b09061e3d387a9037d05d605f87792c99056e31b86390c2e04f609e814082ab155c2c5414187364eb209ec85729b504c60008be8825b00046334127800238ea08dc0011c15045e0008cd281f3000469440e7800238f206ec0dd053247e43bf924881bb1bfc3bb82990f0a47ea069c001188617d468440d180021eda061c0012cf9026e0008de4813354b40df408d800238fa044c0011b71021e000808680fb00045ab406d8002026202ac0011aed012e1ff808c803f000400f403180021c3a011c56911b9007e3328c36802b391c24f8dec80073904000c015003e008c129801f0046089c2b0820504ea0154000837d000615241db83590b92098a001c05500020df4113835700da01540008343003e008c00a81f7000600c41cc804b04a23644b198d6f08ca045a036d26f1eb1000602a801f0046000c113801504a20004036854900fa0e0c3a0850b2d6212842888dcc80fb007c011801504a207dc00180310732012c6a7406d80aa007c011801503ee000c01883990096089c128854b00da373c04d8d5680db152c02a801f004600540fb800300620e6402582270ac20944b198a510afe23144908f591a9d015600f82270ac2008c001800100aa1524036835900fa0ddc2e4850b0a2239b203ec0550002007c011801500da15240fb800300620e6402582270ac20db46c984a10afe233c3fd83a9177e0c0c25c8d9680db007c011801504a2050202ac2270ac200042a5805506ae01f41bb806d00aa01f41bb83570a96007c113856100460004b1985c91c52125c147407d80aa152c00f8023002a07dc00180310732012c1138561000236646c9963309420a3c6b9406d8b9239ba02ac01f0046005412880011baa147c00f404b86da0e54a32812f061e25345d796868063007c011801504a203e200fc08900aa012c0188549003e034c113806d00fa342c1db826280fb01b4018811b044e15842a4801f09420d0c2bf8d05118e4aa448b9695251e03fc37f942d0a12340a036c2270ac200c42a4801f002a00042bc8d471a1e064425088050fda09cc692857f0cb22c741bb88c71a024aa448b826f025e5a54775928f01fe02a437f95cb2db214d41c640318096007c018807d044e1584044854b003e58ec3b7857f00da231a018c2270ac202242a5801f0002351c1a7803080fb35141a18d0c80db4aa4044801f2c76341c1a18f2b1a4500c60008d491a1e3cacb1d8d24803f005404482510062007c03e806d002a022412980c30a96089c2b080d106fa0b5a068c35d0a96089c2848561002a156406e8da1094215fc46288c71242067c48b883f1eb22cbc3d885330602131c6a5812f0dfe0e3a061c0150542030c1a18e448187152c11385090ac200542bc8da51b9e12842bf88c5118e) (q (ReplayFast.packedGroup 6 0xef61ff83e68043106401043a58c3a00821cec4170041022e04580208737124c0104399893e00821cac41300410e4620f802086ff14340104373881a00821aac40b00410d4e204802086931014010434188060082196c42300410cae210802085f7107401042f58c32008212dc3bd04b5091e0588246828f3cac0a342e786960d2215dc10d07310ade2118372820f0c3c08341958ab60652084c543021108b62ad822c80c7018c22a42adae0a0b9a154c33905510aae1ca806c8537171c03641c98aa20722030c36500c10a4e2a8883e8523222c2a64245830e0912146d3e92e32060a140c5d10f8109f60cd96810071030e2a9856d12f212ecb92860709aa4c5c00680c282771984156410d821a539419f94e713fe15cc3a7813b0aa6188c25d93cf078109e62088020821b25ec0864275a6d612ec27e42678336534401c41618976069c9b5812b02c109963a484c0837348dc8a9850309d2066c0dc803884b74544274922e84972b640668b92817702ec0c0418d8c1602040c64247815e318a11dc4bb27961512116c7172ae906de1f081838306110c0104169800a1f7c2358f3c82cb11041f18020819710f443780208193184c010409b8ab215441b292a9122e20fc0b48f970a76266a02cc56d0976240c8e189d480471a1c254972c8043008c0108d9c804705fc04d4021813605f4064837900420d5c1d3887f073e2cf4011819b013616546f5402386ae008c06440218192016401086c7073e574412e963b1bad03260108cb680b3032c04d81b71a36379a01ac3a710fa1e7c0c48551131621fc9549279072249fa010c0351bd6026c065839b09463444065839b013615bc3ec869d036e11ec6f48021015e08b468c848f04760dec1aa82ff1e7221fc44192a910221fdc0b280ef01d6379c51c8103020201640648406806b1eac04d80cb1a3208ec0b68021040a00d2116c09b019634640108205047605b401a809b14e2032a0dbc23b13ae375a010cc4d0476026c065839b10263464116839f06f606dc0cd82471cf621f493c81ef1ab61f1c6f4824b004237aa125cdff141a345a123c37b06ae001cb0d95fb000e07bc0678d5a836f026c73d887f0b2a0e6c4098dea819737b40db80cb06fa15449338c4c836f091c6f540cb848e37ac1ac837d074e0d64065887f25523cac12581b71c1a15ac46e82531969092e04d839f0496356c43e89211eb2066c2b680cb1e82379a125c35906fa026c1cf824b1bd2424443e887f1242520c2ca819a8497096c1258d1084b70db41ac837d13120ada125c37d049628346f4825b1ab60c541a9897702e9096e04d839f052e292c1ce819a8497091c125822d1685092e12380cb1bfe0d4c2b588dd04a632fa123c0cb1bce026ca46824706fa313485f8dd6848f026c1238de904961ebc254896f073e066cb8b8d108497032c6f342478196004c6f340cb845a0df41ab83a710fa032c59e82470d8e026c1cf82071bd2532413040cb967a0df41ab83a710fe245c95487a110fa062449092790ad655240b88f73299637ac06580c90d421a7c77596951f2e4a3c05680f10cbe0caa123c37d2a1e375a11dc09b02fa2cf2116c17d01350826104924b0ef64952104c7810eee4932103c56b071249e449096e10f965c4408a873312f2066a0fac393000e0786b0d80ce836f3cac59d8f2b02fa06da0b9c35906fa0e9443e856b0a4621fc9548551141a05ca0dac52b1bb9004e3d586c7002600640da82910dce27120dac7ab0d8e004c00c84ab0c72271c38f820e824f3fdc2748fd6823b3f042748fb6812f0dec17c845f251900d659e8deb1bce229c6264021873e081459e819b001715442b4837b06b21e7c93f8021074e20ac43c928b10fa21fc32d927903124aa40b88eeb023a046404b803500161fac3f2802303ea217c42488750de60a0413340d5906e0f72061c5db045a072c22483dc8177095c043407b80f644ba018c35d06ae09e200cc127011a00c4536806d0032092c124822701660e0c12481f1044e0d6c11d817b06fe091c9928edc8033006412c95f300da007c06182dd041602ec05982ab0532073c19483a110a221f443f865912424aa44e2864f05ea147497c40bb84a2096c194953e803f0a3c0598292803301b43d1836b04aa0e0cb478ce702f60ec41d6801f0ffa073400b80190b46168472f401f8416030400f904b036a0aac05a8264803f0344066801f036a416c81a81e103c60bec06a8fb920be09d431c8dee803f007c15d4031824e023405d827d2e3a01b416e86832e3e14841dc831d0652066c018876b24a23d8c14680c307ca1a6c1d0917f10fa04b404d8209040e41bc43987f10682022c803428dae3a0b7412983a910fa248402a8f5904d60704222822a84fb5c7404440c381860d7413c4273835201f2119c06d01f1084eb1a811a841b01b413941f382f607ca105c0b1015e096a0d4c0cd022d06661a980af04f905ae4c580e6828f01b41cb82788243166c0a340d3ac3208c2059c1210166034c13c40b3824202cc069c54f100d02ce05995c310a902ce10280d301660484119835b041a082c9888659065a0a6c2ad835b02d60a34ae1886482d71bfc3dd412181661144102836900da0b74060846506b60484069854f033206a4109816b1042214c98880130535084e1b480b3050e415438f829b1266) (ReplayFast.packedGroup 6 0x1c11a40f993ce5c94226856d000e03e2097c35f065a008490e412d9206039c08bc17f04e504261c8835304f2402a07cc3dd02e61332073c0030301034e07c800301a60c4c0c040d381f2000c26e813701a64c14281947b0eba1d9429480e702120dac0c040d381f204dc39482e90eba1d94069947b0a52042426e80e7826e51ec294875d097601b499a87c501ce1352084d2e10582021a069c13705d21d943ae83450e5203e426e86b302b203fc08884cf01a61e8c08493a881a71bfc3e28e1d1fc6034a07cc4dd026e15b408b855312064daca3d817f0eba1d944cb9305262e005c006805902b2044439480f90e6216641a28007025a4ea4254844e825b437c960812d265e097a096c69304bd03e697080f9088e12ba02cc4bb0ada04dc9b58553061e14c40a98059060d045e09b81570d664672073c151019103368ab84e9247502ee0f99562816702c40578c56812f523400983aa8117022c68c816d1e95022e05d8097033615a4059801f0952123c096837b01ce330c0668f1f01162f62073c48f016612a405d8097033604b42b781171e56206c93c81ef01ce326a08bc48f022d04b60b68cab0b1236a4b02854f105224649548c412d3a52346df4097817605b405984a9091e043486f80970b1236a42a789191882523447a8dbe812f0dec04b81171936211c66b4117819a037a04bc37b1ad2330c7078357019a0be404b83a103e221fc62b948d0b2a384207cc5571475039e37085aa817705fc059c16d0176123c05981a9254204b2059c1a9091e1b1c00c818b21be098c18281f9070a089a046c31700060b0a018d1fd23ce0d248f84003800605ec08b400382f6000c04480f9006202341b4837d042500c6046836900da00c43d58087077202cc0cd408d82f60234043801301ce0222046c08d00da00c40438013038e06ec09780af01f209420ddc309010d04be77592a910fe0e3c77592a910fe2084429855103f609ac0f681c103760e8413b828a811b01b40978087002602342a8820b04d607b40dd822b05fa201a105c55104161bfcacd80888417082c954887f071f43ec044420b9dd65a5410580ff14020e3a1f4c56706fa49bca53438d882609e41a9920e85e717e4321863f28c6068c179438387060dcc0109212868f0d1c806837324150d1e010834120290c9e9d4947085e723c40a093ce85631f04266859702e6005c98b4299874609d20e7cbef17e22f9c0e7830a851f51c49d3944d257108e61798dbc840744847ef81d7226905d612a870682e716641ec844e82d705ac90d8391202505ae13c8021204504c651288ae81f3039c08b808d000604b42a8837d24cd039e07381170006023403680f906fa1544101820506ae021c36383a70532543c945887f02361c044f288270ab255fc1c6959481cf045c046800300fa039c11c811700fa023407380f90006023418a813105fa05d2073c0e7000605cc1818130822f0a3c1b4811701120fa41d44117810e0224036828f06d257cc1588117025a05ac07c42b180da0a3c5348299811a051e0a380f8851f596c0c0427381a2021a0ccc34706e60662124d28f1f2e510c20d4227815e3a32100d34d0015066680e832d246105ae40e819910fd051e0b5808881671b1c00c808901ce0234769818b0005007e06884ab094e046c255801f011201b417780312a79007e25584a7023602c4255806d094e051c100801f044e02cc124420184a202cc14c401f895601b42538147003e030417e9070828f12ac253848f0262094c044806d0402204407580c704e60a3c158887f2552051c08d42b1824603e2147c3271a7607ea100c8211106051c14782b104010c26009808c81330c2404c42a5854a13a4272914e87ff0ffc27484e521390ffe87084e721490a063ce92870502279a1dfc2fb1f7d0ed67de832d21010eb683c835521010e0e809834120390d7e813839d20250c763c6831c807f2b9401f8ae286b70d6c872835321b50d6e17d835521b10d1e813835520390cd6b92967115090aae52782aa820f0db40834257a03a13948174255876a2eec3a08c0a839f23bc5f640018652073c0009634846b15b479e4231808e0f742cb940e845f4bbc106d2cb058d07ce103887c83b7181427383be83730ffc0dc4197895625ba068c17f016b02d41198383032e0d7c06881f2832f02d40cb8257049208cc0bd8335070603340f883ad03b65b2a0cbc233032e07ce12b812c83b749e411a96db045503460578a052b7e510a05ac0b52e3a083412b80b52e3a098c1ad8231032e0e0c0578a0510aa1fe442792792dfe1474b0e81f2816b05ec0bf8257082e03441c180b50162030412a80db04e640cc13980db018201b4a27890f076240d47da81db206d02d605a824881a30d1c0bf8257082e0e0c03680d1070a033420c81d7025a07c41178b2b10b510661c1825700da03440668417016203a4406880f24f24aa479983ad083208d40f8812c88334e840dd441782fe046a0f0c39303c1104e9138341242d10462a98a6a881b02c4598415d82be05742cf440b8b565682204d07909ce4112203c4e92085101602383078aa60c1a201d18906824612061c56d018651ea1ffc4e709ca45921f4c87f25523cac08d43e7a4760d0491143e387fe1882172c3ff05c90b361ff82cc87c30ffc9f942c787fe0b1a1e0c3ff07d1))) (q (ReplayFast.packedGroup 6 0xa0c0e48b1c8267004c185813b04a603ec1f440af82ae05cc009858904a60bb43758659015e430c6df40af81c602bc5408b7e802b10fc0808263088a05b40ab8399002a2d6407880471b760d5c0cd856711ba33549a68d790fce1ccc0998092888b052c07886ad0335110625e86f505b910fe023936307ba1c8c0ab879c887b24e47f34395a2b60e548af44238736384a210c5f92619107e7e983551fa110767ec839d1fbd0a660bf8298860b05fc09842b184c21a5c12f4211a5320c1204cc6df047a026412c41a382fe09942248211034606fa06ac9ab02fe0ac406a800f001a4c5c0de859703960b0a194c5db07ba003c00689ab037a0ca2193c4f5064e106220dc12d27511066303947105624c5c00680d4864f04042358326882f105c80d83552049105e1b9832d245d104e17d839120491046208839106e648aa208d01d06a6408a202c1a30c850eee1dd827687f70fec27284e722950fee4de9146871b03c49f4427d871a115c22d827d20e50bde5ec8da905ee0c0c17e8d691c1e347c17487290f1623821a3c38f02da4a020d0c1c7022e068215cc101090a14d4098427d86a6139c8a4424f8382008c29a87f1060104260848346840309841028ad917862fac5f8820117dd07e65f88741176501c603880110125002e15c808d04fa002c98085f90bf6190c13b811704c207e42888931057e093c23a88a0849f098412f81f70bf217ec2ff83b7049e288481742b98bf60f9a13ec5fb06e648ea0bac1170335002e04681750bfe17ec13c835307224714908901b008e024c0fc864302ae05b4038811704fa47bc174915504c20ae410289311af2353c591800b1af905d604685fb24520dcc1a09021243221a432181f904fa01c4152408d8bf6034437481b5011a066c0ba83fb054a48a41b9814b20410fee0ba80d10bf61ba40da808d033618b4372837f04f20d4c1c8921120364bac510814b038257bc1ff816d0fe20a8e1298a7c82eb03442fd86e9036a02340cd85f904ee18b42ff817509ca48ac1c8901c82eb066c0ab814b05d2076c0ba82a3069b0c0c17b8d7a8523052c0ed428582fe22b4279834c847b06fc176823c830b2ec45df8ad1175a0a445de40f18702052c1fb832080d30a14696403b80d203c49db8185007620621fbc04700ea10a404943c98c8600dc00c89e8878f05fc1dcc52d02610a7e35a937d0182098409b829f2cd50e060a8834886d30d5c1c0436786d20bec1b3436986d20d4c13c920c86d30da490a437986f20d041ce9230871f003c00b8092870b0de41a09111064a48c2143c28707910de6909835524390dae838878721110da61a0922486cf0d541ce920a86bf05440c1434d8202057c959434b9b5212646dd434989760c22109c15304250d0e0808130866b43941968fca865f045c130432982fe072a073c32906a6039a194d1e3068247a204fc45d1c19000604f8000817702ec0004097812e0002179c2f300010c868ce80008047008c0004197832e000218bc411000106e60dc8000862716dc0004307860e0002188c40500010a061408000861350ac0004235846a0002182c335000106360c680008187030c0004207840e000206bc0d700010c06971800085bb2a1400042c58c8e00020dac1b50001035606a80008587116400042bb905a0002150c2bb00010a761e3800084d309a4000429787ee00020adc15b0001063e0c78000827b04f400041b1836200020aac155000105060a080008517204c000427791e20002139c993000109ae2ca800084c729ac000425192f20002124d383000108fe49f8000841f083c0004233a9b60002115cd190001089e68d800084272924000420b91fe00020fdc7c7000107e6311800083e71b8c00041f193ce00020f6ca71000107aeb928000838f5cb400041c19e8200020ddd493000106a611f800083174d0c0004181a5d200020bfc56d000105f62a9800082f715bc00041738ae200020b6c17d0001051e2548000826f129400041318b0a0002096c5830001046e2c080008207155c00041018aaa0002073c27923c1032639a83e8816b240c00040ab8002154c4fc408d94ca0002044c06f2615021e03a912e80fb10fc064406d8322078c0ea913480cf27646178e9880ab451427391f08033068c2e7879680071bb44ca4001810e02d40368001010e1b1c0c08003028e0062000c08927f608cc07380870d8e00641ac808d00da0b741d0887f122e4aa443e8867002601540e3807d060207ac15080011e565a5477594431f2e4a3c1b389b3020602ac2e08701007219340338743049101f611980e7010e1b1c00c8359011a01b416e83a110fe245c954801300fa00e414b830b137e1cfc39d83211e56510c07ccf9706864a3a03ec0e7010e1b1c00c8359011a01b416e83a110fe4aa479585eb0ab2046a02ac0870b5a021c046806d0d8e006416e8359074221fc954805507f61c8c795969501fe13641ec811a80ab021c009810d00721b1c00c8359011a01b416e83a110fa49e402a81ef00f9023607c837b06f20ddc0468f2329660a7207cc32f00060ca2033d2a92d2a04044d982c5117a1934033866d11d21f9204fc0a5013e4ba2069c7a906960d3419c831108d21c8202cc4bb00b204c4139818080b304b406984dd026e25e48ce844d13ce1d949828059262e0d1400b80f908d6) (q (ReplayFast.packedGroup 6 0x2d4a06ec3570ace0df4064895316ee03742a890fb0616081443c928b10fa543c39f873b0b8224843b087cc81bb2ddc5318af4815b0d5c1d3887f122e4aa43fd887d2a1e1e7c2a8928b28863bac7cb81890a4e17040568a370c9623b433640d1801e05d2045c17b047d01e60a5819080d31a0c1f24051858208f2011c0230dd2003c011814700a24fa44d5812e80a3003c0ba819900a205441bf838480a301e40cc8051001e008c0a380470fbe0f742ed8121029605440ab8209014e06e4157806880f305b403c805100461b840bd85ab01a2022c0cc8157163e00c203cc02302f606640288147001e011c1ee86e1081609da028c00f00f201443cd94710331014603c8051025d026620e832d0405014618a8319063601e40078023002600e40a3848f0fbe26ac04c879300a20f742cb813902da08ac04581cd01ba039c5698ad70496037a028c7930fbe0c64006804d00a24e5406e80e702920cb47f3841f1f7604cc80c4149a21e462483d922d02670a240588ba281cf0fcc21e40dd86aa139c1b9814d1fbd030e5e18ba517b22ecc1ae95bc813326ac18e85db07ba05b4008825b06aa096c20b832d09d23f6a03cc1570046051c3ce8079008e522a03cc00f27d21dcc0a883848047003c03c8023002a055c04c836705d61e6a04cc079004600540079423049e18cc0a5811703361b7c04c85a9077604cc35640998dca18cc31680990a6a0722011c00f00465c64208402380f2003c08b819b004605940c1929128e209cc9d389ab289a1bdc3c9879b0dd61a1c1689315018503561c8841305f613a47ef40c3811a030c0cf81f921dd030e1da8a57066a13a40708fdc811b0fb40cf83f480f3045c0078023011a055c06192912e32060c13993a713561bac0f98687211a006c03c40c3811a055c208408d822e0232059c1650296096c17d82a481570eb41a982fb20f50236007808d051a0234084815106ce02ac2ff80c281570234084814b0156003c0cd80b304f20fea059c0ab004602341b382b9021205440a580e7001e066c2fd86410b9a09f417b408d816602ac04682fb06a648c2046c08d0167003c948939f07ee03547f182bf022202ca06ac3f728e24e7c5f680dd09a202cea2681588157003c0cd80d5029226ac0079471044e4e7c01183f7001e4a44990944d0dee00340ac8111098e02ac0598a5682930354046800f033605940a586ac811b02349ce40d5801e066c14683670212052c0a882a50bf6030e9b8864081673f8c17482548047035405980c302da59441ad80410046024cb7a82a3001e02cc06a836702fa4eac1bf826681af0c2c2c4406980d2076a06ac0c3008203544af809281ab035424081a081ab02cc011808d273a071a03bc44100ed030e0598410804702cc06180230fe21042061c95f26c204241c58164804702cc0118015082102ce00780b308c21a1c9d397190dd502ce4af932080f3073c5e1400f82fe07040cb800f0186001c05980788187003c05a816b032e1f7c06b817f0f4a16c43708ea90fb2084c42180d506760cc499a8321029a5c0a03cc197001e030425d807902d6035c02c817f04260a0c9b58275029a0daa03cc0d7001e0eac03c400f82fa02d425d816b032e1f7c06b805902fe0b9c00782dd058605142cb84ff26d6052498b841912be0cdc49a400f82fe12ec0be82e7016a1f7c26885db060e23640078935066e0ce41d9832904760a9c0614079816a123c0b680d701821b8410980790a3e06f4115808b14fa2ddc47a8b4e837b05ac0cb84d10976035c02c817f037a0a0c0a4814d055106f625d819702d61344183800d001e05fc9b5941d029a06f41548ec9039501e60b5819709a212ec06b805902fe01e41408283283a3b24194428389a20c1c0078d150b42181c2fd844f03963ad41aa8ebc850305ac06b85b1266a210a109c1170976065c06b805902fe0b7416181450b36165c9b58769045609620b5c19702d603c4097416b8dd2065c078816a833f038c07283be81af065c06b80f1022e084c939817f2c7e18cc0cf81c8842705343cd83fd0331035e078821302b205fc00980d7032e05f4484936b05021344282812e839318b437483b90131067e37380b4832f007c05a413381f6108a089c5510a9e384207dc06b01f6045c0b68b3281f70df4035816d2a1e2d1a035c117071200b4035801314da03ec6d48e0f18ae560c103887c81f700b40358a6d022e0e6c0cb819b033e206c7958112818b0aacb6f406b822e00b4363806b071236a4708888b0aa2330c933825318ad01ae1c4806b2a1e36fa035c54f071215ac3d083652d3a291c4a488971036209432e84530cce24940c4891f11461f343e5928f0de20312016c48f005a05b40f6806b026603ec24c8b468267126470940fb891e00b408b834b02060c140cd80af9cf6067c43e406b822e0d2c0b68e0d13ae2d62016c06b022e00b2035c06b022e0d2a035ce1106b205b45a394c110fe4aa477580e324fe09ac01c402d893205b45ac89d70695005608b815702a210fc1c6801501ae070429a81b5008e0f6478182dd0e2637bc04982bf00d601cc016879b0c5a119c04c402d82ae05440da82dd0e261bfc0e08f0301ae066c0b9855f0026040413187330f160d6c057813302f2094c17680fb0dd6196401682bd052e15443da891d123e1fe43fd96950742) (ReplayFast.packedGroup 6 0x23430181070212046408e810109120f1c9d3411d87ee001c9bc93051e4e4e9c0bf8101036a151208cc5df209e24da084d40b001a4e9c0bf83f7260a04240b48e8126fe28fc0f54109978e11ac9d383f7260a3c9c11a408d87ee4c14080808d08ea042408c9471289a099c06f832d024e076408f8fea82334c141fb8f271fc611dc23a846b00124f8c1d89407067208d2084c08d08d600142ef8053057e06b44f081bf0c0e04240bf8235034e4ec2084c1170dee0024982825f05620a3cb8d8693067e046c23a810104ce11ac26681cb28ee0bbc28882091c9601441ab82cb1af502360808109011a177c82780d5abde04c2046c10907ee4c141f68007020203541fb93051fc63c9c0bf814d04a213bc303847f05660232084c3f7260a3a749d580b50dee023206ad471289a035413341078bae164a07dc1c125e103ce21d810881df242c4d393ec81d704dc0c140e982221104981860902b206fc18c830f2d89039e004802c81532b3c5688a4b10fe4aa479583cf15ad028e054810f02fe028a06fc20309d240948e981d72329037656c86a31765035e1ab8e7b21222dd2068c0c506d22b5a062c37b2a1e1f9c5f240c3aa1e2f62060c96b030902c621b85fb080a18fa056c59b2da102a60bf834907b6028e1428160812f002418c864280d710cc035408b801212ba034c12f007f5c641c1402381e207c409787910792007e93983828027004c27284068027411c273907c801f02b409d40098046002431c801f001e004c22189e32d35004e01180090c72045c00f808b05de055c18a83192c12242c15f801307a2006c06140138012022c01181570d7e00240458319057e008c00f81572c120c54485814d05de01a431c801302da045c068800f062e083c37f831d0e26025c12982ed007e1baa04bc2ad00363b445e1403f92160d94060869927de00fc06183ed01ca038c08e403f87ea2f0c5c1927f007d022e0048023003e40c42ed863901160f340be81310a6a0c5cb04814b02a2023c042879b0dfe4d6c0da8117012e028c12c827f022e03440b680690e6602b40548295081a02c41858b52815b035c0bc40a98e6605b408b80a902f21f9c2c440a98046045c0fe80690aa20d940b680d101b6002431c801f001e0a54aab80a910524c4c48b80290f6a09bc32c93730dd5028e0348023001218e408b801f04a60bb41b286eb0cb2154486187b5042e2e3c1234097879e008a045c009004618e4818879b08520ff4035c4d102b101a60358009002601a40588e1080d301a408b8009002636fa034c00900262fbc004801300d201ac1bd81132baa4aa443f8123063e34ba035c023003e070429a95fd0046003c0048323044e01a400f81b50c72004c06881170ce603cc72681011b7e35f43f78f011a5d01a60b6800900262d72004c0230116045c0b68009166601a40358009022e034404b8da90136008c08b801f016203ec6df8a6d0182421a04dc1171b81025e030959f1b6a3bac40d882524f2247cb0281ef196635647d2928f255e312437f81071a1d01862a883650f3e15a439a838906c65c4493b8925124e4aa43aa882f00c205c2034c117012e002403483891b8101a60b68023022e007c03480a2812f025c40d89210012045c0078238812f01ac004809b0012031403580d10046007c08b944306c202b404b8dd4815b008c00f80ac818b05b40118117003e510c1b08b37015b287c0c7409b82da008c08b801f01362ba453680a38c4a2cda04dc1171b820344011801f022e025c034c02314da01a204bc7351ee6249404d8dbe80d70024028c1171b79002601180ad14da01440a9800901821a0c0c9400980460344056835702da0374090809700a20bbc1d08883102205340a98157018a007c0c7800f03e601ac07780eb2326102482280c709d2063452b905d0ed600249ed81d7061e028c5d54097815207cc04b406b96b601ac7254051804602b406f814b02a20214073816d01ba048408b80d114da007c0c7853506ae06d4081800f0a3e5b0426a82dd07560f5438b825900a20bb40998393038a0b8c34980c701d2203440892791106555c08c83a082671dac0ed834d17d9037e0738023022e02b4536801f031e14d400781650c6a18bc099814500ee037c02882588267008c00f843b02ca056437284d1049104861bd88c082332b8417e8b1881cf02b406280dd0046007c0c7800f031a039c9cf8c071fc62fb2073c023003e02b40c7853514da045c0738183145a18d43728259045a08f2073c023003e02b40c7818d022e034453680dd0a6a0d5c0da816d001e0214047809102a2052c217808713c61bac174868304b20af406083ab01ce031c35a86931455039e074880d102249e44419557163e0e82062ca6d0206008c00f8b69211a5b7c06285d91459037606e80ac81bf16a410f85c5066615ea06ec02314da0d5c00f818f02da037c06e8af915ca0c0c013880710fe153c9548a1f16a5037606e80d081bf03441ab80c900460d5c00f837b1cf6543c43f8e132552287a056c0d101be02b406ec357019102b61ab80d101ba037c1f4837b074e21f493c951d09d6046493f85690d8e02b472440df81ba0dec011801f06ae037c738950f0c4a38b206fc0d101ba393401ac37b006903760b6802301a2007c36380dd15ca2de45bd8303075221fc9548f2b0c4a)))) (q (q (ReplayFast.packedGroup 6 0x22489e91630ef600148538063237a0f8a027c1df227901267f0832d025a10948a6805709be013c8248049069e43d2027c0571e2e3c4c027916927523f84212914d026e016c052808c80af013c8b486071fc210948a6860f27da4bcc89e805703be0f2c87a804900de4122024c08100ba44f49f68fe1065a04dc027916900923c4c78b80bd0142106a040cfe122b60cac040913d031a0b149b3808381ca429a040c153228a002430781831fc2456c016832b008212048b085b90d9e13148b480e5061a429a02ecfe1065a3f84212914d00ba1e1c0a99144809f10ac8af8425229a16f42168fe10bce1dec041804f20920124040965f11be4c6c04b805d2279020678981e503ce077c8959145227a02040e8404f885a10948a6842b22be1dec0418fe11e2601bc04981e503ce077c8959145227a013c0e840938856457c3bd842d084a45342f385bd2cbe237c98d8093227a025e9f684df0599024e7f0877b00b901be037808d81c2429a041c32521e901c69d492f480b7002476f94e922c64584364809e808b494492686c924a501060bf82c4806312fc18440238dfe07aa007c00f000a02b40b28101060a0462007c0050b3606dc1e994c5209e57e2005c3651b9d0016022800b000a04dc007843901e6037ca24400f800a04dc080800b001e3a7406a400f896a002a002c00b000a01140078fe907060afc846816d2372036c0678199057e05b40888fe90012190c04b86bd04220562007c00b00120114011800f01e60d9c3218a7902c5003e011800b008a0afc8469633020205b40028117001204c405a817b1e06066c321835b01661ccc3b581e1001d008e0058005008a008c2ef8053057e4234235811106da046c020805b013200c40ab883d029601c41a281cb294100c6018819880e30024078883d0972190c306405b82da045c00482f30d8206640fa80f102ae20f4038819b2586076c1b781dd04b5010608b800904be1054119403180120bcc321829913c20eec2884023801601141c1811700120544ab0826104360f5a009c00904bd002e00480310016055c00985ff0046190c00c863e8047002c018801300b605b403988690bfe054408b8009026e024400082610d1a26ec1e28128800300049404013801600c40228013026e0d1c004813705e602c408b825f01e2066c0ab816d05620e4c03880a703b607541b740138012008c2fd8013086a0054321401382da045c004826101e2066c02082230602112c940814b07fe0a940718012808306842434023822e00241308023037e1a342e881c6804716642d0844913c219ec85782252cd5002e018811700120114080800b02da03cc2e8802307a60b1418285370a7205ec046863113fa024c3c787710082097c130839312fa278408380cf26fa554c07b8082812700c40118045001602344fe8041008a002c08b8101060a01e40cd408d822e0404182819b01e61744004863d2d3e17ec03cc25702ee053405381d706dd010608b800904be098412189e080470114208800b8062045c022800b0082066c0048137004501060188137008a002c26f80688017002409b83a30082140c08b819b0ba218fc005806d89ca0332020c14d026e00242e8863f0bfe11d423584770c86045c73e82610236501c1d78339039500c602280310082059423b807c8083052c08b80f10336055c0188041008a05b4b28806700e6024c09b8439013a0f44240806d03b61824b31833d037e4ca48b6406d80e6045c00480f1033601140f1825b04c24ca4304870880cf0644046806c8063045c022806701e2055c0cd803100f2052c0c8808d83c60774454916e80f3019c0ab80f1022e066c03c811700ce055c078819b029601b6046806d03aa139c8df408da312139c89040318062011409b843907a2019c08b800901e2066c0ab825f04c20904083809d0c1202340f18290811b045c078819b0296096a018c04500ce0e3c08b80f10336052c0b69281011a046c01883a504b602ac08b800904c2011403380f10336069412d8157032202e4a94846b280e0edc19b87290562072c300879d0ed902e620181d5237e0d048d940ab822e002412f80f102a201cc82b8609212a08cc3b38773070902360ab836701560d6c04e804701c6499453f403180ce055c012806702a2055c0399095006202341818384811b045c03ac0091b75019e0b281370331011607580450c1602e41fb808d00ce002403a801a81d7045c04680b907a2019c0048137020e098205cc08d00ce060405bc535058901d62fe84270302062c22489fd2731019e004832f011a04dc08480670bfa1a340e34067821202dc05c808d026e019c03a80290012045c0a880f102da4fb404396e70562088c19d83c5179d019e08480eb0119010e033804313a6075c7a1410987ee01140468427020204dc05c80b707a211c40848119a7da006a084c17f2d920fbc0c3886c820f04040df868d033901160468045026e04042fe84270ba606fc224925903560c02022c08d020e01d4214804501e24bcc2cb80df0359041e0468137079e060a06fc21d0436062a04cc1bf13c206b2046c08d22f6037a046c08d020e026407880df811a041c0974099a60a4fa4a38944d022e066c04c80df09d20e741969010820f0234b8c80090047190c004802281f70024321408d811a5c640bf80fa811b) (q (ReplayFast.packedGroup 6 0x16c00384f12cca072c039400b801249e443e800b212201d2057c0090ca61aea056c05b06e212ec081813e815700fc03fc01507fa01fca058276807f00fc0cc40a780b60d0a052c05b0589005602d82c50029012e02d810112ce271438f826918ee063c19b8677009600f423690d30bf60912020c041002902860048200813f04dc3124073807a01ca01dc4e7007502760048bea804308bc010409980120bca04bc40f0465024e0048b58811b00246344089801235e2043c00919a9020e0048e4481030024721407b822e36a203bc009150501ce00483ea80df002414e406d80b614f43f4818680b7045c02d40638012391a02dc17302f6016c5af806d00c6016c0bf819b02e61cd45ad406d80da0d5c0bd817300b605fc0cd83e916bd01b60b9805b1665018e02d81731666016c0bf819b02e60d5c031831500da42441f4887f0e6601bc8698b5c80df14a4299829280db05ec0b9805b16bd018e1ab805b02e605ec082887d12422d7c02d817f033605cc7ac8b2280b705ec02d806306f63702031c17b00b637041ab817b00b6157c73d950f10fa21fc70992792552018c0b8405d89ce48d202dc17f033602bc0bf805d03364d346a7805b1b7e01841268dbd1b5201960b780051785016e0bf819b269a353c1c4817b0abe1004683835d00b6014411c8207124e206c417839702e236a4031c115002a04dc50f405b8a5214cc49889c50e3e3104a8984d709a60bc402d87c080bb00246dd805d001205cc0bd85290a663914149887f01ad0176004853300ba0654695405d82fe066c9a6838900125c5c02e805faa1e383202ec0091c860bc46bc405b8e3e0a6c68385332bba36a407a8bc280af002413040558002139c066405381a60782027c00904b9012e01e879c80934b4c2a24047822e0304b8383a9134a02a201fc14b002900f60a68014806f5b84723401f803e0052017cb2903f62dd2016c8092799002e1ab800a802b00b400a802f071a0de2017c02d07f200bc0048015005a0e040ba80b1002a01b41f3402f802a00b40a881b5061100560168001005e054400a81b501e20c440ba810102624fa40bd84e7006e01dc0664037a4560bec918402f805a011c004815102ae00bc84a8073006e00949758a4d000900de3ef85df057e0014136871b28ed00be0169529025a03c4133811b02ae0544045846b27d200bc41e800700020dfc27380551f0244448e381cb050e48e2017c02d01e2022c9f4846b2a5204b4133811b02ae011c003800124ca139c0178f81039648e2017c00106fe139c02a91c70b1a4642016c02d0822013c017923f0722409a017c32d05f6408a016c02d005e066401b812f000e0c9a01bcea5065a3e72017c02d000200bc274825102e900be817832d249900b601683df0002139c1908174805b0024016802f022e00f40cd402f806e140a016c02d001a4c72016c02f005a008401f817f00120e0c321826509be3a943b985fd000e000416b88b10d8612bc9828101034600147fc93a9042a40ba017c17d26c611d4004802f0642099c01ec3a3019900be9b1846b2602001c16797192cca08d2016c009095e00241c186430ee600042fe8f75000e040498297192376137c0bf81a3275209949118005042a210498d82d680033c5c789800122b600240178137007a457c01691570bfa190cb8c817f03463cf2016c00122b600bc09b802d06e63f82016c3df007a457c000915b022e0b24016403d8002456c0178137073a0d54196914d22ae0fdc7f0402f809243d40178fe1007a457c000915b00ae10cc8a6835102ae4512024c02f02a23f82017c03d22be00048ad8085009201f48ab805b21ea00bc08b802d009644ac2ef8053064201748b385bb0f0242840ef81af01d244f202ec03d22be00048ad80850092016c03e804b2256014c9bf8158809700f48af800122b60214024805b022e00b4399815905de43d4017915700be17a402b8f150b7e0794766804b0f022004315916722e644f41e084df26a5016e01e915f0002456c042804922ae01f426891670f02016c766912a80b700f48af800122b60214024807d09a2459c8ab85df00b6235c0f3861f2289016e01e915f0002456c042804900fa237c98d82b7147e451202bc03d22be0e741aa832d229a455c1188fe0807b00048ad8009007a10dc257403d9fc200048ad8009095e00048ad8431229a10ac0048117007a00b42fd8a3322ce4bbc11788910ee61e1498d80ad0c7a451417285d309be44ac3b681d705aa44f2016c02d22ad00f6000915b08624534019842b22ae017c00489f50096459c4008a3322e64cf48b4402da2d2140c272819a800300240168001007a0d4c8ab403d807a0004247804f816a5c6201ec00105f6457a000c001079e4532000c27900023f840738041007a0f0c24780f3131a020a000c0e70202114401e83c3091e10bc16281c722ae14d40bd8173090a108400081ab22c6429c89585ef00ca5b549bd83bc807b039c24783950786015c24783950082457c2de83c3009e1b3c366916122c6016c87a803d1d2644f49f2915700f6021c85380e51fc1016e247835e80af02dc180404f891e0e548af83c301ce114402080571fc2032c01980e5214e01ec8b185e50bba4fb40274057891e0e54073804122be16f41e182c50872278cac68173031a021c8b485e30b46) (ReplayFast.packedGroup 6 0x5d2003c87f25523caa002c11700ae0014003807b022e01d41268dbf024a196400692a9072e147c683400d8002045c03a80e711f252045e1400786f6543c000837b022e0014007800d141a001c70881a91ad202b4545819a801f000400280211cf6220c3fb80e7001e049432c948117b1003e000835706f6044c708928b006a1bfc1058e08801b543c68f400780020dec17f96350176384a002c00700060012003d63b000e393404d800106ca39ec01a887f04d638e2003c0012c76045c0038dbf06ae39ec064887d007249e43e78040800f000403081b102e9000e3b9800182da00040068007014601440018e7b10fa49e41bd839f0002066ca8e8115002900360528000801703ec0554005802a02940a580fb00fe0662000c0011c1e01444eb800396b600060258051000204dc00a814b0006007c09b839f002a052c001803d0032001c096847708ea11ac04c800500161e5c2fd803713c245b40ff804e801711ac021400582be4d04b324003807a00fc27d879a800301441cf808b0016109421884330002004c12180030f360534017400380061e7418a8319003a02a41bd80c280071ccc2ed878d027a233400640018116002c2198431084a01441cf8005000600440cd80010f3a1e6c0358733002e0e7c0078012802f4c0c466400185de053418a83190002015c00982bf00c601740928233070e1b2402381e52335004602880050016000c04584330862109408689a7057a00440a683190a060afc3a980c3003a56e4354895f005a0e1c1f881e501c24162008c4330862109409680050f3a1e6c03585db141604ac09a84f300da07a400888ad09f200ac026810b005a0e1c6a886c90b72428491a4003811610cc2188425025a175c745801700da006c3ce879b000601ac328813509e60044b32803280370e7c4d3810d057a053418c831300ae004c29f880b04424b2400e80c2802f022c212839f0336005c0a6831500aa015c009878d046606ec022805b0ee1005e045843308621e743cd935b00d6005c17081d30466212a00bc39f002623343cd8733001f08cc006c0c515b1002e045848f00a20e7c002800b001a006c0cd8057001e01f4042814b02a2055c04880010026018c014805d002e017c0638241043a03b4012880d15b249e41bd955680530e7c009879d03361ccc12180290092034402990ff00cd00a604b879c802f002c028839f0036066c007807d029600040318151000a017402f8e8b00a20e7c045800b00ae003c03e8151002607dc00b853b262600c42cf401780a200141cf800b0036022c0068057001e01f40a8819b0296000402e806300be0874009823302ae1e749ad815d0122023c00b8029012a1ad401d8693265e5004022829b004a2e9456c8e791765018e2739230807701f4304884b05be17dc15a805f2462445401d919680bf1b2488b8325243d005e07e891310961a4a007c051000a0e7c005801b0116003409692f5085a0ff4186860727da257cb328013001e054c3c684d8801f005c3ce81590992003c76f8bc70065003e1198693295e5002004c009001d016e00494568097016c15d404980124b0a022c0091141010e02d81ca806f016c122403380b61512010c0091c19006e028800b01e201f44d3810d057a03bc00d88cd0185006e0048051000a002c078807d01de022c1f7800d09de269c08682bd029e04b43c6802127c6030c00d8043043a086c0388011015e00b41c38d5103be29da016d02721d60384844400d8f36054c0ab807d01de0d24004879b05de0e7c0a680010632055c18a879303364f8c0098141057a003430180dd003608742748044801b4bcc00680c321fe006a005c08b00a20e7c215800b005a00be2818055033500b602d800b011618c431b8187086e10ac0ad860f025a123c028839f000a1e2c01091ab0a8a091401693d100ae0d5c08288830fee1b5436b869d0cb254b2016c0090df21e3c0ac815b0c6e18c43c591ab030e0e7c0cd8771021e04440098261147a0e4c0aa802d02ee0b6c0e193b300260a7c169402d873e0282005c1450692002a010cea51eea00847d6401180b64b14024400b80a20e7c0a2814d011618c431b8187086e10ac0cd800b14f21364184878b0a7e004c008827b048228f403c80c306f62b62008c00900a20e7c0cd826104ae0044871921301c20b1c019907f1166088c96f802f24650046028839f0336004416384e5117200b48cf4011801201441cf8261002607dc1148237209e086410e802b0022354416c820d005e435c8dd402f8b860f82005c0bf23e21394904400580a202040048005001600bc02f8009000a002c579802f2b0621fc954944300962dca017c00906fa0ddc017400b86f6002c04692670aa2012c041400b801238341bd90bf01190016004809306f6017c0498005026e00540a5800b021a0a84034803f07b201ba005c009002a04544b48036800b019402d810104c6063c03183570ad62374228837b040a0e7c03b80830016021c3f08171022a01cc0448315072609c4002809c80e71f9c2f683570f321cf407c406580120dec02f4051822e01d408b8dbd00a224c402b4051966636fc126807b00e601440d8819b269a01946a7407380e6029c6de40a381460052053c10d1b8101ce126807b014e002409b8015289a052c0cc838308ee11ac6e0864303f6))) (q (ReplayFast.packedGroup 3 0x3cac0028b46800f045c0028b3916a6001c0084009800a2d7c0008117000a002439b873503360164591400d822e003405a819a801b000400281170012003439a8b39002221fc9548f2b014a2d4a004c009022e00145994009800a03640028009002221fca878b53001e2d9c00a8b1d000a09ac33a8b7a802b0014000800f16ce262c5bd87a3014500264ad8001022e001443e89212956066c3e5851d11021fd443f92a90026543c1ab8167168e000400280ff001204dc02c82f516460be401187888013000c00280f1001a002456c4013800a024a008d52300020014013837d15c9003e00080a506fd003600080b506fe) (q (ReplayFast.packedGroup 2 0x1400480030a3e2d1c00280010026002400381b31e56543c954837510fe0a2c1d482ff15cd002600280090006004c1268b4680130024001c005000e000c09b81ed013e2d72001c0030016001a004c001000a2d4479592a910fe050a003c117000a2ccc0068009026e001c1be9523001a002409b887f2552) (ReplayFast.packedGroup 0 0x5b400281171666)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39089 : (runProg 6 (evenMask 217) (s39089,get4 s39089 0) p39089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h44 h64 h72 h76 h80 h84 h88 h103 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,Z6833,(R u1 Z3 1)⟩,⟨(R u93 Z1088 93),Z4491,(R (R Z7726 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1819,(R Z5411 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z5785,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3616,Z7010,(R u65 Z130 65)⟩,⟨Z1317,(R (R Z4632 u39 39) u103 103),Z1317,Z1317⟩,⟨Z1969,Z5504,Z1969,Z1969⟩,⟨Z2773,Z5978,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z465 14),Z3845,(R (R Z7214 u64 64) u128 128),(R u14 Z465 14)⟩,⟨Z1428,(R (R Z5227 u39 39) u103 103),Z1428,Z1428⟩,⟨(R Z2238 u108 108),Z5597,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2953,Z6238,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4296 u84 84),(R (R Z7521 u64 64) u128 128),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1565 29),(R Z5317 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2470 80),Z5693,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u44 Z3066 44),(R (R Z6598 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,Z6861,(R u65 Z29 65)⟩,⟨(R u88 Z1136 88),Z4530,(R (R Z7767 u64 64) u128 128),(R u88 Z1136 88)⟩,⟨Z1837,Z5432,Z1837,Z1837⟩,⟨Z2649,Z5809,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z227 65),Z3651,Z7062,(R u65 Z227 65)⟩,⟨Z1348,Z4676,Z1348,Z1348⟩,⟨(R u8 Z2050 8),Z5528,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2792,Z6020,Z2792,Z2792⟩⟩,⟨⟨(R Z533 u12 12),Z3880,Z7314,(R Z533 u12 12)⟩,⟨(R u29 Z1469 29),Z5248,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),Z5620,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,Z6362,Z2985,Z2985⟩⟩,⟨⟨Z907,Z4349,Z7578,Z907⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5342 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2511 113),Z5713,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6686 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z6918,(R u65 Z62 65)⟩,⟨(R u88 Z1180 88),Z4565,(R (R Z7811 u64 64) u128 128),(R u88 Z1180 88)⟩,⟨(R Z1869 u108 108),(R (R Z5456 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2678 u84 84),(R (R Z5831 u39 39) u103 103),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3741,Z7101,(R (R Z297 u72 72) u78 78)⟩,⟨Z1380,Z4727,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z5550,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),Z6084,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z557,Z4215,Z7347,Z557⟩,⟨(R u93 Z1492 93),Z5274,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z5646,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,Z6426,Z3018,Z3018⟩⟩,⟨⟨Z962,(R (R Z4392 u39 39) u103 103),Z7600,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5364 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3208 u128 128),Z6729,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R (R Z6970 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z4606,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1946,Z5479,Z1946,Z1946⟩,⟨Z2748,Z5864,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z354 8),Z3799,Z7143,(R u8 Z354 8)⟩,⟨Z1406,(R Z5205 u84 84),Z1406,Z1406⟩,⟨(R u44 Z2192 44),Z5574,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u88 Z2876 88),Z6138,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4254 u84 84),(R (R Z7391 u64 64) u128 128),(R u14 Z688 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5298,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2383 45),Z5668,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,Z6520,Z3043,Z3043⟩⟩,⟨⟨Z1003,Z4446,Z7688,Z1003⟩,⟨Z1785,(R Z5387 u84 84),Z1785,Z1785⟩,⟨Z2574,Z5760,Z2574,Z2574⟩,⟨Z3319,(R (R Z6778 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R (R Z6838 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1114,Z4498,(R (R Z7732 u64 64) u128 128),Z1114⟩,⟨(R u44 Z1823 44),(R Z5415 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3620,(R (R Z7026 u64 64) u128 128),(R u8 Z148 8)⟩,⟨Z1327,(R (R Z4636 u39 39) u103 103),Z1327,Z1327⟩,⟨Z1974,Z5509,Z1974,Z1974⟩,⟨Z2777,Z5988,Z2777,Z2777⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3855,Z7223,(R u106 (R u76 Z489 76) 106)⟩,⟨(R Z1438 u12 12),Z5232,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 Z2247 44),Z5603,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2968,Z6252,Z2968,Z2968⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4310 u84 84),Z7533,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5324 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),Z5698,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3074 u64 64),Z6612,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,(R (R Z6877 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1148,Z4546,Z7774,Z1148⟩,⟨Z1848,Z5440,Z1848,Z1848⟩,⟨Z2653,Z5813,Z2653,Z2653⟩⟩,⟨⟨Z247,Z3670,Z7082,Z247⟩,⟨Z1354,Z4687,Z1354,Z1354⟩,⟨Z2070,Z5533,Z2070,Z2070⟩,⟨Z2809,Z6030,Z2809,Z2809⟩⟩,⟨⟨(R u76 Z541 76),Z3886,Z7318,(R u76 Z541 76)⟩,⟨(R u29 Z1474 29),Z5254,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u106 Z2989 106),Z6380,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R Z930 u84 84),Z4354,Z7584,(R Z930 u84 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5348 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6696,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3521,(R (R Z6931 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u88 Z1184 88),Z4584,Z7840,(R u88 Z1184 88)⟩,⟨(R u109 Z1905 109),Z5463,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R (R Z5835 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3761,(R (R Z7106 u64 64) u128 128),(R u8 Z302 8)⟩,⟨Z1386,Z4732,Z1386,Z1386⟩,⟨(R u106 Z2172 106),Z5555,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2841,(R (R Z6098 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4222 u39 39) u103 103),Z7354,(R u76 Z594 76)⟩,⟨(R u93 Z1496 93),Z5279,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z5652,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3028,Z6436,Z3028,Z3028⟩⟩,⟨⟨Z982,Z4404,Z7606,Z982⟩,⟨Z1735,(R Z5372 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5745,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3233 u64 64),Z6737,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,Z6986,(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z4615,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,(R (R Z5484 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2754,Z5868,Z2754,Z2754⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3813,(R (R Z7151 u64 64) u128 128),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1410,Z5211,Z1410,Z1410⟩,⟨(R u44 Z2199 44),Z5579,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u88 Z2885 88),Z6156,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4262 u84 84),(R (R Z7397 u64 64) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5303,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z5672 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,(R (R Z6532 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z1010 u24 24),Z4452,Z7697,(R Z1010 u24 24)⟩,⟨Z1789,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R Z5765 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3324,Z6800,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6846,(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),Z4510,Z7739,(R Z1121 u24 24)⟩,⟨(R u44 Z1829 44),Z5422,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2635,(R (R Z5794 u39 39) u103 103),Z2635,Z2635⟩⟩,⟨⟨(R u76 Z182 76),Z3637,Z7042,(R u76 Z182 76)⟩,⟨Z1335,(R (R Z4640 u39 39) u103 103),Z1335,Z1335⟩,⟨Z2041,Z5517,Z2041,Z2041⟩,⟨Z2781,Z5996,Z2781,Z2781⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3866,(R (R Z7264 u64 64) u128 128),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1443,(R (R Z5239 u39 39) u103 103),Z1443,Z1443⟩,⟨(R u44 (R Z2263 u42 42) 44),(R (R Z5609 u39 39) u103 103),(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z2973,Z6288,Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4322,(R (R Z7538 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5331 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z5703,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3093,(R (R Z6626 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z6884,(R u1 Z38 1)⟩,⟨(R Z1170 u24 24),Z4551,(R (R Z7786 u64 64) u128 128),(R Z1170 u24 24)⟩,⟨Z1856,Z5445,Z1856,Z1856⟩,⟨Z2662,(R (R Z5823 u39 39) u103 103),Z2662,Z2662⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3725,Z7089,(R u14 (R u8 Z262 8) 14)⟩,⟨Z1358,Z4705,Z1358,Z1358⟩,⟨(R (R Z2080 u72 72) u103 103),Z5540,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2818,Z6060,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z545 76),(R Z4190 u84 84),Z7323,(R u76 Z545 76)⟩,⟨(R u93 Z1484 93),Z5259,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R (R Z6400 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z934,Z4367,Z7589,Z934⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5354 u84 84),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2519 113),Z5722,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R (R Z6710 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,Z6950,(R u65 Z70 65)⟩,⟨(R u88 Z1229 88),(R (R Z4591 u39 39) u103 103),(R (R Z7848 u64 64) u128 128),(R u88 Z1229 88)⟩,⟨Z1924,Z5470,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z5854,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3765,Z7122,Z340⟩,⟨Z1393,(R Z5196 u84 84),Z1393,Z1393⟩,⟨(R u106 Z2182 106),(R (R Z5560 u39 39) u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2863 u24 24),Z6118,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4238,Z7364,(R u80 (R u76 Z602 76) 80)⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5658,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3032,Z6498,Z3032,Z3032⟩⟩,⟨⟨(R Z986 u84 84),Z4418,Z7618,(R Z986 u84 84)⟩,⟨Z1750,(R Z5378 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2551 113),Z5750,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3254,Z6755,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R (R Z6991 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),Z4620,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5494,Z1957,Z1957⟩,⟨Z2762,Z5872,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z408 1),Z3818,Z7174,(R u1 Z408 1)⟩,⟨Z1414,Z5217,Z1414,Z1414⟩,⟨Z2230,Z5583,Z2230,Z2230⟩,⟨(R u49 Z2901 49),Z6178,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4270 u84 84),Z7495,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1535 93),Z5307,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z5678,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3051,Z6548,Z3051,Z3051⟩⟩,⟨⟨(R u29 Z1044 29),Z4466,(R (R Z7704 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1801,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1801,Z1801⟩,⟨(R u49 Z2588 49),Z5775,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,Z6809,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z6853,(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),(R (R Z4521 u39 39) u103 103),Z7746,(R u88 Z1132 88)⟩,⟨(R u44 Z1833 44),Z5427,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2645,Z5805,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3644,Z7057,(R u1 Z200 1)⟩,⟨Z1343,(R (R Z4646 u39 39) u103 103),Z1343,Z1343⟩,⟨(R u8 Z2046 8),Z5523,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2785,Z6008,Z2785,Z2785⟩⟩,⟨⟨Z525,Z3875,Z7307,Z525⟩,⟨(R u76 Z1455 76),Z5244,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5614,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2979,Z6350,Z2979,Z2979⟩⟩,⟨⟨Z897,Z4335,Z7557,Z897⟩,⟨(R u93 Z1593 93),(R Z5336 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z5707,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3102 u108 108),Z6660,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z6891,(R u1 Z42 1)⟩,⟨(R u88 Z1175 88),(R (R Z4557 u39 39) u103 103),(R (R Z7795 u64 64) u128 128),(R u88 Z1175 88)⟩,⟨(R Z1865 u108 108),Z5451,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2671,(R (R Z5827 u39 39) u103 103),Z2671,Z2671⟩⟩,⟨⟨Z292,Z3732,Z7096,Z292⟩,⟨Z1368,Z4718,Z1368,Z1368⟩,⟨(R u45 Z2096 45),Z5545,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2831,Z6070,Z2831,Z2831⟩⟩,⟨⟨Z550,Z4202,Z7328,Z550⟩,⟨(R u93 Z1488 93),Z5267,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z5642,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3009,Z6414,Z3009,Z3009⟩⟩,⟨⟨Z945,Z4381,Z7595,Z945⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5359 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,Z6718,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3536,(R (R Z6958 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4600,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨Z2734,Z5859,Z2734,Z2734⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3774,Z7137,(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1400,Z1400⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z5564 u39 39) u103 103),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2867,Z6128,Z2867,Z2867⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4247,Z7375,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1504 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5662,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3037,Z6510,Z3037,Z3037⟩⟩,⟨⟨Z993,Z4434,(R (R Z7626 u64 64) u128 128),Z993⟩,⟨(R u106 Z1755 106),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2555 113),Z5755,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3261 u128 128),Z6769,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7001,(R u65 Z126 65)⟩,⟨Z1310,(R (R Z4628 u39 39) u103 103),Z1310,Z1310⟩,⟨Z1964,Z5500,Z1964,Z1964⟩,⟨Z2769,Z5962,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),Z3827,Z7204,(R u65 Z447 65)⟩,⟨Z1420,Z5221,Z1420,Z1420⟩,⟨Z2234,Z5592,Z2234,Z2234⟩,⟨(R u113 Z2933 113),Z6212,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,(R (R (R Z4283 u39 39) u84 84) u103 103),Z7513,Z776⟩,⟨(R u29 Z1555 29),Z5311,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R Z5683 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3056,(R (R Z6568 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R u93 Z1076 93),Z4479,Z7720,(R u93 Z1076 93)⟩,⟨(R Z1814 u103 103),(R Z5407 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z5781,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3337,(R (R Z6817 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,Z6834,(R u1 Z5 1)⟩,⟨Z1091,Z4493,(R (R Z7729 u64 64) u128 128),Z1091⟩,⟨(R u44 Z1820 44),(R Z5412 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z5786,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z139,Z3617,Z7013,Z139⟩,⟨Z1321,(R (R Z4633 u39 39) u103 103),Z1321,Z1321⟩,⟨Z1971,Z5506,Z1971,Z1971⟩,⟨Z2774,Z5980,Z2774,Z2774⟩⟩,⟨⟨(R u14 Z476 14),Z3847,Z7217,(R u14 Z476 14)⟩,⟨Z1431,Z5229,Z1431,Z1431⟩,⟨(R Z2239 u108 108),Z5598,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2959,Z6242,Z2959,Z2959⟩⟩,⟨⟨Z830,(R Z4298 u84 84),Z7522,Z830⟩,⟨(R u29 Z1566 29),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2476 80),Z5695,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3067,(R (R Z6600 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R (R Z6862 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u88 Z1137 88),Z4534,(R (R Z7768 u64 64) u128 128),(R u88 Z1137 88)⟩,⟨(R u44 Z1838 44),Z5434,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2650,Z5810,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z232 65),Z3661,Z7064,(R u65 Z232 65)⟩,⟨Z1351,Z4682,Z1351,Z1351⟩,⟨(R Z2051 u39 39),Z5530,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2796,Z6024,Z2796,Z2796⟩⟩,⟨⟨(R Z536 u12 12),Z3881,Z7315,(R Z536 u12 12)⟩,⟨(R u29 Z1470 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z5621,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u106 Z2986 106),Z6366,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z908,Z4350,Z7579,Z908⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5343 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z5714,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6688 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z6923,(R u65 Z63 65)⟩,⟨(R u88 Z1181 88),Z4566,(R (R Z7814 u64 64) u128 128),(R u88 Z1181 88)⟩,⟨(R Z1870 u108 108),Z5459,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2679 u84 84),(R (R Z5832 u39 39) u103 103),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z298 u78 78),Z3756,Z7102,(R Z298 u78 78)⟩,⟨Z1381,Z4728,Z1381,Z1381⟩,⟨(R u109 Z2122 109),(R (R Z5551 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),Z6086,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z564,Z4218,Z7351,Z564⟩,⟨(R u93 Z1493 93),Z5275,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z5647,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3019,Z6428,Z3019,Z3019⟩⟩,⟨⟨Z979,Z4397,Z7601,Z979⟩,⟨Z1712,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z5739,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3209,(R (R Z6730 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,Z6982,(R u1 Z100 1)⟩,⟨Z1254,Z4607,Z1254,Z1254⟩,⟨Z1947,Z5480,Z1947,Z1947⟩,⟨Z2749,Z5865,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z357 8),Z3800,(R (R Z7144 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1407,(R Z5206 u84 84),Z1407,Z1407⟩,⟨(R u44 Z2193 44),Z5576,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2878,Z6146,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z689 14),(R Z4256 u84 84),(R (R Z7394 u64 64) u128 128),(R u14 Z689 14)⟩,⟨(R u29 Z1509 29),Z5299,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z5669,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,Z6527,Z3044,Z3044⟩⟩,⟨⟨Z1004,Z4447,Z7689,Z1004⟩,⟨(R Z1786 u39 39),(R Z5388 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,(R (R Z5762 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3320,Z6793,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3388,Z6839,(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),Z4502,Z7733,(R Z1116 u24 24)⟩,⟨(R u44 Z1826 44),(R Z5416 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3632,(R (R Z7030 u64 64) u128 128),(R u8 Z160 8)⟩,⟨Z1328,(R (R Z4637 u39 39) u103 103),Z1328,Z1328⟩,⟨Z1975,(R (R Z5513 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2778,Z5990,Z2778,Z2778⟩⟩,⟨⟨(R u106 Z495 106),Z3856,(R (R Z7226 u64 64) u128 128),(R u106 Z495 106)⟩,⟨(R Z1439 u12 12),Z5233,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 Z2248 44),Z5604,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z2969 u42 42),Z6258,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4311 u84 84),Z7534,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5325 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z5699,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3080,Z6616,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R (R Z6880 u64 64) u128 128),Z35⟩,⟨Z1161,Z4547,(R (R Z7775 u64 64) u128 128),Z1161⟩,⟨Z1850,Z5441,Z1850,Z1850⟩,⟨Z2654,Z5814,Z2654,Z2654⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3675,Z7084,(R u14 (R u8 Z249 8) 14)⟩,⟨Z1355,Z4688,Z1355,Z1355⟩,⟨Z2073,(R (R Z5534 u39 39) u103 103),Z2073,Z2073⟩,⟨(R Z2810 u39 39),Z6046,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z542 76),Z3923,(R (R Z7319 u64 64) u128 128),(R u76 Z542 76)⟩,⟨(R u29 Z1476 29),Z5255,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,Z6386,Z2990,Z2990⟩⟩,⟨⟨(R Z931 u84 84),Z4356,Z7586,(R Z931 u84 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5349 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z5719,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,(R (R Z6700 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z6946,(R u65 Z67 65)⟩,⟨Z1190,Z4585,(R (R Z7841 u64 64) u128 128),Z1190⟩,⟨(R u109 Z1906 109),Z5464,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),(R (R Z5836 u39 39) u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3762,Z7118,(R u8 Z305 8)⟩,⟨Z1388,(R Z5193 u84 84),Z1388,Z1388⟩,⟨(R u106 Z2179 106),Z5556,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2843,(R (R Z6100 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4223 u39 39) u103 103),Z7360,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1497 93),Z5280,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5653,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3029,Z6444,Z3029,Z3029⟩⟩,⟨⟨(R Z983 u84 84),Z4408,Z7609,(R Z983 u84 84)⟩,⟨(R Z1736 u42 42),(R Z5373 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2532 49),Z5746,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3234 u64 64),Z6740,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z6987,(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z4616,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1951,(R (R Z5485 u39 39) u103 103),Z1951,Z1951⟩,⟨Z2755,Z5869,Z2755,Z2755⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3814,(R (R Z7162 u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1411,Z5212,Z1411,Z1411⟩,⟨Z2205,Z5580,Z2205,Z2205⟩,⟨(R Z2887 u128 128),Z6162,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4265 u84 84),Z7490,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1530 93),Z5304,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z5674,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3048,Z6536,Z3048,Z3048⟩⟩,⟨⟨(R Z1014 u24 24),Z4458,Z7699,(R Z1014 u24 24)⟩,⟨(R Z1791 u39 39),(R (R (R Z5393 u39 39) u84 84) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,Z6804,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R (R Z6847 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u88 Z1122 88),Z4518,(R (R Z7740 u64 64) u128 128),(R u88 Z1122 88)⟩,⟨Z1830,(R (R Z5423 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2640,(R (R Z5795 u39 39) u103 103),Z2640,Z2640⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3639,Z7044,(R (R Z190 u72 72) u84 84)⟩,⟨Z1337,(R (R Z4642 u39 39) u103 103),Z1337,Z1337⟩,⟨(R u8 Z2043 8),Z5520,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2782,Z5998,Z2782,Z2782⟩⟩,⟨⟨(R u106 Z505 106),Z3868,(R (R Z7271 u64 64) u128 128),(R u106 Z505 106)⟩,⟨(R u76 Z1445 76),Z5241,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),Z5611,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨(R u106 Z2975 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4326,(R (R Z7545 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),Z5704,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6628 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z6887,(R u1 Z39 1)⟩,⟨(R Z1171 u24 24),Z4553,(R (R Z7790 u64 64) u128 128),(R Z1171 u24 24)⟩,⟨Z1857,(R (R Z5446 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2665,(R (R Z5824 u39 39) u103 103),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z263 8),Z3726,Z7091,(R u8 Z263 8)⟩,⟨Z1359,Z4708,Z1359,Z1359⟩,⟨(R (R Z2081 u72 72) u103 103),Z5541,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2820,Z6062,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z546 76),(R Z4192 u84 84),Z7324,(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z5638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2999,Z6406,Z2999,Z2999⟩⟩,⟨⟨Z936,Z4368,Z7591,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2520 113),Z5723,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3182 u64 64),(R (R Z6712 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,Z6955,(R u65 Z71 65)⟩,⟨(R u88 Z1231 88),(R (R Z4592 u39 39) u103 103),(R (R Z7851 u64 64) u128 128),(R u88 Z1231 88)⟩,⟨Z1927,Z5471,Z1927,Z1927⟩,⟨(R u113 Z2719 113),Z5856,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z3767,Z7125,Z343⟩,⟨Z1394,(R Z5197 u84 84),Z1394,Z1394⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5561 u39 39) u103 103),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6119,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4241,Z7367,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1501 29),Z5284,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5659,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3033,Z6500,Z3033,Z3033⟩⟩,⟨⟨Z988,Z4422,Z7621,Z988⟩,⟨Z1751,(R Z5379 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z5751,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3258 u128 128),Z6758,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z6992,(R u65 Z117 65)⟩,⟨Z1304,(R (R Z4625 u39 39) u103 103),Z1304,Z1304⟩,⟨Z1961,Z5495,Z1961,Z1961⟩,⟨Z2763,Z5954,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z440 65),Z3820,Z7175,(R u65 Z440 65)⟩,⟨Z1415,Z5218,Z1415,Z1415⟩,⟨Z2231,Z5586,Z2231,Z2231⟩,⟨(R u49 Z2913 49),Z6182,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4274 u84 84),Z7497,(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1552 u78 78),Z5308,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2420 109),Z5679,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,Z6554,Z3052,Z3052⟩⟩,⟨⟨(R u29 Z1057 29),Z4467,Z7706,(R u29 Z1057 29)⟩,⟨Z1811,(R Z5403 u84 84),Z1811,Z1811⟩,⟨(R u49 Z2589 49),Z5776,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,Z6854,(R u65 Z26 65)⟩,⟨(R u88 Z1133 88),(R (R Z4522 u39 39) u103 103),(R (R Z7747 u64 64) u128 128),(R u88 Z1133 88)⟩,⟨Z1834,Z5428,Z1834,Z1834⟩,⟨Z2646,Z5806,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z206 1),Z3645,Z7058,(R u1 Z206 1)⟩,⟨Z1344,(R (R Z4647 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2047,(R (R Z5524 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2786,Z6012,Z2786,Z2786⟩⟩,⟨⟨Z529,Z3877,Z7309,Z529⟩,⟨(R u76 Z1458 76),Z5245,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 (R (R Z2268 u12 12) u42 42) 44),Z5615,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,⟨(R u106 Z2982 106),Z6352,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z900,Z4336,(R (R Z7560 u64 64) u128 128),Z900⟩,⟨(R u93 Z1594 93),(R Z5337 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z5708,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6668,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z6895,(R u1 Z43 1)⟩,⟨(R u88 Z1177 88),(R (R Z4558 u39 39) u103 103),(R (R Z7796 u64 64) u128 128),(R u88 Z1177 88)⟩,⟨(R Z1866 u108 108),Z5452,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2675,(R (R Z5828 u39 39) u103 103),Z2675,Z2675⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3733,Z7097,(R (R Z294 u72 72) u78 78)⟩,⟨Z1369,Z4719,Z1369,Z1369⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5547,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2834 u103 103),Z6072,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z551,Z4203,Z7330,Z551⟩,⟨(R u93 Z1489 93),Z5268,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z5643,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3011,Z6416,Z3011,Z3011⟩⟩,⟨⟨Z955,Z4387,(R (R Z7596 u64 64) u128 128),Z955⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5360 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z5728 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u128 128),Z6722,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3538,Z6960,(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4602,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1940,Z5476,Z1940,Z1940⟩,⟨Z2736,Z5861,Z2736,Z2736⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3793,Z7139,(R (R Z350 u72 72) u103 103)⟩,⟨Z1401,(R Z5202 u84 84),Z1401,Z1401⟩,⟨(R u106 Z2187 106),(R (R Z5565 u39 39) u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2869,Z6130,Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4248,(R (R Z7376 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5289 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5664 u39 39) u103 103),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3038,Z6512,Z3038,Z3038⟩⟩,⟨⟨Z997,Z4435,(R (R Z7629 u64 64) u128 128),Z997⟩,⟨(R u106 Z1756 106),(R Z5384 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2556 113),Z5756,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3263,Z6770,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7003,(R u65 Z127 65)⟩,⟨Z1311,(R (R Z4629 u39 39) u103 103),Z1311,Z1311⟩,⟨Z1966,Z5501,Z1966,Z1966⟩,⟨Z2770,Z5964,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z452 65),Z3829,Z7205,(R u65 Z452 65)⟩,⟨Z1422,Z5223,Z1422,Z1422⟩,⟨Z2235,Z5593,Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z4284 u39 39) u84 84) u103 103),Z7516,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1556 29),Z5312,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 Z2440 44),(R (R Z5684 u39 39) u103 103),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u44 Z3060 44),Z6572,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4482 u39 39) u103 103),Z7721,(R u93 Z1077 93)⟩,⟨Z1815,(R Z5408 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z5782,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3339,Z6829,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3355,Z6836,(R u1 Z9 1)⟩,⟨Z1095,Z4494,Z7730,Z1095⟩,⟨Z1821,(R Z5413 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z5787,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z141,Z3618,Z7014,Z141⟩,⟨Z1322,(R (R Z4634 u39 39) u103 103),Z1322,Z1322⟩,⟨Z1972,Z5507,Z1972,Z1972⟩,⟨Z2775,Z5986,Z2775,Z2775⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3848,Z7219,(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1436 u12 12),Z5230,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R Z2240 u108 108),Z5599,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2964,Z6244,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4302 u84 84),Z7525,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5321 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5696,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u44 Z3068 44),Z6606,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z6872,(R u65 Z31 65)⟩,⟨Z1140,Z4538,Z7770,Z1140⟩,⟨Z1845,(R (R Z5435 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2651,Z5811,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),Z3665,Z7066,(R u65 Z233 65)⟩,⟨Z1352,Z4683,Z1352,Z1352⟩,⟨Z2067,Z5531,Z2067,Z2067⟩,⟨Z2802,(R (R Z6026 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z537 u12 12),Z3882,Z7316,(R Z537 u12 12)⟩,⟨(R u29 Z1472 29),Z5252,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),Z5624,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2987,Z6368,Z2987,Z2987⟩⟩,⟨⟨Z926,Z4351,Z7580,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5344 u39 39) u84 84) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z5715,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6690,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z6924,(R u65 Z64 65)⟩,⟨(R u88 Z1182 88),Z4567,(R (R Z7816 u64 64) u128 128),(R u88 Z1182 88)⟩,⟨Z1871,Z5461,Z1871,Z1871⟩,⟨(R Z2680 u84 84),(R (R Z5833 u39 39) u103 103),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3758,Z7103,(R (R Z299 u72 72) u78 78)⟩,⟨Z1382,Z4730,Z1382,Z1382⟩,⟨(R u106 Z2170 106),Z5553,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2839 u103 103),Z6094,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4219,(R (R Z7352 u64 64) u128 128),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1494 93),Z5276,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z5648,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3023,Z6432,Z3023,Z3023⟩⟩,⟨⟨Z980,Z4401,Z7603,Z980⟩,⟨(R Z1733 u42 42),(R Z5368 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2529 49),Z5740,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3211,Z6734,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,Z6983,(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z4612,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1948,(R (R Z5482 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2750,Z5866,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z360 8),Z3810,Z7146,(R u8 Z360 8)⟩,⟨Z1408,(R Z5207 u84 84),Z1408,Z1408⟩,⟨(R u44 Z2197 44),Z5577,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u88 Z2879 88),Z6148,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4258 u84 84),Z7395,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5301,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),Z5670,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3045,Z6528,Z3045,Z3045⟩⟩,⟨⟨Z1005,Z4448,Z7694,Z1005⟩,⟨(R Z1787 u39 39),(R Z5389 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3321,Z6795,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,Z6840,(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),Z4506,Z7735,(R Z1118 u24 24)⟩,⟨(R u44 Z1827 44),Z5420,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2626,(R (R Z5792 u39 39) u103 103),Z2626,Z2626⟩⟩,⟨⟨(R Z165 u12 12),Z3633,Z7039,(R Z165 u12 12)⟩,⟨Z1329,(R (R Z4638 u39 39) u103 103),Z1329,Z1329⟩,⟨Z1976,Z5515,Z1976,Z1976⟩,⟨Z2779,Z5992,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z499 76),Z3860,(R (R Z7247 u64 64) u128 128),(R u76 Z499 76)⟩,⟨Z1440,Z5234,Z1440,Z1440⟩,⟨(R u44 Z2250 44),Z5606,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z2970 u42 42),Z6260,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4316,Z7535,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5326 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z5700,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3082,Z6620,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R (R Z6882 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1167,Z4548,Z7784,Z1167⟩,⟨Z1851,Z5442,Z1851,Z1851⟩,⟨Z2659,Z5815,Z2659,Z2659⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3679,Z7085,(R u14 (R u8 Z258 8) 14)⟩,⟨Z1356,Z4692,Z1356,Z1356⟩,⟨(R (R Z2078 u72 72) u103 103),Z5537,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2815,Z6052,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z543 76),Z3939,Z7321,(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),Z5257,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R (R Z5629 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u106 Z2991 106),Z6394,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z932 u84 84),Z4358,(R (R Z7587 u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5352 u84 84),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2517 113),Z5720,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3175,(R (R Z6706 u64 64) u128 128),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,Z6948,(R u65 Z68 65)⟩,⟨Z1193,Z4587,(R (R Z7842 u64 64) u128 128),Z1193⟩,⟨(R u109 Z1917 109),(R (R Z5465 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2688 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3763,Z7119,(R u8 Z308 8)⟩,⟨Z1390,(R Z5194 u84 84),Z1390,Z1390⟩,⟨(R u106 Z2180 106),Z5557,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2846,Z6102,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4224 u39 39) u103 103),(R (R Z7361 u64 64) u128 128),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1498 93),Z5281,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5654,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3030,(R (R Z6446 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R Z984 u84 84),Z4414,Z7610,(R Z984 u84 84)⟩,⟨(R Z1737 u42 42),(R (R (R Z5374 u39 39) u84 84) u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2549 113),Z5747,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3235 u64 64),Z6742,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z113,Z3581,Z6989,Z113⟩,⟨(R u93 Z1287 93),Z4618,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,(R (R Z5486 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2757,Z5870,Z2757,Z2757⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3816,(R (R Z7166 u64 64) u128 128),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1412,(R (R Z5214 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2209,Z5581,Z2209,Z2209⟩,⟨Z2893,(R (R Z6166 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z724,(R Z4266 u84 84),Z7491,Z724⟩,⟨(R u93 Z1531 93),Z5305,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z5675,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3049,Z6538,Z3049,Z3049⟩⟩,⟨⟨(R Z1015 u24 24),Z4462,Z7702,(R Z1015 u24 24)⟩,⟨Z1799,(R (R (R Z5394 u39 39) u84 84) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,(R (R Z6805 u64 64) u128 128),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z6848,(R u65 Z23 65)⟩,⟨(R u88 Z1124 88),Z4519,Z7742,(R u88 Z1124 88)⟩,⟨Z1831,Z5425,Z1831,Z1831⟩,⟨Z2642,Z5802,Z2642,Z2642⟩⟩,⟨⟨Z194,Z3641,Z7054,Z194⟩,⟨Z1341,(R (R Z4643 u39 39) u103 103),Z1341,Z1341⟩,⟨Z2044,Z5521,Z2044,Z2044⟩,⟨Z2783,Z6000,Z2783,Z2783⟩⟩,⟨⟨Z512,Z3873,(R (R Z7282 u64 64) u128 128),Z512⟩,⟨(R u76 Z1449 76),Z5242,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),Z5612,(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,⟨Z2976,(R (R Z6291 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z883,Z4332,Z7555,Z883⟩,⟨(R u93 Z1591 93),(R Z5334 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z5705,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u128 128),Z6656,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z6888,(R u1 Z40 1)⟩,⟨(R Z1172 u24 24),Z4555,(R (R Z7793 u64 64) u128 128),(R Z1172 u24 24)⟩,⟨Z1860,Z5448,Z1860,Z1860⟩,⟨Z2666,(R (R Z5825 u39 39) u103 103),Z2666,Z2666⟩⟩,⟨⟨(R u14 Z267 14),Z3729,Z7093,(R u14 Z267 14)⟩,⟨Z1360,Z4710,Z1360,Z1360⟩,⟨(R Z2082 u72 72),Z5542,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2822,Z6066,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z547 76),Z4194,Z7326,(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),Z5265,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z5639,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3005,Z6408,Z3005,Z3005⟩⟩,⟨⟨Z941,Z4374,Z7592,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z5724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3183,Z6713,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z87,Z3533,Z6956,Z87⟩,⟨(R u88 Z1236 88),Z4597,(R (R Z7852 u64 64) u128 128),(R u88 Z1236 88)⟩,⟨Z1934,Z5472,Z1934,Z1934⟩,⟨(R u113 Z2720 113),Z5857,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3769,(R (R Z7127 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1395,(R Z5198 u84 84),Z1395,Z1395⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5562 u39 39) u103 103),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6120,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4242,Z7368,(R u76 Z605 76)⟩,⟨(R u29 Z1502 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5660,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3034,Z6502,Z3034,Z3034⟩⟩,⟨⟨Z991,Z4426,(R (R Z7622 u64 64) u128 128),Z991⟩,⟨(R u106 Z1752 106),(R Z5380 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2553 113),Z5752,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3259 u128 128),Z6765,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z6998,(R u65 Z118 65)⟩,⟨Z1307,(R (R Z4626 u39 39) u103 103),Z1307,Z1307⟩,⟨Z1962,Z5498,Z1962,Z1962⟩,⟨Z2764,Z5956,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R (R Z7187 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1417,Z5219,Z1417,Z1417⟩,⟨Z2232,Z5588,Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z6190,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4278 u84 84),(R (R Z7500 u64 64) u128 128),(R u80 Z755 80)⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3054,(R (R Z6566 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1065,Z4470,Z7709,Z1065⟩,⟨(R Z1812 u103 103),(R Z5404 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z5777,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3333,Z6812,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,(R (R Z6855 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u88 Z1134 88),(R (R Z4523 u39 39) u103 103),(R (R Z7758 u64 64) u128 128),(R u88 Z1134 88)⟩,⟨(R u44 Z1835 44),Z5429,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2647,Z5807,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z207 1),Z3647,Z7059,(R u1 Z207 1)⟩,⟨Z1346,(R (R Z4648 u39 39) u103 103),Z1346,Z1346⟩,⟨(R u8 Z2048 8),Z5526,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2787,Z6014,Z2787,Z2787⟩⟩,⟨⟨Z530,Z3878,Z7310,Z530⟩,⟨(R Z1461 u84 84),Z5246,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2297 45),Z5616,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2983,Z6358,Z2983,Z2983⟩⟩,⟨⟨Z905,(R (R Z4338 u39 39) u103 103),(R (R Z7565 u64 64) u128 128),Z905⟩,⟨(R u93 Z1595 93),(R Z5338 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R (R Z6900 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u88 Z1178 88),(R (R Z4559 u39 39) u103 103),Z7805,(R u88 Z1178 88)⟩,⟨Z1867,Z5454,Z1867,Z1867⟩,⟨(R Z2676 u84 84),(R (R Z5829 u39 39) u103 103),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3735,Z7098,(R (R Z295 u72 72) u78 78)⟩,⟨Z1370,Z4722,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5548,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2835,Z6078,Z2835,Z2835⟩⟩,⟨⟨Z555,Z4206,(R (R Z7331 u64 64) u128 128),Z555⟩,⟨(R u93 Z1490 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z5644,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3012,Z6418,Z3012,Z3012⟩⟩,⟨⟨Z959,(R (R Z4390 u39 39) u103 103),Z7597,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5361 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z5729 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3206 u128 128),Z6723,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z6963,(R u1 Z91 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4604,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1943,Z5477,Z1943,Z1943⟩,⟨Z2742,Z5862,Z2742,Z2742⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3794,Z7140,(R (R Z351 u72 72) u103 103)⟩,⟨Z1402,(R Z5203 u84 84),Z1402,Z1402⟩,⟨(R (R u106 Z2188 106) u108 108),Z5572,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u88 Z2870 88),Z6134,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4250,Z7386,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5290 u39 39) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),Z5666,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,Z6516,Z3041,Z3041⟩⟩,⟨⟨Z998,(R (R Z4438 u39 39) u103 103),(R (R Z7631 u64 64) u128 128),Z998⟩,⟨Z1761,(R Z5385 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z5757,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3317,Z6771,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,Z7007,(R u65 Z128 65)⟩,⟨Z1315,(R (R Z4630 u39 39) u103 103),Z1315,Z1315⟩,⟨Z1967,Z5502,Z1967,Z1967⟩,⟨Z2771,Z5974,Z2771,Z2771⟩⟩,⟨⟨Z455,Z3830,Z7206,Z455⟩,⟨Z1424,Z5225,Z1424,Z1424⟩,⟨(R Z2236 u108 108),Z5594,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2942,(R (R Z6231 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4290 u84 84),Z7519,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5315 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 Z2446 44),(R (R Z5685 u39 39) u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3061,Z6580,Z3061,Z3061⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4483 u39 39) u103 103),(R (R Z7722 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),(R Z5409 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z5783,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3341,Z6830,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3357,Z6837,(R u1 Z10 1)⟩,⟨Z1102,Z4496,(R (R Z7731 u64 64) u128 128),Z1102⟩,⟨Z1822,(R Z5414 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z5788,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z147 8),Z3619,(R (R Z7015 u64 64) u128 128),(R u8 Z147 8)⟩,⟨Z1323,(R (R Z4635 u39 39) u103 103),Z1323,Z1323⟩,⟨Z1973,Z5508,Z1973,Z1973⟩,⟨Z2776,Z5987,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z488 76),Z3854,Z7221,(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),Z5231,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2241,(R (R Z5600 u39 39) u103 103),Z2241,Z2241⟩,⟨(R Z2967 u42 42),Z6250,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4306 u84 84),(R (R Z7530 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5322 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z5697,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u44 Z3072 44),Z6608,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R (R Z6873 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1146,Z4542,Z7771,Z1146⟩,⟨Z1847,Z5438,Z1847,Z1847⟩,⟨Z2652,Z5812,Z2652,Z2652⟩⟩,⟨⟨Z244,Z3668,(R (R Z7067 u64 64) u128 128),Z244⟩,⟨Z1353,Z4686,Z1353,Z1353⟩,⟨Z2068,Z5532,Z2068,Z2068⟩,⟨Z2805,(R (R Z6028 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u76 Z539 76),Z3885,Z7317,(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),Z5253,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5626 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u106 Z2988 106),Z6378,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z927,Z4352,Z7582,Z927⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5347 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z5716,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6694,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,Z6930,(R u65 Z65 65)⟩,⟨(R u88 Z1183 88),Z4583,(R (R Z7817 u64 64) u128 128),(R u88 Z1183 88)⟩,⟨(R Z1894 u39 39),Z5462,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2681,(R (R Z5834 u39 39) u103 103),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3759,Z7105,Z300⟩,⟨Z1383,Z4731,Z1383,Z1383⟩,⟨(R u106 Z2171 106),Z5554,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2840,Z6096,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z593 76),Z4220,Z7353,(R u76 Z593 76)⟩,⟨(R u93 Z1495 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z5649,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3026,Z6434,Z3026,Z3026⟩⟩,⟨⟨Z981,Z4403,(R (R Z7604 u64 64) u128 128),Z981⟩,⟨(R Z1734 u42 42),(R Z5369 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2530 49),Z5743,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3229,Z6735,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,Z6984,(R u1 Z102 1)⟩,⟨Z1278,Z4614,Z1278,Z1278⟩,⟨Z1949,(R (R Z5483 u39 39) u103 103),Z1949,Z1949⟩,⟨Z2751,Z5867,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z366 8),Z3811,Z7150,(R u8 Z366 8)⟩,⟨Z1409,Z5209,Z1409,Z1409⟩,⟨(R u44 Z2198 44),Z5578,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u88 Z2882 88),Z6154,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4260 u84 84),(R (R Z7396 u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),Z5302,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),Z5671,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R (R Z6530 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z1009,Z4450,(R (R Z7696 u64 64) u128 128),Z1009⟩,⟨(R Z1788 u39 39),(R (R (R Z5391 u39 39) u84 84) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2577 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3323,Z6797,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,Z6842,(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),Z4507,Z7736,(R Z1119 u24 24)⟩,⟨Z1828,Z5421,Z1828,Z1828⟩,⟨Z2628,(R (R Z5793 u39 39) u103 103),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z176 76),Z3635,Z7040,(R u76 Z176 76)⟩,⟨Z1330,(R (R Z4639 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2030,Z5516,Z2030,Z2030⟩,⟨Z2780,Z5994,Z2780,Z2780⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3861,Z7259,(R u106 (R u76 Z500 76) 106)⟩,⟨(R u76 Z1442 76),Z5237,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2259 44),Z5607,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z2972 u42 42),Z6272,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4318,Z7537,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5330 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z5701,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3087,Z6624,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R (R Z6883 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R Z1169 u24 24),Z4550,Z7785,(R Z1169 u24 24)⟩,⟨Z1854,Z5444,Z1854,Z1854⟩,⟨Z2660,Z5816,Z2660,Z2660⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3691,Z7086,(R u14 (R u8 Z261 8) 14)⟩,⟨Z1357,Z4700,Z1357,Z1357⟩,⟨(R (R Z2079 u72 72) u103 103),Z5538,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2817,Z6058,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z544 76),Z3963,Z7322,(R u76 Z544 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5258,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2316 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u106 Z2992 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z933 u84 84),Z4366,Z7588,(R Z933 u84 84)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5353 u84 84),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2518 113),Z5721,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3180 u64 64),(R (R Z6708 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,Z6949,(R u65 Z69 65)⟩,⟨Z1200,(R (R Z4590 u39 39) u103 103),(R (R Z7847 u64 64) u128 128),Z1200⟩,⟨(R Z1920 u103 103),Z5467,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z5853,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3764,Z7120,(R Z326 u39 39)⟩,⟨Z1391,(R Z5195 u84 84),Z1391,Z1391⟩,⟨(R u106 Z2181 106),Z5558,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2852,Z6114,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z599 76),Z4231,Z7362,(R u76 Z599 76)⟩,⟨(R u93 Z1499 93),Z5282,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5655 u39 39) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3031,(R (R Z6448 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R Z985 u84 84),Z4416,(R (R Z7611 u64 64) u128 128),(R Z985 u84 84)⟩,⟨(R u106 Z1749 106),(R Z5376 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2550 113),Z5748,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3237,(R (R Z6747 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,Z6990,(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),Z4619,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,(R (R Z5487 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2759,Z5871,Z2759,Z2759⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3817,(R (R Z7172 u64 64) u128 128),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1413,Z5216,Z1413,Z1413⟩,⟨Z2229,Z5582,Z2229,Z2229⟩,⟨(R u49 Z2895 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4267 u84 84),Z7492,(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),Z5306,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),Z5676,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,Z6540,Z3050,Z3050⟩⟩,⟨⟨Z1042,Z4463,Z7703,Z1042⟩,⟨Z1800,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z5774,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3327,Z6807,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z6850,(R u65 Z24 65)⟩,⟨(R u88 Z1125 88),Z4520,Z7743,(R u88 Z1125 88)⟩,⟨(R u44 Z1832 44),Z5426,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2644,Z5803,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7055,(R u1 Z195 1)⟩,⟨Z1342,(R (R Z4644 u39 39) u103 103),Z1342,Z1342⟩,⟨(R u8 Z2045 8),Z5522,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2784,Z6006,Z2784,Z2784⟩⟩,⟨⟨Z524,Z3874,(R (R Z7286 u64 64) u128 128),Z524⟩,⟨(R u76 Z1451 76),Z5243,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z5613,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨(R u106 Z2978 106),(R (R Z6292 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z894,Z4334,(R (R Z7556 u64 64) u128 128),Z894⟩,⟨(R u93 Z1592 93),(R Z5335 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z5706,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6658,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z6890,(R u1 Z41 1)⟩,⟨(R Z1173 u24 24),Z4556,Z7794,(R Z1173 u24 24)⟩,⟨Z1863,Z5449,Z1863,Z1863⟩,⟨Z2668,(R (R Z5826 u39 39) u103 103),Z2668,Z2668⟩⟩,⟨⟨Z283,Z3730,(R (R Z7094 u64 64) u128 128),Z283⟩,⟨Z1362,Z4714,Z1362,Z1362⟩,⟨Z2083,(R (R Z5543 u39 39) u103 103),Z2083,Z2083⟩,⟨Z2828,Z6068,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z548 76),Z4198,Z7327,(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z5641,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3006,Z6412,Z3006,Z3006⟩⟩,⟨⟨Z944,Z4378,Z7593,Z944⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R (R Z5726 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3201,Z6715,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z88,Z3534,Z6957,Z88⟩,⟨(R u88 Z1242 88),Z4599,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1936,(R (R Z5473 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2731,Z5858,Z2731,Z2731⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3773,Z7128,(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,(R Z5199 u84 84),Z1396,Z1396⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5563 u39 39) u103 103),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6126,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4243,(R (R Z7369 u64 64) u128 128),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5287 u39 39) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),Z5661,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,Z6504,Z3035,Z3035⟩⟩,⟨⟨Z992,Z4430,Z7625,Z992⟩,⟨(R u106 Z1753 106),(R Z5381 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2554 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3260 u128 128),Z6766,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R (R Z7000 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1309,(R (R Z4627 u39 39) u103 103),Z1309,Z1309⟩,⟨Z1963,Z5499,Z1963,Z1963⟩,⟨Z2768,Z5958,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z7202,(R u65 Z446 65)⟩,⟨Z1418,Z5220,Z1418,Z1418⟩,⟨Z2233,(R (R Z5590 u39 39) u103 103),Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z6192,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4282 u39 39) u84 84) u103 103),Z7512,(R u80 Z759 80)⟩,⟨(R u29 Z1554 29),Z5310,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),(R (R Z5682 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u44 Z3055 44),(R (R Z6567 u64 64) u128 128),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u93 Z1070 93),Z4474,(R (R Z7711 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),(R Z5405 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z5778,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3335,Z6816,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3454,Z6857,(R u65 Z28 65)⟩,⟨(R u88 Z1135 88),(R (R Z4524 u39 39) u103 103),(R (R Z7762 u64 64) u128 128),(R u88 Z1135 88)⟩,⟨(R u44 Z1836 44),Z5430,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2648,Z5808,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z221 65),Z3649,Z7060,(R u65 Z221 65)⟩,⟨Z1347,Z4674,Z1347,Z1347⟩,⟨(R u8 Z2049 8),Z5527,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2789,Z6016,Z2789,Z2789⟩⟩,⟨⟨Z531,Z3879,Z7311,Z531⟩,⟨(R u29 Z1468 29),Z5247,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R (R Z5617 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u106 Z2984 106),Z6359,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z906,(R (R Z4340 u39 39) u103 103),(R (R Z7566 u64 64) u128 128),Z906⟩,⟨Z1606,(R Z5339 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z5711,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6672 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z6909,(R u1 Z45 1)⟩,⟨(R u88 Z1179 88),(R (R Z4560 u39 39) u103 103),(R (R Z7807 u64 64) u128 128),(R u88 Z1179 88)⟩,⟨(R Z1868 u108 108),Z5455,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2677 u84 84),(R (R Z5830 u39 39) u103 103),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3739,Z7099,(R Z296 u72 72)⟩,⟨Z1374,Z4726,Z1374,Z1374⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5549,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2836 u103 103),Z6080,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z556,Z4210,Z7344,Z556⟩,⟨(R u93 Z1491 93),Z5271,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z5645,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3016,Z6420,Z3016,Z3016⟩⟩,⟨⟨Z960,(R (R Z4391 u39 39) u103 103),Z7599,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5362 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3207 u128 128),Z6725,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,Z6965,(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4605,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1945,Z5478,Z1945,Z1945⟩,⟨Z2745,Z5863,Z2745,Z2745⟩⟩,⟨⟨(R Z352 u103 103),Z3797,Z7141,(R Z352 u103 103)⟩,⟨Z1403,(R Z5204 u84 84),Z1403,Z1403⟩,⟨Z2189,Z5573,Z2189,Z2189⟩,⟨(R u88 Z2873 88),Z6136,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4252,(R (R Z7387 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z5667,Z2382,Z2382⟩,⟨Z3042,Z6518,Z3042,Z3042⟩⟩,⟨⟨Z999,(R (R Z4439 u39 39) u103 103),(R (R Z7632 u64 64) u128 128),Z999⟩,⟨Z1765,(R Z5386 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z5759,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,Z6773,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R (R Z7008 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1316,(R (R Z4631 u39 39) u103 103),Z1316,Z1316⟩,⟨Z1968,Z5503,Z1968,Z1968⟩,⟨Z2772,Z5976,Z2772,Z2772⟩⟩,⟨⟨Z459,Z3843,Z7209,Z459⟩,⟨Z1426,Z5226,Z1426,Z1426⟩,⟨(R Z2237 u108 108),Z5596,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2946,(R (R Z6232 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4294 u84 84),Z7520,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1564 29),(R Z5316 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5686 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u44 Z3062 44),Z6596,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u93 Z1083 93),Z4490,Z7724,(R u93 Z1083 93)⟩,⟨Z1818,(R Z5410 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z5784,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3347,Z6831,Z3347,Z3347⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39089 ok39089)
