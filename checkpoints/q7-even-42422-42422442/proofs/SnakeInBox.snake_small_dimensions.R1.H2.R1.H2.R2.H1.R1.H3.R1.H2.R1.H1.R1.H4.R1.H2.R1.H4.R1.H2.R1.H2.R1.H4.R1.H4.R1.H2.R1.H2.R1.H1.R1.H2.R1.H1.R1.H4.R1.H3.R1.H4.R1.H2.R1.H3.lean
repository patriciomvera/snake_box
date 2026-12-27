import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s27896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 8264952076524132401176) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 1130512367248523272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 9076626827968315326484) (lf 7047258149) (lf 7047258149))) (node (node (lf 4899282953) (lf 734172511369134104) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 7379562406379015110684) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1130512369261789222) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 9076626837863919976486) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 1108019656671526939) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 1107994367903858758) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825410057) (lf 954875276826345507) (lf 3825410057) (lf 3825410057)) (node (lf 516123) (lf 9298113875234985246772) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 9076842994153359736840) (lf 2056413) (lf 2056413)) (lf 3424537))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 7822338305145354944536) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839069255) (lf 1130517865075179532) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 7674737329858134196246) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 1134990677303123992) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9298113862040845713436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 1130537659237564472) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906709713) (lf 7674737348549831868472) (lf 15906709713) (lf 15906709713))) (node (node (lf 99516071190661) (lf 963869282075697204) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 9298122878036193493036) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 9076437670186895654920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 9076861048134287851600) (lf 2072701) (lf 2072701))) (node (node (lf 221195) (lf 1008923975214694486) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 7896125297933001785398) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 9076536751577721241612) (lf 8389369933) (lf 8389369933)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 15637749925) (lf 7822176177757792567324) (lf 15637749925) (lf 15637749925)) (node (lf 44535120453641) (lf 1130534357884059662) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 7674674287159932289060) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 954852741669879836) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 7084369471799921393704) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 1130534361642156102) (lf 7449747471) (lf 7449747471)) (node (lf 2007157) (lf 1153049060304551992) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 1008913531129298998) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655833) (lf 8265006131814288850990) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 747672310840082440) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636487230) (lf 9076897090125446414440) (lf 25636487230) (lf 25636487230))) (node (node (lf 4362313753) (lf 7822122132363240767512) (lf 4362313753) (lf 4362313753)) (node (lf 12684992669) (lf 7896161332227578953792) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 8560172032700990390284) (lf 1843297) (lf 1843297)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 7084333436405832597532) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 1130504671606538262) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 8781587017975575740452) (lf 15906726091) (lf 15906726091))) (node (node (lf 106505) (lf 954870334661230632) (lf 106505) (lf 106505)) (node (lf 93091568025198314593222676) (lf 7896161319033439420456) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 135247849783323) (lf 123709085556937) (lf 123709085556937)) (node (lf 1103514964915290292) (lf 1107993268392230980) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429642887) (lf 1008911876090257472) (lf 14429642887) (lf 14429642887)) (node (lf 101717107875993) (lf 8264961099116549947444) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 1153029265873731592) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 88255274414894044227608610) (lf 8264916047727113371672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 8265105227498765598796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1153056753933271052) (lf 1876163) (lf 1876163)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 7527091320773662916632) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 1130533257969762312) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1098959680724205588) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111943) (lf 864780748853870616) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142112669538808283150) (lf 8265006121918684200988) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162635) (lf 1130533259983028262) (lf 59928820162635) (lf 59928820162635)) (node (lf 909359) (lf 1153035864956862502) (lf 909359) (lf 909359))) (node (node (lf 83418980840616371656237074) (lf 963865983540813870) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93696104730989123407855654) (lf 7822284272944942678060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 140754334695542) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 1153049061244076102) (lf 7986815033) (lf 7986815033))) (node (node (lf 84628054252196339615170568) (lf 1008918477656555596) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564861) (lf 7379562420672666271798) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1153056753664835592) (lf 1728715) (lf 1728715)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440740) (lf 7896161310237346398232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1035945575462789314) (lf 1130534357749841932) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 1044917583902081046) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820592747806859) (lf 783712101566103580) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1433769) (lf 6641602578033813061672) (lf 1433769) (lf 1433769)) (node (lf 130306960629957) (lf 1130517868833275972) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941713) (lf 1153030368606601272) (lf 1941713) (lf 1941713))) (node (node (lf 117108525670533) (lf 1008913530995081268) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 7822230230848925761582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 6124994647185017716744) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585126035516) (lf 1153055658985029712) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 103914386137229) (lf 1135024762163740739) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 8265105215404137693238) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 8560036924712169029644) (lf 15101305037) (lf 15101305037)) (lf 3375405))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 12416524425) (lf 6420241642551826022428) (lf 12416524425) (lf 12416524425)) (node (lf 48933703852101) (lf 1130494775867523092) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1153022670682914852) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980775231620) (lf 963877533110681628) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 8264961092519480180776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1504246260973486094) (lf 114355115524123) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 8389566565) (lf 1153056756886061112) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 900827140743299136) (lf 10268893331) (lf 10268893331)) (node (lf 31339638497305) (lf 8265060175009817395246) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108003719927611542) (lf 7231952413996934955016) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224555201) (lf 9076897092324469669996) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 794649) (lf 6715371531134182948888) (lf 794649) (lf 794649)) (node (lf 4362592311) (lf 9298122889031309770816) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 9002947933666353479692) (lf 141302345490641) (lf 141302345490641)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 7895990175650529263644) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 1130537656955863062) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1044925280483475492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080049508360) (lf 1135014319756378152) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 103916265447589) (lf 6641611587432091074604) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 1130534363923857512) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896983) (lf 9076843027138708570180) (lf 7986896983) (lf 7986896983))) (node (node (lf 13745439023113) (lf 918844280247222307) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288604825) (lf 7896071253637961613364) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 9076689871766028861448) (lf 6510288969) (lf 6510288969)) (lf 3260681)) (node (node (lf 99517145063557) (lf 7084333434206809341976) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 9298122900026426048596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 7305739393590442262542) (lf 1892547) (lf 1892547)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 7379562404179991855128) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 140754333794312) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 9076897043945958047764) (lf 16443580645) (lf 16443580645))) (node (node (lf 756688309476966532) (lf 900827138058944536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11142328850567594819598) (lf 8265042150715703230492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 140754334040102) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 1153049059096592422) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516071190675) (lf 819754099167117364) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 7527172396562072010796) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 7231754255613330292744) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852466233) (lf 1044949469739286608) (lf 7852466233) (lf 7852466233))) (node (node (lf 101715094446217) (lf 963886874261880899) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 8265006136212335362102) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 9076464693983683182604) (lf 1810525) (lf 1810525)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3473761) (lf 2483134469) (lf 2483134469)) (node (lf 12416524455) (lf 9298122867041077215256) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 140754333827084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 9076897045045469675542) (lf 7986798663) (lf 7986798663))) (node (node (lf 5167620109) (lf 878301993364799516) (lf 5167620109) (lf 5167620109)) (node (lf 1581229) (lf 7527055300772736909352) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132676) (lf 1130534361507938372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105553) (lf 9076734934150581715000) (lf 2105553) (lf 2105553))) (node (node (lf 7822122132367603810436) (lf 864791194952532022) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 7084369475098456277038) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713788998) (lf 7305649318299359805448) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445872513900345131228) (lf 140753058463832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120958896808076) (lf 6198808653873847435288) (lf 120958896808076) (lf 120958896808076)) (node (lf 8389107757) (lf 7822320312737077985344) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 7305739392490930634764) (lf 16980353237) (lf 16980353237)) (lf 3506477))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 7379472334386467536924) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166948361) (lf 137998642118676) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258185) (lf 891802892078989348) (lf 7047258185) (lf 7047258185))) (node (node (lf 11745222795) (lf 1134996726765027356) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 7527172394363048755240) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 1130534362313244752) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 9076689904751377694788) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282175639) (lf 954868679756480547) (lf 12282175639) (lf 12282175639)) (node (lf 4362543145) (lf 8265105211006091182126) (lf 4362543145) (lf 4362543145)) (node (lf 48934106603593) (lf 8560117987306438590472) (lf 48934106603593) (lf 48934106603593)) (lf 3187075)) (node (node (lf 303139) (lf 6420241640352802766872) (lf 303139) (lf 303139)) (node (lf 516151) (lf 7896161336625625464904) (lf 516151) (lf 516151)) (node (lf 140752589668572) (lf 1098955282677694476) (lf 140752589668572) (lf 140752589668572)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 7379508363183486566428) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 1130494776941264932) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726093) (lf 1153049058962374692) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 7084360466799689891884) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 1130534364192292972) (lf 16309199059) (lf 16309199059)) (node (lf 7986667575) (lf 1153056757691367492) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 954873085252239432) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495894168) (lf 7822320306140008218676) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761939) (lf 8707800026287440527368) (lf 761939) (lf 761939)) (lf 3375377)) (node (node (lf 8412490009117514285188) (lf 7895990173451506008088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1130481580922486792) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1153035863346249742) (lf 1925283) (lf 1925283)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 8265006119719660945432) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 1130494775330652172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 738672808166719510) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502150) (lf 1008895936929988632) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11745419407) (lf 8265060165114212745244) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939107644646129676) (lf 138001058037816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958121) (lf 7305793459875714990136) (lf 1958121) (lf 1958121))) (node (node (lf 117110136283283) (lf 900827139937992756) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 8707493781512778776584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693418338057388088) (lf 8707908152260916215888) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 828746454143238280) (lf 1008922877850550356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 7896107283534492270646) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 7674584201973245181964) (lf 6510321693) (lf 6510321693)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 6641584557038233780252) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 1130512367651176462) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 8560036937906308562980) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 7527082322370501181480) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1130517868967493702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 1107986671322464312) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957885309060) (lf 954863182198366262) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558569) (lf 7379562416274619760686) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104419007622332438) (lf 1153011673687425032) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9335178535360133824700) (lf 1108019656671527000) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14899724438) (lf 6715317487938654404632) (lf 14899724438) (lf 14899724438)) (node (lf 16980123837) (lf 7822338327135587500096) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 9076626823570268815372) (lf 16980353181) (lf 16980353181)) (lf 3506479))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 8264916049926136627228) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1130537656821645332) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1153030367264423972) (lf 15638241481) (lf 15638241481))) (node (node (lf 122893) (lf 864783498371137576) (lf 122893) (lf 122893)) (node (lf 64324987297813) (lf 7822338313941447966760) (lf 64324987297813) (lf 64324987297813)) (node (lf 794705) (lf 138004279394392) (lf 794705) (lf 794705)) (node (lf 139104664330421) (lf 8707800059272789360708) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782161559) (lf 963875884313002048) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974313) (lf 7379517383576880857140) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348761) (lf 7305793433487435923464) (lf 53332287348761) (lf 53332287348761)) (lf 3326211)) (node (node (lf 1368227) (lf 7379472332187444281368) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 9298167929425630068808) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 9076842996352382992396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425))) (node (node (node (lf 2751537159) (lf 3441023) (lf 2751537159) (lf 2751537159)) (node (lf 15906218149) (lf 7379517370382741323804) (lf 15906218149) (lf 15906218149)) (node (lf 1044945627757707400) (lf 1130537657895387172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 7674674288259443916838) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 140754334613612) (lf 16309182611) (lf 16309182611)) (node (lf 135805928128694) (lf 9076734941847163109446) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 3825410069) (lf 1008916274136809539) (lf 3825410069) (lf 3825410069)) (node (lf 499755) (lf 8265060178308352278580) (lf 499755) (lf 499755)) (node (lf 1558296054108602394) (lf 1098953083654438920) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3277077)) (node (node (lf 30239724216359) (lf 7084360455804573614104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 747672307484549128) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1153056754067488782) (lf 1876069) (lf 1876069)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 9297969744653746339864) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 1130517864806744072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 891794095985967124) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869319544422404) (lf 702645109250031640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709974640019669132) (lf 7527136358968959959068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1130517866820010022) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 8560172046994641551398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 864786790463569966) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 1130538762775740532) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 140750776631366) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972893705) (lf 954875276826345539) (lf 5972893705) (lf 5972893705)) (node (lf 417835) (lf 8265105214304626065460) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1153049057083326472) (lf 1827027) (lf 1827027)) (lf 3375389))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 7896125281440327368728) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 137998105247756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 8560181045397803286550) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 878294296783290396) (lf 13624254603) (lf 13624254603)) (node (lf 12953444525) (lf 8265105201110486532124) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323589) (lf 1130538758749208632) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941737) (lf 891813887195267128) (lf 1941737) (lf 1941737))) (node (node (lf 117108257235077) (lf 963877534721294388) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 9298167914032467279916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 6789068426640514777096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1711436585663037532) (lf 1153051260938453072) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1286173) (lf 1008923970718318659) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 8265060179407863906358) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1153011673955860492) (lf 6241755165) (lf 6241755165)) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 7895963154052764991516) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 1130537656418992142) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 8560118002699601379364) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 954848888547205148) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 7379517376979811090472) (lf 12282388627) (lf 12282388627)) (node (lf 7449698375) (lf 1130537660177088582) (lf 7449698375) (lf 7449698375)) (node (lf 8389566579) (lf 9076861034940148318264) (lf 8389566579) (lf 8389566579))) (node (node (lf 10256777044238889312274) (lf 1135007169977540662) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 35737953542185) (lf 9298023799943902789678) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951430) (lf 8560036922513145774088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652350) (lf 1153055660595642472) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 532509) (lf 7895909108658213191704) (lf 532509) (lf 532509)) (node (lf 16980091053) (lf 8265096213702441074752) (lf 16980091053) (lf 16980091053)) (node (lf 6510321753) (lf 891789697939456012) (lf 6510321753) (lf 6510321753)) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 7379481341585722294300) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 137998776336406) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 9002947946860493013028) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435924489) (lf 963877533915988008) (lf 5435924489) (lf 5435924489)) (node (lf 101716973740197) (lf 8265096200508301541416) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 138005219033176) (lf 14027432137) (lf 14027432137)) (node (lf 9298262528114529304756) (lf 140750642413636) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429905047) (lf 1008913531800387648) (lf 14429905047) (lf 14429905047)) (node (lf 106115288703145) (lf 9297978767246163886132) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 7674737322161552801800) (lf 5973385289) (lf 5973385289)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 9297933715856727310360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 9298122895628379537484) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 6789140487533087719438) (lf 1876131) (lf 1876131)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 7822239225953552613400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1130534357481406472) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 1107966880113164308) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 864774695835664408) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594852390) (lf 9298023790048298139676) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 1130534359494672422) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 1044926379995103270) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840614172431630340) (lf 1008901984982138926) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 7896071249239915102252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 6051162634893771505672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986683961) (lf 9076861042636729712710) (lf 7986683961) (lf 7986683961))) (node (node (lf 84122774184073) (lf 1008918473160097859) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 7527136373262611120182) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 7305577262904345001996) (lf 2056403) (lf 2056403)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786378424328) (lf 8265096191712208519192) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 963880284776317062) (lf 1130537656284774412) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 1098960780235833366) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 810737553593761820) (lf 1155085) (lf 1155085)) (node (lf 1581231) (lf 7379472340983537303592) (lf 1581231) (lf 1581231)) (node (lf 121509793800333) (lf 138001863344196) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248886993) (lf 936849883469054008) (lf 17248886993) (lf 17248886993))) (node (node (lf 117110136348821) (lf 1135006073083625524) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 7896017207143898185774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 7305586267904576503816) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088509751603462204) (lf 1153056758496673872) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 103364630315148) (lf 1135030262339436640) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074909) (lf 9298122883533751631926) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 9076545758776975998988) (lf 16980386013) (lf 16980386013)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 15637881001) (lf 6641602571436743295004) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 1130504671472320532) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 7674728330355460833316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828892453707908) (lf 1008895937198424092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 7527136365566029725736) (lf 1482805) (lf 1482805)) (node (lf 1504262754050588686) (lf 138002668650576) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8389566549) (lf 7674737355146901635140) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834835) (lf 918839888039215168) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639465) (lf 7896161322331974303790) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553853078) (lf 7305739390291907379208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248821441) (lf 1153056760375722092) (lf 17248821441) (lf 17248821441))) (node (node (lf 6510092313) (lf 7084306412609045069848) (lf 6510092313) (lf 6510092313)) (node (lf 4362592303) (lf 9298167925027583557696) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 9076734909961325903884) (lf 141302345474257) (lf 141302345474257)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 11611234469) (lf 8264925057125391384604) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035269) (lf 1130538756467507222) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845590604) (lf 1098968476817227812) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 878301994438541356) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 7527055302971760164908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1130537662458789992) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 1153049061109858372) (lf 974935) (lf 974935))) (node (node (lf 31337759301653) (lf 918844280247222339) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992488) (lf 8265006135112823734324) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288921) (lf 1153030365385375752) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 99517413499013) (lf 7379481339386699038744) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9298167936022699835476) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1153022669206519822) (lf 1892515) (lf 1892515)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 7527136356769936703512) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 1130481581190922252) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1153055654958497812) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803497552822404) (lf 918817891968114712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452199) (lf 9298059818845317169180) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 1130511270958104632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936173) (lf 9076861025044543668262) (lf 17248936173) (lf 17248936173))) (node (node (lf 117108257235091) (lf 878301994975412276) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 8265042159511796252716) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 7305541231908302716936) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7047159865) (lf 1098992666073038928) (lf 7047159865) (lf 7047159865))) (node (node (lf 828746454143238280) (lf 963886881576763476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 9298023804341949300790) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 6125057699778824273932) (lf 6510321749) (lf 6510321749)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 11342766217) (lf 9298167903037351002136) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 1130494775464869902) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 6789149506826970382372) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167751181) (lf 864780749122306076) (lf 5167751181) (lf 5167751181)) (node (lf 1581225) (lf 8264925063722461151272) (lf 1581225) (lf 1581225)) (node (lf 8117504253868195217548) (lf 1130537660042870852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153052362330144976) (lf 1153035866164822072) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7822230220957885309074) (lf 864791188510081078) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813353) (lf 7527091332868290822190) (lf 31339772813353) (lf 31339772813353)) (node (lf 12617969311018801217558) (lf 7674584199774221926408) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445872513900345131196) (lf 1099008059235991640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282651824268) (lf 6346382606463792283672) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107741) (lf 7896107289032050409536) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 7674674273965792755724) (lf 14832803997) (lf 14832803997)) (lf 3359023))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 7527046286976412385308) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1130531059751780372) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 8560181053094384680996) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745222791) (lf 1134992876326379548) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 7822320299542938452008) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1130537660848177232) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 1153030369411907652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429659287) (lf 954868685058244672) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 9298122879135705120814) (lf 4362543129) (lf 4362543129)) (node (lf 5973401685) (lf 8707691939896383438856) (lf 5973401685) (lf 5973401685)) (lf 3195139)) (node (node (lf 319523) (lf 6641602569237720039448) (lf 319523) (lf 319523)) (node (lf 516143) (lf 8265096218100487585864) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 1107962482066653196) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473723))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 7822230220953321111580) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 1130504672546062372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 9076861023945032040484) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 954857684640227372) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 7379508371979579588652) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 1130537662727225452) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 936857580050448454) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301641) (lf 963880282359513160) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845361676440) (lf 8265042163909842763828) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761931) (lf 9076734907762302648328) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 8412526037914533249156) (lf 8264925054926368129048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 1130484879457419272) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1107963581578280974) (lf 1990851) (lf 1990851)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 9298023787849274884120) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 1130504670935449612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 9076536757075279380502) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294652502148) (lf 1008889885857701912) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040452263) (lf 9298077833243826683932) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 1130531062167699512) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105583) (lf 7674728341350577111096) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 918833285130903604) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 7896161321232462676012) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 9076428662987640897544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072827) (lf 9003056057440805912656) (lf 2072827) (lf 2072827))) (node (node (lf 101165338640520) (lf 1135023665269669972) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056363) (lf 8265042165009354391606) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 738667310608580620) (lf 6241820749) (lf 6241820749)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 7084306414808068325404) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 1130517865209397262) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 8707610890496253411364) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 900827138327379996) (lf 95118293049477) (lf 95118293049477)) (node (lf 7717953587) (lf 7822230227550390878248) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 138001997561926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 8707908139066776682552) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 7527136368864564609070) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 6789149491433807593480) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636552814) (lf 140753863868504) (lf 25636552814) (lf 25636552814))) (node (node (lf 14899724430) (lf 7084252369413516525592) (lf 14899724430) (lf 14899724430)) (node (lf 12685058221) (lf 7896125303430559924288) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1153022669072302092) (lf 15101321431) (lf 15101321431)) (lf 3522863))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 9297933718055750565916) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 1130538756333289492) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638012073) (lf 936838888352776228) (lf 15638012073) (lf 15638012073))) (node (node (lf 122889) (lf 900812295390167080) (lf 122889) (lf 122889)) (node (lf 93089501971846011145191444) (lf 7896125290236420390952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 138004547862616) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513980628) (lf 1153035866970128452) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282159251) (lf 963875879145463872) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 7527091336166825705524) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401673) (lf 7674728314962298044424) (lf 5973401673) (lf 5973401673)) (lf 3449251)) (node (node (lf 1400995) (lf 7527046284777389129752) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 7896161338824648720460) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 9076861010750892507148) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 1677795333) (lf 3473791) (lf 1677795333) (lf 1677795333)) (node (lf 12684992653) (lf 7527091322972686172188) (lf 12684992653) (lf 12684992653)) (node (lf 1044949476249747592) (lf 140754334023716) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906676909) (lf 8560118003799113007142) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004465171) (lf 1008900880973979692) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 1130537662861443182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1112522164304265398) (lf 1153035867104346182) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5972893717) (lf 1008916280780783688) (lf 5972893717) (lf 5972893717)) (node (lf 499739) (lf 9298077846437966217268) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1107960283043397640) (lf 1827037) (lf 1827037)) (lf 3293461)) (node (node (lf 88859811084653856798556166) (lf 7379508360984463310872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1130494775062216712) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 7674584206371291693076) (lf 7315726437) (lf 7315726437)) (lf 3440973))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 137997836812296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 8560181044298291658772) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325703) (lf 878287699444989976) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 7822284264148849655836) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 137999850078246) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 8560181054193896308774) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801187861) (lf 900815587818102830) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 7379562415175108132908) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 140753863868443) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913337) (lf 9003056051943247773766) (lf 7986913337) (lf 7986913337))) (node (node (lf 5973155865) (lf 954875284275494988) (lf 5973155865) (lf 5973155865)) (node (lf 352283) (lf 9298122882434240004148) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 9076861008551869251592) (lf 1827019) (lf 1827019)) (lf 3440925))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 8265060162915189489688) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023060679) (lf 1130531059214909452) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 936831191771381782) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 774708756574732316) (lf 11476787339) (lf 11476787339)) (node (lf 1433773) (lf 9298122869240100470812) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 140754334187576) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 8560181064089500958776) (lf 17248919761) (lf 17248919761))) (node (node (lf 117110136316053) (lf 1008905283517022260) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 7084360467899201519662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 7305577260705321746440) (lf 1761367) (lf 1761367)) (node (lf 1711436585663037500) (lf 1153052360450097232) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1946329101) (lf 1008923977362178134) (lf 1946329101) (lf 1946329101)) (node (lf 4362575901) (lf 8265096208204882935862) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 6789149493632830849036) (lf 8389369885) (lf 8389369885)) (lf 3424553))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 8264898035527627112476) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 140754333843470) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 8707691955289546227748) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 963859940924637212) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 7527091329569755938856) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 1130538759688732742) (lf 7449665551) (lf 7449665551)) (node (lf 7852679253) (lf 9076897063737167347768) (lf 7852679253) (lf 7852679253))) (node (node (lf 84023517546404981246148614) (lf 900825489529700416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 8265042160611307880494) (lf 35737953542169) (lf 35737953542169)) (node (lf 999917328870719638) (lf 8707610875103090622472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050849) (lf 1153056760107286632) (lf 17249050849) (lf 17249050849))) (node (node (lf 794653) (lf 8264843990133075312664) (lf 794653) (lf 794653)) (node (lf 16980091037) (lf 9298113881832055013440) (lf 16980091037) (lf 16980091037)) (node (lf 6510288977) (lf 8560226075896518934540) (lf 6510288977) (lf 6510288977)) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 7527055294175667142684) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 1130531059885998102) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 9076734923155465437220) (lf 1941613) (lf 1941613))) (node (node (lf 663565) (lf 1008898686447255592) (lf 663565) (lf 663565)) (node (lf 134702591025331) (lf 8265105207707556298792) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206733) (lf 17181925464) (lf 15101206733) (lf 15101206733)) (node (lf 1135041811574325428) (lf 8707908145663846449220) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026202252887867526) (lf 1135012670153392192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288703129) (lf 7527136372163099492404) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 891787498916200456) (lf 48933972287513) (lf 48933972287513)) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 6641611576436974796824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559293) (lf 9298167931624653324364) (lf 17248559293) (lf 17248559293)) (node (lf 1925351) (lf 7674584203072756809742) (lf 1925351) (lf 1925351)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 8264961083723387158552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 1130537656016338952) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 9076843000750429503508) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 878307490654584856) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142328842320922066958) (lf 7822320292945868685340) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535388872717) (lf 1130537658029604902) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1107976775717814310) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371656237060) (lf 1008901980485607470) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104703966975552176150) (lf 8265006130714777223212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 6124949611188743929864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 9076897071433748742214) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094462613) (lf 1008918479804039244) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 7822284278442500816950) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 7674512144379207122956) (lf 2056395) (lf 2056395)) (lf 3178785))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 9298113859841822457880) (lf 11342766245) (lf 11342766245)) (node (lf 1035937878814244998) (lf 1107962482066153484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 9076843001849941131286) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217674763) (lf 819744752848519196) (lf 42334217674763) (lf 42334217674763)) (node (lf 12953428137) (lf 7527046293573482151976) (lf 12953428137) (lf 12953428137)) (node (lf 130305886822541) (lf 1130531062973005892) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105577) (lf 8560226100085774745656) (lf 2105577) (lf 2105577))) (node (node (lf 117110136283269) (lf 1135006070465912884) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8264952088618760306734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 6125057697579801018376) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224719085) (lf 1099005860212703320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120956816359564) (lf 1135030259721961539) (lf 120956816359564) (lf 120956816359564)) (node (lf 8389107765) (lf 9298167919530025418806) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1153012773467504652) (lf 15101304989) (lf 15101304989)) (lf 3440941))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 15637749897) (lf 6715389547731715719196) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 1130512368053829652) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 1008892084880957468) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 7896071247040891846696) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504262754050555918) (lf 1130531063778312272) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 8389566517) (lf 891820484265033796) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879251) (lf 918839882200670272) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 8265096203806836424750) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 7674674271766769500168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 1153056760912593012) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794689) (lf 7379454317788934766616) (lf 794689) (lf 794689)) (node (lf 532543) (lf 8265060189303468556360) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 1153035863212032012) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473719))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 11611234445) (lf 9297942725255005323292) (lf 11611234445) (lf 11611234445)) (node (lf 114912455598217) (lf 140754333909014) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 1107975676206186532) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 7822203208151649861676) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1130538761970434152) (lf 5839167571) (lf 5839167571)) (node (lf 974903) (lf 9076861041537218084932) (lf 974903) (lf 974903))) (node (node (lf 48929945346069) (lf 918844288233209928) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 9298023803242437673012) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 936823495189987336) (lf 5973286937) (lf 5973286937)) (lf 3326217)) (node (node (lf 6641602578041397330052) (lf 7527055291976643887128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 9298167937122211463254) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 882783598196326414) (lf 1990891) (lf 1990891)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 7822284261949826400280) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 7305649325995941199894) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812293645844612) (lf 954846689523949592) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745452175) (lf 7822338307344378200092) (lf 11745452175) (lf 11745452175)) (node (lf 100344237589254090412032012) (lf 1130512370469748792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 9076897053841562697766) (lf 1958125) (lf 1958125))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 7822338316140471222316) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 7674476113383164837896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862825560) (lf 1107999865461997648) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 84122707067016) (lf 1008922875703066708) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056383) (lf 7527172402059630149686) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 6789140486433576091660) (lf 6510321741) (lf 6510321741)) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 15637749927) (lf 6346436651858344083484) (lf 15637749927) (lf 15637749927)) (node (lf 44535120453701) (lf 1130504671069667342) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 7674593222366639472676) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 864776894858919964) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564794618024) (lf 6715425583125804515368) (lf 105564794618024) (lf 105564794618024)) (node (lf 8707800064226900869260) (lf 1130538759554515012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 1044936275599753272) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230218758660702340) (lf 900819985864613942) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 7896026214343152943150) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419557713788950) (lf 738665111585325064) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445872513900345000124) (lf 1108015258624950360) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12751913102) (lf 6420169582758764707864) (lf 12751913102) (lf 12751913102)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 828739303156154380) (lf 16980353229) (lf 16980353229)) (lf 3408175))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 3154468875) (lf 7822194192156302082076) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 1130533258775068692) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282128667113555558440) (lf 9002902910864219226148) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95667109314694) (lf 878296496611885096) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 7896107275837910876200) (lf 64325255864357) (lf 64325255864357)) (node (lf 663629) (lf 1130538760359821392) (lf 663629) (lf 663629)) (node (lf 139104664576213) (lf 936856480538820676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615582834823) (lf 954868679756505152) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825541145) (lf 9298167915131978907694) (lf 3825541145) (lf 3825541145)) (node (lf 48934106603545) (lf 9002839845076273135624) (lf 48934106603545) (lf 48934106603545)) (lf 3219847)) (node (node (lf 352291) (lf 6715389545532692463640) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 9298113886230101524552) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668560) (lf 8707908114877520871436) (lf 140752589668560) (lf 140752589668560)) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 12684992677) (lf 8264952078723155656732) (lf 12684992677) (lf 12684992677)) (node (lf 936859236700815496) (lf 137999715860516) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127639725) (lf 9076897052742051069988) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 963864884029186092) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7527082324569524437036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1108015258624950299) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 8560226107782356140102) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945346057) (lf 963880277192015939) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 9298059832039456702516) (lf 516157) (lf 516157)) (node (lf 761883) (lf 1153035862943596552) (lf 761883) (lf 761883)) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 9297942723055982067736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1130485978969063432) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9076861011850404134926) (lf 1990819) (lf 1990819)) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1130511268005314572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7305658333195195957270) (lf 16443547845) (lf 16443547845))) (node (node (lf 80396297311661228071944203) (lf 1008913529116033048) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16040452239) (lf 7896161312436369653788) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871749) (lf 1130533261190987832) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958097) (lf 8560172056890246201400) (lf 1958097) (lf 1958097))) (node (node (lf 99516339658901) (lf 954862087988478004) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 8265096202707324796972) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 1152998479547695112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056435) (lf 9076843033735778336848) (lf 2056435) (lf 2056435))) (node (node (lf 101165338624136) (lf 1135023662652096579) (lf 101165338624136) (lf 101165338624136)) (node (lf 1126004373065187498) (lf 9298059833138968330294) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8389369941) (lf 8560027917512914272268) (lf 8389369941) (lf 8389369941)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 12416524453) (lf 7379454319987958022172) (lf 12416524453) (lf 12416524453)) (node (lf 48933703852103) (lf 1130531059349127182) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 9002758795676143108132) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691405331) (lf 8264952085320225423400) (lf 3691405331) (lf 3691405331)) (node (lf 7449747527) (lf 1130531063107223622) (lf 7449747527) (lf 7449747527)) (node (lf 16577880275) (lf 9003056044246666379320) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447000599) (lf 1008906383028650038) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 7822284274044454305838) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 7305658325498614562824) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014640652350) (lf 140753998102616) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 122058542596238) (lf 7379400274593406222360) (lf 122058542596238) (lf 122058542596238)) (node (lf 12685058205) (lf 8265060184905422045248) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 7674728317161321299980) (lf 1843423) (lf 1843423)) (lf 3375413))) (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 6641611578635998052380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135164195684672269221896) (lf 140754333892628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 8560226089090658467876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940873) (lf 900827139132686376) (lf 5435940873) (lf 5435940873)) (node (lf 93091568025198314593337380) (lf 8265060171711282511912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 138004682096728) (lf 6510223437) (lf 6510223437)) (node (lf 1135041812513980596) (lf 1044942872669519940) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 7822239241346715402292) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401625) (lf 882780299661443080) (lf 5973401625) (lf 5973401625)) (lf 3482023)) (node (node (lf 1466531) (lf 7822194189957278826520) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 8265096220299510841420) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 9076897039547911536652) (lf 1925349) (lf 1925349)) (lf 3522881))) (node (node (node (lf 2751668233) (lf 3506559) (lf 2751668233) (lf 2751668233)) (node (lf 15906218125) (lf 7896026204447548293148) (lf 15906218125) (lf 15906218125)) (node (lf 1044949476249731208) (lf 1130504672680280102) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16980484301) (lf 8707691956389057855526) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004497941) (lf 1008913530458210348) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 7084369473998944649260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1130538762373087342) (lf 1744981) (lf 1744981)) (node (lf 135805122822326) (lf 1044943972181147718) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31337759285257) (lf 1135017065582231619) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 7896161325630509187124) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 140746615881736) (lf 1810643) (lf 1810643)) (lf 3162391)) (node (node (lf 88859811120682653817520134) (lf 7527082313574408159256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1130504670667014152) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 828743701202665492) (lf 7852597349) (lf 7852597349)) (lf 3457357))))) (node (node (node (node (node (lf 548871) (lf 3490127) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 7379517368183718068248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 1130531058946473992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 936830092259754004) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 810731500307120152) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049777679) (lf 7896071240443822080028) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560226090190170095654) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 954858784151855150) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 7527136367765052981292) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995510293) (lf 140754334679156) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986815065) (lf 9076843028238220197958) (lf 7986815065) (lf 7986815065))) (node (node (lf 48932092846089) (lf 963882476215304259) (lf 48932092846089) (lf 48932092846089)) (node (lf 11584834534455200006170) (lf 9298167918430513791028) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1153055654153191432) (lf 2056415) (lf 2056415)) (lf 3473693))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 9298077831044803428376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 118210990497927) (lf 1130533258238197772) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 9076734915458884042774) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 12953444521) (lf 9298167905236374257692) (lf 12953444521) (lf 12953444521)) (node (lf 121510062301325) (lf 1130512371275055172) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105581) (lf 9002902921859335503928) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626117) (lf 1008905279020490804) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 7527082325669036064814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 666607517547266056) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436585662906428) (lf 9076897076931306881104) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 85837127663780156267462668) (lf 1135024764781297750) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 9298113876334496874550) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 7674593209172499939340) (lf 15101305045) (lf 15101305045)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 9297915703657241051164) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 1130493676355878932) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9076626836764408348708) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 963856087936163868) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308920467) (lf 7896026211044618059816) (lf 16308920467) (lf 16308920467)) (node (lf 1504262754050588742) (lf 140754334302278) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7852679221) (lf 1153055657374416952) (lf 7852679221) (lf 7852679221))) (node (node (lf 10256777044238889312262) (lf 900825483422752832) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4362543157) (lf 7822338317239982850094) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951382) (lf 1153012773199069192) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050817) (lf 9076870070726705397868) (lf 17249050817) (lf 17249050817))) (node (node (lf 532505) (lf 9297861658262689251352) (lf 532505) (lf 532505)) (node (lf 1564735) (lf 8265105220901695832128) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 8707800028486463782924) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 7822203199355556839452) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 1130534358420930582) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478765) (lf 1153035864822644772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 663561) (lf 1008913530189774888) (lf 663561) (lf 663561)) (node (lf 134702322573461) (lf 9298167911833444024360) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206729) (lf 1130533264412213352) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 9003056050843736145988) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1135012667535679552) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 7822284277342989189172) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973385241) (lf 8560181037701221892104) (lf 5973385241) (lf 5973385241)) (lf 3211529)) (node (node (lf 99517413531813) (lf 6715398552731947221016) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559289) (lf 8265105231896812109908) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 7231952417295469838350) (lf 1990887) (lf 1990887)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 9297978751853001097240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 1130538755527983112) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 9076861015148939018260) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 900803493190197272) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567594852366) (lf 7896107269240841109532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928820162573) (lf 1130538757541249062) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 8707908129171172032550) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657363) (lf 1008913530592428078) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 9298023798844391161900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 6789032397843495747592) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 1153056757825585222) (lf 7852597305) (lf 7852597305))) (node (node (lf 101715094462601) (lf 1135019264605519939) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 7896071254737473241142) (lf 2056381) (lf 2056381)) (node (lf 1126021967398977738) (lf 9002677717688710758412) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3211553))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 8265105198911463276568) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 1130538755796418572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 9076861016248450646038) (lf 7449927719) (lf 7449927719))) (node (node (lf 3020136461) (lf 819740898585133084) (lf 3020136461) (lf 3020136461)) (node (lf 1417385) (lf 8264916056523206393896) (lf 1417385) (lf 1417385)) (node (lf 130306960629901) (lf 1130533261996294212) (lf 130306960629901) (lf 130306960629901)) (node (lf 1908945) (lf 9002947957855609290808) (lf 1908945) (lf 1908945))) (node (node (lf 6641530511650192507012) (lf 1135014320561684532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 6789140484234552836104) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719037) (lf 1108013059601662040) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 120958896808084) (lf 1135030264486920288) (lf 120958896808084) (lf 120958896808084)) (node (lf 4094009373) (lf 7527172407557188288576) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 7231952416195958210572) (lf 14832804045) (lf 14832804045)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 7084324429206577840156) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 1130517865612050452) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274537) (lf 7674737337554715590692) (lf 7047274537) (lf 7047274537))) (node (node (lf 385039) (lf 1008913529384468508) (lf 385039) (lf 385039)) (node (lf 31339638579221) (lf 8265006128515753967656) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504262753647902734) (lf 1130533262801600592) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852564533) (lf 8560181070686570725444) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893319) (lf 918841539252813888) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 9298113871936450363438) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348821) (lf 828737104132898824) (lf 53332287348821) (lf 53332287348821)) (lf 3162371)) (node (node (lf 1297089473536032792) (lf 8264898033328603856920) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4228309039) (lf 9298077857433082495048) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 1044912086343942156) (lf 123709958095056) (lf 123709958095056)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 15906218155) (lf 7084360458003596869660) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 747687700647411739) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 8707908128071660404772) (lf 16980484331) (lf 16980484331))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8264925065921484406828) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 140754334580840) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 1153055658179723332) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410071) (lf 954873077803057219) (lf 3825410071) (lf 3825410071)) (node (lf 833265998702641304) (lf 7527172400960118521908) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103971162662587912732344344) (lf 8560226073697495678984) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3457291)) (node (node (lf 8412526040113757855906) (lf 7822203197156533583896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 1130480481410842632) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 9076734911060837531662) (lf 1925315) (lf 1925315)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 7896071238244798824472) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 747674506507804684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 7674584207470803320854) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 963853888912908312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226791) (lf 7896125283639350624284) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947084) (lf 1130517868027969592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936169) (lf 1153056755678101542) (lf 17248936169) (lf 17248936169))) (node (node (lf 117108525670547) (lf 864790088998453300) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 8559919828922833928200) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862694456) (lf 140751447720016) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 101165338640532) (lf 1008922871206674499) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 7822320307239519846454) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 7305649320498383061004) (lf 8389402717) (lf 8389402717)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 6420223628153316507676) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 1130511268139532302) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 747687704002871332) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 878307490923020316) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 7379508369780556333096) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 140754334285892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 1098979471933505592) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 900827140072210486) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 8264961095818015064110) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419557713690646) (lf 8560027915313891016712) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445872513899808129212) (lf 1108016358136594520) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14899396750) (lf 6641530511643681980440) (lf 14899396750) (lf 14899396750)) (node (lf 12953559197) (lf 9298059838636526469184) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 9002839847275296391180) (lf 14832738461) (lf 14832738461)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 7181033515) (lf 7895981168451274506268) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852041) (lf 1130534358286712852) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 9076689887159191650340) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739465) (lf 878301994170105896) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864341) (lf 9298059825442386935848) (lf 64325255864341) (lf 64325255864341)) (node (lf 663625) (lf 140754334384208) (lf 663625) (lf 663625)) (node (lf 139104664461525) (lf 8560226106682844512324) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118207768879239) (lf 954870336271843392) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 7084369478396991160372) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 1153022668803866632) (lf 6510288983) (lf 6510288983)) (lf 3318163)) (node (node (lf 1351843) (lf 7084324427007554584600) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 8265105225299742343240) (lf 1581247) (lf 1581247)) (node (lf 140752589652176) (lf 9003056020057410568204) (lf 140752589652176) (lf 140752589652176)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 7084369465202851627036) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 1130531060825522212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484325) (lf 1153056755543883812) (lf 16980484325) (lf 16980484325))) (node (node (lf 945853788350218387) (lf 963877534184423468) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 7822230229749414133804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1130538762238869612) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 8707800060372300988486) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1677893641) (lf 963880284506996808) (lf 1677893641) (lf 1677893641)) (node (lf 499763) (lf 7822338320538517733428) (lf 499763) (lf 499763)) (node (lf 680011) (lf 1044909887320686600) (lf 680011) (lf 680011)) (lf 3195157)) (node (node (lf 1368103) (lf 6715425574329711493144) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1130493675550572552) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1153052356020912142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3211609) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 9298059816646293913624) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1130512367516958732) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8560172038198548529174) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 1134996726496591896) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 1130534360702631992) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919785) (lf 1153029269094957112) (lf 17248919785) (lf 17248919785))) (node (node (lf 117108525703317) (lf 954870335466537012) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 8265105209906579554348) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 6124958618387998687240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056427) (lf 1153049061915164752) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 1135023667417153620) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7822338321638029361206) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 8781388846397831544844) (lf 6241820701) (lf 6241820701)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 7527028272577902870556) (lf 11342749833) (lf 11342749833)) (node (lf 57729796874311) (lf 1130533258372415502) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1153012775078117412) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 918820090991370268) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405043) (lf 9297969753449839362088) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 1130533262130511942) (lf 5436399631) (lf 5436399631)) (node (lf 9224480056519836713138) (lf 9076843020541638803512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256632912558071889926) (lf 1008906378532118582) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825655849) (lf 7896071250339426730030) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068487) (lf 7674593206973476683784) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636552766) (lf 9076861061328427384936) (lf 25636552766) (lf 25636552766))) (node (node (lf 237593) (lf 7526974227183351070744) (lf 237593) (lf 237593)) (node (lf 16980091061) (lf 9298077853035035983936) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 882782498684698636) (lf 1827031) (lf 1827031)) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 6715398554930970476572) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1130494776001740822) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 8707800041680603316260) (lf 7449976939) (lf 7449976939))) (node (node (lf 663567) (lf 918841537642201128) (lf 663567) (lf 663567)) (node (lf 93091568025198314593337364) (lf 9298077839840896450600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 138005084799064) (lf 6510223433) (lf 6510223433)) (node (lf 1135041812513849524) (lf 1071964470836396100) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 7896026217641687826484) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 8560172030501967134728) (lf 6510288981) (lf 6510288981)) (lf 3514795)) (node (node (lf 29140078370853) (lf 7895981166252251250712) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9298113888429124780108) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1153055654421626892) (lf 1990885) (lf 1990885)) (lf 3547567))) (node (node (node (lf 4899151881) (lf 3539327) (lf 4899151881) (lf 4899151881)) (node (lf 103915460010125) (lf 8264961085922410414108) (lf 103915460010125) (lf 103915460010125)) (node (lf 630859) (lf 1130511269750145062) (lf 630859) (lf 630859)) (node (lf 16980484269) (lf 9002839861568947552294) (lf 16980484269) (lf 16980484269))) (node (node (lf 46731190542357) (lf 1135001672419401772) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 7379517379178834346028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 140754334629998) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 1098987168514900038) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48929945329673) (lf 1135017070347386952) (lf 48929945329673) (lf 48929945329673)) (node (lf 516139) (lf 8265096207105371308084) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 8707908112678497615880) (lf 1810635) (lf 1810635)) (lf 3277079)) (node (node (lf 88859811120685952352403462) (lf 7896017195049270280216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 1130511267736879112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 9002839851673342902292) (lf 7047258181) (lf 7047258181)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p27896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e683c87f0a147036c6f250a1895a1062255c4ab093e163a29dc53b0b1d427e31a83ed06020c6c8438e170f4214a43eb87f3084509be14a826f014a097284ec0572105426e35d839c9073218c41c85d8a133076410650978c761184309865ca12b145c17786e0a127074c02a90118c664042848c3190419423e1f5802f08093f5e0c68fd6a11b1adc39686da8a9700bc2a5508b8d5a399a844c6b70de9421e0e9863503f908e631e8238a10b0fb483f8422a1070fb43188527084542061248098a0ff149437c507d843a18a40ba827b81061db43eb88470ca909b613d826d073941ee7d787eca0f320ac3cf506b82ce064472d8dfb0a5203b483550778b0a12c20d4c27b035240fa2a5c3eb0c12140420245498a92160c2a54fc380ea3f0a83ac4ef0a8d41ce28184049ecb0fcc7b2507180a605140018082a0df0c1c82f506d8e261c3472082ef1cc541ae1f68423028241a682e87eea0cf020c832c82b0ed50cae3228069085d0ca619483910655418e01d902aa0c3184432e403583a200d282fc1d30c5201740fe442987ea10a282ec84f0efd0bfe037842c85f70bfc1c582faa0b7169c82cc5bb0b9d3eb603a8faca0af054c2df8546a0ab047c2d9851ca0a713843724afb95f62db41d88af095f70e9c1d083a315f5414601d8091002a0312827c1d7008a07b2372c5a70b9d1b7e37285df0dbd3dae00e80b91ed541362d584e720971d142e950498b4202cc7f0866904d2411e43687af90a21eba822c6cd0da22f12821c253051d410631081f4a07f027c060503d8d6e1b7281dc6b70c3a1b7281cc389206f16f40dd4dc78166371a81ac3f30c4207d408a812b004e02e420e503387b20c8a818c7d7108d3abe7578dd10e1e373a757c7130e22375a0f1ceaf1e363c443888eac80630744018826303c53abe7578f130e1e3aaa757c7130e1a3aba817c0ef026940b604f80d4a057027c06246fd8e361d3237cc6f90bce1bf27c1cf830b1d408608b9020a0530fcc2d385a90839175e2eb81cd204f072444445d792be071c44c45d58bae15ec2ea47d590fe0e1c3ef87d4a04b21e43e5c85b0f95408e3768f26a04316cc0d7501f87e618847e981170839407637b86f50642151280dc31b0a891cde39b9019839a07240e289baa02f16f42e750158386271a809c09f0185404618281fca01f00642fb500da01a1c3c3868eb8a01b3b143898f38a017039c6e5500987da01842115007857e0e7275ac7050e063ad2802c7991081400e3f588610ec921ce43988751015400665082d318b13ffe3658c589ffb142c435880f90b6203a35ec5f70e3a1af42c74ffb87960f8242cc86b0e2e1d6e3ad88588e47165c3914ff987d6100a7fbc8610fd53fd61828ac29fe707440f14ff180ca024a7f6c71d1fd93fbe1f585ff0896100a7f6c6b90b1d00d61698601006a07927f5c6d90e693fa607781309fcf054c065c5bf0379031e063800d01953d9e1ed8f669fcb16bc20484b28daf1b5c36a85f69fc71bac39d4fe1876219a439447378e6e27140e18a188e6f06fc0e38a88848716d439b41398e361cd439b86b70c2e17da099c133001e04e204dc1d7007e187c176824303e5026604d800b01313f7e03280988eab012c20b475380121d543a9449b8146126c0624fdd9eae20b23c0c85b0f0110c632284308ef7184c20a423983b20c5c11c820c8eaf1d5c3bd4fdb83b218f411a820a9fb3191435b831b0df50b16162839c9e3b16bc25b4eb19e3a3aac75687071d613c767ec8f110e163c727ecc7130e123c527ebc0ef02c93f5622f8fc49fa70fcc0eb804d004d3f46277858e9f9f218c3bb4fcd9882163a7e5c621009a10623f4c82b0fd11e4e43187929f931adc37d446588ca3f1e31d8fc4852f03c41ce4293852e0a4c1ce442b87ea10aa7e2c3f508593f0e1fa8fc29ec716942cc8b22900b3d8c4024fc38c9210b27e0c6470419083e0ec820e9f7f13842e74fbd8b5a1e227ddc3c11ea13ee60948117004d3ede0898123004d3d462d98f509f6b16bc28d4fb387ea10c2429c3f50c9210c2400c8751001212e3f38779909e1de23e2c85310951d863b087c49f631c6c39b4faf90c61f8a7d6c64904193eae42588530fc9205643a88148ebb1d7440247ab90d21eaa7d4c867105d3e9e40a887510c9207641a881c9f4b1d6c40c4fa38b6e3e861db81b0903f1f8c431881e817f16dc05f4f9d8b723e727cfc7e310c6210a7cec3c503613e6e36683ad0e4d3e663e0885b10d53e5e2ed86f69f2b18fc37b4f93825a104c2914f918e7e3e3e7ab88649f130eac7c44f8d872e0a827c5c0bd03611f1e0ed81dd07391d8e3b187c706153e262d286cd0e4d3e1e7ba83e09f0b034c0dd4f8381ea06e23dfc8690f7d3e061fb83f90b1d3dfe2a984ed0a1d3df627685349ef70afc7bb4f79874e0e945494f7784b20eec1ce4f7590ce1f6a7b9c353068e27ea7b8c3bd1edf04740d74f6d838e070c4de4f6b836206b41de81349ed316943934f6782a206e27b2c61d08351e664308798906f21fc1f087dd8ec21f723ddc7610f751d463a888370bb13d8e428887a9ec31d047afc28f1ebb21ec3dbc8510f6d1ece43a87b29eb703bc0134f5989de1472433c86910cd3d5e43a88729eab15cc2654f5390e621d43ec40bf817e1e261e081b08ebf1d7c3c44f51823e06ba7a7c08f0339) (ReplayFast.packedGroup 6 0x434a72ec5ff0ca9396e83c8e4090eb12347f748698b5a06b2430c649085d216e31d842e90a305b485942318c8e4072106c231041920fe0eb9034820f05ec083483d8762412241dc04d203d05c61f98170906b018485f48338e023ad2415c71b1fd520a62d78f9283c316dc7c541d183a207820f2c1d103c9069e0cf81a687ff0fac1ff440187d61002203c3eb080d07fe0e981fe88470fb421141fb83a607ea413c3dd1f091f7e2278f7a8f171f7c3c547d1906a1f42403c83510651ffe41a88068faf20d43ff47598fae1d623b6c7d70ed91fc641587f0813b214404e47fd90a21ff23fac8510fe91e9e42887a68ee721443b947c190b61f023d2c85b0f491dbe434876e8e9f21a43a747f990d21fe23e9c8750fa5002643080088bb320fc2ec4823907a1762410c83b0bb115e641385788fa720842bc47d1905215e23b7c8230af10e1e3e983868e9f1f441c3409d8ede0272004c74f00111d663ac80089c9f16b480b4e4180c2421a195c3f5065538d6222909c85ff0fd417f477b83ae4102018c6070061090e38d8242806b088401a475587e61d5235fc3f30ef5097638e86be83b7076c12e420b83b2082a104c1d9041112161fb848483eb075c0fa41f383ae07ca0f7c1d703dd07c60eb81f0840f0764103441787e6105a20ec3f308391cd638d87348e671c6c39947318e361cc2217c3f5085d0b260ee82c889f70fe427d41ed83ae07b239cc71b0e7137961d98f6888330fcc20c441587e61052699c0711cbd213e322884e847301c411c426f83b609ba431c06d2151141e1f98fca82e3129420c410b804e17a4105405b90c6393c28380611c6a042c0b880651a66390402d8de501220034725c29901a934ce4318e4f0a0e01846998e349c8305c4085818f2195385e0a480269bf708cc04a486390c6396a6ccc18f04923f7a431c1711cba1c4c383870d1c82399473185411fb11df603381d904660a641054171a196396c0858171046e4342218c4631f8905c670b8e5b02e2385c71a90cb0efa37ec21888628efb0174283810b1cb610c4034810b0492366404844319cba0174283810b1f2a118c72584331cb601a41fa81911bf603b47bd87e110c21df47d68fc1060e10c47324fc180ba04fa7d6c52502813666085804100763eb472590bd1b313eb60858e5d00520104725844f20e53e5602e85071cb6042c0348fc51cba19148674f7b806e41ca733c12f003a0302431ce5b02163974389906d1c82218c7334f6b8122010423947e38c3242823b5c3d91ef5141e727810b1cba19343f18e5b08861c4c383870d1c8239947318e67032208dc84a8e3508e6141c84f8211013108de03382370ed51e863eb87a090c709241f383729033086c85847e39cba393c313810b1bf6432c72d84430e0e399473387e30a0e063c8358e168fd71a9c14147e39cba110c31383ed06020c6c70b8529028a41a42114507821609241f3837089ff0c0483f4405a00a1952201c03707da210c420886310c21f8c3f58403080a108c28384ff08fe15e440c85349cc3024400680d49cbf07641908fc09a6708cc0854847a1162102406c5890a99042e72e8d330216087471a90a31cba34cc085821d1c6a089472082110ed639943838e5a841b0764106820b06220a4a3bbc5b71ed51dae0ec9090821734cc72e810b08b6396a3b4c82f0e5b21a4406410b9a661cb471a80550e5a38d482f90cb0ed6396c69985251cba1c1c3868e651cc6399c2a08e17021637ec84a8e4b0bfe00bc83e472da0be432c72d82311f59042e0ba86b71cba00ac0bf876901da1d9c3b6830110c61f5c7ca87e30eee211c730862520e6392c0858e5f0bf61952085c61d211a1cb427e903b0596042a839c3eb0bfe41ca82fd0cb0ed6149472d8d331cba393c1f6862700ae108c3f687eb10c621843f187650e1a398c0bf8dfb1cba1c1c73290951c9617fc01780830ace10123b5d0cb1cb634cc72e87070e1a39947318e670d6e436471a862900aa1dac70b831b1f923e543228e611c9e13146f2806b1fae37ec0bf876d0fae211c32a85fb0d4e397a3b5ce5d0e0e39943868e6321b238d402a81750ed605fc0418dfb005e4254725476b9cba436471a86290eda1dac3eb882b0fe61e7c82f83011f92191472790cd87da433286cc64706323f22865d0cb1cb5435e14c902ca1ab01d442950d387d610120fec1d303f942c60e98629216109be331826ea1a3433c72e50cba19639723b4c05302fe1da40a250c983b243227d6ce5d03b23eb418c90cf8e0e39920bfc02b02fe020a866c5290845432e3898e40904b15e440cc81910b62092864c3171f59431e051858ea18b01bc7d950958d6e187484a50918c8e4242818c6470de914fe818876c828b03b40b681448a7714fc29d484f87ea01cc2a0842e8f9f18ec216c3f500d210b23bfc8750f9e0e1a3b4c77f109e1da2861c6390cba177c37b50c181da05b428180370215428e03690a2a17f0c0c84350bd9096041a85dc6b70ded42e61fa863b08d210b285bc1d91f59148e01e80908a3f147c2be8522820f00cc0768503034a041a20dc3f3083542d62d981aca16700dc28180ed080a05143f0908b90c21df272ed08b1cb942c618181fca1430fcc02390a0a15f0a541ce501183a64042856c65f0cd942ae15580d4a1530a647ed50a786260e72852c28501a9)) (q (ReplayFast.packedGroup 6 0x3d1a106cf4700123614106826b1e7e0c546ed80451ce608541498e92862b00240708d8484d7002c00680091b0a08741118e931ce601146ed826b1e1613147258df484d700246c28315213d08367a3820d1bb600246c2826b1e16218c84fc0d71be9218e0048d85062a3cfc35780e31e410c5603782110012361410e8e9305320c46324820a84d708440048d8519ee12f479084c51bea1abc79f821d044a088c7498ec31ce601b414c820704160c4418a85db03e607c4174826b073908360048d85041a39cc10a8e9304463cfc0048d850527218c06d8df484ff13146fa420d842200246c282931d860834749821d04fd0a4e10880091b0a089413fcf3f04ee1df2106c21119ee082613f827703e2413c2ed85dd05c6083414980150412076c18a839c84ff0ba413f409780ce025a7a5c03705a60792730c05d060607f26ccc61f03e521462bd85469097176c7e247d5829a03da3cac065031e025a3bec61503e11dd684f8f348eaf160c2e744a78a06434a13fc27f03d911c631081f288cb1f5439e4401808211b404a429d8c4207c213ac27703e10926032818f0121041e34d8f4a81db00fc0f6400980123c843588f4a815b01a42348094806b01a485c40098012037c6fa400980c6002410880ad1dda42cc79f80352162376a056c0090422018c056843304923b0c13a8e93053a02440c8818f1c1e3cd471784010fda03b43f38779020e376c01a8f3f08d23c2c31a909081db092476180630012084414e80910322383c79a8503006e02b421987df21a63cfc30680ed1ce510061248ec300c60024108829d0122063c7178f350322383c05684331f5e3f3c20081071bb50a7613a8e93015a0024031800d007e39cc10b8f3f08d211c47858f21097a035414e8f4684eb092476180ad08660024108806310c61df414c8f3f0c92081c2ff8f0b06020c5c7178e6100be0fac0c88e0f1e6a14a44284249801208440318cf7049239cc01f80ed1e7e086c749877d0532176c10381f103e60afc13a826b080f0f6c1ce40ed8012084401f80ad08e2185479081f104ee4292056c0090422018c04a8029007e00f401d8e731c1e376c30680ad01da3b0c124c22104263cfc4318e9281db366479a8e2f0a06041c42590d2815b018c8668f3f1e6a112421b8f2108ca3c2a004c4a700c63cd48518e0f21523cfc4318e9321663bb401b85032142003401f803b1ce6376c30682490132059c0048ec305a607943ca8779034a0432004c60d0a0600dc1f581d31b3238bc076805d020e1dd43ab877900121e5c3f38ff3015a101a124c063086611a486982491e154286031809508664282859c04108de0252854cf3500c600d46ed90a91dda42c6020809508da039479050a9a146383c858844f0a06397a851c063007a02540488433032242847618eed08de1c4c79f50a180c6428c8508f3f10c60934749809508d211c47858f352152027c70d87e10802383c0c58e2f0a9214a4859832f06520c0c5634401806e140c20090d3090e183483182771ce542868508f34a163188c314877d1d25428601a90a12153429479050a1a1423c2c0318467219d4286851862721523fdc8488e2f031e4282851c0630122129e12690b11e7d092670d87e0806b00ec04f84a71e4242f48518233049208fc7498e730c5200d4776844b219500d601a84551e6943663878f48806b18043148ec300c6195442188410f26386c01a8f0b1c1e118c7bd900ca14742f404f803b00c6025421990d91ce618048518eed07e6118c79a8f0b0c4e19544208ff71c3642447498e2f03b20a6484a8206a147436473980630076025421990bd094e3c8485190cb1d26188c3be50d980c600ec04a8433217a129c790809f04ee03140f885db08161df477690a31d2542f604f803b00c6084485e80911ce609dc82780c50182434608e83bd217f16dc0d744a7813e00ec03190bf0422024485e8e7304ee413c06280c1023a0ef425381aea17b018c10b90bca17f018c01d90bf219f42c404a50cd889e3cd2865c0390c0219544218faf0f263fe47f9848704be418a85fc09f00c600ec233846d1e163bb479a90a91c3642f686b8e92a153018c3f087df2152383c04887132167064476150b184923b0c3898f34a153092485050a38c52428c0488e5d108621047d787991e6a1f7c707819103163b0c40c8e2ea14b03946ed50a38076398c6ed50a18e263b0a84fc70d1e914276314821d03f512ee02a821d02fd12d625a857f0975386e31a80610f3242940fd4e199c3214a470d509582b6009a731ce6310e904fe076816b027d424602f90cca11b0e74139c2730cc7198c72b43878f5e0e1a843c2bf05e941f6323820aa0f7145c17b472f8e5e1b7a839c5170839395e05081da9c2b395c70a506d8df23682835c5b71fd53fbe2458feea0d30c4c0b2481980ba206282fc03b012141263208fb2a083169c28d50358b5212c243ac03310e9407e30490d2a03b184c20c50058c7219726fdc0671bf53fae1db81ae9fbf0f5c0da4e1b8a5e39b270cce190a4e386a7ecc2c101ed08ee11d806701293f2e16180f69f8316dc0d64fada0f6108a7cac51b0b1212ca7c9c5850b9d395e294852b1cad3e2e0d685b7082d3e162de81b69ef7145c7b24f6980d210aa75ac06910b5399624180a89cc73e7c72e4e5f9cba17fc01b88431f5e) (ReplayFast.packedGroup 6 0x16e488b51518b7245428b4c3472215459e2dc83c50e6a1a9c39c51658c3e07d28aac5b922a9458e08f90b4a2770ef489d4fe18b2a43247f051618b5a17428afc11f0a3545760ab819aa19f1cfc7768347219d456e375910ca2b3205c4338f20a2af16b47b85155823a45428a9c6d10b3621ca8a8c3c5035d0a3e344828ea29f0f847a9873e97ab1b343688bd4a26f16ac89b4f5f8d123d7c3a1514d815606aa8a5c2531079452636982dea28f13dc07b5145807a02528a1c7b30f5145061dc8fb0a27f0ed41b283e8a27b01b41035105a20a21aa89dc11d035544e630d81f09c1f0a3c3dd84ca8f170ebc70786d30f1621c488c51378e923ec289ac8591bc944ce38b8eed0e7d44c60388206a25f186c0f7428983f20a227cccf9905b944b6272912b8e961752894c5a71c35449e1c182dca24b0edc07c81aaa2471ec43af81a6a243164c2af85c6a23f187c30d8738a23b13442ea511b81f2143a88cc6690b421caa88bc3c51f6144562d08fe0893719dc24d8feca2270f147a8510b8746442c3ed83e106fe0df413482df0f821eb2885c7ab0f7e442a888c37d05bd443e2a986cb0e2d443627685530a69442e134838305bd4426373832ca20f0f843ec8f5721bd4416407850e840b0814819467b8dbe3cea339c67b0ce617da881c6eb22030f3439f50ff86863fea6fbc6891bed43f640e8534a1f713742e350f98dda1c5a439c4ed0aa61bac28788730e7d438e1e190e2a1ef11fc3b750f583ce0bd2879c585096d0b8607c82e09027186420d47618ec2204a101c203064543c61d38f870e4d34ae2ce87171a561c9a67bc8371c95124e67b8492a04b1bc418590250e7d43be2d68fbd035e010c05b810f004d43761d690dca1c716ac87150ed8c3a1062875c6b10b9d43a616190e789e603da872c78b1025217e3ee885ea1c71d1486550e19f0e42c286fc6eb0e7d437616f87c121b721ac39350d983ce0bda86bc4ef0a89433e3688716861307e418450cd9f2612da865c67f1f61432643790bd900e171a85cc6ed1e16392a391ce4b0d9621dc4338722a1670d043768e4b0d96159c78550b18b3a3e6a857c5bd1ecd0a2e3db828a88cb1bc415c8464a03f1914214500388fe3d227f6cfed0dc13f4e34487409f231bac7c84f5b90ce3e6a7a4c741100a132a7a3c6ed0d960f4439f8f8f1bc93cfe2ce86cb0e4d3cd623f84969e431b2c6f2412b825606ba785c7171ddb1d6c43c4ec39f1e392a3e8c7d110f93ad634487429d271bc439f4e738dda04f41854e4b87a238be376873e9c3b0ae43bf4e1b8b761742707c3a90b3602d46fac105034d36162d0880987a21bb47c88f9a8f771eec4044d2b8eb621aa40ec81d10f934a6322842c99ef1f5c4374cf58c3e07ba561c04903d9214e30a81ee907f16b40d8483b80e610aa3bac3d506be0fa235dc6bb0eea018402f8d288eeb1aec69e805d1a551aee029805500ae3872201c055088a18d4041900308450c5630a803f03e10b262348eb4852701ac7ad427f8a12407a083c04503e1000608380008013188400442458092091213dc5bf037509ae35d82c8845f012430f82f303e50836023841684131884026841c8353076c1ce417f805e020a0a0c5ed0bba1b82075c22f2191013e11e82ed03e50026026841a80030c541498f3f00123614000845b1e6900060048d85000201446fa80551d26013c86b40019c960a4c79f80eb1ce618040008f470c4a0834004827b1b0903ae10680091b0a06a470780eb1bea01440a0817f1e69050607582091be903ae0d48e0f008a075c000826b1e160fd41498f3f041a00246c2809f00de009c07584030eea020c3b28799211609fc292815d028238ba3bac0091b0a014c02a8e2f1d2605744294403801205dc6c241a984d63c2c20181a91be909fe03780091b0a03547d982850c9209fa0d4c04507ea075c037809f004e03c467b80d507ba06a485744038012036c6c2420980123614028804505263cfc7a387650f3208247498271850e4272014c83f018100061358f0b001236140178eed005a39cc31084031e4200041498f3f1e8e13046fa809f00de0354142802910821e6484e8774805300246c2802b1c1e00bc776802d1ce609ac785862108063c847a384c11bea027c0378fd301e203541ee82931e7e00a4312820d19ee19542fe8f490a2e0bcc36f81f5078609c41ce440388be05c2135c0091b0a015c7a382931e7e18941068cf504d600a402380431dda383c2ff86551cbe2114281906508061db60b4808284ff4274749426b9e8e09ac13f420985263cfc67b8277045a07c4104861f21b23b0a135cf4705263cfc31280091b0a027c1358f210eda2b0c016802f005639cc7768e0f094a404c41d8f3500d642447174ac38eda027c79a80091b0a015c7a382931e7e189410681832122020c717876500d6035470d877585323a4a3b6c26b1e4200246c28057041a1fcc3b687751586020a3bac2931e7e00246c2802d005e00ac7398eed1c1e1884252841d0a2e1dd27f9c60d1ff23fcc243825f205542a6309846b02e13dee0258f7a82e3011c0b850a58ffa15e2122c2450c2a428e17581f28c170b5430550a180e63f1a6edc68903f5182e30581e4862b0c546ed509f857e0c9a149c6af0525392e0048d851587060c79a486386062b0a149c0091b0a039c790426b897a))) (q (q (ReplayFast.packedGroup 6 0x4a063758d889ccb15c429a472584b602e4732426184c21c927dac4091f6908160af8204a4ff3cd45de527d85ea49940f8527b8de21d0a819c29f206549e627785af0812146284ac15f2129484615f92109fa316bc7e8527780160352926d24d062949d600691d4a4e70f5c7d552718ace2f9a937c6c30ea145de2db83bd22ed49b635b8f970db549ae1b382b4903b207429841e9877a049c0f451e58fae0ef42db90d103c21ddc8f2868c820f499408382f4a4d345fc58652678dda34aa932c2f50c3e0be2707c3d3019e1a2426a847f1c1d411e823872a84070f6c1014407857e101a0edc1db0739198e331839ca4c716d433e8738a4c31ecc147525f84a60f3c3bf525d9eae3f4e1e98fd2a4b702bc92cc25304c9495e129828f87a6033c14752558e8e0fa2929c3d7037549462d784b084d30ec488c904704d148b62df81630379350e32286f69a7748b41934d2d9a7634b41108d42a49f162c2c0851aa49b0bbc8a8524b89aa400a13ec5b91f3a09f439c415582aa08128fad1f5159e0d5450c524981fe45aa923c3d707d1491619f8355141902a62c280b70151490e2c0868ca4831bac5d4523f8872358a91ec2bf064548ee0dc806b037548e61dd8127017606aa91bc09120be00f40d5523590ca3d5c7495233a05a06d2918c5bf1f55486636d82f69a8f48646a3522f994a33bc1108c7aa45b191c036820aa45718e437b522980c640b2913c3d321bd4896160839c8e7b0f4c344873d10f61edc90b522380ca0592910c34114310c363e5830ca43f003c0b2507d80ce41f290ec0672131080e0af82029efb15547be52178d12485a90dc7d91eae3f4a90ccd39042e360a90bc0cf052104360868bac9b770e9c3934db39b761ac46d94e2f879a38ba90ac153032d484e09282fa83d307a417a521184023eb2121c67d0485043657381f916a90426031806b0329000e086800302113dbe1dd83dd22763dbc05b80bb0af616044139203004d43ce2bd90f29c2f053c70b520f80c60252906c14921cd482e2238eaca413135c21084c8a40f06740cb8065012941562779054a40b0204329822aa4070b047bb51ed81a647b2695c6cb0ace34aa8bbc12722ed480689d8fab8376027c8ea466d9f5619b28ffc115024e009a8fec353067a28328fdc351067a2b228fcc6a7096d47de20484b4a3eb0d441a989cea3e7142472f51f1a32606e28f7c48323a947b606880269f0706e47c18164a3d723e447e85f6a3d31f5c5e14f358b4219a4059911510da1ff479a51e7814e027c259412b8b6e0ef409581e1035e209c3bb91e5822a009a0edc4810906076a8f1c25b05414786023847ca3bb06bc8ee81b0a3bf01143be51dd808603128edc1b1035e010c81551d9a01e17dc01080d4a3af0fcc1fa8472a3ab06e40dd806b01a9474e023841ca3a300740b251cf80ce081a8e3c40909610b8e171839ca35716cc8e34f3589aa3cd2134c66904d109d602282748faf0ef40954269816609a224bc269092e1f5c3d8468d877a06ba345c68b0d1a17da014c04d00510c3e21c830e9cc318d4730519f8c5246aa8cec055233d45e6222919c9cc7112c7314777801a1dda86cc61d22f141a6277915e89770eec86c44a788b612ea138c05504e1068601b84a681e703cc834409d83420272749c3d11d2507be30f81ee8a9711442a5427f806e09fa88cc3b1223104ae2d9812aa3830f5c81b500da01a1c0438487071d6d45b61db8f5085cf0b9c8e050738c3a41ca14ec04d053944de1dc9136862b16e48b64247848e0c52430c07510c11dee026877aa39b0f5c8c05127a24e09928e5c5bd0ba147260d891950189471e0d781b1013e3ee28e2c2012065470e2d484e50b9945e620a85b722f143be1e090ee9847308c2c74fad82a20f6c191452d874e3cfa254c52d0edd127624e84a90b1d0c3e01785ff0c4e0c3c04187670eca3ebc7fb90d30aa6469a187c627005e17fc2b3855d1f5a434a186c30f06fa0c321bdc37b0af1460e27691830a654706078826aa13b015484e5073809641ca3e7c46f0f9d41e603280ef03160592730d09120f239828dfc2cb0dbd46f60058fc4880b10140fd500f8036403a833cf4b02fa419c3cb4f4b8c1a3d2a8ddc5ff1ff1128e22f84a30a0d0a060228280a373013489c51b782b2065a140c61b050207c28dac463012944e613c9138809f187c02751b3807602528d8c03b018546be0388317040d46b602781f305d614728d5c5fb043a1952188c075062113fe3cc8ff71c8213fc211440382ea14a420151a18c32010423691a0a35305f416989faa2cb01248b251a780ae108a8d2c5471f65468e18c86f6a343128c20c519d80ae087c8ce519f843246760c38082a3370c1455a51998dda07f2415c5b1077e20aa0f7c2ed03dd19c633886790bed465e2d980a7013e163c1c781b0a32b3e740219150a32705740b08026a32313bc28d516585e64592337c6770cde17da8bfc253019e45fa8c7c3db0b7e058c0dc518d8bce176c370518b88fa11d431d8fb2a3130f6c0a881b4a30f16fc0a981b6a30b1bac2108531230713243ae881aa30316fc0a981b8a2ff0f4c8bec6891ec145ee1ed815f036945e630e8f7b083645de05e81b2a2eb071445951739dae35bc21d8ef4a2e311342258d82a2df3b6c6b084591dd545b61e28734a2d713b42aa850ea22f) (ReplayFast.packedGroup 6 0x4dae3848ce2a6d332f4656843b180d17f62ff85fd19654d461dc9350826304c489f8136a6cf0edc0d5536585d6413a202c62908094d8e2de83d703714d86017860521a54a8617692a09cc3084c730535fa6be4d846b545058a0a2aea9b0ced308a23c0a9afd35f1afa10ec771535f886e11146b0535d86021e64720535b80c6024a8efc2770539402613b91de8c6b18d48044d3f842634fa9acc49104c62bd29abd32f23654d562d78518847700f411d535380ce082a167c3d7059d4d463a48734a69f169c7ac534d85724ac29a5c8591b754d261dc874704854d1e19883e0a68b077c02d53438c7610a29a0c3a1267f0d1c8835105a1621b4c882427d878609f28afc5b322bd0c3e02b830ea2f300b48bc414b86c2052a99ec3b7248d4836089920c858f169c8e5425d858e09727f9c0391fe5449e1d4912688cb0f4423250cf879a433a921c2eb24860b8a99dc3d116614ce66ae844b1aed4cde17b8f7b05e94cd61d887268217076408547d582221f52999c61d08394cc607380df1a4137be6b980db1bdd4cbe00a800b01814cb632485f6a6572f142a78bc89c7312b471c4d339a66150a6a4cd490872352a994ce9d08763a92993d311262735749898d76a64b0efc39c532387220e2417b5321803a003c062488d839a223298fc5b90e714c760fc8daaa637114c76a531987f217cc2f486f70a854c5e8ff81aea62b0fe42f985e90dee1532988d3111dba10ec77e531388723592988c44708a63b32987c5950b262ee2986c61b0d091f5627b87d4a61716e47ce809f23914c26308861505ed4c1e0e481c513614c16309841aa6070bbc9314559a60628542ac8bc0a60715842a78a16952b16642ca859315294c063768a7c930b16542c98984a5ff0ef4093804703554bf62db84b0a3a70d9c0928f4e8fab0b043ea4a9b8b2e16642ca8a9a825b049409680909d1707340e28a809cf707340e28a3a9cd3165c2cc85931541390e7798f11088e35b271cc61923a538ce2b58e329c6f01a401f80949c67155c2af8a2885d300fc90742e385d20b8a6a0c1c514ed27264e4833d139534de0c581b89a5b34dc7198d41042e088c6964e339a6e089410d8d2c9a8334bc10e8e329a6f34dc6a08213043e34b26a0ce7b042a354269bce431c72086469b4d359cd234d410b82231a8134d669a821d1c6d39a67348d77042a3a2a97dc54103714be62ab855f17814bde160811101ed4bd60a98544a5e701ac036923ca5e3165c2ca8bbea5df179c2ed86daa5db07e473c52e98ad64ba2184c3cf06114bae2cb85950b262f7a974c55f1429474600a91d0911b072444652e7802e002c09b5107879a441a972c5f30bc21b82732ce651f3544be14e912f209e12d2951c6cd25454b8e15c872aa5c3413c56181aaa593187c36e4fc98d6e1b742ed8fc8a56b4b2495a8b86a5931b3496450698b6641a2833c02f20cd4a9e9538ac9157a0cc456752df8176046c0d54d1da5be35d40728d1ca5bf039c0708dcca5bb232c0e1895ea5b7233c0e18962a5b300ec8095277801a49da96bc18f03714b5601f8090a5a729d40e18b6aa5a32a9c0e18bcaa58b0cdc7634663819e198a930d2610f5137d61d58df4a587454408792c32311486e0ef8ace9beb167c6fa4f7590ee13b43b74201a4360f820f0d18903c208023acc5b702364b120a5c14b0eb13d7641b8e9283c307740f04eed874e0cc48588f751ff507861c582c303c247b238cceed0e310a367ae828ca3e3055c031819a859f16fc8f842cd833e0b3416781a6a59f02fc5bc527b87a249ea959c0fd25654b361e987b3242d4b2e2df9074a51b33d4897904f0ef62b0c94652c98d962dfa399ccf5225e1cca963c29923114b1605e81aca58746548f652c182a2065a394c3a70e514afe27a858e8d7b191435e52bd8dd63cf28f7c58523dd1cae12983a90e9d198e34484ca85cf0eb439542a7a22e0c541e2871b07ae491c7ce915106ba0b9c15382ad0cc54aee1ea835d07d1080610083611f594ae637785530e2d4ade00e801701a94ad63688bea9c3b0f3c70e522da56a48b45b552b5868e0cdc5c844f985720b7212ec4f904b9051e8c086f882871b4c2ce810121b900160a3800502854ace0808a9e899711fc26a84caa56304f408152af8d0e0a82363c6c70d9e1762956c1050da20b7a92dc63b0bed48b619e8b60870f0f6c91642cf85a60b3c1c38264859b0ea416650258d6e463437b4e6784a6383a69dc0431ccd1d6616191c4859b1e0c3c3877f0f5e0e0c166826482070f4481240fb81f6040c3ac4291a312054469d8fac851b0a441bf828c9f233e447c451f789c647da8a4c1df24b50c2e082914882db0ae443b88790f7e1f2c3ad82df061605b438b52ab8bb61b72238c04d08e14aa603180d4a54f4a9c5b0834317214a9e199833916d54a96007801701214a8e2d290dca54301146cc529f88ce151294ec01f0022030a94dc3f907e6146294cc04500860bd294bc3bf249a0fa2920c6ed2481487e94a921f018948461b39210a4fb3fa493e5295802a002c06252938df23b22948c02100260302947c3bf0db216c439c4dfb807637ea945c3dd25154a362d784b90b121482942d18905323eb2910d22125094a261de9288a51748dc069806503694a2608e810722754a1e1548370a44347f49105285a3fa2e42941c0710541)) (q (ReplayFast.packedGroup 6 0x10e45ff51659092141a410c821072a018c2c3907f80ca06f2410c03f086600a404a465188aa10f465e4007886600a43288e37000d194683f863308661944656850710422126014858d0b0246e48ef84b6904319443198c6a8ca341fc22d8cab0ca21c049bb870580a6337a328c58707ea075c2c0871f0b1a1884251c6bd19c5013e38487011926014c65940078c66301c3288633180e3184027907f17fe4dcc2c383f503ae160438f858d0c421af4607822d17f610cc3118633180e459442487990ca6001c8cc404f83ae41fc5ff8621045a2fec0e993730c82302c2c383f50b021c7c2c686bd181e188c219804d0c66301c3828c030946459460487c50cbe208435a8c0d009e1c245fe5165a6e619046058507090e00a414e825f094642b4604507fa0fe114c219844f180a00a471b50858e1e325a83fc0290c66421460384331c6d18ce0eb86150c6513fe27f9071a0e23282818c02f1fdd08b638f871d07ea4cb2014c22d005108f638e9030805308f40144c8f990a0fd438f858d0b0e16040eb8707191e1af430f870d1919350e38e8d42a0df014c6064c6198061c1622a8c048d7732cc3868caa80a71c7438d805284831d947fb907f0c6905d638e871b198a1c04661805385da4b22014c241005205d4029871f0e3a075c35d8c6107ea17dc30f8ceb0e0a150437a47058e0a33b2630c24100521aec9b98c87047e084465e936920de1c7437a86f70a4a0c0465146bb98c200a412080530bd2176c83786450c7e1aec6748cbd008a09dc0fa9165098a30f28b2c277008a0e3c2c081d700d6027c98b903ea0df00a4120817518b7316c6764e5b8dd63422651ce5b0c693186014823f0482301a319c71f0e3a0fd492d4517890e0bce0228277205500a601481750e3a1c6c389870f19be187c36d92c905e6493a015c71f0b1a161c2c08cb5194e0fd435e402982ea00a4319802b09ff1c4c0bec70f19bd00ae015851718c100ae0158713190900ae0be844700ae4dcc31182110e261c246288ce30056020c27f876498c3188462fc71d0e361b6a0bec18702fa31423b6c4bd19f518ce0ba823f08071c4c60240298c420fcc11f81750e3e16342c3858103ae00a460086bd0e12303a014c029080632fc3538cc6880700a40ba862107e61c7c2c685870b02075c35e81fb0d4e4dea0fdc709000100a60ba80290b0e18840eb83f30b021c7c2c686bd0e124db4671402982ea4dcc0298c810e12331431f8cc103f62104422879920ca09c461c806b1976129c0708c4d183e09dc04f802883f7467c0f3c45b197505d6029823f17fa31f40ba8c9303f632549b98641193e18ec64d8073009a0fcc0eb8403108221143cc906504e230d464c84a7189603bc013809f03cd100e9b9863b1936317c31941fb83f6090464d41fb82ea324c9b98623047e2ff463e805500a608442238403192e18cc420879903f612fc1428c3500d640b40718c1a8c67467c64e86a71949100e2238403233e1aa464e440380aa21043cc81fb050a1a7464f84c5186a01ac81681e781c2306a0bac175192a090464d823f17fa08441878c9882eb1c7c38e81d707ea05d464d861524b505d663e8053047e2ff40ba8ca30c6608442298e5d00aa2114832817f030632620bac71d0a82191437a4053847e0844120805317fa31f464d8c6100aa18a43b68ca320de079c6498e5d108a41940bf81751931079e11f8bfd0482326c108871d0e3641c4650840303ce4b22838c70d1931100e2c381d707e6160438f858d0c421af464a9165189600ac2018c98a0df114c2238c93192a19149b9476d847e014c5fe8c7d00aa31841208c9b042241bc3cf9065055e317c3808ca122ca312c015876c98bf116c64c417389223fe2029c05302e6317a635c6b119dd317e1208c5b8e16336235dc0e1184905ce384805384820e641ca8323047e084438e86bb00a6350c607405387ea1c7c2c685870b02075c62d8c8718be323c02981730c8a1af49b9861f18fe32340bf8c8526e21d9a62dc05520e219146768c6b103205cc3cf906518b6116c671417f88a605fa838c05507ea1c7c38e81d726e617dc30f907126fe1bfc38e85870b161bdc2a35071a0e231946568ceb02e600bc041876719b24dc67d7854aa0e341c4656908588a23362838c45b08a632aa35dc24107320e54191823f042242149b993830d751e762238453194d1aee35d871d0f3a1bdc607479da0e21e749b850718e3a1bdc635479d860605cc3ce8835103232f23cec71d0f3a1e7c82e906520e2020c292802f0dfe32d29b8c71d26f1421611f86bb04820e641ca83230422188c9c48c8717f6317c6408c8f088e4dc43b28ff721094dc60b9844701c2020c60c802b04ee31248b29370a71308fc35d824104224e2431f8ced181e31ac6628447103205cc3cf906518b70384041870f185e00ac681827722ca316a9c4c24107320e54191864b0b0e162c9c0538799b2111c6025385996e10ec608493b8dd624ea9c1d383180a32ec21d8caaa7074e0c5ff8445194d4e0e21b8451180148ae38e922aa703151437c537f8e1e340a9beccd50e12325a9bdcca50e1234229b5d36d26d632629bcc6f7191d1bf62e786fca6ef1c243838c98a6eb176c37a53738e3e1c740eb83f30c4217da301c6030a02122c1ff53718e1e32329b7c70f19e54db638987071945) (ReplayFast.packedGroup 6 0x1ba60e9860507da00cc3f08ff70ea21ba431a476d85d207fc667864319a2197c0b986050c2a001c01480130efa097c13a869798421244336c66d0065190e17481ff0d2e335a174c2e90d320ba434d864305d200dc0ff91df083e00a438f829b19de12fc3b682f3183208741408bee8edb00a41cd83951866304c10d8277186a413c92180c68c870ba434d8cef0e3e0ba414d8173097e21d47d788430ed90a6e14d86430d1d1db60b985ff0c4e07fc20f800700523114140932c8bfb477c0f942e983fe477c25e82e903e633c2174c4bd02e600dc003860509160ba4605802f1ff21f847fb85fd0d5a33fa2fecc0b19d2189c112821d234e327c64586eb234633f2174c4bd0b1a161c2c0858b05d217f425f8fcc8bfb17f467442e980521c7c38e81d70c2a091c25f8c41054a476432b82e88bfb19340ff841f00520a02122c277048a07b47b880c683e71c7c38d861b03e50a0601f806308e6025213cc68f196100de01b817383fe32a465b869b097a32c201bc1ff23be001c014871f0e3a075c13c80370c2a05cc2458ad111be1db20b9c0370c2a05cc07c81ff000e00a40eb8281249e317a140c0f90e3e1c742c0858b0a42334c562850911c21db201bc27902e600dc07c81ff23be001c01485810b160a0430f85210bfa189c3bc91f319a51de67f78f9f0fcd17f66668ceb0916142456c428184f218140b9803703fe001c38e871b0bfa189c32a8e5f108613f42848faf1fde0a022fec2790c0a05cc01b81ff23be107c0038029199a33bc2458ad11ff211dc3f2803f0f8a07c412f90ad0d3633a213cc17303fe001c38e871b04f2333c30d830f199a189c72f84fd0a120a0636d8cd284f3079c0b980f9249e07fc20f8007005209e4326847315a6140c2848cde84f305cc07c924f03fe477c20f8007005209e42fe850915a62384239877900521c7c38e81d70502186c612876d8cae17da13cc029091a2b642848cf30eda1a4467541f384f21a120b9c0290b02162c0f9822f0a3205ca3f3c6271cb917f60148cf3050230aa122c27720a105ce01481f3045e07fc8ef841f000e1c6c1228cd30bfa1f9c610817308ee2aaa0b9c029045e334c38d830f02e6333a3f3c02903fe0a043f38cce958b1c6c555cad30d962b5a3f3c1ff23be107c00380290e3609d413b861508ee2b5c5688669155517f612281f3009207fc8ef80290bfa308413b81ed20a2047406345fd848a07fc8ef81f30bfa333c014822f19a61c6c0b9c49115be1b2c56c4033806605ca2fec029045e334c30d90a3192e0c3c3878ccc861f1a7c66b424583e60914245848d0bfa0c3a3bcc615005209d461345fd809200a430a8275005244e4613430f891a122c014822f061e17f4014822f050232749b78ce68bfb306c615870f18490c3e014822f03fe107c003871b21460bac30d8cf3061e4dda122c1ff23be00a41228ad8861f4a9423b424583e600a40ff91df0e362b7c2ce88df000e2b4420f871f0e3a161c1ca83990b16075c2398615048a17dc31e8639064a150c56286cb15b60f4443941f383fe477c0148c4f061e493c0f98ad900521c6c56f80531ffd0c3e014848b091a31541408c1483e707fc8ef8c4f061e1c7438d86db03fe313c20f800700521c7c38e838f0e360e640eb8c5905f24ddc0f98013007e17dc23b84bd0c6e315a187c029071e160438d83990b16186c30f926518aa3164290848b15b22b7c3698ab883ff079c2fe86bb26e2162c2c085190bfa07fc357841f000e00a418787790fce2b4c23c803f27121c343138c590fbe1f847fb9091049231a23f3c5010a0630349c48c588ef34e3c2fe46098e1a4e2a2fec1ff26e21abc20f80070052161c2c0858b195a079c28c8ceb0a022b4c23c86090bfa1de42a28c650a522b822fecc9b19d60e3c1cc8c5305f20b5c55d41ff8d5e1f9c6569371083e17f423c80070b021c6c2c581e70a3233ac5ea87110a021c0c5b88c9b19da0bac0ff47e78bfa4dc420f871d0b0e162c386870703ce3034681821d046232322fec1e726e21abc2c0858b0a3217f46568ceb0c121c4464d477980ca00a40c592d48c131404304841f000e161c38d858b2712314c0d087e70ef24e1c2a28c650a5243043668be8a70f00fc01482488bfb4dc42c585810a3200fc00380290c4e17f49c38cb3271a42446348249271f4e1c9c59370a71b001c3f68faf034231649c4938b8e2632829c4c02925494e1e3869370a7071c3c64c537f89861f4a9bcc8010cc52086014858d0b0e16042c586a91041468e38e8647234507fe6568c5304fe1f843cc8ff726f2188c323863f190e33a403086350a4a07fc37c53798e3a1bd437b8525063218d4643532da65a19520ffc3010d1207fa9bbcad715a61b4c55b52a5807e0bac0c88135a54a04d29b8c6b119c9208666d82751041079e30f81e68e0b1c04382532d9822087464850a38092428a964c70103ce337a92dd26f0fc1424e10c90929043124461141e780521c7438d822f249e1b6a003c433000e20840f385072705079e0f3802924b60a7413b86a0a4b7079c8ef80290b1a160435490090971477e014858d0b0212cc14084b08d4300a42c6858123be0a7425986a10971477e2c685810d021abc25b41e783ce20840039199980e32f4222938683cf001c41081e71802110c60241e7888e079a3cec79d1802)))) (q (q (q (ReplayFast.packedGroup 6 0x38c61e82f3184900de01b8033005613448ef800700521c7c2fd804f18fe08748cf805510820a143cc8051091e307413a82f30bb630dc138827880a300bc319803300ee00ac26891df000e00a423e8ad0809f00ac01b802f0066001c8188faf1086467c647403781d600ac01b8caf091a309c01984d123be03741798c3e806f00cc03b802f0c6600ac268847d005e18cc019802b09a2477c003802915a207cc673821d1f863222017c02b09a2477c01b802f03e632fa017c037194e00bc65e85ff00561344019807708ee0fac8ef800700521c7c38d848b20622f3c4b48ad10fc2089410e8c951902014c14d8cc31982197c312926e805f00cc01b8ca7005e00ac003804f197e18142458ff90fca1f1403a825f00a101d601b8ca70056013c65f848b006600bc00386051ff21f843cc861507d600a438f871d03ae214c3be80130bee18e431e8075198a3204661909305da3252027c0370c661a7c6634033809e00dc3198c01048e097c6538615005613448ef8007005207cc13a8cbf183e181424580330fca1f14028d0ad0d323302027c02b006e013c600805101ca307a028c03f005613448ef80290b020912027c04f01360142075c02b09a217f204dc3f5005613448ef871d03ae079c04d870d0e0e33cc68181ef0c8a19ca04dc3f50e3e16342c3858103ae336c66f861b0e02128a028c04f005613448ef81f319cd013e1fa802b09a2477c38f871d0b02162c0eb804f00a232b4674848b0c8217dc30f8ceb19b214642808cd909a2161c2c085cf0b8a2f72028c051005613448ef80df01ca31041798c2880a3075c38e871f07ea19042fb861f00a21a6c67240518e1a1a6c683404f805600a432f804f180e2ffc2fd8625091601445f78e6310ea1f843f287c50cd613045f8809b17f60a64188409b97fe0fac0e9821b0ea22ff4361906e80a300ac26891df05e613045f8404f80a2013c30f86bb00561344027861f00a21a1c33285870b021c6c359809b0c120f9c2e7874c8137162c2c085190056122c1f586250bf6197c26891df000e1c6c66f809b07fe260492d8bde8137142462893892705013e028803f005207c413b803703ae013c01f802903e2097c2c383f503ae160438f858d0d7a17ec015848b215a21343f48875185e1c1c9644051807e00ac32f8007005232b4302848b00a207c413a825f0cda3092028c61f19d600ac656848b0c0a0fac32f84d123be001c2c0858b19b21464280860313021f8402887510c5e18ac3888c8719da08dc64d40518a021c6c3618bde805700ac0b9803700a232f43558cc680eb188c31b86390c7a33046628c810cbe1ad40e9875080a300ac3198c6b02e500ae015817300a2014c34e8cfb0e1a337202ac21d00aa1012028c02b02e61a7466e8713193d00ae0b9807501d6026c312828102ea07fc7d7827f050217ec01b800703ae0bac1128655108221143cc906500a232cc30f822d0056424c63f40518bf6001c01780332376014466f861f10410146003802f2376121c11281870fbe46740bf805105d230ac1798c4285d300a40eb861f045e0ba2175c0291926326465087df045e312a13fc173050203ac03a809b02ea07fc7d7870f1926152c64c41ff8c4a17ec00381d7108619548cf822518fa08b430f907082eb100c5fe407581d6026c14085fb000e00a40ff884310823ebc3cc805300ea05d45ff8c0d006609fc5f782eb17e505d60298faf050217ec003802902ea09c463f8c8d006609fc60c8c4905d709dc9b2417585021a1c7d782eb0c4a197c2fd8007061e074c10e805503fa0c040ba430f98fe30cc019806f205a3062175c5fb000e0e6c1ca82850542427463f8033005e306428b91ba82eb3ebc14085fb000e05d40298d43196a340c1f593610d8a20e20ffc0530502001c0ba81ff0e1a338c8d18c85233e30120ffcc0d1a06467c8d18c8c82eb1c1c38240eb81360a042fd8037000e329c60080eb03fe3ebc421919f1902468c0ba41ff800e00a40198c1f04ee4a848278cc305d609fc62640eb805e18942fd8007192a089472e8843108a3ebc83280332376307c24382f3187201440c0817e813700dc0758cbb01361c4c64a409b806e026c3868cc281d700a40ff40758052161c2c58649216e01d4075831923490ba61168c48850300dc14086a9197d0a0631982810d52339a140c6a919b61c340f38cf283ff119c71b404f809e00aa0b9c037197218cc6668173006e32e43198ccd07ea1c7c2c685870b02075c30f86bd00a64df20f7c71f0e364c320b9ccd30e1a332a01bc1ff23be0ba401b8c2105e630ec2628cd10d36335a01bc1ff23be00dc0b982e9061e33340f78cd303e60a04667862707da001c014864315860bac84246438bfe00cc3f4849119a6160438d858b189e14842848b1513022f7c33386c310450a0612f817303fe0ba41878ccd0bfe001c667828119a2197c13b869685030ba40ff828104ee3082140c2e903fe0c3c6668037083e00a438f829b19060874601828101b230ea0f7c5ff000e00a438f861f03e609d46678c21092200cc3f287c503de097c8568cd10536320c10e821b0c8507be30f802903e207bc01f8c97044a300a321cc030136325a187c1ff05d20c3c30a82e902e607fc00380290e3e1c740eb8ccf0c863344316865f0eda17dc31c863d19aa320c37490091841) (ReplayFast.packedGroup 6 0x186e0098021076e06ac15680c487ff0ffc22f88ce87ff130444e817707fe239c260889d01f20fcc1fc861b0982227407c85e10be624a40bc81c722a21f5c4b189af13321b6c1b186cb1aa9187e009802126921d1c30f80c487ff130444e80f907e60fe422f88cf07fe186e1658101133216cc30d85208c3f19fc88b461b8bc217cc8a886dc8c2b130444e80f9038e06bc1db896287ff117c46784c1113a01f449487d707fd117e260845e87ff130444e80f90bc217cc1f9899907fe233c0bd91511aba142436d8d788c0b0f140d946038b6614822ffc5e90be61bda2fecd49088e114c74c42eb8bfa16fc17545fd9ece1bb44a045c98b22147636590f0841f24a44a085e90bc2006c00982ab05620acc487820f11fa07d447381df03f238f228bc33f03f23a02283c3ad21c1130607c85e10be60fcc28384c10bfa258c1b286dd0a3e17244cc44c18a0e0fd41fc85cb01f217842f983f30a2e457c96089990db61302283c0f90a0e266428e8929020a4544467451da2aa147428b45fd865e03e41f983f90bfa26648af851c8bfb26bc1fa83f90b9626942f085f309fa1b2c29686db10d61d6c2608553221e054477f852f1c55172e2df92f48b930d7c8e684c08a3b03e42f085f307e6233c96d83650a3a24a228bc51725b5147608289990a3e141c36e4517919e05cc4bd80f90bd2006c00985f3004247347a78197134a239c0a889410df64264377833f1d0206940fc8db9121e0a8c060450787e60fe42d8851a898325042f485f307e6269437d85530dde3ce470585091dc1128e38d85b91f010c66365831888e30ac445b446b857e0d5c1ea8322880711ac201888488d7071422fc1bf1139100e0e488ce816b22ec4b680b511e10ffe4cc80ff11390c66366891e861f1bd472d42eb8dd62692174c73f04eb3f742e341d383a6139c13a86ad0ba90a6e1a8910683a7074c80b81d304ea1aac8e541d383a616ac2ea874b0535074e2f081730b4e25c42d5897f0d9617cc36d85a912da16b445d8581002600840e980c30162377a13dc5ab239509d613a827b0e8a0a6c1fa83f309ce11ca14dc1730bc20fd41fb85f307f225244bf81c7038616f444888bb1ece4c648ab85ad126e1be44bb89190dba163c37786cd1a0509ee2ea84e702e609d44a48173038616f48b088ba84eb006c01082ab01aa4702122c5bb0a8907ee1eb827a82e705cc0fd824505361ab413a429b8d6205ca122c1fb0892113c21b817307ea1ab43588ef482e709140fd817307e6093414d843708863baa14dc3f507e63b4c2278f0884ff16f48b0427587ea0fcc13a8ecf08aa3b2a13ac443087a3b5a0fdc17307e6091413a827f049a07ea13fc24502e609343588f3104ea10e41f9827f1bda1a742628ede85030f748c0427f8036091401082a901a909e62bd81ae84eb0fd41f98ecd048a05cc1268efd08963bcc3588f02848b004c00d8433012a05ca0fdc1fb1daa10e478841fb887e10d476e417387e60fd40fd817304821aac9af4241a622111422d84511d9d07ee0b981fb0d5609141fa83f3048207ce21b84431abd05ce0b981f284e3267c368892e848b0fd41f99312848335640ffc44f1acd07ee1fa83f326bd07ce1fa83f303e635746b284351ad907ce1fa83f303e611042268ecc83e70fd41f98ed508763bca0f7c3dd0375074e1fb83f90b92172c2c7417382e60fd41f981d283cf114c91f41d383a6356421e8d5a83a7112421b8d6282e711440b9417f87ba06e20bed09f0bd217cc37a41758aae264a0b9c3f507e6115c2228eca828f138c8eb40eb80764782029c6010ca9013e1db91aa809b42bc0a340338a3643b428e402b8072434a014c5ab26a1001e0198007199600ac9b9802908e2013c64b82ed19a61c34381804c809f1c2c389804d99aa18e46664007805200ac2388621009e0bb49b880070a0e05c435886a100e9001e015804f26e200a423882ed045e4dcc003846d08d6117c026802b08d64dc4358805281bb14a4636404d9896326c5fe8c9526da191c63e84a7043a013203acca500a71c4c677404f805200ac31085810b16013c851851d001300242718208809f00ac027800908d613fc029404f805601d4235804f20e2326a027c02b00ea11ac027809b8e1e182466f404f809e33aa03ac029005611c41c7839905f20494357805300ea00a404c800701361ac4608409b844a27340c3817c80eb1ac4652405399d6326c027c71119b100de66d8713193900ce0198053006e00ac31083f300521c7c2c685870b02075c8dc8cbf193a18cc35e804e80a700dc0159373005246e40198053097a33c2029cc9d0c6e18fc027c1fb19cd00ce01584d1109200cc104404d8eca4d741204037809a1344015937322ca00dc23786330c6e300425e8c0a806f00a4015829d05621344332871f0b0e1604027829b006d013e268802b00520a74158866526e6013c31f86b300a3161c2c086fc809f00ac2688849041200cc02793730c961a6c9bd8cee809f00ac268884904124594026862107e61c7c2c685870b02075c35e8463180a00cc9b68c06809b1994268802b26e600a414e85870b0201dc8b282b10cae11ec32080378dfa1aca019c02b0c42013401485810b1646b2017ccff097a331a015c02b09a200cc03b802f0c6600dc23e8fc2806f00dc0178633006600ac26891df01ba)) (q (ReplayFast.packedGroup 6 0x3a42009c2b30bd2006c00982490415004e8e685e90be6004c37a82708027473433585e90be61bfc00985e1056607c40e9812d065205d48b683f7038a232412385571d710fde0e288a282eb05d409643f59c960c667ee912082eb05d433585e90be61bfc18c83f51d723cdc7368e8d1e02338410988e311ae238472584c30b263dd2194d1cd0cd617a42f986ff0036008485591cd07ae074c09683f307f23f7c0dd818d0af6146c19481758abe05d2194c31907ea3cdc6f984c51e0109c61af8151065109262f4801b258e4262123c33f1161051e2cb810b9f36155c8644091831e1522012c3f3004a024494883f7096615ec01083d7016b0aac8ea4091812202d412381d3025a00949a485e100260fdc1f983f90b6e4bf48af8f7103ea042c26c805b028e190a123c3f507e6196c0478476828f17a42f986f70bc21b8c138902282170edc35387748193136489040b5812200940e9812d07ee0fcc05a8691028e4bf205ac1d3039204b2048c17303a604b4012801b07ee0fcc0e288bb0b6e0edc97e84b30d4e072492381af05560f5c919818d112100960e9812d0122137c04885e90bc2009432e8025049a0fcc06480b51db20fd477b80911ae210ec12340b58d46009604885ef0bc2009400d80130042092434282b30556128c89c80c5012a042c02d863f11ba02d43014249819202441fa83f31dee3b6478c8439048f25b44788013004203146e340c98632199406482470e8e1aca123c0c90122006c00986990566025431f40c9812217a42f082b30cb9024615580910e8e1ad4010801b01aa0c641fa8efb1e4a13146f840918d6a17bc2f0801b0d0a03248eb865b048e016c04882ab0d5a3f6c7918e891d66084c25440918036004c04885e90bc20fd42f983f304920d7c1b281910dee1b7428f854904e219ac79340c98c920fd41f984770d5a004c01080c91a3919261fa83f30c9211d2339cd75042a3a22324c013004203140e983b70d6a04b42f083f500360fcc1fc82b303e2024402d91dd035644ec2bd818b08e6151435686490ce51ad60e984d90259051e35181468d430f4c34480cf1e911a760e488908d3325b4478866912fd1a5e21f84591ab11a567c791148d270f6c0dc461f8dd6433a246c48d1ba9180e6d382171b8912a646f88e90cd2235218cc31908e3074c0964319839a11c418c81c5116d0c66238888d0632180c08f91510c3d0c6630d8319130a11c40e6895708e2136418c84a912ba153c2e34691838a2212339c8e31246077c47b44df89ba137c4b644a98d0e20b44178f5710021d0439d8381079a253c4ae847f0952131a238c5ef0bd211c2336cf431e9a1c1c79d460387e60fe408f86028ccf1084787447185561a3a18cc3f707e60c6434e869525f90c660e284d907ea0fcc23883190d261a443338473117511c6271817311750c661f984b5252207342384271863209c2335c6ed1275199e1fa83f31db63bec21c8f1e8cbf45c48b7464b8f3a4da2324c5571e2d190e48988d703be23aa31fc3f507e618fc8b984390c83111c6ad463f87ea0fcc76581e71de918ce3fe883089970d1c36686e726950ffe2e38f5b105d0bae33e9116841f033c26541c186ae0fa2096c1c112c604b446784a305d607044b1812d119e004c01082b1041e4344062913a841f26bc1ff81c112c604b446783b705d61dd48b689990bc217cc49486e30da6083a1ffc1c112c604b446783f707e61d1c4d782b105561ac447e890f22961a9c97e898c85d70bac4d7863313321b2c2ce83ff0c7e21944358f57101e3dfc4d2918f1c96250231fc1c112c60bac4d7863313321b2c2ce85ef0bd217842f99335056247aa319c1c112c604b446782eb0c3e16cc94d461f8bc217cc36e87d70db50bae17581c10e8e258a175c1c112c604b446782eb0947187c7ce42eb913a07044b1801b002626bc15988e7012201f42f481c112c604b446782ab00360acc1058013056217840f888e711fa243c1fb83f32296351c4c686a30d5e4bf20e0c2eb038224a41ef83ff0bc217cc96d81c70fae22748aa811d0e9a1b6c70942eb85d626bc0e08929094645541ef92da8c370fd42df8153231e4c52251c1c711390bae0e0892907be4b6c3eb861a838307044d786cd05d6233c0e089af0b4a0ffc1a392a306fa43c2175c1c1059617842f983f307f2071c44e82eb023e16cc36e852085d726640e089af0da616741ff83470a5a437443582b9101e25047bf918f134907060e084a3078a071c2df889d134a3d4437589990aa6433a0e0c8cf038222741d0834705d616fc88389a48c5f167c2ffc6d11efd0bae38d82cb07fe00940098f671f0217fc2d8899925ca04dc36882eb1c2118ae2dc83c5222e090c31146258786432a311c67f239117f62fe93291aa1186e36589988c2b1d1c33f9140825b18544d782ab121e04b449483ab07fe0acc158934911ce23f44c69149015e168c8914615825a24a42d282ab121e05f67cd925d10c904b609682b311cd04b60968999037e22741b291cd07ae26942a9817d128217fc22fc33f0dde3ae20bec15102f904b61ff812d037e22741b28125239a117c0c944c18e8e20aa096c21107fe0fd400d801307f202440968365032e172c22fc151134a25042ff86ef067e38021ffc45f119e006c26083ff0026024444e80f90c2a16dc30d81c712c5) (ReplayFast.packedGroup 6 0x1e4c3058ceb012632b4306802f211d024e003871d071e1c6c1cc8f7b0c3a0bd436e405d99364664603805d000e31dc64d838f0732024c7bd82f719d60b544fd818719b1024e0038c7719360e3c1cc82f52352314a02ec013180e32f402b800718ee087c2c38395195a192c8338c5301de03846128043004e027c0dd403980a202d401c8145000e31dc64d8c8704263fc4007803d0082314c6568f4b0f221e647fb805d2446316c292884f197a336421b863480bb326c0038c77190e084c1ca839906020c94720884f197900e605a800718ee014464d838f072a0e64632809305960bdc17a8f7b007a32b404b860d00720c8c643821300ba07943c88799202220d46768d431979024e63280b5000e31dc0288c9b01ba0b541698ceb18a63dec01e8cad012e321c049800718ee01a465e8cd9086e398204bc233012d037605a805101ba0516119809881bb319464d839507320c8c643830302de27da05ac02b00a21ac4666800718ee326c1c78587072a16041cc840303160bd462981af19b2173c16985c516e629d432881a5109e30946768dfb190e0c941828b6080a300ac3588050815b0a1c02c840480a300ac1f3805080eb318422c845b1995019e6668ce9097a32f2017c1e509fa46fa015c00718f601d466380dd19de00ac11d8c5d015a32dc3068ce5086e06843f08ff700ce32440308635210614940178d0880cf019c03a8cc701ba33bc0158ce5047631740038c7b015a32dc306843703421f847fb81451822140c2c585810a3608e411a823718da02d45e84145800e31ec10a8e351922468c68440ad802601d466380dd19de00ac10880670c2640146848631047631740038c7b0e3e1c742c3858b19ca150c29380ad064225cc3f785f720ba18f4648821500c23044020879518da0c1c0a240ad99ca03746778075198e10f4116402b81ba33bc03a80670b0e162c015922b203600ba015c0750b0e162c2a18d09061e00ac06e8cef00ea331c03380ad19ca31b46848395073211141fb8c1119220cb41278307158d02b601580dd19de01d46638067047232443768e410f361e4c6728445015a3042187c0dd19de149472d802f8e3a18e437a402b81ba33bc015802f19fe18dc292871d061d00be06e8cef00ea1a1c017822d8d5e335a015c0dd19de01d46638067045a00ac67f862d06421fcc3d08235192201846ed42358b0e162c11a43218c6a108c648805f047231b2015c013045a03746778075198e019c0038c7b0e3e1c742c3871b0b1618dc12588db15ae41842fb8d070bf2184c65b802b0fda18d464882358472468c2a6402b80723ebc3c9802b0da60792116c0dd19de019c1258ad481bb33941908067000e31ec06e82170446324411b8c1081bb01d46638ce50886019c8d18c91045a1be4180831b01ba328a116c075198e339422186270a4a18d40038c7b0fe22114029407599ca01d46848587072a0e642c5822d196e08d463685470a562184648832d060e2e64227845119de0b24608423580ea342438390a119dd08b603a822d0c7608d2190c7071a1108d611a8d08845b01d4684822d046b1c1c677422d8e3e1c74309900f1f8901d62c38395109e06e2033c067194a01d49158d090e163392033c06700eb01d46724067891e076411a8cc7045a32940038c7b00ce304410f802d0c22184c6838cb70c161e5c3f4854b19c908d6009848f03b21c7c38e832119de18f42fb823509450c8620f848f0e3a161c1ca83990b160c8411883268643123c190937a891f0c04652800718f6019c608821f072a0e6464883250646213c6638e41091e1e7a251cca5000e31ec0338c11043e0e3c1cc86110c264c24683938505aa2ada247d06522f233921fbc01303b21c7c38e8443086e33bc65b863d0c2617da056c00718f610f4221843719ae33bc65b90a9234230c40188cf880cf3294033824d07ed019e2c3839500ce018c83f406780ce32940038c7b071e16041cc91b3012a30c401e8c5d05ea06cc16981a51471019e0568ca5000e31ec1cd858d071e16041cc8211047648bc1098c5d05ea32441698dfb00ce1a8c618840119f20a0c25c9359196d11c601e80650316024a056cca5015a0fde677871319c902b600980ad194a001c63d871f0e3a0e3c2c0871b0732162c12683f71922084c46d83f91a1218e42fb86112612184c683851926ed0fe61ca83990dce0c947fa43f79bf61a8c1fb40ad99ae02b465b844919c902b666b83f9049a0104672843d015a331a1fcccef08aa339211dc00718f60fe4652922f043e084c608823b19210fe6108800718f60fe46088223042a33bc64882390807161c1ca81b887f3064404c43f799f2335c0038c7b073616341c78581096e30c4141848f04c62c421f9c4ef0a310ca66a58d51087e3532138c55917862f1c2aa8a188493047487a41d39eae440a096c3db02a20d6c84f40138026074c0e6812c83e3203c3fd417389b2091a009c1f1002605cc1f983f903a604b48af84d912ae186c4ae82478a9e1bac105c4ed0b26171c4168f57102a1cfc39d853107024dfa0f8c013116e0714238417382e611c20bac6cb0b3a21ca0b9c013111902d62978d0880270ac4009402184ea392a009c0210026074c20140258b8e3f747f140218026074c0b9812d0d3a0f5c1db80250042138c8ee857b0169006e6a382150446))) (q (q (ReplayFast.packedGroup 6 0x188e87591ca8c3716f4305d0eb058d0fe61de811d07f244ea304c34721e1181614e80490a3d180e85b8d328bf316d439c45f78dd6437c2ae8718863f0c7c18e839c84f309e40dc45f3801610aa270c4e124a117be1e2931e8bd30d7c37c400f801e002c0b244bd8b5e12f22f2c1050c5d07ce22281f283cf112c0f34403866a4d3216ac5bf05a908e620182388bc3184481e4231894208c2166c3af059905b619b816c8b1748ec7c1412ba1a204aa2acc55b2309152e8e8921e83fb0ef40fe44ff868239ca185c3b3061513f61e9921685c70f4c7af42df800e0b8a081c3370572040a0ecc33d220d060e2a5840307b6060c27e854b08060b7c48a81d910ee0f747e9890085bf060c27e84c512be152c8aa902683b31efc27f86c109fa060c49882b90a96454407c81d9017e23b41d4833705bd07661658183126213144af854b078a16e40ec801f1296477426e82a50cfe0abc48091170d6223641b5833725d913fe2a583c50b72007c39c92630c4513f62a58403098a13fc0e683dd07b64554492890b127a0e841988ffb09fa1f622a5c183098a151e96e81cd22e9132e177836c898b16ac3a291ca83071c6c0c144b38b56405a211cfd3067220da1f9c03912290c9e1a3833d122100e60e1803883bb139c80b4039807222041ef84a2807323440ee88ad067a00e419388c4865b1674365855326950c9e1d391068073054c46881dd064e232c2cb83f3115a0cb436086cb118204942f584c50a3e00e40ca432d8b2e0cf41e490f0864f23442f585e3003217d42dd83270b3a168419688c1117a1b7409284ef21ae3ed47e243278b760774456833d11a20f242f585e30bea0fcc19386db0dee41d2193c3270a3a23021f9c1dd115a0cf446883c9115612cc878432d8b7616442ce88c121ae0fcc211905883bb07748c788c483bb23440ec81dd1f5a42bc0a883db06b6232c19688ab0b2e155c26544ff838e13fa0a1c2b9028513fe0e6889889fb497448544df8aba1bbc38b44c58bd617d437b8548898716e430244bf8b2e4cd225ec4e3238d0fde1d8926687370fdc366839a89671b34468418387ae0ee43e3417b896605ec0c181851a4512ce2598d4f02f2349a259c18102ee37f2254c38f035d128e0e381bf1165123e2d490cc886304ec08140238022008c2d385ad026d108e2f580191fa9101670c8e151ca1100e38d83c50f8d0fe6008801f018242fc06243f792561b444cd439b8d9624721ccc1f31ab1030e00a800b01850c9e092934e864b0f7481b432389ae1084266401387ba004a190c3a3220d0c3e8588fa922410c1e0f69344859f0edc2d6883f059e06ba182c1bb247602b217bc82f05af13642e342d589ee05742a342cfa6c60a0c8e042938b7a209a009c5bd206e004c0dc42878116021c0134283813e010c009423b83760e240d842398b5616f41e281af107e465481b81b9013e004a11bc06f085508d69988dee8467011c71c841d0c3a1ce2118c66101461212009c0130525013e009804e845b004c16741fd80264c5a0f0c01303c1079600991fe8343004c84a41878026385a0a2c013258504e600991e48257004c09540ef802647b206ec0131edd02b600991aa8137004c877409780261a2a049c0132325020e0098fb680eb004c3374067802619c202ec0131f71016600986d680af004c09c4053802617da013c013004d01467e285e5090900e60348430806f3db450881bf150100be2ce9104805b010420b402b805600bc028802d0e3a161c2c5823126d500b67e1802b805e1934028802b000e0e6c1c783990126025c128803700ea00e4029802d00b22fdc6028c0d089e2ffc30e8f7b0d4a05c417a8bf318122fbc141805680b3001c1cd858d071e161c2c083990b16116c2298c7519be32ac30e8f7b0d4a05c417a8c5119b60a0c611805785a6098c55440539932116c5fe403997f6116c642402d800e0e641c786c105ee19341288093072a00b45fb8c0505aa110c0338c01109e0c8c5fa8303156900b60038399071e1b0417b809308b6111c63a8cbb005a020c305805d0f22213c3cc881918c500de017864d00a2001c04b8251012600ac01c86a70d621a6c01b8057193231cc5fe8c7d192e1824029919f01c63dec61a88431836324c7d7879300863fca02bc0370b1a160404d87131ef6332c65584b100ad00e6017864d00a2001c04b8251012600e2029c62900a621043cc860100b202b40fe8c9f19a20c1418184bf19fa319c4278cc08127001c06e809318e503760038221043631c201cc38f07320bd455b80dd007102d62c3858b1a864e0204bc02f00a2001c1c785810e360e642c58097080611c417a80b526d5037638e85810e36162c36e86df0c3a146a05ac6df2076146a04bc05109fe00ba049c221042e31f2017c02b0d5a00ba041cc9905aa337a02ec399072a0c9464c8c8500ba338a033cc0f000e2fdc5fe839507322fec192805d8426466a02bc48b15a100e6003803918e631e416b8c468073400416a82d9189500be0158039180e00bc02b86b1199900be0288039005e321c0038251193631dc603821f072a0e641fc8ced00ba213c632832310c5017601586b10d36019a017c587072a00bc0dc405788ae3362017cc9b005e213c62d402f80e207640038c77180e00b464d821f0e3632f402b919900ba059c04187671f5e) (ReplayFast.packedGroup 6 0x1d2c2e847078cc21974347c13b26c5198613f81710966251c4ad855b0ae119761f883ef104a14e20f8c59b092a07c4286462387d60fc432e457982e212cc26b894689270fac1f785a10926445213fc5bb04fe16b4311427f84fe16ec0b884b307d60fc41f786610af222d44a3894d033e136c058868e8af316ec13f86610e0e067c0df871901620fac1f883ef0e9615e42ea87fd09a2125238cd1cd11251c1e13f84b311721d2c89487190e0d1ad62b186b48ea316ac3a485d08cc316442e881710cc21d2445a85a31299198633088d30b46263a13fc5bb0ec905c60b885bb04fd05c60b88767079a1c140e188c68d870fc41f686c284ff1d940b8827f038622fa2e9c6f5118d05c63a887670ba61db413f84b3079a1c1472784e51306261c82a906922c618740b847518ece174c3b6827f038e224c44a84e5079a416c38288968ba71df42e987450b5a13943b383cd0e0a41644d445d389ca16b43b385d30b760bac3a889a88efb1d9c13f898f079a1c144c387798b761bfa3b6c5630cbd1d9e259827f0c5a25aa3b2c5a909ca173a3a8c55b0de91cee04180270826146a39ac4290856176c00584188e33158c46147058ab61ba2305d18702a641d427782ff8a8a191417f427f8b7a09fc2d3860a84ff09fc38285ad0386230a362c3f107de1b12382c5bd0dfe26741f785cf09a2070c79a86a1118623cc483801387823ef405b81af0176004a37fc5ab0dfd09fe38287190e8a1c142de827f1ece070c32f88d31286455c37690cf12591c6624384b30e0f0fac1f68ee31e06105c20a800b10951bee1f583f121621b4c7fe427f8df6071c13f87050e8a197c45047058e0e158c259870509660fbc2a989750386460445c83dd1c9e241426886a08e0f12cc4b783ef09b61a84483856d0ab60f7444a918113211c162b18567111d1bfe3a285d088bb0fac1f6807f08b91bf62ee84848df7070c0e388828db71bd444b45f38be6105a259c4e709651a6e2d683c11f7a00440d744b38d361b6c2598e4f11a51bde20791908deb0f34374c3f107da1bac36ec81d21bd1a6e34d86d78b4e405a34dc6d70d360e9c36d86dd1c9e230c441852d230242bc43883dd115e1f7445486e3867a3fea36ec69b1c9e231c46185530cbd1b6e0e1869a8d0b1dbc34246d7838e1a6a362c7d11fa51b0e32188170a651af688a86690d7721b43fe84988d37139c895869a8d6b16941f583f11e421b2c7fe469da39a220a34dc69b09ce259c34e8e4f11691a7627383eb07e20fbc0cf85a50fa61fdc35a894d09aa1a7235ac5bd0d6716a42e746ab8b7a16b42e9469d8162125234dc5bd20991a6640a880a84f71d2413d453987e20fb437585388d23222c4aa911311691a3e85284948d170fc41f686f10a711a1643b90de8ce302e405e8069004d19be2d48fbe8cd7120c04146618b4a168445f465f87d60fc4365859d1ffa14b22b8c3f107da0fbc3b785708cbb1b2c2ce850a8ae3205c27945158b7e435a288c5110ae21452328c0ef03790d6615f835903d2080c013464b8ae61a82324c3cf0511190e1f783f10edd18fe2b884f38dd614c2278c4090b5e047c8af85891f2a13cc278806701720a1c32b847c8c7b0cf41a0833713f118ee2de81a1037118de2cb88088c6b0f149854631801e1e522fac3911f190a0e30b866100a500460088282850f004414340138022004a182c01106090b3e00882ce809f0044027422d802208b20fec01103f9079600881e4834300440d041878022061a0a2c011028904e600881388257004409540ef802203ba06ec01101b902b600880ac812f004404b40938022024a041c011010501d6008807480cf0044033405d8022017204dc01101350166008805880af004402b40538022014a013c011004d17c684d87348bd711fc9044589897a16247da45e383be449a2ebc57b0371151e27385d487f30f4c7b043278b5a4162150d3231a6e0bea0ebc5bd058e1aac372418384a60f2c8be403984a61bb41714023a2de197c78f84531ae9006e00d8d471c7e0874738401f8d360a8200cc081084234c2008c02305620acc15583d70be217ac008801903ae007c06a91d50d1e40dc2c387c7076a0edc06080391216239447c892511961a240ef80af1b3d00e60e288a722fe2292011c5eb0032008c01c818307f2151c2eb81cd09b2178c15482a507ba236447691811e6a25647d9894b064e075c02d8e590842138c4a245e38be217ac00c801f12021a3c06a80cf1bed128e2cb90c921610fe601184a311f2060c2f585f503ae151c2eb83f9124a178c15483dd11ca46040ef86f513421bac73b45e38046128c47c917f1215128e011895f00720abc15288e512160f2c2a385d7017e3eec4c489950b420d4428e41838046060c3a6432787f2077c48a40398306259401181cd1355008e0c1802312ca00e42d681c7113e42bc8ab839b12560c9c4d383a1220d008e0c1802307e600e2011c02307e716b480b86b104fd008e01184a31111008e011818322ae00e41f985e30c5b16a431645e3830600e445985eb0bc617d44a5929d016242bc30d89310dee1b6c3768ddc87e71b2c30d895283a714b40e98864873716ec82c86b10ba1008e2f185f503061b7430d839b0c5a16a42d68023253a00e41f988b312a6252c08280b11b1d18be19b90b88c37169c30d462d8b7a)) (q (ReplayFast.packedGroup 6 0x22822ebc499039a175a311c04b1ef6204c2f745d784fe222c2e9c1c9093109fe2e9849908ba06cc1f583f10bae26a48a8911301f226442c9827e8baf0fbc2eb811b021e47340a9865d1206136435045d7a2a247344b345d3839a126622e81b302e20fb41f789a30932226c8c0918707ba033417bc2f7121915663ae887b1fa512660b883eb07de15644d681c712c20edc2e988fb0b7e07ec1eb85510372265c2ce8499035e4d9c2db80ab0d6a262a24cc59d02e20fac1f780f9002214347d1881113161ff433480b30931174e0b881c712c215644d681710b7e07ec1eb85510372265c0ae80bf0db605c44c583ef0df6249c91c80ef121a1354350455982e213dc0e389608a1b0fac1f8859d0a19155671c85ee8a6702ac89244f78b7e07ec1eb8f9d22a213ce00881b8899f16fc2a844c989ee057408a8fd888bb117445a81b3118e05c446681c90d3911760b881cd11990bde3448fd3100a133a0f8c3ed07de13220d9c45d036605c4466859711a607c445a8595269222fa0f8c5d3036713cc2ac81b303e20bdc889866085ef05c44c585550b720fac1f78feb1f420bdc05588110ffa1264332868a85ef05c41f583f101f2047c286899683e313cc2ac81b303e245441f583f101f2047c330898304ff143439682f683e313cc2ac81b307d60fbc26e85951f3a02ac31941b38bae07c429981b30db60fac1f781cd129a13742e38fe1105e23bc3fc83c1229a12520d9c53303e2175c36d8171131605c44b0827f132e16cc0d986230cd23eec47d462387d60fbc35d8728836705c405580b303660f0447d453383e2175c36d817107d60fbc9b380ab0a66262c31184d50929188e0b8916d0c46265a299c1f126ce45b42eb86db0a6613647f5857b07da0fbc26383d7037604ec06691828a6702ac1f583f107da0fbc4c184dd092a1fdc40a85330276131a0f8c5d70db60fac1f780f9023e04743498691015607c4361898309ba18ca361c1f10db60fac1f8850d0e5a20bc37d85c709ba246a0f8c171132e262c26a81f08d27047408f81710d26047c08e86c301f21b6c36e81cd12a91b761f583f10a1a1cb441790fa8d23047408f85d70d221b0e4c1864312351a4608e811f02e21a44349c6c3132d1a467d0857b09ba0f5c0dc813b031a1a4c99e86b11991175e0b883eb07e20fb44c789ad09ba165434880f9023e267428681f1101602ac059881511fe14cc1e0813b039a06c42eb89668d2305c44d686dd26ce1a4236ec171135a165426e83eb07e20fb41f780ab092a1fdc40a85330276073426389668db705c42cb85a1131519860b88661132e166c4c546c38c86249a35ec3eb07de1af235ac6690932188e3fd880f0c451a660c384c68d171d1c88b46618b2616544c1455989e61564345916d0cc21a44330859708b91a3e8b6817107d60fb47a8875922c60e2c1c480b9241a061c01381b500de018c3a68ed31ad612940738efa8d1719842db868b017e1d6447981cd12aa3fac7d0810f0172061c32e917f120d1a2e330868f0b2e16dc1f583f107da0fbc8688759039a190c34589168d1f26743478691839a259a347c7590b2616dc1f583f107da0fbc345cfeb1f4203e405c850d030e13644058fdf10020334264466182e226b40b890d1124e190c4cb916d0aa9197e08481b48cbb0f7407781b48c87167437d455989e619748b685b71ee2454407c855908ba1ba42c983d107a6190a2acc17107d60fb44cb89270da2156431f86990a2119760b8855509e6059c37a86910b261562321c939028a241a279c4f302e2226c22e85951126165c45085250db64d2444545d38a4a174a319c6330b8d175e1eb85d68c6718cc24a44f3839213ca30cc6eb0e0d15e602e90b489e70fc41f6857910f23e9427945798dd605c439f83cd07a625842b8c2ab1219155637a89608aa30edc1eb830484670f142dc82330986012c839841d0c3217ba29cc1a120f1131e1eb85d71fd512ce3b485c684ff05c432f896083e30fac1f883ef03e105c60b8853904fe131c0cf859f0966154434786c28967190c40b81710a7212cc9b1813b0d861a2c2aa8935215e223a263c27f0af212cc45c817107de131c8e0881b019a1d7490444c782e214e425983f107da22e42a8868f0a6509fe13f84c70af2231a263c57102e214e413f83ed07de067c2cf86431006131c34482ab121115e616781708ae305c429c85710b3e167488e8749059e234a2b8d11d02e21d2429c827f096615c44ba89a90d6a19822b8c5390ab3154c22ec57107021ba20b8c53904fe05c425983f107da251c4ad855108ba222c857893307a21bc436e445d8a7209fc0b8895b0966251c2a8855910361fd42bc845c8ab309fc0b8895b0a7212cc4a3855107e20fb4299813b027a16f432e45398ab21c1413f91c126c60b3c066813b118e14e440d875d04fe231c25988b907de4822382c55904fe05c425983f107da251c4aa895b116a156c3758531102a21543eb89170e0a0f1c1e882391266259c85786cd11161c1e1a687168e0b05c413f895b09661c144a346938b421b0a330c2cf118d197634989328ab3067c0b8855912aa19842d289670e8a0b1a2acc707033e4d8c09d865d0b4a16448e080cd0b7a12cc1f883ef202e1d44268855912f91c1e383827f02e2261c896895a8e0f09fc0cf85a30cc21c1c4c885a70b7a) (ReplayFast.packedGroup 6 0x73406e46098cba160c0878fca81bb15a406e817c8ad31a3c30481c3154615a45a8468f839a1822330c3c125bd197e1db865e81bb2f1c2cb81c5150e136406e8b0b1e6a2eec3ac90d116d23e6c31b886f171e201c0a891210cba2f042aac2c324190c1e5b48b0b060e2b3206ec0dd1f761a3c5b443f58c120fd45a882b10aa90fd60e283f514d20ac433043f5856205f48b686910b6e3e8c3ac90d11fd602e4087818707e23f7c03184d907ea2d2c1878b2a87eb0fd41af819a87eb45fc1fa4691876e45b4348865f9ece197c8c446918d222c5c26e83f48d230ec4348866922962d2c3918b348d232f6c0de8ba087eb2c6c1fa8b008c230fc47d14609967e1824308468f97824be42514609978e07145438609167d1a2e0c3865c8cc345fc52b465f8af6476a31dc63b016602c452b463b962e02bc54b417d82fa18ec51881c7179206fc1678aa48c7705f431d860f0cbe18b4511465f8386270c79a89df002615644f8464389ce1b92162c71d0589004e2d680128c77071c3074117822e1b1a07dc11701f5176608b85d88c47045c3a9460f8c1e285c155860f142e05f489689f114460ac48a589de8c1f183c31181bf02fa44b454b8559055629a2319c2b11e6a295a311c60f037e2a1a299cf350a65183e0be85bd059e183c1ee832503721a6c58582cf0b7a3cd43b28bba8c1f05f41678b3f059e183c308d17f1615183e1678609817e175e2ac8bba82fb05f42eb8605945e071c5e345d782fa174e0e481cd142d171607787248ae3040470444bf85720c220bec2ab02fa2d4425f85698aaa02fc2b0cbe10ab315643314555a2fe2c7a25fca2f037e2a8a0bec2ab02f902b606980ac82fb15540e489f1038a270c26c8597097e05f44ff44bf8fae28a43659121105e219c25f82b113bd15560e48a308a670a9458545138dda0cf48a7450d857e4a12279c33d1d9113c63668608840f0afc1484071a27a081c0388fde899f0cc467b44998d120fe21f7c3dd064a06e40a480ee87db16b441f81af00860f6c31d809f206d0fae8a880111f390dee34484d320050a0e2dc8614837b3b0c79f41b3a2a2043c7ce91950cba02e40c3412983da33d43024117822e0714094417184b60682094c171025225840e18116825305c408b81290b4a26b42d19349131504a60b88117033e1b142b84117825205c446681b307da06f408b871b0b720f1418a911706f620ac7a886d5124e226c1a6855d0ada268c4bc84ef0b7e13dc2c78283084a1454754816306d90dee0de81710252233408b8315222e185c0d989970ace154c44d89a322aa463c37090250d72415a08bc171025206cc4d68117132e159c36585530b3a226c4d1918106f6463c1e38961127e0cf48784117825205c44d688cd0366045c4d186eb0aba226c7a8837b023e0e2c1c483c1077a458c4b0920d11f6249c88081f10d9a21dc4c588672231045e0948171037a23340d985bf093215444b0845d113615b41a9897908ba16fc2a884ef0b661f5c08b918f0a66146c1b6903b1d9106f6094817107de26b446681b307d6265c2b385531136268c8a881530b7e046c08781bc87d705c409488cd07de26b41e281b31ea2226c2ae856d13460fac4bc4499825205c437386ed2596058c49f43ef825205c446681b30e421d341bd889b0ace15744cb84cf13450dee0948171119a06cc8b689970aa647344d142f787ae16fc27981fa837b06f40db41f18eb202e41f881870cbd06f60b883ed07de033407782f6812716fc04981bc825304a40f881cd116907c609481b303e247342ab88c683e304a40d9856b110504a60d981f102520dea24ac4a50465124e1e2862321b2155426143f1817202f401343818c22183c2f741f183e206cc1c083f10ad6228482a906909de1f5c81d905687e3444c0d9856b0ad207c41c0888f07d7045c8a84381870215ac2ab9113112d0e062ab89a882c316cc0b0809300ba1bda1bdc55706f507c60d981290aae07c213fc4e309e107c60f8898704fe07240e6889712b645b486889912162248213fc59707d60fc4435880f04fe02f405c81c9039a225c4ad916d21a21a644c8892101f21b4c289427f9f461a2a0f8c5c50b2e0fac1f7827f11ea07c443687fd092a02ac3c485b306f7157c4c841f18b8a09fc47a83c10b2e0fac1f781f1092a02ac3c481ab0b6626442b090b1112e047449041f18b2e0fc41f787f70ffa3d5c3e9837b07021c9c381873e825304a40f8845d9ea20e248c041f18366157c0f84109813e0654084803b004d07c609481cd239a2552094c1b30ad607c208bc5bf09de045c094823b232e024c01384270a2908ee2df84ef0b6606dc0dd823b01260e5486343f984a60fe213fc669092507c60d985bf039a222c2a8855f112906ce0d9845d093209fc28681c90ba6165c2df81cd11160f5c0fd85512476033444a8643110e04e444984dd0b8e20b440081f08ba747348c083891ea207342cb83eb07de255432189172276434405585d30c6625322e9c4dd129914ce2d98f588a1b174c4c3850d1242190c4c885d70b2e3eec33091628a1b174c4c387d71322165c1f583ef0d16134c2e3882f0ff21cb424a85330a191a2e0e6895a8cc302ac35e88f48ba7174c2ebc1c9112d174e39090d11242190c347899084ff06cc13f85d70ba6225a2ebc45d0bae13dc13f84990392))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c94b863523ba3e741b78fdf0142429a3cfc25b0f3d05c60b884068fc30e0c16d47d38d8209f23e8c2a514c11f1e37890fc8a6b04f437785348f431bc410544d390fa134c85e476da32a40bc8a8437b86f61e5c0e481cd142506f61d881bc86f713741bd4723839a275a1bdc5bf06f6463c11881c9039a0f740dd85950e461e8431a876d0f8b3cd450d476d8b2a154479a876c8f43170415587368e471df44eb89d50aa21c8a3b6ca0f0eda28b23cfc3d9200d1e760598a4c8f2f0aac1bdc37b0f2e07244f6479786f608c40e484c3a2fe276a1bdc4c306f61e5c27b81c90f3707144da479786f608c40e489f50f2b3cd44e84793838a26da3bec1c513651db62af80208e471c8c010437b86f6130a3b3c1c5138d1d4e26986fa8e73134c010472987a64b8a391c56b0abe27721bdc1fb019a0f4c1bd4631831e18c2124c3670491183e390860e89c3102427040dd8e420372031c06320bd082e2a7820a89bf0d0426f4719878619fc39c47079726445457e470581fe2d9a261c1cd09851bee1e9868904ea1d02261c2310392284c4f48e6713ad07d619e89e6809307d4024804509851bde8068f2c83830f540e046f5881a11da374c3d505891b762bd90768db7177c7cb46d5808200f428d421f80ca01a486b421580b6087c6a682151cf1087e10f8d3e8d8f010499946c580b61b1411082131d0d1b1675682171cf11b0e85085428d7b15ec2c284b88d77165c2ca8a2685cf3e6417346b588b6113c6ad46398c7242ea34ec4ef0a8601cc83a469b8b2e166454546998b32164c54242ff82a616fc17f90568d27010402581948d07176c20e414d82ae053434146758cea05042f7463d8d3218f434946998c7a0d4c1a389f68d2728141a68b568d2341145b686cb16cd1a3e1a08ac08d07133c7ce46518ca241a2335c57d10a1194687690548c831b2c2874633a2e6079c3208eca8c0b0f341e9933a8bc70f74328405180a2163a2b0c1570ac1133e05b84ce8baf055c2a280690329174e4238e5c82bb16fc1ee81bb037205740774309867e0c222b0c14d004d0c3e0a6810f032d0c36013828722b908c615282b104610a8e2ac8a2682870cd40a142318546073411881c9017e284c2ac89e884ef15645094231a30e054c15181cd055e0c3413b9187231e11742df85c104621d347ce91f1205908c605f8231061d09de8c083910cc2461c0a9845d0782463c2df82768a13157c5e2431989ba4482187c6df06322e2c5c68b571726137418743198a12392c5b2831916cd142682292c484ef0dac26491551ee2047489d857d016e009c037854d24da09dc17e430d89920474084913a846316e47ce9117062a08c43418fec84930f0412442a3861a0f748c085c105461cda186c2af06190a36344828d1fa50c361869019230e033473d918f039a071453b8a610dda392c19f887910f61f2c3db830907061922186d18f0b7e47341eb81b9027607140e49307136a26e4376830d1c9506a60be8747036504d601e813481e3007407881a889e338cc9388a2e862705f42dc81b31f423fac1eb83b90e364d243a386150c5618d494a83e901423f7c1ce83131fad06ce0be84c5036509e69808de0847337246de85091b1908061ee8238836705f42e98bc704f208042b080bf036613c458f456182fa45548a8810f078a46547ce871b0ac22d441ee80a9028a175c06245d382fa174c0e681c5150e178c05f81b3161645fc59f45e382fa0f148a8810f22aa3e742dc871b1776156459f80a907ba05148ee85d7814209ae1ce826b22cd16268fb84bd0b124cbc33545338abe2c6a278d17f16a1133e05d802684f3174c3024201839a070c55140a987ba09641e0866103c219740778187015206ea0f0c149021e09e20bec1e1099e1d2c0be80dd04022c8416783d7215e44b41638aa5227e2eac31d8be9170a37d415c87830a660ebc0cf925e899f03745e480dd04022c841d181e102fa13c48578bab0792455c2678b8483c3078406e8201164245fc299c2ab16a50c6626e831884030ac4100430d83f20cfc183c30d10f1080606e8bc904020c1c0e1801315490c1e06e8bc916a60c1c278c1c315490c1e05f855917c5080606e8bed040202fc0e28aa483c303740f0420181ba078415180dd17c615645a941e197da07345e440dd8402037489680dd04021d2c18381a302fa0f5c15882c7227e031c31d81e10dbe377a1fac1f90e790c1e06e8201225a037410082cf0c662a5a100c201038608040be80dd074e42bc1e683f30a2629f2100c17d01ba08042788307150e16f41ee90af037606e45c780d1030e392c43b88671bca3e2479086c116d220a45e0430789e205f406e820122ae1d6405f8b69161613941fa82a9060d0fd636683ad01ca135c5d9827f17823cfc435886d0f821ebc15483f5159913c65dd85330403175c0e185d7074e03740be83cd09e229a48578a7d067a0802278d157079a16f4857868f09e216742f18b4b017e45fc58d44f183c243c4278833d16bd1a3e7a891630d170e247d545e38b3a16845ed45d781ba16f43b285d7167d15a6075901287eb0d2c2f140dd81ba0f7c15583f483c31b343658b7c81bb1a3c06e856902fa0f340e18aa3054a2c7c79a8be121a21d645c181e10a0e2f9c7a89163071602e4906868a83c343445c1833106862ea40f08ae48d1f) (ReplayFast.packedGroup 6 0x3fac05c83f10a72061c7ef806f00da136407c91cd06260edc8b6821506d217a49708405108e0f9c339c01b0d5e19ca10ac3b7267a0acc35892e1042a211e55f8abb07a605d2422d17f1495210601281cd0d7745fc57844d3804a0734420879304620c4c0e489f9054e02fc2ab922713fa1aec2694841804a072442042a7a6920a9a420d17f13a520d693b935a8a7314e4418d2291fbd1e4e0e4879285d319a45d740c9814a009a012c025039a071417480c88c97201c3ff8f550b8d0ba61eb913f239a06a4913887d100e155c26c864b0b8d0b5e1eb8f710af64802064c2e9106a0ba44188231150e489c43e880705ae1b640648a8485af2a1c913887d100e155c545859705ad0ba68aa90d125e20ef47a883d3105208c40d992f909b21bac1744829823a1a342bd8f6722aa43441de8f51105244ea41cc0e701be36248318df890534bc426c8815230e06cc97c88290b8d20d62ac8a82906345fc5274829905a20bc7ab88671d261c1e3838b8a8ad71b2c5204025838a07340e48829004a20c49a4837b137e270c2ca84dd244e15ac13a483187ae1d1c94b4829804a0724414882b86f6284c0d9859509ba155c13a922690531b649748a150b26209c7e947f9868243e2012c025039226ec13b80bf22fe275a3cbc0f902e900961da81c9004a1e5c11882f722fe26ca012c17d10521f5c71987f90d761a2426c80248ff31f5c0be80bf22fe13644ee87f9041520a60be83d3138e437c2b58597104f21f440382d6904b0bdc3cb458d87ae0d5c979917a85ef16dc7f582f70361076e2c681da86c70d8c14e432d867a0cb2411c557004915ae2b58557138520862ab855f15390cb6377832c903b155c0d9481b807640fa36cc3bf0db2498a40ad27720551ff63a692928177047489d868d017602dc2bd8187036e4aa40c947fb941a1bc451747f18d9a1c5c42a8857102a219c732426185720ea43ed82610f7e13e239dc5af0e7509863ec87db0efe219c1304267a08e099a112c6b50fe103de1c580f6843b0874112822104263a3a112ce6f043638ea10ecebb1c8a085c73e4219843a086410d82251a89086674782191afd1ad63fd86b50fd91fee224845508ae357a10ecebb1aa6087473e47f59ade390c2218d628fe34ce46b64795809610623b1d2b51d8d13c60b384f0825f002c097430985720c22171c25305c51d3e0f2915085770ea412982ba8e531bb41e8872910ee3ad2089c2c30226439a184c74f0f920c222b1c563176905b60b6873e8ec309c427687c68bcb1574232437786ee1d8a278c55d09e10ce619c86e285170a2c43d44b78bca1d8431e4483896a12dc2098483004d07d61a381f480930f142dc911f0091176617f918688cb1bac785922685771a24232429183be2b22139c3db052104867ce911322aa0f1488b831504e60b1433b86e0822f0d6c09040fb81f6176408b82bb05b91b8e1e68f5c8c7b0eac95644c39bea43942f24121857e4a22088c1110242009a0fac3511579007e00f81f509860b3c8c7874b225218f44df8a0914421b8c7a38a268c7b0ac426186e30c7a278c15587fa8dc716ec3a8463d855615643ca44c38e960b1c31e82ab13da0ac4261463d87be1b8c30782cf056218f479a89dc8c7b0ac431e936302761fbe375910d1f4e3cfa371c2cf04f605f451689c726c604ec0cf859b09da1fd488690f7102d1a563759159221919063758f2a8c7b0ecc1d889b28a2713b432041f5803e07d42898a130ab20a944f4451393ae13143e241eb83d6009a288c69521bd07d600f81f5038626fc2628a27074e0f342888a23231e144c5044511874e074c51087d7267e27f20fac511104207d431e81b320b61ac4894463d879a0e9c86f887710ce445431e81c305360abc4d8463d838626ca288c82103ea1f5c1d383cd0a2221944388f570fba437c0d9918f0c7a0f82288c5a11f362074009855913c907d641081f50fe214b44328f5703a606cc8c78e4b0ff907d641083cd0b5a1b8c0d9918f1c9e139c0fa83c1002606bc07c881b0fde158c288481b8ab227aa0fac5ad03e91fbe2ac89ee8a231b2c296886510d63d5c407851107fa392c3f741f5874e16f40fa8827064a03440fe863d1f0e20720fac1f513ba452c4f741f58b421b2c87881f5067a452c4ea46e3879a0e9c0e990df103621fc1e080130fba0fb44f786e3141520861e685bd098a40542ac85ad13ea209c009832513c603441d181fd14060d1c88383e103661f648c78f571c5e283a40ec5a1222a3e6c4e9481b879a437c43b88670a5a44544ee481386a20f82408d23522291ff60e189b88fe3070c4e047bb8d9613b488d46858b361a1200fc01f144a0aac3f844fd8cc61eec27e401f944a007c5198f350ffa278200fca25003e1ff615287f0803f278438d8a19144a1cdc1e286351f3a46548a880b32642031407c80a1003e445c18a86650d8245a45008407249a47f46f580df0d523aca00fce6713e60f740ae865d23a20c7c00f47fb9cce27d23fcc6eb13bd1fde37589f08feb1bac51847f3871a096c8ee468589da1a123f8c55913e51fbe1f68a068fdb3b5c78884511add0e66993824107311fa64dd8a15020a27e20fac1f513d11f9e05980b113651f163e28a128fcb43a401347c79d2604f43e342a78e8e0a0c153436f90561a9c94742a7878a16e438d83d7267a)) (q (ReplayFast.packedGroup 6 0x90c32f8147269209ae1558698848713640e58243028e00840e285af039a0b5c33e85570dd61624745826b02a23d9c8c481130b061614066869b0cba048c20984b90a4202ac01d86c103260cbc1b0871714762174040877301d109ae2ab812108be21e47d284210c7d090e0e2837a82e7160c06980d10e75020e0418fb4818b389c78a85291df1009e1d085c28043009c0b98319004e00840b980c515da2d1c79a8b4e818b05cc1ff81cb0e3645448ca8f9d0c6a0f1408780c52312028412183d704d5090e013802102e6090c18cc55922fe2c52121c1cd167905ce25183ff0eb2008400d802709b205cc7d191cd01720c4c0c38fdf019a0c645a782430215128e0108027094505ce0e68172894707349a4817286333f4c344917f10fa14cc3254173967a45fc5844021804e0ffc0e5828101ee0c4c0a292eb02e6008412dc4d90215008601383ff01ee072c0a292eb05020c4c26c86eb0aae00842e38ba7105a05443048f57023644042638bc482e72bdc5bb8f351701051607b83dd0e3645442dc8145078a043c8ee825b04d5009e1ff84a30966006c2848173062647348c785c10e9a072c36f802721621b4c4378d05100e073418c858c804f164c0e680268a130ffc2518635230e0c4c8a880f90a1212ce1ff82810a99128e1ff80f7003612cc2a791cd0abe0734251454f87fe15360b98312894713642c984a30a1f1bec5a144b387fe03dc00d87590b26072c8a88f9d078a03e408780b907e2061c2a783130b7e461c8c7806f0abe1b4493190250a9a13ac26c84b30a1d153e8a880f901ee142600d84d90a9e07862c9850881ef1d6407b81490b8a061a07bc3dd0cba06e408781e10b0603da284c5090b8d18267b381510c11166697c930f167a1d4c5dc45098ed217fa13ac6d104e9117e7498a7687ff0ffc28481c508be0aac8bf8a6687ff07141ff8a95039a19cc0b9869b239a20840be81a9152e13741dc85988d37293c8bf8a608d3345fc5364673850205cc15581b28b870cc4371458d97162c1c3948b3a87ff0ffc2c98e692692117a1ffc1c50b1a117c8e68a9d26922a842ab81cb14e613641ff458d8b1a4d248e6817302f916663ba802114f916360b981b30abe46041c4918f03960dec3cd858d0c6e0b5a2c6d2630d8218ba1bdc1cd14dd0b5e0e68a8a84eb0cdc95c42479fa60e8c1e68331106d072e12385990b26165413a81cb039226fc3eb8a2083970b2c00d82ab06f61f5c13a82470b32165c2c682d703962a2a2c6c6d906f709d412385c30b220dec1de81af0c8e07f4165801b022a45dc32e858d0126488c18980d30ce50dee2c985990392270213ac2cb0036091c2c88f71039a16542cc827505562a0a13ac37b0556091c2c88f71039a09d21bdc2470b223dc40e682ab0d3109d636c869a848f1b1413a864706f606cc0e484d920321f5c0e682471429191e80c87d70596006c0fe809301a645ec0d981cd039228143238a148e0f171c417886700421c1a22fc1c5039a2a12090c1210f3509d622f8f710af6455436282cb00360f748c08f6703661be413a85c10e9a4af222fc2cb00361ce436287a10596006c1ee918108be06ca3d0c2cb00360f748c0881c88bf1b143d0879a880b06e4202845e8f770e8c40947a1904e3a4a3cdc1cd1a811ce61ad850c860f0c1c74946c58596197a339c6f90dd635ec06d8df28cbf0aac00d464789b21e82284c1c514a9052e42c9334804f2e4c2848739177d001e1de8367004e001c843402786ce0ef415f814b0f3e05540f480268a67155c29946418d521ac488b45e78b2e166452d4539808e43b2088c2bf02aa1e7c0884399a5fa1b7440642418df219020ffd0b7243a191c2a441fd8b6e1ddc0fe41f3a64e0e6412081f303fd12c614e84b089a7110477e44c99fd2117e0da81b9207e43ca202d0f3008e1b721b4ce250a5e3bca049c3dd099245dc0778725012506ae0f281aa85af165c2cc89c683830ed40e0428984a60a2213ac55702f9090e2cb8593169d06f61df8242824309d4749401b803607340de82d706d2073400d81bd05ae2c9409080bf164e13748b68b29239a091c5954121839a006c0de82d702420da60e28a5c8243073400d81bd05ae2c948e68b2b22da2ca42a7859315d21bac0908b2f07621fbc79f813b10d6131c40787ba82430edc8e683d726921d1c2dc812123b64cf47d886f90d523f7c0c7823485af10141b482b1038a0f5c89f91cd03520b5c5328a4909ba155c7f0874714d90da62028b3b09ba165422f82310366155c0108b3106b602ec1b4445f838a20a45304405880a0f5c89f91cd03520d9486882b3040e1be40e28a3714be155c22f40c9a56e0322202d0d106d3071453041bd803610141b4801b03921e6c1da882506261fdc0de4405839227920dec7d7037a27ba1b4c01b039a08560e489e8837b136410540258bce4aaa00dc01b004a073415881bd038a29ba0dec0bf0ab22d9200dc01b004a0714422401b89a621041eb83b7003645443a3862b1f3a491c00a818d2465006e42084d322da009410a865f003613745bd8af516b606f45bb401b8cbe0edc29c836925c21014038867307ce006a339c18f0322131a00dc01b0ce61abc02d4539876e4cf415986b10d5a4b8420280710d8910165548abf22962ae210ac4d3108247341db83d703c200942db87591f46) (ReplayFast.packedGroup 6 0x82c93540218036052c5b08b87245a444c3718b7f0746154c0108af884b7006c8c48f67019a15ec7b886eb07a60726344874310f61edc3ae90430cc64b3c57c41c5803647a20a5c01b179645545b54075839201d40a582cf04ee047c9a08b3c80eb071412d8074838b149403a814b215e0b3c0e2872105961be437581c904ee047c36f8691171a2c2468082ba85072c242888bb88393052c03a81c904ef16b42de88690d1606ba0e2c07502960b3c85785bd0e420b2c04d8fbb0cc200540a7810100de071412dc3ad267d071629286f90dbe1a443758e311e1a14a479c414b803607140a593411681052e00d81c500ea45b45a682b115de096c59b86f10b3a1b4c19b85530295096e00d81c522da2d3403a81510392131a0f5c01b03d5078600d8ba322962c0a0e2d341003601d41d68721059614940d1816702160edc8b686df256a071437c81cd1e9a073c3c6879905660ac435683e700e24b847a08ec51d2a39d410988190fde2b8a0e2c15106be3d9c2bd81e11f41042e00d81c480eb01d4167810b04b64d045a1425b80ea0b2c11840758036042c5aa9113169a12745a0874700e9042e9a0810b059e42bc16586eb0c0a08c406786890e8621ec3db875d2086083c58780bf177d08c62d685bd22263e748ca874521c61aac18a849b222d0856242858f09f61ae413e420b803602fc7dd8be517d613b42cd86631c1e11fc40183850edd07ae2ac8ba2838b49a400d80bf03d5042e9a081c480eb0b2c2dc83c522263e7417586250c560c5488b80ab01424634332807506320f5c08541c580360b2c1058bcb22da4ad40e28bea8417006c1058215269249a210ad15101f2444c1e285b923b60f4c10a83d70e8e3f7c0c683e8842b006c5e191531779082e00d85b9017e18540f5c55917790786418819a828f006c0a341cd803649020e5c2af1b31072607c802f89da154c01741c58aa611941a582b315cd051e1488b028217006c5de8b4117862c3426a847f0b360ea4129849680431f4c232401b839a07140f080210036042c0e587928217072426c85970e4212e431b85331371006e00d82ab039200840f0810b0c8e27e40a38313231e18dc50241478042042c32389f909b2051c0f0410b8042006c0f08721054a153200dc1e10216165c390801b03d6096c0be410b8042085408581c900420a0a085c021017e072441540218abe136401081e10e4208c40be85970216006a0f0c1c903c2082c3b385351515082e0f081c90b82082c39b934905560ee43a389bf06f6006c15880c70efa1f9c15993070e660b72105c021056200840f087d10042082c26c86a10ae61bea105c231103907860e481e10416153c14b82ab13e9082e0f080210562008405f8fbb25d608c49958bbf0776137428741e183c20a9c0f083c5232a454438d81c904ee27a40ae831309b2072c4fc829f24c616342ab86c1041618bc502429f83c2072413b89e9054a13648ca815d06260f741e285b91f3a1c6c509859523b61fcc0da839d0a960c74957882284ef07840e4827703c2072405f8283a2fe1c8a0f0c0210152008411883131f760a0c97c80bf22a203e400d84d903c2166214bc1c9052e02fc8bf89e2852f0724151420b87ba068432e81b520420b0c14b8a15053e442410545938c32215442b8f570f7e444439f43bb8152008211ec3bb080e05441ad812d047a48f20b0c5bf02c241d22c6c0d10e49157e152802087ff0d342f241eba39a0ffa0aac3bb06b61e7c08882bf210e05540f5454f8392286a2a6c1c90f8a1c8a29ac2b1004114ce8c7817c8a372fe40768c6e897f0ccc25f41ada09e2b0c0d645139b86069470145098fd203f43824187885620ec03781b48203061c0db40fd81fa040454244b98216271a259c1530329128e1d090fe860f1bc4183449d8aa6187a088c35b022112462ae8534890716bc241445f8b3a144a103c3db040d104e2df860a82470e840914007823a001a0fec7d703f90a261e78288881f167c92443ff876e209217bc3b705ed0df600d8b2c86f70b2c00d420786b6081a18cc71d0be10b760ef8da285af077c1a58e4884f31e7453d426b8762445479f8b7682270ea40ef811284871f841324241867a2d8a0f8c2dd06fa1eea091c3c9268d04860ef834b2409044e19984f881973c6476b84911b89020e0688286804300840898083019645b48e680c702fa06a431d83b90eea1be40e282788197008408981b308ba07140e682810d35020e0898083239a4d240be40838042044c0d99187010613bc2df81530a8a16bc17f806f01aa102427191e6810713bc2df81530a8a0f747f382ff00de0344041405989de16fc0a9854520ea191438d8fd10902016493c935505fe127406583890bf1044e010811322da444c09091631ea20e2c9068389023e13640f88151024507c60e692f10aae1c1a091c1090369048601081131ea20e2c90691630712047c0f8411389b2071408982430042072c5298a4b0b2a048c090810b14b5048e0e68a4e8227071412180210226197c0908a9b021609aa090c5250b621d1c1dc91410eea1aa41204113848600840e682d71506155c54585950242171c2d881511ece462441681130b060334400869b0bd619745408123081e146a16bc1cd1e6a2a0a121c1c5048613640e58a4b039a293c9a48a5b0bce042a121c1c509b2))) (q (q (ReplayFast.packedGroup 6 0x64a119c5ad0d19063600d8f911795047e00d8b030de22c7a08dcfd31ea6128a08bc01b17ca399c5aa4091822e008a037c06f0dee403475e870b1e8101be3608833201a3cbc3888ebe80af0084189877900470084189802300de046c02b80910036463c916811f04c1024682a90690bc211bc3e780910319047e127836a8237008418991511f3a0e04889818b02360c54120827682370e0434f85ef0482096a037c0210626008c8c781530336092c1b540578d5a008e0108313004601bc08d811f031e064402b85b320aa13bc7a8916320d21b541c5861d207610648a386710a91015e00d806f023e064408d832f00461b7c95a80571e863cec13e823316e62f645e983cd0a0d08ce22a844f1e523bbc13580411f15047e08d8021062609a408f905522c641a4119853884d3006c02b811b00de0cbc011804500420c4c36f92b51b0e3d0c8c79181078e03840738ddf1e5209ac777845304d22ed2119c759032a3f0405c856082370084189845d00de0084189811b011e463c1b5411b8036008c95a86df00ae008418980451b0e461c0a98195023603840738ddf1e52138c815414d80362c3493f8bca8283006c5868bcb177a452c5a0406f80420c4c0378141029a06362d9811f09de458c36a8651061e065c0ab83f0829b006c02b80230dbe4ad41308f430e263cea0a0c06f00ae008c0108313011e07d422e826080df006c02b802300420c4c0cd819d02b2047c916826080af1d34011c04500420c4c2dc83c522a23e7488980570046063403782750629043e01083130c6a461a011c05722264544010831300de0c5488b86170046062c12d4023808a01bc18a91170cca444c8c686c100ae124c7ce80ab22a203e4175929509d23f1408780230299043e00d85fd176a2c4c8858b7280df444c02b849322a2043c0228f9d078a0084189918f230e054c31a867d24c60fc4812806f0d620e6202bc2330b72444c18a91170c2e1b841e28021062646340a0805709ea415a119c0210626454408791131f3a0a440c88283084e0fc411986b108f90a467ce9151021e46540108313061a027c8c3428388f6125423c427d8036158c5e14277a22e0c541e285b9008a008418987e320d209d68c6814100ae0bac2a492951f8909ae252820c84d3006c5898b7317b207645cd4225844a1ad413487ed089a3b72134c4592635098600d86df0ec5096e8c686e10d6e10b42a442418cae11a4237854920d242ec37986e08463006c586921b16d507d600d81f516d60d2c56741d780362c345b58acf177a077c26d805a829b006c5da834716e501160228021239a0c4a086c01b16aa043439e414580362d045c883f5159d011602281178b5a00841cd831280eb2ce4023c559175d011600d83c11ea2011436f92b500420c4c3a6918f245a3b1c157836a808b0084189827d22a2043c7ce84cf07823d440a6918f230e40940378548804300841558007808e455c01082850a4a01d413090d122760f747b880070af606ec815906325fe01140e686f90e9a20e47958ef11b1239dc274860d08661abc14c8f4500aa3a5a003c007022d01d68aa804780ea0b3c01080f7028a01d42d680210a4a098412d823115f609041ee832504161bac08d910110d221dc831804710ce3cfc0ee818704d2075c28f81f30d822bcc88c8b6e84d309ac57b4241a15e0904883425b84c20514118825a84c30a94010425b96da2d9479a8af0841716f41f74145828a0b3c03a4145a682008403a81450dd6149437c825b0416098407b8f510712458c7dd80210a4a4c842de832503720b1c0eb8e4f01de190c831883b0d4a011c0f9800105d22c12130cb8d015203dc1e8828284b7008403a814504622e4c15c83370b7a0f7421881b8846300841008074842b0f240ec420b875a16b4010802f1e7e03e443581af0eb60f0413a8afd01ee3cd45c5412384ea217c0914145a15e01d603a8021003602a407b814515f22de479a8b8680eb01d4155802083e3006c564881115b907661d683e121e215d41304075a68201d20e4c34703be07c203ac01b00ea00841528b0d1e6a03dc5de414b875a1684334826907060b9a03ac01b004202a40a293411795008601082cf00ea00848ab809b164a082c59781d903a62ca204dc021059e00848ab8075215e026c0a581c903b3047c13b41c9874e074c883833d16b9052e04d8075004242bc2d691570c0a052a04dc1c900ea008485791570136082c5b18afb03b1082e01091570461026e03a802122ae02fc04d855916f5026e010809b0b7a3ef405b923b072a005c7dd80bf0a4a16b48ab867504290726010807522ae08c45b6414b8d760f047dd81af0f2e2d9a05dd2350e4d008600d807500420df48aa913b1ee21f5c5aa857b169a3d9c59b832d24e62d02010c01b00ea096c01083d302960f5c0e490d122763dc489f83650af602ec92982b30d5a44f483182f31a5a2b742888aae8393006c8b6825b0e422d845bf92b50aa61194159833f1579052e292807504b61be40e680210e421d340a590d102160e9c0e481e1056a0d9c27941c9a1a202ec0f5832f0dc5052e00d8b61245a2dac1d386e28043006c03a825b0a4a0f4c0e686f90042052c08e915506ca131c5d682b32262145c573414b8036033c0e440218036149403a825b0df207340a5802122aa2eb43a6833d1d92) (ReplayFast.packedGroup 6 0x292c0148a4d0e960702014c385149600a452b86eb23824d8c035813b07be16f418083d11d261be443c87cb1f4a1d6c8868a550b4e04644d981cf06ca1b94092878f1f9e1abc0018e011c1605963898e0c82330c041da8167092213fc26f816509d60adc360811905fa0be41b1852080530e140148a5504df1d2c894402984e629441c2918f149a47344d9936302760ed41eb91c10aca0a5c1f4832f054e296c38d8029226e0b94137839c854f1bb41e886cb0ff234ac1bb8854852f0e143a490b314b509ce1c2874b0a8e0e12131c385069a0cdc4d990af1499090e220844d1d52425c74f406d855601b2116c1a303f5080e0a8819a83f7013c1864193852a489407741138f0e1e143d787c1048501b602782e9032601b408981e587ae44fa089c06d05620acc08985c702431dd41af838b04e5044e2fc82e9015e0df48e682dd098615841f781df06021bbc08985eb07724d2439980c720d9044e15c834b0bf2077c17483af0b4a1b3408982e702961f0c33282eb0f4e1624090829680db01b415885f8832706fc2f8406d87ce0f8c15983ef0d5a1a9c3588747009e0ba40df85f10bd60ec412f91cd02fa01b437582eb23de101409d81510fde171c37c8561067e12f475f8653052d0606270858520a505de2f68e570dd1057e13a858e80db20f41bf8510809f0f5c02785bf247607ec27b82f7239a0b3c1db806d02ee48dc0af822d055a064a0bbc06d009e473417b801f0b7e15441eb84f7231e0b3c1db82b102ee06041f4419381a20bac2f58f350bf1060615586ad0d4e0acc17585eb0bf201c41f78669043105de19782ab0b8e17ac2b083f70bf1057e01e803b26cd01b6142804f03f6033417b918f059e1a240c9828d07f215640fc849b055a01b2071c0cf05c5013e167831300420aac15880f3009e038c2e3917f094503ce2f8917f0bf9038e0718313027a0ac416786f108063a4c43c8fa51efa03cc3eb8135a2fe147a079d17f0929038e189813d05560b3c37884031d260df443c87d71f4a3df42b0404f85560ac4027406d85e615641f7404f859e0c4c010804f054e3f7c1eb81b90af63e8404f80d500da11ac26380f901e617f428f85f901c61272079d17f06fa17c42f583a90aba1bac1a686cd0b25038e36683fe809f0c4c01083b702be013c1599236809f0edc1eb83130042057c02792530b0e15ec7d08feb00860684050839d01e60fa4203831f02b6133c16782ab05661ab48278d2d078245fc1f7404f862600840ad815f0c22007c16783eb009e038c9b384cf20c613c40bd83570c2e1b7c6bc81771c11038e0af804f07d60c4c010815b0c22007c16783b7002206c42c0813501c6060431f81e481c70d5c1ae84f10c2e1b7c2918d791ba2038c789418189e240bc30b86df007a060209ac2b10022057c02783eb062600840ad8611003e0b3c1db84f10d62070499e92bb0d5e1aa497081350c2e1b7c18b8d351cd637447998263078106066bc81811d6d07d605f8736827307d409c86050c2a183419e8249055e455401090d10b2e0c4c0f082810b8d04e60fa8139065e1264304801f068e13ec15f8737040607f224cc1f50932008c0e183470631126615f81f5065e070c2cd8151231219148e280cd055e0ba424c83848b37008408e91b7062507d609c832f0a96166c0fa8399067e1664322c2bf0e7209ca2cdc2a903d30abc0dec2c322fe125a0c2c1bd018e37820b7c2e3058504e619781670c1a18241a9834d09e60afc39b816f02f206140f483bd038a0f6c101918f0272153c29a915b0b36205c396845f22d614e4360871b0c5e05c48e2463f814a101a31dc39903860c3231bc2c303f21662237c46f0082106a2b7c44f0fbe207c2b7462f8bde0f148468f9c8c573e9443c8e928037006c3fd461f80364aca00fc01b003d186600d92a68c2f006c95a4615803648b2306c01b2441182e00d92448c13006c8fa4605803647ea2fec01b13c117e600d8aee8be3006c4f945eb80362d522f3c01b17c9178600d8aa68adf006c2b745c780362cda2e2c01b14fd170e00d8b608b83006c5d145b380362e6a2ccc01b1721165e00d8bac8b2b006c5e94575803628aa2b9c01b1749158e00d8bc28ac3006c5a6455f80362f5a2abc01b1545153e00d8bc68a9b006c5f641cf8036073a2a5c01b143114e600d8bca8a6b006c5de453380362ed228fc01b15f1143e00d8b7889f7006c50044f580362dfa279c01b16d513a600d8b8689bb006c51744db8036283226cc01b138912e600d8a32894b006c50e44a380362c0a24ec01b1645126e00d8b18892f006c586449580362c72249c01b139d11fe00d8ae488bb006c55e43ef80362aca1e0c01b155d0eee00d8ac88733006c567439580362b9a1c2c01b14b10e0600d8a8886f7006c548432d80362a6218cc01b14e90c5600d8a9e861f006c571430d80362912179c01b15b90bae00d8b4885d3006c53542dd80362d42161c01b16810b0600d8bd88547006c5e6429f80362dca14bc01b16890a4600d8b12850716b47b8809084fb16ec33742778036393c5e542758e3a1c7c029426984d228d40598a3e84d302bc0588aac84b707e453d424b80362d040e18a6a8493006c53f81c31721090600d92d283d7006c9684193803607ac59b40b7808a00841b38249023a0c4c160913b0cc202dc2678561010a)) (q (ReplayFast.packedGroup 6 0x12243424185a2aa06120b7c2810569048e02b8059000d0436152814480b34d2408680910c760904124816f00b202a409181b30502046c1254059a692016401381b282df04349a4836b0122090412482b90c3205bc02c81b3039a1be424882a504624a34723416f812209041c080a9096e18f40d987bd05023d5c7e9824a821b19f42da934922aa1b6499282490c7604e436086ed07a202a40868145050244cc2a981b2821b0f44376873f226621ec43f85530f6e1f740d983e1230e0a041bc80cd0c92092a054c3150386158a02bc00700ae0aa405440fb838600a2054c0a9055e4d24124824b0dda0d1c0e180b3a2fe00a2054c2b306ed015e02b800680f314d40e1832c80af0acc03c82cb00ae070c0ca824680af01e415982cb00ae092437682a9068d01e615982af027202a48aa836700f20924063853507de07a437682810df236e2054c057048101e60e18139055e45541b38297065a031c20184d51b65001e01c84b9000e0acc2cb80390972001c15586ed021901261d582b9067e13e416d8229044e1b3c327807901f5001e003849d009207ac86880a90bce15642f54007809207ac00390d10a9a0a0408b4049812207aa01cc397016608ec24c8039038e0a942cc86ed055e051201cc1c70b32125c01c84f3038a159c8a891950dda04540b7815d01de1be46f94039859601242cc8335092e0f140b3836d00720b0c154816704620e646f1807d01a648dc69740398072166224cc0b302ce1cda11dc3970166059c39b9167019a059c8a89195027208ec26587d7038e158c2cc86ed0ace12640ae84c1819e0b0a24cc6f91d7108ee09c816706da08ec0d981cd0df2157475c423ba32a16fc11d876d036d0fae1f7840309350ede24b85351cce0b0a0f7c5bf03dd0e5e05981c70a7102ce0598747072d02ce059839782ce0b5e02783b6855b013c01441ad809e0c62059c1ad02ce0ac41dc82ab269206fc02783af06320ba401480c7065a02cc15981fb00e20faa0d6c2b1037e13041559349009e0ba41568e67065905ce2eb84ce829b0e5c819402f805e0a940a6402f805e14e40468091070216941ee91810a9e13cc1d686cd02e602ec2cc4173892a46242aa8172805f0f7404691810a9e02441c084f30a7200bc2b1408d8e6e0aa40d640898112023402e81a10fc906b615284f3092e0adc0d6839906e61d3416b41438286152a24acf670e6d124618086f1068d121e69e82371a3d0d7693b920e868f0b0c0a280cf055e0b8c24b42b78b2216042bd853906ba0e041a3854f0e6e3d9c2cc81390dde121c2b185af029a0abc24886cd09e605142a783dd1eee06e415b8430892316641d980ba890f1b2c2a99134868f0d7424385af0a6a1cdc1408346890f0e0429c85631e4221947ab918f1c9616621aec5b706a714d40a682a5068f1564161431f863e0d4c1a3835d1ac9075e2ef937483930094844412982520d341a58492825311741aa84fa8107024412081c90122020c0e1848704be031c05986d102520c520e4c0910106070c18683a903ae1eb43d587c10fb607220ebc0910106070c18681df075202cc92c81d705d104a6048830d03be097c36685e10b6204a46cd84910d4e368a0ebc083032b0a049a081b28107097c0488139016608c41c085a3022604142b1812904be121c04880c7046202cc15a81391b2a0e042d18113020a158c07c839906d6020c29981d70ca61abc6ce40838aaa05448c4808303291246360870d0e621ab46ce41138752044c0d3446ba2760242201c0b3015e0cb207ec50901fa29ba19dc33b068a170a0a1c4f30a72158c0a1859887ff0f341e982c287ef02041fb429f853e1b3416043f98e9a185c33d43f780fe124a07fc0ff09e90fbe05880b300510fae39981f903be364a0b6c1c70e6e05b400f43b78bc206fc25c43af8b8a06fc26d438583f606fc249437f8fae1cda1bbd15501210d8e281856e848f008c18c82e90b8a0abc123829684c31d34130435d86a610fc6bb4353863e0d1c22a843d1acd0d1e22c845709a50ce67598ec108b2355a18fc7f51c86116c2228ef4862f15f43ab42fd86a61a3a17cc44124150bde29385291c59079e17b863303ce1a5a017c105005d0bde31982f7089a10d46b342f79abe1104767429b874e0a6a175c57f1f250b9e335905885cb0e9c19c42638ace098a16ec1bf003d04fe0e3801e80bf0f3486f88791f4a456c2a984ed0dd614c402f875b10ee1cb443991330a161c5419e8351027e189c21c85d2859f0ecc2d286cd01750a9e1a682ce84e70734764426386820a9a0b6d23b03f900a601483850b7a0a5c527875114b60eb49b1813b04e626cc13186cd059e295c8c78a4d07a21bb40b642cf8dd615743f842ad870a16f414b8a4f0ea2296c01486cd04e626cc1658a5502661b7c2b38570852f0f3401483850b7a1bfc3b28a5b14a616847cd88651eae437c52b918f10122932139c029070a16f48578a4d04e6296c3b28d8514a509ce262838480530a5c52d838504e6294c272802914ae416c15640298052293c14b8a5b070a16f40e986e514a909ce14b8a5b070a1684139861b14a90a5e14b874507090ab652a859d04e50a5e0148a4f070a16f40e389b3215e0b1c5268a550dda440443b88670a5a296c2d585d084e700a452783cd03a61b2c52b90f1067a463c5264029870a) (ReplayFast.packedGroup 6 0x47dc94680031b42108480f8d9683973e7439b41ab83961faa0d0c47703ce000a0aac1f30005025e04b8155003e02fc0794155838e025c06483ff0e42001c8c783130dd61304344874310f61edc3ae9043041e125c05f853481930b0c0e385f0812f454407c83c50b72028438d872102aa0f7418980c9038e13cc1528007092e0ea40d0867d0cee1fcc31a82c5073a06d404b831d0be906862f786c1002503260aa8313014213ec9a0854a81431c8400382bf029a0efc38d80a1050a1e7c06482050e9e01b439b40c98e3602843b583bf080e05341ab87370b72454498187f281430f6c15f814d0e3602841ab873722a20bbc31740a187b6053405091950355028638d83bf080e0f6c0a680c9037606d42bd81a1014206c40d5c1e90e6d032697980c8829b0efc38d819306b60f6c203918902a20294979814d01a9064e390800683070ff400141658dd615748994155a32a057209dc30d0632077c0768285239e043c71f411989460f0425f851e820711642208ea480eb0ba40c18028809b15b40014037a4060552001c103009a14cc00185a723961ac4081804d0a661b5c0014013869a157437585928007004c001804d020600dc5db83b300ea2ecc5d8859f0a661b2c05d8de5035621ac857880f081e284201bc04d020601d45d985330b7a2ec40098003006e06ac37886f90aa6046458280af1ba61d940634119809a040c8718532806f013408180130a6642bc01b4075809a040c29985bd002600dc140876500e902ee36580ba809b04640098003037e16f40b291cd023242bc02681ab05720cdc08c827b26c610c40be404d82320134009800307ae09ec9b182c7227e05f409d8b710d2a2dd209fc72107721dd4003404d809a1d2408c404d8026000c026874b000e16941d9813f056206ac1eb91cd0abe204405d82a30d820a7c36583650556165415986b10d4e47bc2d784b1242504fe1588290809b463c857804d0abd0466158829122fe01b2026d0af056201b4375804c8027013c08185330c5a004a023c6eb0e85004e081804f0026011c59c4013809e04640818013027e2c12023c04f0206011a09fc103175e04641008f35176d0466081804f0a65040e08c85bd027e42bc0d586ff020504fe7b68119027e08040c9413f87be0464141813f038e27ac8bf89d8827f02fc09f41198386000c1ef81cf012204620e7c11922aa064e08181ab231e0f341ef81930fae06cc04890df1ee6046443f83ed0fba0e7c1f04193820606ac8c781cf0b7a42bc0c941cf8582157c0e9859482070f3419e81cf058204640e1800302061f5c7b885c90b29073e0e781c30005073e2de810322ae064e0e381658eca007a081c3df0122040c0e389fa8233071c252410387920cf40e3801f143e02fc36681d913b103fe33680ff0e021c3479e40ff9e8a1c0c79840e381c60d3c1a484f281c70e641a2845c80d701ac26c84fb020a15d2035c61f01fe0c62026c0e30521000e1bd8003152616ac8e5837b00061d145494003845a2a3c0fe8a8106f6040c53880030aba059c1da91c107ae4d8c015804d02ca01ac5318a8d0d961192035c37b0b4e08b4547800302ce07f4540810314e20ed49b191c100d60f5c015816514c60f4c91388790f963e943ad874b0562070408c81aa82cb064c14a8407001d01361da837b065e1d2c1f4400383fa2a041bd810314e24d8c09d83d70b7a08b454789bd215e0d9402681ab0dd63a4c0e788790f1e3e947e7910d00062a3437281251c1638043578164820707f4540837b26c604ec1168a8f047626f48578103035508ee0fe8a8106f64d8c09d822d054e2a3a116c1fd15020dec8c781ab239a26f4116826f151908b60fe8a8106f64d8c09d826283fb1c841ef8f7903fa00dc8c79187050246040d583cd019a0bfc531839122fe3f4c2778a5110ee21fc546828d10ce1f742ce8eed03f236ec1f08a71147a1b0419784ba83fb2a3c1ef803706f616f47b381ab0e423de419e83df006e0dec2de8f670dc606ae0d58b890b66013c53c81bf140e09ec5ce83d70e960ac4896913f058e2bfc5ca8b590f162e5a0d5c3df038e070c5038a79050616ca00ec01d077a07f499081aa804708b42f8802300da092a011c2cb009e008a116c1bf05d2013c0e382c284530e541a584e883d30ee492a41bd87ba06e432e858325ed05be1e9828b0e8505b63a5854680af0e0402b85c482471bb42cc410f8b8a07e41744057874e33da01cc73706fe00e41ee8057038e05b42ba85bf03a6137202bc7210b320adc2a581c50d1a049c0ae805680731c8401c801f038e0d4a02bc7610c1d00e60fa80f3038e06f2003c039000e015c00f93490a961cdc0fa860d232a17f41d1910709ba05740794057800e015c091810f056205ba0f2c1e509e60e9418c41e587420eac1c0416f80ae001c091816f021e011403c800700ae048c087816f008a18ec1528249008a092c0fc84fc821f05bc087845d07820bcc041806d045a0f041dd830d033e473415d847e821f043c0b780c707d6079403c808301f703ec24b41e58e8e0ee4155806d0e66491c8e680710bd207346d58da103f206560a385c2830b099470e87a882df05bc3a381e482df4554124863b02de1bb412482a507ea092a0b7d15500f2092406383eb02de06cc1e886f10df230b40c286a70d624a3c0008dcb0152)))) (q (q (q (ReplayFast.packedGroup 6 0x16440e1813f02c2299c28e8a6c82c30a342ac825a827f28fc2ac8a36816304240c780271f0a06442de920f0cde404c85781b907ba0f1c1c98389019a0ad430d854709ce0dac3f582ed041202c409f8559159502c65308b3b167a02c426a8238827f1a24146924b03f22e2a084c18f004e16f40dc83dd24ee3e12013c18f03220cbc013835b06be04fc045809103ca463c7b391890366160c2bd80cd1f961974143810907fe0294120910704961bac1c0818d05c6125c1e1862503561c6209fc027231e009c1af81b306b602440c78191041e04fc1c084950b0646247e58f6902120154289413f83ca0cbc88340ed80aa3c02013c0ed004e0ad4013813f00d6052e1408010804f0a940768027027504fe076836a8277048c1a340ed809e0f9c09f800701da0d94158813b0052147c7b1880882770f9c03682ab06ca0ac40c7813b015e473441885e9039a3782076c0270b320ac41b2819501da0d942e182b10946063c0c8832f000e1b340a585c120d6171405791cd002220c42f481cd1b41009e1ef8191029a009c124414d87be11ac0b080211ee243440d9857d0af601ac3ea8172804f0f2412e83df0386053401381b3230e0a04066824b021e0a320a6c3df03860cbc18c814d00ae07aa12ec3bb065e09841cc836b07920972130c36508ba0984003830d07764734167847e84c30d9422e83bb032245447f583950b22202212ec14d072a0f7c31d8f71077a3d442c8851d061d091e219865480071144001424388a6000a11ec44f00050206040800284771134001422d8896000a112c4570005083e2ad8002840b111c0014201888a000a0fec443000507ce220800283e310fc00141ef887a000a0f4c43b0005079e21c800283c310dc00141cb886a000a0dec45b000506d622a800281ef194c00140f581ee03d206ec55301b902ee2ce80ba803b005c00e418187b608f201dc03b0fd105861ef809082bf013c13b409b850a026a0a7c61308dd04be13f858882570ec413341299ed24d0c02c4117802e04ba081c449000503f619d81ca81f741d427786c281ef0bdc714852f1e5d03d67118efd0a563c1a03fc07f0005039e26b800281bb05d422f86cb0b3a0dd440790da81270c8c001406b80d60284010817d2276461c140881480d701ac07d80a100d607ac79a807880d70d9403580a1239a05f403682850566045c103807103c21be40e6851703e101ae1f580c7014247340be806d050a47341598207078201c437584a30df24c72033d02920b10166112847d00050156210800280a700a40df85fc8077059c07e40118556004406e800309c6001c39086f90e9a07346f080e51e55004606e800309c600ec33e86810556014c00885bd03e61d340e686f91e56015407b80e701be362440d8df880ab001c01c836c802300ec25780dd0006138c80b803b00a61284257868107ba004402982ab007612b406e800309c60f7402c918b25ae07ca008c1bb0372162c00780110951014e01d84a1095e037400185bf00a6195c21281b480a719e4081806680770aac029803b00aa16f403583dd03720a94007406b80aa037400184e31c9d0156029803b250e07ca029c2a901ba000c029803b084e138c82f805500d603d415580070e420374001837103ce1cdc2c6809302c2098207ac4250b7e16a416a80eb08fa178c205849f0a7a057a035c055007603740018053084e16fc16a83f105561ab48e1873680c704cc035405580a616fc1ee92fa80770a0402980dd0006138c14290d50df200ec2de86dd000e073423184610e420004155874d1b123a5c7a285fb00a900ee02990d501ee037400184e300b24124152803b07ba030481f91e280b3005c005814f0bc5014e09482a901ba000c27183dd03de01640f481bd03e616f42d490370302413437c81b901a203bc031801100a60a94060405387ba06e407a80dd0006138c09581af0dbe0e3c12e858b095612040d086570cb2014a0dec3dd037907ce0038721032507a602c81290552037400184e307ba0dc40dec04f054a003c202405983de04a415480dd0006138c07b820b0df2073402c81e905561d341b58f2b054a06f407380df207e063c69041ef8252037400184e3001600ee206803b231507a61558193827207a2094c0dd0006138c0c9815d081a11d2035c6df0c2e04a40358dfe836b0374001819309c61bd40ae419380760572081c275257d003e8e8800f0181037621982ab0552037404c81e706e207cc0818433036a07bc0698fc705520aac06e837103ce026419c81fd03261d320fec5bf0d65040e15482ab01ba0dc40f384330132040c0f9c4e50d620fdc6ab41ef85520aac06e837103ce1be40f784e50d6209ca0f7c2ab055203742198099036a034c21581e706e2040e08186ad1aae090c75940dd8c5a0372081c103065103760da82a90556034c1ee918100b2001c219842b03de0372081c2f902063a820f7c1cd0df21d3433341b588660f740f79037000e1c8415582a90272073437c874d03d237e406d81b50c6236220f4c1cd0ff9079e0f3835506a20cfc50241e785fa27220e7c29d266d072e26d833109f5068e23d831f0005006605084f303661bac12f81a30986158c0e580c7265e19f40e785890552000c9ab842b209e0e641188018839f068c39b41cb836602840e582a904be020c11885350cfa) (ReplayFast.packedGroup 6 0xadc0938115007206c41ed82bf01020edc7d5858704d902061ed80ef0cba06ec2c3817080d7020404840378242139c27187370c7600dc03c806b054a081c31b811280f31cdc09582a5022e092a01bc4e309ce01e439b8121038600dc0978083005100de27381210c761cdc2718079020e0a040d98131092a161c01b9341048104c600382e50491041e0e181068257125c04185348243139c024812102561c840038737011e0d84101412f80d61cda095c2af09ce138c02482a9028204840e1810700f1048602482af09ce138c090801f038e0aa41db412180d6024208fc117019104660e387370f123e7415b41178ab214d2089c53509fa0b0a087c0fd0b320cd427941078ab20ba207fc1c70e6e0adc34640c5818a0da429585271c4103de6c1823d1ac103c6977806e8043008418940b7816e03a604890d100d5035e06b81fd03c23ba206bcf2f03ce3b8206aceaf1b6902966db8dd10e26375a011c02306f9026e37885988103028415b8f7080e3027c0ae80d480db023c01340638a7e091a029c00b0835012604d912d001f026c15882b300da003c165805300c6029403881d504a6095412b91cd01e20ab408f84a3023207e43e487cd0f7e1e9c02440718136014c07880a500c6003c16582b105560acc02780710102067c087851b18de03848278c168103014c8e680a501d2003c1d6806d05620204251811f079e0c22040c04f014a018c074800f075a01b41558081021e17141e782b90666387439587a30f521ed4113925901ae0a22040c06d07a60ac404d800f01d20eb40368063015e09943d48e1d0f621d7c6fa85730b4a069c3d687a5014a014c166877f05a204ac332812f010203dc11540a580c6014c074800f075a01b404d82b105660f0412980f103f60eec0cf80af0309018e03682b30562018c1e0825300a603a400783ad013603c40fd8147033e16940578e1d0f0621940d382d92669018e029800f01d201b404d934905620aac15991cd02fa018c07886cd014903c61eb804f05620aac15980fe814b0b2c1a58071028e07e43778e7f1f92145a031c1df055a16941af8809028d014e027800f0596026c9a482b105560acc02983e707ca1ac41f186a700c603cc0838d3b022e02942418f1d005612040784107820e02640bd4107a3de12f2052cd3b23ee04ca029c0e9001e0eb4165809b26920ac415582b307ae0e1402981df014a138c3548099010234e414e904f03da1af493a40a580da014c12983d3070a44bc02d80e5026209941d787a9231e3d5c86f817c801f02941da811301364d2415882ab0566048400783d5057e07041ab81db0d621a9c083929902ee04d426492fd053a073c2059218826b05cc928400f8242044c15882ab009e0f5c99792332462003a090c0a5022601b404d82ab05663e8c1c281210c160ebc03881f9026a1ac427186af032904d609a83e71d1203946d641359cf203946d2412185560f5c8f78fa3076a0ac415982bf03820d5c35886a7080a12d478e927d081a073a052c113014a13ea089c11300da026c868813482270ac4036809b26920aac159811308ba147c12983d7239a05f40a4816f0b86054409086a7080905be12981f902dd04d615881348293134427180cf00aa06aa098c25301ca037c13291430c91044e158806d05560acc8bf8365078247343228071039a1be428b84a281d3026c9a482d701d213a4868811281d30acc158809b26920b5c24e839500da0b2c0ef83a901d249643d687c1022645b483582290c2e0b82089c2b305560ac404d934905ae001c1ea80ff9ece462409091ef24ee15ec81f86b123f103a605580af1f461782052c1bf0359026e04d80e900d9026e3a585d501360ac402780c707de061c9b185bd23820f5c15582b30d5e475493b80a501fe044c68b81491a1604c410b91af1a19052614e81ed02920b7c68740ff8556026c158804f04f60acc0d081bf01fe007a0d0c029146e452c52340ff84f61d2c1eb913f0c361b7c8e082ab24ee4adc30d874b07ae44fc09b91cd09ce1abc15992070bd203fa0c3d1c105560acc89584e706b9052668881870d5e139c68b821b03ce052468641879a2234542458d190d46345c0d0821b062234320a4c3111a2504c668782211a2d044e3a58547010103a62ac809a816702ac07493790ee1026e02781130562026c00f81bf0165026e02781130562026c24d806b0a1e0ea415982f303be094c1f5926124b1026e08982b105661d2c04d81b904d20acc51f82b1018e05b43a582ab0c3647049b1827b239a05241eb818715b249dc0be913f0262015455c81051b1506e6089874b013605b415882ab05660204857861b23824d8c13d91cd02920f5c0c38071019a49dc0be8131241e01540638d251a26121c0d281f904f106ae14786890f721ffc266409b8b5a026c0d541138556044c0278a648357386c189411385ba0aac1588aeb015e01b43a582b3156242bc30d83d716662d1c89f859f164e077c08283330225065607b8e90806f0f6401b416f8d121bc40b74173857e0a7483d90868163152423382e6804f02c4013818f26c5058670d857d0cd634a4122413f8b76100423183170a8900ce2d3803281db1bac10780ec82133c5406f8df28163009c1418027031e3e1406685bd03720f1c1ee8109241e02c419785bd0cde42bc30d86ff03ba)) (q (ReplayFast.packedGroup 6 0x19c00340fd862e001a07bc2eb000d03ce0ee800681df08cc00340e98a8e001a071c20b000d0356141800681a7190c00340d18eca001a067c6ff000d03263378006817f186c00340bd87e6001a05dc48f000d02e61498006816f0c9400340b3907e001a057d037000d02b689480068153393c00340a7a0b6001a050d029000d027e81c80068137405c00340978dca001a049c5bb000d02462d38006811b1d1400340838b7a001a02bc74b000d011627280068087175400340398ba2001a017c5cf000d008e2e68006803b16b400340138b56001a008c5a9000d003e23c8154800f003c00980070e4200440418039038e1cdc046810b0045004600e802f0022474c209802f00220d9c050801303250046017801d0fae011409780130086004415a4043805e00743eb80570386004c0214045805e00743eb80570386004c1578044811301540d9402f8112004c0038721024600ba044c1c7038600e40488056805f0244017805681070dfc00e402f805e004c0e183468073003c009800709b6152c04185fd007213ec0778106810707d400f408183164a7a03ec5ab209501e60df8a8480ef158c8578b8d00f22f043778077041e015404986f9167a3c0411b832480f301dc2b185d90afa0e6a03bc0370ac616f43378bb9202e16ac5e28f35161215641528b3c80d71c3406a4003837a000c775405d81ee35f2027c22503de040c6ac40479d4a053c74c401b86c2009a00cd0af0027012400c81670e6e00640b3809700320174009804d008e1f5c279874d0a721b348c781b30dd63cf40e48f3a8027004c02387d709e6013c32d801b0e9a14e436680770112361c03581c9250206ca03bc037009e006409c804700ee0e1c0d980fd05520b0a03bc09f01a2029c1618fe5022d006e00c8167012d004e02387d70032059c04b804f003201fc32d807709e614e400d86cd00d606cc1538169002501ae3a68037008e16fc0b1907500b240ec20480831e5101760e38018809f00640b380170e6d006609c8047009e152c8c78f67036600842bd85850dd6015c02e836f0032125c38c867f055e1b04152807907fe12f4107913280bb463c0108057036601741ff82c3031a45fc1208497055e081a02ec739005d0066057917f00320b0a027c139008e070c8c7805703661f5c048801f03ea0c842fe4047801e007600e804f008e13ec0e384f2809f01740278047003a1cdc8c78271012e0fe202ec04f008e071c8c78575019e074c0d9404f808e0074003804f00ba0f3407781c7054a15d426d85fd0da6076202ec0c9038e15d477684da809f001c390801d0286011e00e809100ae02a40e1804f231e011c152802f092e02bc00c4047a31e06cc04880570152167c120810503860ffc1618047101617fa023c689008d013e048804f0c76015c0e18241000e092430c8721057200bc18582c30c6e4b343de404f8122015c0e18241055e125c0578df50f061ecc02b81c3055e125c15492570585007600e80570e6e070c02e8367009e0f6c096921102a248f437382c303ee1cf2027c01d0e6e013c097814b003a015c0e1813a80bb007439b80a9014207ac02b83b300ba09240e18043017606ca02ec35b0c89013e00e8737055e013c1528206809f007439b82af00ae070c022c0430366026c08640438502048c0a2401d802e0abc0508017016e007429c80390142005c05b854b01fe045409383bd056e06c41ac80810172050200ec017016e02840e3801f017e12e43bb801d06b200e200dc3a1075a14e200bc3f30086011402780e9038e033c00f8017077a007401c9177010203ca00bc04f01d20f3400f85b70bfa0e8c24984fb0686141c1f085750fb20ad47ab83dd0b1a1d048808687002e0c140d780ad0b7e01748bd801a802f007c2c6838b071a005c02e8579017a0fc40ae90e702b6006a00bc3dd002e002c06992830cb9010e022804f00863e7415b806b0361010e027804501d2152c02183c500d70ef401782b48087013c022816700d6028407f801d038a14e407c80430072463c040831307fe05d2035c04f073201f40b3804501c608c482782b525160dcc6974045809e02fc1f98045003e071c152811e808b013c02280b300d504760df81c71505046e772848d1e3104661a68a6e8227044c76a8d5b04023b2a089c113000607a477941139ac607846b640758bb601d400a8fc4808f3d5c0234029805219a4541410f8d5a068a066cb47173e07e456c403b807604cc3488dfe80bf28ec5238a41148615ac2ce805e80eb1774208848480af012439b80cd063201d417480570052043c157830c821f012408d8380819b01241c0873700ea0ba41e580570052028415785e1061a081c1d384230b8901d602b80290502155c03a82af061a0124098838080eb0a042ab805700520964024838103024d0418c405780920e0412f80570b8a043c18c873706b64624066850d00e9043e024838100ae17149a0918f0aad015e180800700920e0419e804907020f241808056820f1b3410a40fd8d9a1792077c0fd021e152a067c737012e12e2049c689019e49ec40280928107135429a4079838601e201bc0490242139c27180370106071c00f8091016704740a64083810602cc320802e816701ac00f84d1073201f4260806b0192007c29a83b701660462041c06b003e02841de80ff0a72) (ReplayFast.packedGroup 6 0x1be43758009000a011400780bf0059003e06b80751da208f478340098006020c067817d00321be4004400d809206ca004c6eb00e20152002c00900ce000c0218005021e06cc013801b031e093c37c8010800b000c9a18f690006010c0028059010200f42f9400980920024006800f00062184215842926863da441d800b0bb60abc1288199083604943bd400f800606cc00780ec802303d406281f1036a01aa007c00d025e068c0208009010a003c00181d708361be42aa80050246120a007c00d025e068c02084190c3a039c0f1400d8012000c094803f049a0032004c0e70006010c07e808d0012003c0088197021a019401982c901e10046021914500d2011a007c00d00b2066c039885a801300247bd804b03c603dc02180050062407434f8f1c801306740209206800b0014009803f00ba026a002c0030042016c008809a8007024c0688003000a00243aa802d0965002605686b1014d000e0078009000a00943588002804b0024358800502a6047a007c6af00130024002800f004a00347e390a1020a00148c7809301fa03fc2eb819b25ce0d9c8614025800a003c01a8032801f0164052803e801302442778519000a463c04980090c7203ea004c0050126003c0678008801f04b428a8471001d00260968125012213bc28c8025000a463c049842d1f8a016400a81570d3a011405a903d0dfa14ea002c037014e042c0518005033a066c004854101420164025933300dd00260d1847500960142002c03701fa010c0458005083e04540ac86ad0011029620f80048147042c01b80a700da054c07f801901421b6c02c86930839028601b812e812b1c243898dd281031a9c05d4063834601642f9811703661bac0d190d500b217cc1048021010208d486285db01e602840258063010f03940708d72810317cc06180eb0d063eca031cdab1a3637646c88da11ba618a425382230c02018a03ec07d139606fc00b8a3a80fb005c0e181c7136100a60e381bf00522a2a011c0110045014e21584290bb6014a03ac0d71e0101c60388d6903fa3602038c201037a3c1a035c6eb1e01019e02b804280bb0244008820c800701740018f3104863b8a02dc0c3085501566bd8f2f040a3c02027c1bf038e2982023c0e7035201541078ef2806704bc01f402b808e1cd401584ef012602442c7807508321e540058032808f1afc20a802d082e176c8de81a2807f040c03e400d8226013c089800d1aba072c6b2403d814e1cd40944031a60a053c025819c80271ab43578042801b044c0f9823b1d990026049802f01fa11cc05086db0a8500160048005011e054c358811e8013001404780c8800b024c2928167004e00240238081007a041409180f7020e001432680310026003404a822d228a08f48d8803f026204d40cb8e0700b61504043401380ce1934049802f0026011c0138eb103c6463c9364067812600bc00980fd008e009c045864d012603947b39057230e49b4038806b014900c60028081007a002406c802700ce022c01380df01ca028c01880710e2637b2051cdaf00e2379a033ce9b0e263b52018c7131b7d0016040803d001203f405880cb1d9e17640918ee5019a393430380271d3a024c01780130b02010c08280470a4a059c04580e30a82065c70f812b1dce1b7c03382cb02023a0c1098303000a1e440e8803104be028c6e04005a1160012080c027032e07fc088907c81c73b7401380e31d39033676e80271d3a03342a080e38e163ba2066c0271d3a065c117812b1dcd032e040803d025d02c6040803d001203f406c80b108d2172a058c08b01ee048c0838047004e11cc21280b101c64d4c8c79215230e08bc03880cd0196122c08d40cd820203947888e87019a3c6a080cda91b9e375c066c5010199038e04580e2816304040c580b1231e024c0178013020a011c93681268203009c90a40d9810200f4064c0fd0bb1020601391f1230d00f60138081007a4852043c363010e06943848dd2810f0884520818301a228fa040c0370129019e178872e808f024c04880a709de087c36a810d01020252004c0930012029c10f84008013010402386210012019a023c093008204040498133029e011c7298e5101921b1c3868e54808f024c09983fb004e021c751804701b20324363870d1d4d03661fd8133004e011c7518041241e06d46f48ea104d603646d84087812601040438101801a483c0804087827604e40a780930266009c043846d0192048407e86c70316056430182fb1e0a381409b8e8482771c4c09cc14f0266010477e813b1c06062c08a80fd08da3d9409c413b812604cc0a78efd0082009c07c920701921b1c09cc70f1dfd04de16982130a0904ce02080692369028e06080c70146041a081c103036a04c2081c13303de040c767413382663b5a006c00d002a025209acead047a3aaa099c1e11de904c603e81fd047a3b2a097c6ad00850146309806680670244019800d00a104b6277810c82571c443878edc824f062c0c88093007a05740db82a1256e04da091c6a7008503c619580f1085d01f603e8ed51d9a07c476e407d80fa3bcc0f38f1080fb072c1168efc800f01f40034121827e001a08fc161000d02c60588006822f05b40034115848a001a019c033000d04368208006821709f40034107a06a001a082c327000d03fe173800680cf))) (q (q (ReplayFast.packedGroup 4 0x42dc35380148003020c004800d0042006c05b817f01720234009801700060a64353801506e20c6c37580290001005600a92d50052086200ac0290439003604180d08017004c005800500063dac0d1400b8006026400b801b000a010c07b80130346016400680d1012610ac029801500160a9435380c11e390086001807c8037012404180170006034400f811d0ab2013a00cc0490111004637587ef01ba05ac695400f802e0472002c0370006011400f807f017a00dc00180490d62003c04c9081047e0aa441a8003006e0114041801f019e00e40db80af013e0244238839105ea0012007c0370006011400f804d0d6235f2006c0590056068a002c6df037e071c00240098006001e068801e800b046401d4003800a006400780030df200dc074800701ca1ab47584007801a001400181170dd600dc041800701a2025c074800f0012023c00880190df236e435680951bb1004600c86f901aa4b6437581090022017c2a98aa105362a12008c1c30aa601da004c0050006006437c803701060344074800d022e1ab4004400f800a03a400180190df200dc041809701a201b435680628013035437582350ad2021c8058d1a800b0014357800d00060014004901f008a1cd47b486eb041e3cbc77082431af50036001800c8013000c00680190006) (ReplayFast.packedGroup 3 0x6fc53b400180920004003c1c701060022000c0830006001c0418341001a000410886ed001e004c0be855d027a00540698bc512a2002c74983d1054e21e443d913316ce4ac43e385f7060e1e047d286c9077a03bc1c182bd0aee18a429b80b301f2091c03080ab0312210c06d807b013a188a00ac00d002605f409e855d0dda006431585368027003c00280a70152002a007c00d000a06fc859815f15150036002808d0085002e0e380788003012400080050106008c00080050036000c00f800f054a005c06384d507de3732000c01b054a00340418009003605fc05c808d0026005c0018021000206cc0b1800b06e2)) (q (ReplayFast.packedGroup 1 0x5f400380050006010c017809701a2015c00e801f037e002c54580dd0d9600440bc837502c900060418007000200140018043005e015c00e918f140a) (ReplayFast.packedGroup 0 0x418001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27896 : (runProg 6 (evenMask 217) (s27896,get4 s27896 0) p27896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h79 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z4986,Z967,Z967⟩,⟨Z1734,Z5996,Z1734,Z1734⟩,⟨(R u49 Z2526 49),Z7246,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z160 8),Z4050,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1140,Z5138,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6416,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2776 120),Z7586,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z475,Z4378,Z475,Z475⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨Z2150,Z6701,Z2150,Z2150⟩,⟨(R u60 Z3054 60),(R Z7780 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4593,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1475 29),Z5636,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),Z6872,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z5022,Z1004,Z1004⟩,⟨(R u39 Z1770 39),Z6072,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),Z7362,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4115,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,Z5176,Z1200,Z1200⟩,⟨Z1960,Z6524,Z1960,Z1960⟩,⟨(R u120 Z2878 120),Z7697,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z499,Z4447,Z499,Z499⟩,⟨Z1406,Z5497,Z1406,Z1406⟩,⟨Z2187,Z6746,Z2187,Z2187⟩,⟨Z3158,Z7810,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4674,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),Z5674,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6957,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1028 88),Z5081,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1825,Z6156,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z7514,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4162,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z5352,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z6588,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2946,(R Z7722 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z534 u15 15),Z4496,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u60 Z1423 60),Z5537,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2235,(R Z6811 u108 108),Z2235,Z2235⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7840,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z789 16),Z4914,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1534 93),Z5732,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,Z6995,Z2435,Z2435⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1102,Z5104,Z1102,Z1102⟩,⟨Z1847,Z6252,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z7542,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4288,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1333,Z5397,Z1333,Z1333⟩,⟨Z2067,(R Z6645 u108 108),Z2067,Z2067⟩,⟨(R Z2996 u124 124),(R Z7752 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4535,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z5593,Z1447,Z1447⟩,⟨Z2255,(R Z6847 u64 64),Z2255,Z2255⟩,Z3339⟩,⟨⟨Z905,Z4961,Z905,Z905⟩,⟨(R (R Z1628 u24 24) u64 64),Z5802,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7036 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,Z4993,Z984,Z984⟩,⟨Z1749,Z6012,Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z7275 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z177,Z4078,Z177,Z177⟩,⟨(R Z1169 u24 24),Z5143,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1927,Z6432,Z1927,Z1927⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7611 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z482,Z4399,Z482,Z482⟩,⟨Z1382,Z5457,Z1382,Z1382⟩,⟨Z2156,(R Z6712 u64 64),Z2156,Z2156⟩,⟨(R u60 Z3061 60),(R Z7786 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z589,Z4602,Z589,Z589⟩,⟨(R u93 Z1484 93),Z5653,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z6883 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R Z1011 u24 24),Z5036,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1812 u103 103),Z6088,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R Z7377 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u77 77),Z4135,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5314,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1967,Z6540,Z1967,Z1967⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7704 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z503,Z4452,Z503,Z503⟩,⟨Z1410,Z5514,Z1410,Z1410⟩,⟨Z2198,Z6766,Z2198,Z2198⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7816 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z714,Z4687,Z714,Z714⟩,⟨(R u29 Z1505 29),Z5693,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6965,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1032 88),Z5088,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1829,Z6184,Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R Z7521 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z298,Z4168,Z298,Z298⟩,⟨Z1304,Z5358,Z1304,Z1304⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6601 u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u60 Z2957 60),(R Z7732 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u79 Z539 79),Z4516,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1427,Z5554,Z1427,Z1427⟩,⟨(R Z2239 u108 108),Z6829,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3306,Z7846,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4940,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1554 29),Z5741,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z7013,Z2469,Z2469⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),Z5109,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,Z6284,Z1854,Z1854⟩,⟨Z2754,(R Z7546 u108 108),Z2754,Z2754⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4308,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1344,Z5418,Z1344,Z1344⟩,⟨(R (R Z2078 u72 72) u103 103),Z6660,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z3002 60),Z7757,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z567,Z4553,Z567,Z567⟩,⟨Z1456,Z5602,Z1456,Z1456⟩,⟨(R u60 Z2259 60),Z6854,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3355⟩,⟨⟨Z923,Z4968,Z923,Z923⟩,⟨(R Z1655 u80 80),Z5841,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z7119,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z5002,Z989,Z989⟩,⟨Z1755,(R Z6028 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z7290,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4084,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1173 u24 24),Z5152,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,(R Z6448 u64 64),Z1943,Z1943⟩,⟨(R u120 Z2867 120),(R Z7622 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z488,Z4422,Z488,Z488⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨Z2160,Z6721,Z2160,Z2160⟩,⟨(R u60 Z3068 60),(R Z7797 u108 108),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z605,Z4651,Z605,Z605⟩,⟨(R u93 Z1489 93),Z5658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6915,Z2329,Z2329⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1020 88),Z5045,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1817 u103 103),(R Z6100 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z7395,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4144,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5331,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1971,Z6556,Z1971,Z1971⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7710,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z507,Z4470,Z507,Z507⟩,⟨Z1414,Z5521,Z1414,Z1414⟩,⟨(R Z2210 u47 47),Z6797,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3205,(R (R Z7822 u64 64) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4905,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),Z5710,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z6983,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1039,Z5092,Z1039,Z1039⟩,⟨Z1833,(R Z6208 u108 108),Z1833,Z1833⟩,⟨(R u60 Z2642 60),(R Z7532 u108 108),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u79 Z340 79),Z4182,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1317,Z5373,Z1317,Z1317⟩,⟨Z2030,Z6616,Z2030,Z2030⟩,⟨(R u60 Z2962 60),Z7739,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u79 Z544 79),Z4525,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u60 Z1431 60),Z5572,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2244,Z6833,Z2244,Z2244⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4952,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5768,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7019 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z5117,Z1127,Z1127⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,⟨(R u120 Z2763 120),(R Z7556 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,Z5432,Z1352,Z1352⟩,⟨(R u109 Z2115 109),Z6676,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z3018 63),(R Z7768 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 Z572 16),Z4564,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R Z1464 u124 124),Z5610,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2298 45),Z6858,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3392⟩,⟨⟨Z932,Z4973,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5960,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7151 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z997,Z5007,Z997,Z997⟩,⟨Z1761,Z6052,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z7313 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4102,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1180 88),Z5160,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1949,(R Z6508 u108 108),Z1949,Z1949⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7688,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z495,Z4432,Z495,Z495⟩,⟨Z1395,Z5476,Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z6726,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7803,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4656,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1495 93),Z5666,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z6951,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z5075,Z1024,Z1024⟩,⟨Z1821,Z6136,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7495,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z4151,Z282,Z282⟩,⟨(R u29 Z1255 29),Z5343,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6572,Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R Z7716 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z511,Z4487,Z511,Z511⟩,⟨Z1418,Z5532,Z1418,Z1418⟩,⟨(R Z2215 u47 47),(R Z6805 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3209,(R Z7830 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4909,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1530 93),Z5718,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z6990,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z5097,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6224,Z1837,Z1837⟩,⟨(R u120 Z2666 120),(R Z7538 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4270,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1327,Z5383,Z1327,Z1327⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6632 u108 108),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2991,Z7743,Z2991,Z2991⟩⟩,⟨⟨Z548,Z4530,Z548,Z548⟩,⟨Z1441,Z5588,Z1441,Z1441⟩,⟨Z2249,Z6839,Z2249,Z2249⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4956,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5781,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z7025,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3883,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u88 Z1134 88),Z5128,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1868 u108 108),Z6392,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2772 120),Z7580,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨Z1356,Z5438,Z1356,Z1356⟩,⟨(R u109 Z2128 109),(R Z6688 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7774,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z577 16),Z4571,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1470 29),Z5620,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6866 u108 108),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3417⟩,⟨⟨Z941,Z4980,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5977,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R Z7172 u64 64),Z2522,Z2522⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,Z4989,Z970,Z970⟩,⟨Z1735,Z6000,Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R Z7258 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z165,Z4051,Z165,Z165⟩,⟨Z1146,Z5139,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z6420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z7591,Z2778,Z2778⟩⟩,⟨⟨Z476,Z4379,Z476,Z476⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨Z2151,Z6704,Z2151,Z2151⟩,⟨(R u60 Z3055 60),(R (R Z7781 u64 64) u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4595,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1477 29),Z5638,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6873 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z5023,Z1005,Z1005⟩,⟨Z1789,(R Z6076 u108 108),Z1789,Z1789⟩,⟨Z2575,Z7364,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z4128,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1229 88),Z5178,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1962,Z6528,Z1962,Z1962⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7698 u108 108),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z500,Z4448,Z500,Z500⟩,⟨Z1407,Z5501,Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z6753,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7811 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z671,Z4675,Z671,Z671⟩,⟨(R u29 Z1502 29),Z5675,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),(R Z6958 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,Z5082,Z1029,Z1029⟩,⟨Z1826,Z6160,Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z7516,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4163,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),Z5353,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1989 39),Z6592,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u60 Z2947 60),Z7725,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z535 u15 15),Z4507,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1424,Z5540,Z1424,Z1424⟩,⟨(R Z2236 u108 108),Z6812,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7841 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4915,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1535 93),Z5733,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u16 Z2448 16),(R Z7002 u108 108),(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5105,Z1114,Z1114⟩,⟨Z1848,(R Z6268 u108 108),Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z7543,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4292,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1335,Z5398,Z1335,Z1335⟩,⟨(R u120 Z2068 120),(R Z6648 u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2997,(R (R Z7753 u64 64) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z557 79),Z4536,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1450,Z5596,Z1450,Z1450⟩,⟨(R u60 Z2256 60),Z6848,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3341⟩,⟨⟨Z906,Z4964,Z906,Z906⟩,⟨(R u88 Z1641 88),Z5805,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2510 113),Z7084,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z4995,Z985,Z985⟩,⟨Z1750,Z6016,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z7276 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,Z4079,Z182,Z182⟩,⟨(R Z1170 u24 24),Z5146,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,Z6436,Z1936,Z1936⟩,⟨(R u120 Z2817 120),(R Z7612 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z483,Z4402,Z483,Z483⟩,⟨Z1383,Z5458,Z1383,Z1383⟩,⟨Z2157,Z6717,Z2157,Z2157⟩,⟨(R u60 Z3062 60),Z7789,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z593,Z4603,Z593,Z593⟩,⟨(R u93 Z1485 93),Z5654,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6908,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1015 u24 24),Z5037,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1813 u103 103),Z6092,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),(R Z7380 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z4138,Z247,Z247⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5317,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1968,(R Z6544 u108 108),Z1968,Z1968⟩,⟨(R u120 Z2883 120),(R Z7705 u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z504,Z4462,Z504,Z504⟩,⟨Z1411,Z5515,Z1411,Z1411⟩,⟨Z2199,Z6770,Z2199,Z2199⟩,⟨(R Z3183 u61 61),(R Z7817 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4702,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5696,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z6969,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1033 88),Z5089,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1830,Z6192,Z1830,Z1830⟩,⟨Z2626,Z7523,Z2626,Z2626⟩⟩,⟨⟨(R Z299 u72 72),Z4170,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,Z5364,Z1307,Z1307⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6604 u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z2958 60),Z7733,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z541,Z4518,Z541,Z541⟩,⟨(R u60 Z1428 60),Z5566,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2240 u108 108),Z6830,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u120 Z3310 120),(R Z7848 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 Z796 16),Z4941,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),Z5745,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,Z7014,Z2475,Z2475⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1122 88),Z5110,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1856,Z6288,Z1856,Z1856⟩,⟨(R Z2755 u56 56),(R Z7549 u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z406,Z4324,Z406,Z406⟩,⟨Z1347,Z5422,Z1347,Z1347⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7758 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z568,Z4555,Z568,Z568⟩,⟨(R Z1461 u124 124),Z5603,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2261 60),(R Z6855 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3357⟩,⟨⟨Z926,Z4969,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5845,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7127 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,Z5003,Z991,Z991⟩,⟨Z1756,Z6032,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z7291 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4087,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1175 88),Z5155,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1945,Z6496,Z1945,Z1945⟩,⟨(R u120 Z2868 120),Z7625,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z489,Z4424,Z489,Z489⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨Z2161,Z6722,Z2161,Z2161⟩,⟨(R u60 Z3072 60),(R Z7800 u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4652,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5661,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6946,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1021 88),Z5049,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1818,Z6120,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z7490,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4146,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5335,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1972,Z6560,Z1972,Z1972⟩,⟨(R u120 Z2887 120),(R Z7711 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z508,Z4471,Z508,Z508⟩,⟨Z1415,Z5523,Z1415,Z1415⟩,⟨(R Z2211 u47 47),Z6798,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3206,(R Z7824 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R Z722 u77 77),Z4906,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1510 29),Z5711,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z6984,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u60 Z2648 60),Z7533,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u79 Z343 79),Z4183,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1321,Z5375,Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z6620,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2965,(R Z7740 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z545 79),Z4526,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u60 Z1432 60),Z5575,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2245 60),Z6834,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4953,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5769,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2485 u80 80),(R Z7020 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,Z5120,Z1131,Z1131⟩,⟨(R Z1865 u108 108),Z6360,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2764 120),Z7559,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4343,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5433,Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6680,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,(R Z7769 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z573,Z4566,Z573,Z573⟩,⟨(R Z1465 u124 124),Z5612,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2299 45),Z6861,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨Z933,Z4974,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5964,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7156 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z5010,Z998,Z998⟩,⟨Z1762,Z6060,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z7318,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z193 u72 72),Z4103,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1181 88),Z5163,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1954,Z6512,Z1954,Z1954⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7689,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z496,Z4435,Z496,Z496⟩,⟨Z1396,Z5488,Z1396,Z1396⟩,⟨(R Z2184 u108 108),Z6729,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7805,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4666,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5667,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6952 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5077,Z1025,Z1025⟩,⟨Z1822,Z6140,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z7496,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z4152,Z290,Z290⟩,⟨(R u29 Z1261 29),Z5345,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,(R Z6576 u108 108),Z1976,Z1976⟩,⟨(R u113 Z2928 113),Z7718,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1419,Z5533,Z1419,Z1419⟩,⟨Z2229,Z6807,Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7831 u64 64) u108 108),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4910,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1531 93),Z5719,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6991 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z5100,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z6228,Z1838,Z1838⟩,⟨(R u120 Z2673 120),(R Z7539 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4274,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1328,Z5384,Z1328,Z1328⟩,⟨(R u8 Z2043 8),(R Z6636 u108 108),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2993 u124 124),(R Z7747 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4531,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1442,Z5589,Z1442,Z1442⟩,⟨(R u60 Z2250 60),Z6840,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4957,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5796,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2506 113),Z7029,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3884,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u88 Z1135 88),Z5129,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1869 u108 108),(R Z6400 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2773 120),Z7582,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z465,Z4351,Z465,Z465⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨Z2133,Z6692,Z2133,Z2133⟩,⟨(R Z3049 u124 124),(R Z7775 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4572,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1471 29),Z5623,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),(R Z6867 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3418⟩,⟨⟨Z959,Z4981,Z959,Z959⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z7207,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,Z4991,Z979,Z979⟩,⟨Z1736,(R Z6004 u108 108),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z7259,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z175,Z4052,Z175,Z175⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R Z6424 u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z7599,Z2785,Z2785⟩⟩,⟨⟨Z478,Z4383,Z478,Z478⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨Z2152,(R Z6705 u64 64),Z2152,Z2152⟩,⟨(R u60 Z3056 60),Z7784,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4596,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1480 29),Z5641,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),Z6876,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z5024,Z1009,Z1009⟩,⟨Z1799,Z6080,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R Z7370 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5181,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1963,(R Z6532 u64 64),Z1963,Z1963⟩,⟨(R u120 Z2880 120),Z7699,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z501,Z4450,Z501,Z501⟩,⟨Z1408,Z5510,Z1408,Z1408⟩,⟨Z2189,Z6755,Z2189,Z2189⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7814 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4676,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),Z5688,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),Z6960,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5083,Z1030,Z1030⟩,⟨Z1827,(R Z6168 u64 64),Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z7517,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4166,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z5354,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),Z6596,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 Z2949 60),Z7730,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z536,Z4514,Z536,Z536⟩,⟨Z1425,Z5546,Z1425,Z1425⟩,⟨(R Z2237 u108 108),Z6813,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u120 Z3304 120),(R Z7842 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4916,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1536 93),Z5736,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u16 Z2453 16),Z7010,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),Z5106,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,Z6272,Z1850,Z1850⟩,⟨Z2734,Z7544,Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4294,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1337,Z5403,Z1337,Z1337⟩,⟨(R u120 Z2070 120),(R (R Z6652 u64 64) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2998 u124 124),Z7754,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z562,Z4546,Z562,Z562⟩,⟨Z1451,Z5599,Z1451,Z1451⟩,⟨Z2257,(R Z6849 u108 108),Z2257,Z2257⟩,Z3351⟩,⟨⟨Z907,Z4966,Z907,Z907⟩,⟨(R u88 Z1647 88),Z5809,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2511 113),Z7087,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,Z4997,Z986,Z986⟩,⟨Z1751,Z6020,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z7281,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z4080,Z183,Z183⟩,⟨(R Z1171 u24 24),Z5150,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1937,Z6440,Z1937,Z1937⟩,⟨(R u120 Z2820 120),(R Z7616 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z485,Z4403,Z485,Z485⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨Z2158,Z6718,Z2158,Z2158⟩,⟨(R u60 Z3066 60),Z7794,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z594,Z4604,Z594,Z594⟩,⟨(R u93 Z1486 93),Z5656,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6909,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1016 88),Z5040,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1814 u103 103),Z6093,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z7386,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z257,Z4142,Z257,Z257⟩,⟨(R u88 Z1238 88),Z5318,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1969,Z6548,Z1969,Z1969⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7706,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z505,Z4463,Z505,Z505⟩,⟨Z1412,Z5516,Z1412,Z1412⟩,⟨Z2203,Z6793,Z2203,Z2203⟩,⟨Z3195,(R Z7820 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4703,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5700,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),(R Z6970 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1034 88),Z5090,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1831,Z6200,Z1831,Z1831⟩,⟨Z2628,Z7525,Z2628,Z2628⟩⟩,⟨⟨Z300,Z4171,Z300,Z300⟩,⟨Z1309,Z5367,Z1309,Z1309⟩,⟨(R (R u39 Z2002 39) u47 47),Z6608,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u60 Z2959 60),(R Z7734 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z542,Z4519,Z542,Z542⟩,⟨(R u60 Z1429 60),Z5567,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2241,Z6831,Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7852 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4942,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5756,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2482 u108 108),(R Z7015 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1124 88),Z5113,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1857,(R Z6292 u64 64),Z1857,Z1857⟩,⟨(R Z2757 u56 56),(R Z7550 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5424,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z6668,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7761,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z569,Z4556,Z569,Z569⟩,⟨(R Z1462 u124 124),Z5606,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2262 60),(R Z6856 u108 108),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3359⟩,⟨⟨Z930,Z4970,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7130 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z5005,Z992,Z992⟩,⟨Z1759,Z6036,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z7311,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4095,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1177 88),Z5158,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1946,Z6500,Z1946,Z1946⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7630,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨Z1391,Z5474,Z1391,Z1391⟩,⟨Z2162,Z6723,Z2162,Z2162⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7801 u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4654,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5663,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6948,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1022 88),Z5073,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1819,Z6128,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z7493,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z4147,Z267,Z267⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5340,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1973,Z6564,Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R Z7712 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z509,Z4475,Z509,Z509⟩,⟨Z1416,Z5526,Z1416,Z1416⟩,⟨(R Z2212 u47 47),(R Z6799 u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3207,(R Z7825 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4907,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1527 93),Z5712,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R Z6985 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1056 29),Z5095,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,Z6216,Z1835,Z1835⟩,⟨(R Z2651 u56 56),Z7536,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4256,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6624,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2978,(R Z7741 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z546,Z4527,Z546,Z546⟩,⟨(R u60 Z1433 60),Z5579,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2246,Z6836,Z2246,Z2246⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4954,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),Z5772,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7022,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1132 88),Z5122,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1866 u108 108),(R Z6376 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2769,Z7564,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),Z4347,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5434,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6681,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7770,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4567,Z574,Z574⟩,⟨(R u29 Z1468 29),Z5615,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R Z6862 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3412⟩,⟨⟨Z934,Z4977,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5968,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z7165,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z5016,Z999,Z999⟩,⟨Z1763,Z6064,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z7323,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z218,Z4104,Z218,Z218⟩,⟨(R u88 Z1184 88),Z5172,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1956,Z6516,Z1956,Z1956⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7691,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z497,Z4442,Z497,Z497⟩,⟨Z1400,Z5489,Z1400,Z1400⟩,⟨(R Z2185 u108 108),(R Z6730 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7806,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4667,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5670,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2335 45),Z6953,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1026 88),Z5078,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1823,Z6148,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z7498,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,⟨(R u29 Z1266 29),Z5347,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1983 39),Z6580,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2933 113),Z7720,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z522,Z4494,Z522,Z522⟩,⟨(R u60 Z1420 60),Z5535,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,Z6809,Z2230,Z2230⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7832 u64 64) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4911,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1532 93),Z5720,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6993,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,Z5102,Z1091,Z1091⟩,⟨Z1840,(R Z6232 u64 64),Z1840,Z1840⟩,⟨(R Z2678 u124 124),Z7540,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4276,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1329,Z5385,Z1329,Z1329⟩,⟨(R u8 Z2045 8),(R Z6640 u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2994 u124 124),(R Z7748 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1444,Z5591,Z1444,Z1444⟩,⟨(R u60 Z2252 60),(R Z6841 u108 108),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4959,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5797,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2507 113),Z7034,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3885,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u88 Z1137 88),Z5132,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1870 u108 108),Z6408,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2774 120),Z7583,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z471,Z4352,Z471,Z471⟩,⟨Z1358,Z5443,Z1358,Z1358⟩,⟨Z2136,Z6696,Z2136,Z2136⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7776 u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z579,Z4583,Z579,Z579⟩,⟨(R u29 Z1473 29),Z5632,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R (R Z6868 u64 64) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3422⟩,⟨⟨Z960,Z4982,Z960,Z960⟩,⟨Z1723,Z5988,Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z7241 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3686,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z983,Z4992,Z983,Z983⟩,⟨Z1737,Z6008,Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R Z7265 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,Z4071,Z176,Z176⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨Z2787,Z7606,Z2787,Z2787⟩⟩,⟨⟨Z481,Z4395,Z481,Z481⟩,⟨Z1380,Z5455,Z1380,Z1380⟩,⟨Z2154,(R Z6708 u64 64),Z2154,Z2154⟩,⟨(R u60 Z3060 60),Z7785,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z585,Z4599,Z585,Z585⟩,⟨(R (R u29 Z1483 29) u61 61),Z5645,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),(R Z6882 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1010 u24 24),Z5027,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1800,Z6084,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z7375,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1232 88),Z5185,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1965,Z6536,Z1965,Z1965⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7702,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z502,Z4451,Z502,Z502⟩,⟨Z1409,Z5512,Z1409,Z1409⟩,⟨Z2197,(R Z6757 u108 108),Z2197,Z2197⟩,⟨(R (R Z3181 u61 61) u64 64),Z7815,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z696,Z4686,Z696,Z696⟩,⟨(R u29 Z1504 29),Z5691,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6963,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,Z5086,Z1031,Z1031⟩,⟨Z1828,Z6180,Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z7520,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4167,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),Z5357,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6600 u64 64),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u60 Z2950 60),(R Z7731 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z537 u15 15),Z4515,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u60 Z1426 60),Z5552,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2238 u108 108),(R Z6817 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u120 Z3305 120),Z7844,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4919,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1553,Z5738,Z1553,Z1553⟩,⟨(R (R Z2456 u47 47) u64 64),Z7011,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z5108,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,Z6280,Z1851,Z1851⟩,⟨Z2743,(R Z7545 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4296,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1343,Z5410,Z1343,Z1343⟩,⟨(R u120 Z2073 120),Z6656,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2999,Z7756,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4547,Z565,Z565⟩,⟨Z1453,Z5601,Z1453,Z1453⟩,⟨(R u60 Z2258 60),Z6850,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3352⟩,⟨⟨Z920,Z4967,Z920,Z920⟩,⟨(R u88 Z1650 88),Z5838,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2512 113),Z7118,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z5000,Z988,Z988⟩,⟨Z1753,Z6024,Z1753,Z1753⟩,⟨(R u113 Z2549 113),Z7285,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z4083,Z187,Z187⟩,⟨(R Z1172 u24 24),Z5151,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1940,Z6444,Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),Z7618,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z486,Z4404,Z486,Z486⟩,⟨Z1385,Z5462,Z1385,Z1385⟩,⟨Z2159,Z6720,Z2159,Z2159⟩,⟨(R u60 Z3067 60),(R Z7796 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z599,Z4615,Z599,Z599⟩,⟨(R u93 Z1488 93),Z5657,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6914,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z5042,Z1017,Z1017⟩,⟨Z1815,Z6096,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z7390,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z261 8),Z4143,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5322,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1970,Z6552,Z1970,Z1970⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7709,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z506,Z4464,Z506,Z506⟩,⟨Z1413,Z5519,Z1413,Z1413⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,⟨Z3197,(R Z7821 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4704,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z5708,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6982,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1035,Z5091,Z1035,Z1035⟩,⟨Z1832,Z6204,Z1832,Z1832⟩,⟨(R u60 Z2637 60),Z7531,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4172,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1310,Z5368,Z1310,Z1310⟩,⟨(R (R u39 Z2003 39) u47 47),Z6612,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u60 Z2961 60),Z7735,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u79 Z543 79),Z4520,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1430,Z5570,Z1430,Z1430⟩,⟨Z2243,(R Z6832 u108 108),Z2243,Z2243⟩,Z3317⟩,⟨⟨(R u16 (R Z800 u15 15) 16),Z4947,(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u29 Z1564 29),Z5759,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7016 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1125 88),Z5116,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1860,Z6349,Z1860,Z1860⟩,⟨(R u120 Z2762 120),Z7552,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R Z6672 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),(R Z7767 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4563,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R Z1463 u124 124),Z5608,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2264,Z6857,Z2264,Z2264⟩,Z3366⟩,⟨⟨Z931,Z4972,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5956,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z7150,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z5006,Z993,Z993⟩,⟨Z1760,Z6049,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z7312,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z4099,Z191,Z191⟩,⟨(R u88 Z1179 88),Z5159,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1948,Z6504,Z1948,Z1948⟩,⟨(R u120 Z2871 120),(R Z7632 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z492,Z4427,Z492,Z492⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨Z2182,Z6725,Z2182,Z2182⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7802 u64 64) u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4655,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5665,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6950,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5074,Z1023,Z1023⟩,⟨Z1820,Z6132,Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R Z7494 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z4148,Z281,Z281⟩,⟨Z1254,Z5342,Z1254,Z1254⟩,⟨Z1974,(R Z6568 u64 64),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R Z7715 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z4476,Z510,Z510⟩,⟨(R u60 Z1417 60),Z5527,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2214 u47 47),Z6800,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3208,(R Z7828 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4908,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1529 93),Z5715,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6989,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),Z5096,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1836,Z6220,Z1836,Z1836⟩,⟨(R u120 Z2660 120),Z7537,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4268,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1323,Z5380,Z1323,Z1323⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z6628 u64 64),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2989,Z7742,Z2989,Z2989⟩⟩,⟨⟨Z547,Z4528,Z547,Z547⟩,⟨Z1440,Z5587,Z1440,Z1440⟩,⟨(R u60 Z2248 60),(R Z6838 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4955,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5774,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7024,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u88 Z1133 88),Z5127,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1867,Z6380,Z1867,Z1867⟩,⟨(R u120 Z2771 120),(R Z7566 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4348,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6684,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7771,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4568,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1469 29),Z5618,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),(R Z6863 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3413⟩,⟨⟨Z936,Z4979,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5976,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7169 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,Z5019,Z1003,Z1003⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z7356,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4114,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z5173,Z1186,Z1186⟩,⟨Z1957,Z6520,Z1957,Z1957⟩,⟨(R u120 Z2877 120),(R Z7696 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z498,Z4444,Z498,Z498⟩,⟨Z1403,Z5494,Z1403,Z1403⟩,⟨(R Z2186 u108 108),Z6735,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7807 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4668,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5673,Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6955,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1027 88),Z5079,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1824,Z6152,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z7500 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z4155,Z293,Z293⟩,⟨(R u93 Z1281 93),Z5350,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),Z6584,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2942,Z7721,Z2942,Z2942⟩⟩,⟨⟨(R Z533 u15 15),Z4495,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u60 Z1422 60),Z5536,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2232,Z6810,Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7835,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4912,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1533 93),Z5723,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6994 u108 108),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,Z5103,Z1095,Z1095⟩,⟨Z1845,Z6244,Z1845,Z1845⟩,⟨(R u49 Z2682 49),Z7541,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4280,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1330,Z5388,Z1330,Z1330⟩,⟨(R u8 Z2048 8),(R Z6644 u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2995 u124 124),(R Z7750 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4534,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1445,Z5592,Z1445,Z1445⟩,⟨(R u60 Z2254 60),Z6842,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3337⟩,⟨⟨Z894,Z4960,Z894,Z894⟩,⟨Z1606,Z5800,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z7035 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3886,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1138,Z5133,Z1138,Z1138⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6412,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2775 120),Z7585,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z472,Z4363,Z472,Z472⟩,⟨Z1359,Z5444,Z1359,Z1359⟩,⟨Z2145,(R Z6700 u64 64),Z2145,Z2145⟩,⟨(R Z3051 u127 127),(R Z7779 u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z580,Z4584,Z580,Z580⟩,⟨(R u29 Z1474 29),Z5633,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6869,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3427⟩,⟨⟨Z962,Z4985,Z962,Z962⟩,⟨Z1733,Z5992,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z7245,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27896 ok27896)
