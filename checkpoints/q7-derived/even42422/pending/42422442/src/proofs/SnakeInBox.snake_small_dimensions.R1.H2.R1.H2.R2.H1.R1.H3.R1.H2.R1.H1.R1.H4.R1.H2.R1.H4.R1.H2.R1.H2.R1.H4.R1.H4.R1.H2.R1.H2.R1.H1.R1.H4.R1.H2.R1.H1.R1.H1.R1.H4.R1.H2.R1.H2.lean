import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s17156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138546787221556) (lf 57349) (lf 57349)) (node (lf 401455) (lf 1062963870664851468) (lf 401455) (lf 401455)) (lf 15906676933) (lf 107212852920344)) (node (node (lf 1677795335) (lf 1071941932861472780) (lf 1677795335) (lf 1677795335)) (node (lf 1441187619047604256) (lf 1153049058022850582) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7449944113) (lf 16913031292)) (node (node (lf 47832446984211) (lf 138005219033120) (lf 47832446984211) (lf 47832446984211)) (node (lf 15034097864) (lf 9076861023945032040484) (lf 15034097864) (lf 15034097864)) (lf 14093884496544365527102) (lf 1135030262339436640)) (node (node (lf 11208532105) (lf 140754334302278) (lf 11208532105) (lf 11208532105)) (lf 8389402717) (lf 3547567) (lf 11677466670))) (node (node (node (lf 1597579) (lf 1144031961552699468) (lf 1597579) (lf 1597579)) (node (lf 11437260579116744491030) (lf 140747018076174) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15638257863) (lf 139648916504600)) (node (node (lf 95118293049483) (lf 1071941932995690510) (lf 95118293049483) (lf 95118293049483)) (node (lf 8412670170696942895236) (lf 1062940778772611104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13724936101522781798484) (lf 95668450803758)) (node (node (lf 2214797321) (lf 891803996086911014) (lf 2214797321) (lf 2214797321)) (node (lf 134704470204565) (lf 1044949476047650886) (lf 134704470204565) (lf 134704470204565)) (lf 3219847) (lf 16912449560)) (node (node (lf 3154485291) (lf 140754334613612) (lf 3154485291) (lf 3154485291)) (lf 794719) (lf 3457359) (lf 16912449590))) (node (node (node (lf 11074084997) (lf 882790748243132424) (lf 11074084997) (lf 11074084997)) (node (lf 1466523) (lf 882786895388737556) (lf 1466523) (lf 1466523)) (lf 16040943819) (lf 954852741669879836)) (node (node (lf 2214715405) (lf 140754333892628) (lf 2214715405) (lf 2214715405)) (node (lf 57729259986953) (lf 140750642249760) (lf 57729259986953) (lf 57729259986953)) (lf 17114783975) (lf 139648916504630)) (node (node (lf 2214830105) (lf 1130531061630828592) (lf 2214830105) (lf 2214830105)) (lf 1108007568553951382) (lf 3473693) (lf 1008923970718318616)) (node (node (lf 103915728511117) (lf 675614713043927048) (lf 103915728511117) (lf 103915728511117)) (lf 140752589652176) (lf 3539297) (lf 16912449612))) (node (node (node (lf 4764852231) (lf 698136016963354636) (lf 4764852231) (lf 4764852231)) (node (lf 12684992669) (lf 1107967979624333334) (lf 12684992669) (lf 12684992669)) (lf 1957999) (lf 1597504)) (node (node (lf 14161436819) (lf 138000520839200) (lf 14161436819) (lf 14161436819)) (node (lf 1044949476249747592) (lf 140753326932000) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2072827) (lf 116561319460940)) (node (node (lf 1351717) (lf 1062957274601717828) (lf 1351717) (lf 1351717)) (lf 1827037) (lf 3457327) (lf 1008892084880850972)) (node (node (lf 97318524477583) (lf 1153029265873731592) (lf 97318524477583) (lf 97318524477583)) (lf 1990851) (lf 3277175) (lf 94563100704812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880277192015926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532529) (lf 7305586271203111387150) (lf 532529) (lf 532529)) (lf 15369543845) (lf 94568939094040)) (node (node (lf 13490004103) (lf 1107970729880502284) (lf 13490004103) (lf 13490004103)) (node (lf 614467) (lf 747687700647411744) (lf 614467) (lf 614467)) (lf 7986913395) (lf 783720904101576748)) (node (node (lf 10134634630) (lf 792723704772952100) (lf 10134634630) (lf 10134634630)) (node (lf 5839167571) (lf 9076689893756261417008) (lf 5839167571) (lf 5839167571)) (lf 140204310388927) (lf 85766202163224)) (node (node (lf 1368201) (lf 138005085552756) (lf 1368201) (lf 1368201)) (lf 6241820701) (lf 3162439) (lf 123156980039726))) (node (node (node (lf 1089541) (lf 698136016694919176) (lf 1089541) (lf 1089541)) (node (lf 516147) (lf 1153018271159943182) (lf 516147) (lf 516147)) (lf 16040911015) (lf 10469531676)) (node (node (lf 94567463469188) (lf 140754333843470) (lf 94567463469188) (lf 94567463469188)) (node (lf 118210990497927) (lf 882802288551657504) (lf 118210990497927) (lf 118210990497927)) (lf 16980549875) (lf 10939269172)) (node (node (lf 1269907) (lf 1071947981182058534) (lf 1269907) (lf 1269907)) (node (lf 1098995421161226388) (lf 9076861042636729712710) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3514795) (lf 1144009971319816216)) (node (node (lf 26941055131685) (lf 1130538762373087342) (lf 26941055131685) (lf 26941055131685)) (lf 1040479) (lf 3211609) (lf 14227767360))) (node (node (node (lf 13221601413) (lf 114359612276744) (lf 13221601413) (lf 13221601413)) (node (lf 9224227824150015983770) (lf 1098959680723746836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7315693645) (lf 1008892084880957468)) (node (node (lf 3288604687) (lf 1062934734277804054) (lf 3288604687) (lf 3288604687)) (node (lf 7047028745) (lf 1107994367903711264) (lf 7047028745) (lf 7047028745)) (lf 16577896681) (lf 13086851136)) (node (node (lf 6509830173) (lf 1130534360165761072) (lf 6509830173) (lf 6509830173)) (lf 5839167513) (lf 3260709) (lf 10469425180)) (node (node (lf 6936768500368374268044) (lf 1153003977105915912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1892581) (lf 3211625) (lf 138552693194836))) (node (node (node (lf 9597689991) (lf 738675560435449868) (lf 9597689991) (lf 9597689991)) (node (lf 1564735) (lf 9076536757075279380502) (lf 1564735) (lf 1564735)) (lf 8523735147) (lf 622659)) (node (node (lf 46732801155093) (lf 138001997414432) (lf 46732801155093) (lf 46732801155093)) (node (lf 614411) (lf 140753998102560) (lf 614411) (lf 614411)) (lf 2072701) (lf 123158389325900)) (node (node (lf 15369347237) (lf 140750642962500) (lf 15369347237) (lf 15369347237)) (lf 1810587) (lf 3424567) (lf 1134992876326453276)) (node (node (lf 131403519221903) (lf 1044949471886901256) (lf 131403519221903) (lf 131403519221903)) (lf 7315726437) (lf 3219847) (lf 954857684640301100)))) (node (node (node (node (lf 1335429) (lf 138546787221568) (lf 1335429) (lf 1335429)) (node (lf 133052920774802) (lf 792711602964267022) (lf 133052920774802) (lf 133052920774802)) (lf 7047274567) (lf 4496818200)) (node (node (lf 9597722763) (lf 85221680873486) (lf 9597722763) (lf 9597722763)) (node (lf 1663171) (lf 1062939679260966944) (lf 1663171) (lf 1663171)) (lf 16443662515) (lf 94568939257900)) (node (node (lf 14362534022) (lf 114360216412196) (lf 14362534022) (lf 14362534022)) (node (lf 8929188018558074372242) (lf 140751448440880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9445881521099197104318) (lf 426008)) (node (node (lf 1351817) (lf 140754334580840) (lf 1351817) (lf 1351817)) (lf 15101305045) (lf 3342663) (lf 14227767348))) (node (node (node (lf 4630585349) (lf 85221278220296) (lf 4630585349) (lf 4630585349)) (node (lf 94905178124558540946620442) (lf 1153049057485979662) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1908841) (lf 783715955829489692)) (node (node (lf 385039) (lf 1130500273425743892) (lf 385039) (lf 385039)) (node (lf 1035937878814244998) (lf 1062946276330831904) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16443547861) (lf 123156241842228)) (node (node (lf 85837127663781805736280084) (lf 140754334040102) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7986667591) (lf 1071986467645800556) (lf 7986667591) (lf 7986667591)) (lf 3293449) (lf 116553870213144)) (node (node (lf 26941055082509) (lf 140753864188020) (lf 26941055082509) (lf 26941055082509)) (lf 1843297) (lf 3391835) (lf 17046683712))) (node (node (node (lf 7231862348606289805445) (lf 1130533257969762312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362575901) (lf 9076861015148939018260) (lf 4362575901) (lf 4362575901)) (lf 68726792233005) (lf 13087637548)) (node (node (lf 3288604681) (lf 140747891458070) (lf 3288604681) (lf 3288604681)) (node (lf 128107132035271) (lf 130855843250208) (lf 128107132035271) (lf 128107132035271)) (lf 2023657) (lf 123156241842240)) (node (node (lf 53330676293657) (lf 1130538758212337712) (lf 53330676293657) (lf 53330676293657)) (lf 1549291054145634376) (lf 3211559) (lf 116558702215196)) (node (node (lf 8707709974640019669132) (lf 1071931485487104008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1876131) (lf 3285391) (lf 139652339056726))) (node (node (node (lf 10134610055) (lf 882790748511567884) (lf 10134610055) (lf 10134610055)) (node (lf 4228309039) (lf 9076590800270807924758) (lf 4228309039) (lf 4228309039)) (lf 140203773452463) (lf 14362632278)) (node (node (lf 85771907383428) (lf 129749620097051) (lf 85771907383428) (lf 85771907383428)) (node (lf 59928551661581) (lf 936857585150640164) (lf 59928551661581) (lf 59928551661581)) (lf 141304224719085) (lf 1008922875703066708)) (node (node (lf 10847144907794593103878) (lf 1130533262130511942) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1826971) (lf 3506491) (lf 11543248940)) (node (node (lf 8781442908838841073806) (lf 666609712812425228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7315693637) (lf 3473789) (lf 963865983540789294)))) (node (node (node (node (lf 1335431) (lf 7896161336625625464904) (lf 1335431) (lf 1335431)) (node (lf 11363716799950764785684) (lf 1044913185855111182) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 7986798631) (lf 117658683621400)) (node (node (lf 3020136461) (lf 891797947900542990) (lf 3020136461) (lf 3020136461)) (node (lf 97926681115941660810297348) (lf 882796790993436704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2007157) (lf 954857689941966892)) (node (node (lf 2214797335) (lf 1130537657895387172) (lf 2214797335) (lf 2214797335)) (node (lf 5704818709) (lf 1153030369411907652) (lf 5704818709) (lf 5704818709)) (lf 17249067233) (lf 622616)) (node (node (lf 1908913) (lf 1130537662727225452) (lf 1908913) (lf 1908913)) (lf 14832803997) (lf 3490125) (lf 622646))) (node (node (node (lf 4630683653) (lf 747682759421771784) (lf 4630683653) (lf 4630683653)) (node (lf 2056381) (lf 675621310113693716) (lf 2056381) (lf 2056381)) (lf 15638241481) (lf 107212853215260)) (node (node (lf 11678113930) (lf 1130533258775068692) (lf 11678113930) (lf 11678113930)) (node (lf 4899528773) (lf 140749299908640) (lf 4899528773) (lf 4899528773)) (lf 13798732086116386258998) (lf 10939367478)) (node (node (lf 990878240020267148) (lf 1130512369932877872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118211661586583) (lf 9076861061328427384936) (lf 118211661586583) (lf 118211661586583)) (lf 3162391) (lf 954873077803057176)) (node (node (lf 90673421238059478307651620) (lf 8707493781512778776584) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1153045214564942032) (lf 3408225) (lf 139651399532616))) (node (node (node (lf 2617319431) (lf 1107970729612066824) (lf 2617319431) (lf 2617319431)) (node (lf 8389107765) (lf 114359275880470) (lf 8389107765) (lf 8389107765)) (lf 1135037413930598572) (lf 548916)) (node (node (lf 12013707411) (lf 137999849668640) (lf 12013707411) (lf 12013707411)) (node (lf 114912455598217) (lf 1108013059601661984) (lf 114912455598217) (lf 114912455598217)) (lf 2105577) (lf 139651063988288)) (node (node (lf 1351843) (lf 1130512371275055172) (lf 1351843) (lf 1351843)) (lf 778333) (lf 3391789) (lf 774704902915325980)) (node (node (lf 61026184060967) (lf 8560036922513145774088) (lf 61026184060967) (lf 61026184060967)) (lf 1892515) (lf 3482023) (lf 7822203208151649861676))) (node (node (node (lf 13355901063) (lf 1044920335097200652) (lf 13355901063) (lf 13355901063)) (node (lf 17047216302) (lf 1153030366324899862) (lf 17047216302) (lf 17047216302)) (lf 139654017630382) (lf 15033172035)) (node (node (lf 954848892909928580) (lf 138004682096672) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7449665551) (lf 1071971071530221604) (lf 7449665551) (lf 7449665551)) (lf 9335178535360133824700) (lf 1135023667417153620)) (node (node (lf 15503581351) (lf 1130537660177088582) (lf 15503581351) (lf 15503581351)) (lf 1663131) (lf 3440961) (lf 123156845821996)) (node (node (lf 1450033) (lf 1107962482066194444) (lf 1450033) (lf 1450033)) (lf 6778560549) (lf 3383707) (lf 116553870213172))))) (node (node (node (node (node (lf 155653) (lf 1144030862041055284) (lf 155653) (lf 155653)) (node (lf 4362477613) (lf 9076861010750892507148) (lf 4362477613) (lf 4362477613)) (lf 15906676901) (lf 1335320)) (node (node (lf 4899020807) (lf 1130534357749841932) (lf 4899020807) (lf 4899020807)) (node (lf 1441187618913386528) (lf 9076861016248450646038) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7315726385) (lf 17046986878)) (node (node (lf 10256777027746147745798) (lf 17181138976) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1712328) (lf 9076680881059448520742) (lf 1712328) (lf 1712328)) (lf 141304358953199) (lf 1144037461594194016)) (node (node (lf 15637733541) (lf 127557308735592) (lf 15637733541) (lf 15637733541)) (lf 6510321693) (lf 3195205) (lf 109962840309806))) (node (node (node (lf 1335443) (lf 1144052852273938508) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578646) (lf 936838891976294414) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15638257831) (lf 139646432993304)) (node (node (lf 95118293049477) (lf 1130534357884059662) (lf 95118293049477) (lf 95118293049477)) (node (lf 1026937276495052932) (lf 1071947978161569824) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13724936101522781667380) (lf 95668450885678)) (node (node (lf 1269787) (lf 1130512369261789222) (lf 1269787) (lf 1269787)) (node (lf 1098999269653364932) (lf 1107999870830952518) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3285391) (lf 17046683672)) (node (node (lf 11745468587) (lf 1099009161364930670) (lf 11745468587) (lf 11745468587)) (lf 8523620447) (lf 3490127) (lf 17046683702))) (node (node (node (lf 13221568645) (lf 1130511267736879112) (lf 13221568645) (lf 13221568645)) (node (lf 1400987) (lf 114359141662740) (lf 1400987) (lf 1400987)) (lf 1941613) (lf 954870333855924252)) (node (node (lf 3288457229) (lf 792718756635082774) (lf 3288457229) (lf 3288457229)) (node (lf 7047028805) (lf 114362497417248) (lf 7047028805) (lf 7047028805)) (lf 17114783959) (lf 139651063988278)) (node (node (lf 35736342732825) (lf 1062946279485440048) (lf 35736342732825) (lf 35736342732825)) (lf 1108003719927611542) (lf 3490077) (lf 1144031961552699416)) (node (node (lf 130304812916909) (lf 936831194992132104) (lf 130304812916909) (lf 130304812916909)) (lf 942181) (lf 3195235) (lf 17046683724))) (node (node (node (lf 2617434119) (lf 698139315498287116) (lf 2617434119) (lf 2617434119)) (node (lf 16980091053) (lf 140747554947094) (lf 16980091053) (lf 16980091053)) (lf 1040495) (lf 13423108168)) (node (node (lf 1220629) (lf 107762541953056) (lf 1220629) (lf 1220629)) (node (lf 1044949476249731208) (lf 1108016358136594464) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2089211) (lf 117660831105100)) (node (node (lf 10773348923200854310916) (lf 1071964473856475204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1810643) (lf 3522863) (lf 954848888547180572)) (node (node (lf 131403519221927) (lf 936857583271591944) (lf 131403519221927) (lf 131403519221927)) (lf 1990819) (lf 3342711) (lf 963864884029161516)))) (node (node (node (node (lf 1106053) (lf 138546787221558) (lf 1106053) (lf 1106053)) (node (lf 11879702701) (lf 9076473702282449567758) (lf 11879702701) (lf 11879702701)) (lf 1892455) (lf 10939170840)) (node (node (lf 13490004101) (lf 140747891376140) (lf 13490004101) (lf 13490004101)) (node (lf 680003) (lf 792723697592205344) (lf 680003) (lf 680003)) (lf 7852679219) (lf 878297596391964716)) (node (node (lf 117657878806662) (lf 1130500274499485732) (lf 117657878806662) (lf 117657878806662)) (node (lf 14430150867) (lf 1044949474571255856) (lf 14430150867) (lf 14430150867)) (lf 9445881521099734106334) (lf 963856087935844376)) (node (node (lf 1908903) (lf 17181925584) (lf 1908903) (lf 1908903)) (lf 8389369933) (lf 3211591) (lf 139649654702126))) (node (node (node (lf 872488965) (lf 698139315229851656) (lf 872488965) (lf 872488965)) (node (lf 516139) (lf 1153029266276384782) (lf 516139) (lf 516139)) (lf 16577781959) (lf 13087506460)) (node (node (lf 94568470126730) (lf 85222083526676) (lf 94568470126730) (lf 94568470126730)) (node (lf 127007083520135) (lf 891809487940616224) (lf 127007083520135) (lf 127007083520135)) (lf 16443662549) (lf 13086752820)) (node (node (lf 1269899) (lf 1107976778201088038) (lf 1269899) (lf 1269899)) (node (lf 9003002017000365523092) (lf 1062977069367787624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3547567) (lf 4295393304)) (node (node (lf 24741897609229) (lf 140753461534830) (lf 24741897609229) (lf 24741897609229)) (lf 15101321431) (lf 3277145) (lf 14362001472))) (node (node (node (lf 11074183301) (lf 1044920334828765192) (lf 11074183301) (lf 11074183301)) (node (lf 1548349) (lf 1107966880112705556) (lf 1548349) (lf 1548349)) (lf 8389501005) (lf 1135014318951071772)) (node (node (lf 2214699017) (lf 1071941933532561430) (lf 2214699017) (lf 2214699017)) (node (lf 114912455614661) (lf 140750776483872) (lf 114912455614661) (lf 114912455614661)) (lf 2023669) (lf 116559171977280)) (node (node (lf 53330676293661) (lf 1098975076504469552) (lf 53330676293661) (lf 53330676293661)) (lf 6510272537) (lf 3309861) (lf 10469507100)) (node (node (lf 8707709976289488486564) (lf 792708304429383688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1925349) (lf 3260777) (lf 139652204838996))) (node (node (node (lf 10134560903) (lf 1130494775330652172) (lf 10134560903) (lf 10134560903)) (node (lf 4362592311) (lf 1153011674626949142) (lf 4362592311) (lf 4362592311)) (lf 8523735143) (lf 1597516)) (node (node (lf 46732801187861) (lf 13959913504) (lf 46732801187861) (lf 46732801187861)) (node (lf 128656485138570) (lf 936839992964333604) (lf 128656485138570) (lf 128656485138570)) (lf 14020088513050675347516) (lf 138551552344140)) (node (node (lf 1026915284114751620) (lf 140754334285892) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1827027) (lf 3359035) (lf 1144000075715411996)) (node (node (lf 131403384938639) (lf 140751448113160) (lf 131403384938639) (lf 131403384938639)) (lf 7852597349) (lf 3391869) (lf 1135001672419475500)))) (node (node (node (node (lf 1597573) (lf 1135023662652096576) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 882783596853854222) (lf 64324987412517) (lf 64324987412517)) (lf 7047274535) (lf 13086752792)) (node (node (lf 13624254603) (lf 747682759824424974) (lf 13624254603) (lf 13624254603)) (node (lf 1728707) (lf 1107975676205760544) (lf 1728707) (lf 1728707)) (lf 16577880275) (lf 900814494413422636)) (node (node (lf 117657878806662) (lf 138002669273124) (lf 117657878806662) (lf 117657878806662)) (node (lf 1744981) (lf 9076861030542101807152) (lf 1744981) (lf 1744981)) (lf 9408965512754617893054) (lf 442392)) (node (node (lf 1908901) (lf 1071986464089030764) (lf 1908901) (lf 1908901)) (lf 16980386013) (lf 3375437) (lf 15033172020))) (node (node (node (lf 2483134469) (lf 137997836353544) (lf 2483134469) (lf 2483134469)) (node (lf 1564861) (lf 9076861011850404134926) (lf 1564861) (lf 1564861)) (lf 1621353597059760200) (lf 878297595318222876)) (node (node (lf 95667109314694) (lf 891797948303196180) (lf 95667109314694) (lf 95667109314694)) (node (lf 8486466154191170060422) (lf 1071953475719790624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1135041812513980628) (lf 123158389325876)) (node (node (lf 85837127663781805736280076) (lf 882802294390292528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5839052823) (lf 1108015264664830060) (lf 5839052823) (lf 5839052823)) (lf 3326217) (lf 117653516058648)) (node (node (lf 59926672416805) (lf 140754334679156) (lf 59926672416805) (lf 59926672416805)) (lf 1585320401457348640) (lf 3473755) (lf 13422395464))) (node (node (node (lf 1105927) (lf 1071941932593037320) (lf 1105927) (lf 1105927)) (node (lf 8389140541) (lf 792716001010778134) (lf 8389140541) (lf 8389140541)) (lf 139104127639725) (lf 11678277678)) (node (node (lf 1225005489071439884) (lf 140754333909014) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 114912455614601) (lf 134154378182688) (lf 114912455614601) (lf 114912455614601)) (lf 17248985321) (lf 138549404860480)) (node (node (lf 6510092321) (lf 140749300785200) (lf 6510092321) (lf 6510092321)) (lf 1549285556453179416) (lf 3260711) (lf 117658213859356)) (node (node (lf 8707709976289488437388) (lf 1107960283042938888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1925351) (lf 3375473) (lf 138553498501216))) (node (node (node (lf 11208351879) (lf 891797947766325260) (lf 11208351879) (lf 11208351879)) (node (lf 8523341879) (lf 1153029266813255702) (lf 8523341879) (lf 8523341879)) (lf 139654017663206) (lf 14362001475)) (node (node (lf 954848892909928580) (lf 129752774836256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12249124504285601153092) (lf 9076689887159191650340) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 9445872513900345131196) (lf 1008922871206674499)) (node (node (lf 10847144912192639614982) (lf 1071965573368102982) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 2056403) (lf 3350935) (lf 109962706092076)) (node (node (lf 8781505959783715651726) (lf 792710503452639244) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7315693605) (lf 3506557) (lf 9371846805035894243374)))) (node (node (node (node (lf 1597575) (lf 9298122893429356281928) (lf 1597575) (lf 1597575)) (node (lf 30239992635415) (lf 1062927584633028622) (lf 30239992635415) (lf 30239992635415)) (lf 6912794663) (lf 123156241842200)) (node (node (lf 5167620109) (lf 1130512367651176462) (lf 5167620109) (lf 5167620109)) (node (lf 1026937276696404162) (lf 891803990382395424) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 68727329415221) (lf 1008900885470511148)) (node (node (lf 1677910025) (lf 140754334023716) (lf 1677910025) (lf 1677910025)) (node (lf 7852433429) (lf 1044949475913433156) (lf 7852433429) (lf 7852433429)) (lf 17249050849) (lf 14227767320)) (node (node (lf 15637815433) (lf 1108015258624950299) (lf 15637815433) (lf 15637815433)) (lf 16980353181) (lf 3539277) (lf 14227767350))) (node (node (node (lf 4630814725) (lf 1130494775062216712) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 1153003977911222292) (lf 1564843) (lf 1564843)) (lf 1908937) (lf 900809546141335580)) (node (node (lf 11678113926) (lf 1071941933398343700) (lf 11678113926) (lf 11678113926)) (node (lf 57729259987013) (lf 114362363183136) (lf 57729259987013) (lf 57729259987013)) (lf 13798700558169410289718) (lf 116559171977270)) (node (node (lf 990895282651873428) (lf 114361021718576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 135804116066455) (lf 9076870070726705397868) (lf 135804116066455) (lf 135804116066455)) (lf 3277079) (lf 963880277192015896)) (node (node (lf 90673421238059478307651596) (lf 8707502788712033533960) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 123709958095056) (lf 3473761) (lf 14227767372))) (node (node (node (lf 4764803079) (lf 1130538755527983112) (lf 4764803079) (lf 4764803079)) (node (lf 4094009373) (lf 1044917583901622294) (lf 4094009373) (lf 4094009373)) (lf 130307833233580) (lf 1335350)) (node (node (lf 14161191059) (lf 96760244731931) (lf 14161191059) (lf 14161191059)) (node (lf 128107132035209) (lf 140753058463776) (lf 128107132035209) (lf 128107132035209)) (lf 140753999134952) (lf 954873085252239432)) (node (node (lf 1368227) (lf 114362363895876) (lf 1368227) (lf 1368227)) (lf 761931) (lf 3457325) (lf 9371720694350722990108)) (node (node (lf 61026184060943) (lf 7305793433487435923464) (lf 61026184060943) (lf 61026184060943)) (lf 1990891) (lf 3195253) (lf 94563100688428))) (node (node (node (lf 13356032135) (lf 1130531059214909452) (lf 13356032135) (lf 13356032135)) (node (lf 11806208975238779502624) (lf 1107999867609726998) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1144045712696983726) (lf 15033983072)) (node (node (lf 116558702747780) (lf 138005084799008) (lf 116558702747780) (lf 116558702747780)) (node (lf 1504262754990112838) (lf 1098992669294493732) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 2089087) (lf 1144030864524427348)) (node (node (lf 1035923583015338118) (lf 1107994370387132486) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9224371956932425629850) (lf 3473729) (lf 138550008840236)) (node (node (lf 3288719405) (lf 140746883858444) (lf 3288719405) (lf 3288719405)) (lf 15906709733) (lf 3441023) (lf 123151745286196))))) (node (node (node (node (node (lf 286727) (lf 1144031961552699444) (lf 286727) (lf 286727)) (node (lf 4362477613) (lf 1153051256375050252) (lf 4362477613) (lf 4362477613)) (lf 16443547845) (lf 548888)) (node (node (lf 1677795333) (lf 1098963530625744908) (lf 1677795333) (lf 1677795333)) (node (lf 565315) (lf 1153055655092715542) (lf 565315) (lf 565315)) (lf 202317522370608) (lf 17046683715)) (node (node (lf 84023517546404981246148614) (lf 17181925408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1835217) (lf 936857585284857894) (lf 1835217) (lf 1835217)) (lf 141304358953151) (lf 1144052856904466556)) (node (node (lf 1450151) (lf 129756331991148) (lf 1450151) (lf 1450151)) (lf 6241820749) (lf 3293509) (lf 116559910174766))) (node (node (node (lf 1597587) (lf 129752774959212) (lf 1597587) (lf 1597587)) (node (lf 516157) (lf 1153011674090078222) (lf 516157) (lf 516157)) (lf 16577847527) (lf 139651063988248)) (node (node (lf 774704907278172292) (lf 1107970730014720014) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1630279) (lf 1107976775717404704) (lf 1630279) (lf 1630279)) (lf 13724904574675183108148) (lf 95668450983982)) (node (node (lf 237595) (lf 1130531060959739942) (lf 237595) (lf 237595)) (node (lf 990909030104334484) (lf 140751448621126) (lf 990909030104334484) (lf 990909030104334484)) (lf 3350935) (lf 94561490010136)) (node (node (lf 15772016811) (lf 1130537662861443182) (lf 15772016811) (lf 15772016811)) (lf 778327) (lf 3539279) (lf 13422362688))) (node (node (node (lf 10000375941) (lf 891797947497889800) (lf 10000375941) (lf 10000375941)) (node (lf 2056363) (lf 1044916484389994516) (lf 2056363) (lf 2056363)) (lf 8389501035) (lf 1008892084880695324)) (node (node (lf 2214715401) (lf 1130500273559961622) (lf 2214715401) (lf 2214715401)) (node (lf 4899512329) (lf 1044943972181000224) (lf 4899512329) (lf 4899512329)) (lf 1144050111280365782) (lf 10939367488)) (node (node (lf 53328528777241) (lf 1130533260654116912) (lf 53328528777241) (lf 53328528777241)) (lf 1108007568553853078) (lf 3178789) (lf 94568469331996)) (node (node (lf 130304007577741) (lf 8781325793804024987656) (lf 130304007577741) (lf 130304007577741)) (lf 942183) (lf 3260771) (lf 117661971955796))) (node (node (node (lf 4764917767) (lf 85221546655756) (lf 4764917767) (lf 4764917767)) (node (lf 16980091037) (lf 7305649325995941199894) (lf 16980091037) (lf 16980091037)) (lf 8523735087) (lf 13423370312)) (node (node (lf 29139004497941) (lf 138001863180320) (lf 29139004497941) (lf 29139004497941)) (node (lf 630859) (lf 140753461166112) (lf 630859) (lf 630859)) (lf 2056435) (lf 123156241842252)) (node (node (lf 10773348927598900822020) (lf 1130534361507938372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1810635) (lf 3424565) (lf 1008892084880932892)) (node (node (lf 105015240155279) (lf 8560181037701221892104) (lf 105015240155279) (lf 105015240155279)) (lf 8929278100447367282850) (lf 3449251) (lf 1008900880973955116)))) (node (node (node (node (lf 1138821) (lf 116553870311488) (lf 1138821) (lf 1138821)) (node (lf 11879694508) (lf 738668406630514702) (lf 11879694508) (lf 11879694508)) (lf 7449944167) (lf 10939187224)) (node (node (lf 109960357789828) (lf 140754333827084) (lf 109960357789828) (lf 109960357789828)) (node (lf 1614019) (lf 891802890870751264) (lf 1614019) (lf 1614019)) (lf 7986896979) (lf 94568939159596)) (node (node (lf 14362534034) (lf 882795697320525860) (lf 14362534034) (lf 14362534034)) (node (lf 14295916691) (lf 1062963873080770608) (lf 14295916691) (lf 14295916691)) (lf 9445881521099734106302) (lf 1008892084880637976)) (node (node (lf 15637733513) (lf 1062977065811017832) (lf 15637733513) (lf 15637733513)) (lf 6241755165) (lf 3260743) (lf 524340))) (node (node (node (lf 1409359877) (lf 1130484879457419272) (lf 1409359877) (lf 1409359877)) (node (lf 516123) (lf 9076689875064563744782) (lf 516123) (lf 516123)) (lf 15503777959) (lf 774708756574732316)) (node (node (lf 94568470126724) (lf 137998641659924) (lf 94568470126724) (lf 94568470126724)) (node (lf 1035945575462789314) (lf 114361020842016) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16980549861) (lf 109964249595956)) (node (node (lf 1286173) (lf 1130538757541249062) (lf 1286173) (lf 1286173)) (node (lf 1098999269653250196) (lf 1071984268622545000) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178761) (lf 5100699672)) (node (node (lf 59926403964965) (lf 140754334629998) (lf 59926403964965) (lf 59926403964965)) (lf 17114603743) (lf 3342681) (lf 15033172032))) (node (node (node (lf 13221666949) (lf 1130531058946473992) (lf 13221666949) (lf 13221666949)) (node (lf 4362575925) (lf 140747420729364) (lf 4362575925) (lf 4362575925)) (lf 8389500973) (lf 1144021518205829148)) (node (node (lf 3288440841) (lf 1130534358420930582) (lf 3288440841) (lf 3288440841)) (node (lf 128106595147973) (lf 127557308317728) (lf 128106595147973) (lf 128106595147973)) (lf 17249001705) (lf 116561319460928)) (node (node (lf 4362346521) (lf 1130537658700693552) (lf 4362346521) (lf 4362346521)) (lf 5839069209) (lf 3326245) (lf 109961632350236)) (node (node (lf 8707655931444491223180) (lf 114358336356360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1990885) (lf 3309929) (lf 123159664394326))) (node (node (node (lf 11208302727) (lf 792718755963994124) (lf 11208302727) (lf 11208302727)) (node (lf 4362592303) (lf 7231871356900223533078) (lf 4362592303) (lf 4362592303)) (lf 8523735087) (lf 14228414548)) (node (node (lf 117108525670547) (lf 16846028832) (lf 117108525670547) (lf 117108525670547)) (node (lf 42336231399437) (lf 936845490522554404) (lf 42336231399437) (lf 42336231399437)) (lf 14020088513050675216444) (lf 139646433067075)) (node (node (lf 1368103) (lf 1130531063107223622) (lf 1368103) (lf 1368103)) (lf 1827019) (lf 3391803) (lf 95669054717996)) (node (node (lf 7010555477762724118670) (lf 9076861008551869251592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7047258181) (lf 3416479) (lf 1144008871808434220)))) (node (node (node (node (lf 1138823) (lf 1008923970718318656) (lf 1138823) (lf 1138823)) (node (lf 64325524299813) (lf 891790796242812942) (lf 64325524299813) (lf 64325524299813)) (lf 7449927719) (lf 116559171977240)) (node (node (lf 1155085) (lf 792718756098211854) (lf 1155085) (lf 1155085)) (node (lf 46734412161093) (lf 140748494503968) (lf 46734412161093) (lf 46734412161093)) (lf 16309182643) (lf 94568939356204)) (node (node (lf 1677910037) (lf 1130531060825522212) (lf 1677910037) (lf 1677910037)) (node (lf 6241820741) (lf 936857587298123844) (lf 6241820741) (lf 6241820741)) (lf 17249067261) (lf 524312)) (node (node (lf 15637717129) (lf 1130534364192292972) (lf 15637717129) (lf 15637717129)) (lf 15101304989) (lf 3391821) (lf 16912449588))) (node (node (node (lf 4630618117) (lf 738675560167014408) (lf 4630618117) (lf 4630618117)) (node (lf 1548459) (lf 1153051256509267982) (lf 1548459) (lf 1548459)) (lf 15638257865) (lf 89620667072540)) (node (node (lf 9597698182) (lf 1130512368053829652) (lf 9597698182) (lf 9597698182)) (node (lf 1035945575395639430) (lf 1098975073886666784) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 69826975031351) (lf 138551552344116)) (node (node (lf 103914386137229) (lf 1130511270421233712) (lf 103914386137229) (lf 103914386137229)) (node (lf 7986667543) (lf 140753327751276) (lf 7986667543) (lf 7986667543)) (lf 3457291) (lf 123151745286168)) (node (node (lf 59926672416781) (lf 140753998405750) (lf 59926672416781) (lf 59926672416781)) (lf 141302345490641) (lf 3318163) (lf 123158724870216))) (node (node (node (lf 1006706695) (lf 1130534357481406472) (lf 1006706695) (lf 1006706695)) (node (lf 4094074925) (lf 882787994900365334) (lf 4094074925) (lf 4094074925)) (lf 139104127590573) (lf 11677491246)) (node (node (lf 1543675923) (lf 90170355646496) (lf 1543675923) (lf 1543675923)) (node (lf 128106595147913) (lf 135253889826848) (lf 128106595147913) (lf 128106595147913)) (lf 2105589) (lf 138551552344128)) (node (node (lf 303139) (lf 140754334122032) (lf 303139) (lf 303139)) (lf 1549291054145536024) (lf 3309863) (lf 123155772080156)) (node (node (lf 1433647) (lf 140746615422984) (lf 1433647) (lf 1433647)) (lf 1990887) (lf 3408241) (lf 139653010145376))) (node (node (node (lf 13355835527) (lf 1130512367516958732) (lf 13355835527) (lf 13355835527)) (node (lf 8523341871) (lf 936857584211116054) (lf 8523341871) (lf 8523341871)) (lf 131407344877742) (lf 14362894422)) (node (node (lf 116558702747794) (lf 138004547862560) (lf 116558702747794) (lf 116558702747794)) (node (lf 12249052438445024641036) (lf 1044949473765949476) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 9445872513900345000124) (lf 1008922877850550356)) (node (node (lf 88859811120685952352403462) (lf 1130534361642156102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1728667) (lf 3375425) (lf 11543347244)) (node (node (lf 8781505959783715618958) (lf 114358604791820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7852564549) (lf 3539325) (lf 9371909855430677545006)))) (node (node (node (node (lf 1204363) (lf 9371909869724328706120) (lf 1204363) (lf 1204363)) (node (lf 34638307581975) (lf 1071934784021987342) (lf 34638307581975) (lf 34638307581975)) (lf 16040927463) (lf 138549404860440)) (node (node (lf 5167751181) (lf 1130531059349127182) (lf 5167751181) (lf 5167751181)) (node (lf 954873085387358340) (lf 114360349671456) (lf 954873085387358340) (lf 954873085387358340)) (lf 68727329300533) (lf 1135014320024813612)) (node (node (lf 2214797333) (lf 792724804284579878) (lf 2214797333) (lf 2214797333)) (node (lf 64327135043605) (lf 140751448604740) (lf 64327135043605) (lf 64327135043605)) (lf 141304291885280) (lf 14362001432)) (node (node (lf 1908873) (lf 1108015261108060268) (lf 1908873) (lf 1908873)) (lf 1826911) (lf 3359055) (lf 14362001462))) (node (node (node (lf 9463472261) (lf 792718755695558664) (lf 9463472261) (lf 9463472261)) (node (lf 1564827) (lf 738671705165398036) (lf 1564827) (lf 1564827)) (lf 16040960235) (lf 900827138327379996)) (node (node (lf 95667109314694) (lf 1098963531162615828) (lf 95667109314694) (lf 95667109314694)) (node (lf 7047028807) (lf 1098986069003108384) (lf 7047028807) (lf 7047028807)) (lf 13798732086115580952630) (lf 123156241842230)) (node (node (lf 990895282651873420) (lf 138002669371440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1108007568553951430) (lf 1153052362329145452) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326231) (lf 1144024264971190296)) (node (node (lf 97318390292621) (lf 5534689829625983565832) (lf 97318390292621) (lf 97318390292621)) (lf 140752589668572) (lf 3490145) (lf 14362001484))) (node (node (node (lf 1543626759) (lf 140747891343368) (lf 1543626759) (lf 1543626759)) (node (lf 8389107757) (lf 1071939182068498454) (lf 8389107757) (lf 8389107757)) (lf 138554371817644) (lf 1335360)) (node (node (lf 12013723795) (lf 96767425511456) (lf 12013723795) (lf 12013723795)) (node (lf 1044949476249747652) (lf 1071986461069115424) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1024123) (lf 1135017070347386952)) (node (node (lf 1400995) (lf 1044942876092203076) (lf 1400995) (lf 1400995)) (lf 778315) (lf 3522861) (lf 7822203199355556839452)) (node (node (lf 61026049777679) (lf 936856483759947784) (lf 61026049777679) (lf 61026049777679)) (lf 1925315) (lf 3277173) (lf 954857684640104492))) (node (node (node (lf 7305658333200028598407) (lf 1062934733606715404) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1441187619047702560) (lf 140751448227862) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7449976937) (lf 16912769148)) (node (node (lf 47830433718291) (lf 135247849324571) (lf 47830433718291) (lf 47830433718291)) (node (lf 1504262753647902734) (lf 1107999868549251108) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 14093884496544902529118) (lf 1144030866671910996)) (node (node (lf 11879637157) (lf 1130538759688732742) (lf 11879637157) (lf 11879637157)) (lf 6510321749) (lf 3506497) (lf 139649520484396)) (node (node (lf 4362477615) (lf 936838891842076684) (lf 4362477615) (lf 4362477615)) (lf 15638241477) (lf 3473791) (lf 963880277192015924))))) (node (node (node (node (node (lf 548871) (lf 1135030259721961524) (lf 548871) (lf 548871)) (node (lf 401453) (lf 675618011578810382) (lf 401453) (lf 401453)) (lf 16443547813) (lf 1597464)) (node (node (lf 9740205143286557491204) (lf 1130537656284774412) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 581699) (lf 1153056754604359702) (lf 581699) (lf 581699)) (lf 202317522337840) (lf 17047249022)) (node (node (lf 10256777044238889312262) (lf 1130494776941264932) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 15034097864) (lf 9076861025044543668262) (lf 15034097864) (lf 15034097864)) (lf 141304358887615) (lf 10469212184)) (node (node (lf 15637815463) (lf 138004682899566) (lf 15637815463) (lf 15637815463)) (lf 8389369941) (lf 3342661) (lf 117659421818926))) (node (node (node (lf 7158066364012550996100) (lf 698134917183275016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 499755) (lf 8781442890692871716878) (lf 499755) (lf 499755)) (lf 16040911047) (lf 10940022812)) (node (node (lf 85771370446980) (lf 1130538755930636302) (lf 85771370446980) (lf 85771370446980)) (node (lf 98531217821732469624815622) (lf 140748628738080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13724936101521842143284) (lf 107214061273134)) (node (node (lf 1286299) (lf 1062940781927301158) (lf 1286299) (lf 1286299)) (node (lf 1098999269653364884) (lf 9076843028238220197958) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3482023) (lf 94562295316504)) (node (node (lf 1417261) (lf 1108016360619688046) (lf 1417261) (lf 1417261)) (lf 8523604055) (lf 3178841) (lf 622656))) (node (node (node (lf 11074117765) (lf 1130512367248523272) (lf 11074117765) (lf 11074117765)) (node (lf 2056347) (lf 1062930883167911956) (lf 2056347) (lf 2056347)) (lf 7315742797) (lf 1008895937198424092)) (node (node (lf 3288457225) (lf 1130531059885998102) (lf 3288457225) (lf 3288457225)) (node (lf 57729259970569) (lf 1062958370958917664) (lf 57729259970569) (lf 57729259970569)) (lf 17249001717) (lf 5100822592)) (node (node (lf 4362346525) (lf 1071953478740197424) (lf 4362346525) (lf 4362346525)) (lf 6510272597) (lf 3195173) (lf 10469408796)) (node (node (lf 130303739076749) (lf 9076473698983914684424) (lf 130303739076749) (lf 130303739076749)) (lf 106994141370981130044981282) (lf 3178857) (lf 123159530176596))) (node (node (node (lf 4765048839) (lf 137998104789004) (lf 4765048839) (lf 4765048839)) (node (lf 138551150084252) (lf 936838892513165334) (lf 138551150084252) (lf 138551150084252)) (lf 909359) (lf 1335372)) (node (node (lf 46731190542357) (lf 108862053597216) (lf 46731190542357) (lf 46731190542357)) (node (lf 876619) (lf 1108019656671526944) (lf 876619) (lf 876619)) (lf 2056427) (lf 123151745384515)) (node (node (lf 11611185285) (lf 1130537660042870852) (lf 11611185285) (lf 11611185285)) (lf 2056413) (lf 3408183) (lf 963856087936237596)) (node (node (lf 131404458762415) (lf 1153030365385375752) (lf 131404458762415) (lf 131404458762415)) (lf 1876069) (lf 3187075) (lf 900814488574951468)))) (node (node (node (node (lf 1204357) (lf 117653516156992) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 747675606019473422) (lf 3691421747) (lf 3691421747)) (lf 7986815079) (lf 10939269144)) (node (node (lf 80396297311661228071944203) (lf 698139315632504846) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1630403) (lf 114360215437344) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 94568939175980)) (node (node (lf 117657878806662) (lf 1130512369127571492) (lf 117657878806662) (lf 117657878806662)) (node (lf 14430134419) (lf 1071971072335527984) (lf 14430134419) (lf 14430134419)) (lf 9445881521099733975230) (lf 11543085080)) (node (node (lf 1450149) (lf 1130538761970434152) (lf 1450149) (lf 1450149)) (lf 8389369885) (lf 3293511) (lf 622644))) (node (node (node (lf 2483101701) (lf 1130485978969063432) (lf 2483101701) (lf 2483101701)) (node (lf 1007679) (lf 140751448162318) (lf 1007679) (lf 1007679)) (lf 9076870068535266164902) (lf 878296495806578716)) (node (node (lf 1171471) (lf 792718756500865044) (lf 1171471) (lf 1171471)) (node (lf 963880284776317062) (lf 1044931877552914464) (lf 963880284776317062) (lf 963880284776317062)) (lf 16980549845) (lf 116559171977268)) (node (node (lf 18143888187405) (lf 140748629696550) (lf 18143888187405) (lf 18143888187405)) (node (lf 1761367) (lf 140753059315816) (lf 1761367) (lf 1761367)) (lf 3211529) (lf 109955995140120)) (node (node (lf 33538393350181) (lf 1108019659154571380) (lf 33538393350181) (lf 33538393350181)) (lf 17114587351) (lf 3359067) (lf 16912449600))) (node (node (node (lf 13221798021) (lf 1062934733338279944) (lf 13221798021) (lf 13221798021)) (node (lf 4362575917) (lf 936838892378947604) (lf 4362575917) (lf 4362575917)) (lf 7315497005) (lf 11544059948)) (node (node (lf 3288604685) (lf 1130538756467507222) (lf 3288604685) (lf 3288604685)) (node (lf 110514274869385) (lf 129756331606048) (lf 110514274869385) (lf 110514274869385)) (lf 2105591) (lf 117653516058659)) (node (node (lf 6509830169) (lf 1107982275759226928) (lf 6509830169) (lf 6509830169)) (lf 6510256153) (lf 3162407) (lf 10469605404)) (node (node (lf 8707709976289488486540) (lf 1062924286098145288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1876163) (lf 3342697) (lf 138552827412566))) (node (node (node (lf 13355786375) (lf 1130500272888872972) (lf 13355786375) (lf 13355786375)) (node (lf 8523358271) (lf 7305703369191469744150) (lf 8523358271) (lf 8523358271)) (lf 140203773485231) (lf 14227767363)) (node (node (lf 117108525670533) (lf 138004279394336) (lf 117108525670533) (lf 117108525670533)) (node (lf 51132458639373) (lf 936856485638996004) (lf 51132458639373) (lf 51132458639373)) (lf 14020088513050138345532) (lf 139651063988300)) (node (node (lf 10847144912193109418018) (lf 1062958374113345606) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 2056415) (lf 3473723) (lf 11543150636)) (node (node (lf 8781505959783715651750) (lf 8707502790911056789516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7047258149) (lf 3441021) (lf 9372080991117006307372)))) (node (node (node (node (lf 1204359) (lf 1144031961552699456) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 114358739009550) (lf 64324987297813) (lf 64324987297813)) (lf 7986798663) (lf 116561319460888)) (node (node (lf 3020005387) (lf 1130500273023090702) (lf 3020005387) (lf 3020005387)) (node (lf 97926681079912863791333380) (lf 792724797103849504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9224480056519836713138) (lf 107213927055404)) (node (node (lf 18143619768329) (lf 1062939682415673380) (lf 18143619768329) (lf 18143619768329)) (node (lf 7852433477) (lf 8560181070686570725444) (lf 7852433477) (lf 7852433477)) (lf 141304359002337) (lf 13422362648)) (node (node (lf 1450121) (lf 1099008061853302892) (lf 1450121) (lf 1450121)) (lf 16980353237) (lf 3457357) (lf 524342))) (node (node (node (lf 2483200005) (lf 1130493675550572552) (lf 2483200005) (lf 2483200005)) (node (lf 1548443) (lf 1153052356020912142) (lf 1548443) (lf 1548443)) (lf 1908967) (lf 89620667170844)) (node (node (lf 95667109314694) (lf 1062934734143586324) (lf 95667109314694) (lf 95667109314694)) (node (lf 1646665) (lf 1107982273275625504) (lf 1646665) (lf 1646665)) (lf 13798732086116386390102) (lf 10939269174)) (node (node (lf 846763051944411276) (lf 891809493645049904) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 65426780905495) (lf 140753461969006) (lf 65426780905495) (lf 65426780905495)) (lf 3457297) (lf 138546787123224)) (node (node (lf 59926403915789) (lf 140754334695542) (lf 59926403915789) (lf 59926403915789)) (lf 141302345474257) (lf 3375457) (lf 138551887888456))) (node (node (node (lf 1543577607) (lf 1130537656016338952) (lf 1543577607) (lf 1543577607)) (node (lf 4094074909) (lf 891795194289324054) (lf 4094074909) (lf 4094074909)) (lf 138554371817700) (lf 1335348)) (node (node (lf 10134659219) (lf 137999715434528) (lf 10134659219) (lf 10134659219)) (node (lf 128107132035269) (lf 17181573152) (lf 128107132035269) (lf 128107132035269)) (lf 2007273) (lf 139646432993344)) (node (node (lf 319523) (lf 891820488761327684) (lf 319523) (lf 319523)) (lf 1549291054011318296) (lf 3326247) (lf 139648446742556)) (node (node (lf 26941189316623) (lf 936838891573641224) (lf 26941189316623) (lf 26941189316623)) (lf 1892547) (lf 3457393) (lf 139654889193596))) (node (node (node (lf 11208417415) (lf 114359612309516) (lf 11208417415) (lf 11208417415)) (node (lf 17114325167) (lf 8560181045397803286550) (lf 17114325167) (lf 17114325167)) (lf 139654017663150) (lf 15033720928)) (node (node (lf 116558232961156) (lf 130852286480416) (lf 116558232961156) (lf 116558232961156)) (node (lf 12249124504285601153036) (lf 1062963872275464228) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9445872513899808129212) (lf 1135023665269669972)) (node (node (lf 11745419399) (lf 1098987171132375110) (lf 11745419399) (lf 11745419399)) (lf 2056395) (lf 3408193) (lf 117659287601196)) (node (node (lf 8781505959233624260750) (lf 1062926485121400844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7852564517) (lf 3359103) (lf 5100798004)))) (node (node (node (node (lf 1335435) (lf 1135023662652096588) (lf 1335435) (lf 1335435)) (node (lf 65424633159703) (lf 1107963581577822222) (lf 65424633159703) (lf 65424633159703)) (lf 16577798375) (lf 138551552344088)) (node (node (lf 42334217805837) (lf 1062934733740933134) (lf 42334217805837) (lf 42334217805837)) (node (lf 1026930679425286276) (lf 1044926379994693664) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 68727329169461) (lf 1144021519279570988)) (node (node (lf 1677893641) (lf 1130500274633703462) (lf 1677893641) (lf 1677893641)) (node (lf 117112149942421) (lf 9076861041537218084932) (lf 117112149942421) (lf 117112149942421)) (lf 3195139) (lf 15033171992)) (node (node (lf 1044931881714614408) (lf 1108015258960576620) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 6510338135) (lf 3408207) (lf 15033172022))) (node (node (node (lf 10000343173) (lf 1130500272620437512) (lf 10000343173) (lf 10000343173)) (node (lf 2056383) (lf 792714901499150356) (lf 2056383) (lf 2056383)) (lf 15906726091) (lf 107212853313564)) (node (node (lf 1006739465) (lf 1130538756333289492) (lf 1006739465) (lf 1006739465)) (node (lf 4899528713) (lf 1107993268392067104) (lf 4899528713) (lf 4899528713)) (lf 17114783987) (lf 138549404860470)) (node (node (lf 8117414155484147122316) (lf 1044931880975925296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 999917328870719638) (lf 9076897092324469669996) (lf 999917328870719638) (lf 999917328870719638)) (lf 3391773) (lf 117653516156952)) (node (node (lf 130304007577765) (lf 666607513789169672) (lf 130304007577765) (lf 130304007577765)) (lf 140752589668560) (lf 3514795) (lf 15033172044))) (node (node (node (lf 2617368583) (lf 140754333794312) (lf 2617368583) (lf 2617368583)) (node (lf 8389107741) (lf 1098960780235374614) (lf 8389107741) (lf 8389107741)) (lf 138554371768492) (lf 548928)) (node (node (lf 14161207443) (lf 96765278027808) (lf 14161207443) (lf 14161207443)) (node (lf 1044945627757707400) (lf 1108015258624950304) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1040507) (lf 116553870311491)) (node (node (lf 1466531) (lf 1130531062973005892) (lf 1466531) (lf 1466531)) (lf 104576584825608356753915930) (lf 3359023) (lf 85766202359836)) (node (node (lf 91277957943850287122169870) (lf 8560172030501967134728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1925283) (lf 3162487) (lf 1135001672419278892))) (node (node (node (lf 1122313) (lf 1130533258238197772) (lf 1122313) (lf 1122313)) (node (lf 11806208975238779502624) (lf 9076843001849941131286) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7449976881) (lf 16912449603)) (node (node (lf 47832447000599) (lf 135248185573408) (lf 47832447000599) (lf 47832447000599)) (node (lf 1504262754990112782) (lf 140751448342564) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 14093884496544902398014) (lf 1144031966183538774)) (node (node (lf 1368229) (lf 140750777180230) (lf 1368229) (lf 1368229)) (lf 6510321741) (lf 3522881) (lf 11677368366)) (node (node (lf 4362477615) (lf 936845488911941644) (lf 4362477615) (lf 4362477615)) (lf 16443613413) (lf 89620666875928) (lf 117653516156980))))))
set_option maxRecDepth 524288 in
private def p17156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1625e83c509712fee018834497f3055c20d817297ef075c0b84bf583aa02f25e1c287082e0cc41534b05951e2c145e189d700de0af45784bc3818a0b04511807515e12c160298bf513ae01bc036806915d62c145118bc30bce171c2194bf5951e2bdc06280d114462bb423e8af903d202e25f9c21f099e2bf25e1c157178507062e68432837b07040de824897e316d42aa4bef801600541f48af717db07140544bcb87d210ca489ca990b8d24460908a8e83cb00b452780d700622bbc14689fd0052244c48880d1018a2bb45118091004e057c0ae8bcb049207940594bcb838204d45e54beb83b205c21a2c28507ea0c5c14c434386860dac1a24be980f62dc25f3c30b06812f9618c829896a70a345a94bdb843e2f6a4fec02f005627f239dc11b06661cea5f1c417066e0a9a5f0cbcd00b62f7e2e6808717bb16d42984bdb82ae2f5a5ecc00f001604225ebc41300c605ca156c28f05592f562a985d10a752f4e03a82b097a30e44088c3ab0775043608880170219117e06b80f088bb117c1e5845c979f13741c5809d143a11440dd85f10ab717642ad45818272035c5ab455d8b0215725e6c41108652f2e04880a49793180c0a6865c978f0a341514bc58802117a5e1c54f016205c25e0c4e308ed2d3e0ef84df169d2efe2b985ce960b10442098b0482c7055401981b702c52ef606b80f6816702440594b0f812202a2585cb0d161e11f45854bb981da2ee22fdc28d07220a8a1e0c14d0c350efe1e08361077d179611185fb0ad317942b44bbb851a10141518399064204ea5dcc39902752ede1468409174603b41514bb5976a2edc0a98714976f1c7c5dac14f029a1eb209ec12702792ece278845697632ec40a681470e0d2ec638a81410e95148629084f6975f02440534bad8256049c0534bab894217242edc5e90bb52ea604880b4974f140c2394b9583aa11d25c8c01907c92dfe1438067054d2b162a485dd8ba21772550c15b08520f922a3c547153f17a42974a9d88f2171a54dc5890bce14b2249c3e509ca124c1bd4297850a0a5a54cc5e70b112a360aa816289d713742754a8983da11d2056c3ed058610ca055c0ab001a02b2211c26d0845287612e845109dd1d961d9827f0e6b16f42df857c8e1b13841cb84af09f117561c5844b0ba914860a781490e0d13de27b870d028e1cd227bc141029a1d9207dc4e109ea13dc24783ff07c903d607a800f01f5147e00e80170169002600485210a3d110622082ea9433024c0544a1380f2284a50ac3b30a022d242db4a13851e0cec21582b4810309dc0404a0f87fa0a6a292c3ef02c5148e0f580ba800f12ec1e184328003001c0008b948a27013407b442384a609fa0f1c5e70b8d05f60d3820c82f7049c5c8408381ae043a040c4e30a25001604080cd0196020c02c805b00aa014c0028001142a2aac54d81e102b605ec1e483d30816108c0be8ac5151a0fbc21985c90a42151c0b181a7036e116c56340818196016402a805303c6283c05d81e300b2032c54e8055141e033454b8081010607a4551852314260b2c181452380a62e5c54f840d051e148c15a83c907a610ac5528a9905e214945508a89037e116a291c053172e2a7c1f6832f0a45078e06680cb00aa014c5bf81e3155a078450b41e380a62dfc21680cd0196016402a81e3142628361658b8e83c7014c5bf80cb010601545d381e303c2061c0be8a1d143214945064ba7885a0a3c06680cb0102020c02a8053142207ac5cb82b515662abc19783ed081a148e2918432974b0ec41824ba3851a0564027802697430b345be4b9f88020a8a5cecb9b0865228645188a106f52e6e2d585c897331024027829e8b0b16d42c245ab8bd2151a291c5cb0a460c142d583b106a92e5e1688b7d88422e3a39cc3190e71153602580f68a4b10341f6800500022df4219809d0b9e058c292854c972b0fb42198b6d05312e4e2e885aa97230dec11c813e855f0a3c1574b8f851e0ac25c6c42d03dd2dc61478b8c96a3059c01345a196a2168254cc40f16e1284e5098aa903c22a625c6c42d05612e2e0ad817a9713035c0844b43872a2d0a5c3c0ef01da009a5c2c42b17070a3c15a4b7796ee0eca5c0c28f085a0ad25bfc15b085a05ea5bec40d16e116762fc859c96f7138427b4b798bd2160a293c5270b4115662f6855896ef17ac2dc45ef824e17ba5bac5850b6a152a5b9c5830bd216a22f7c39b0bdd1436271850c96e3001c00083ed052e2dbe2198b6d8b0617a42e44b6b825602d22f7c2650279174e2e984848acb15942f285ee96d30f541ed84728bef0f241e584728a5314a42f945d38bee17e42e945d78a4e175a5aec25b16b92d9e26f83a908c613f25b2c15d02be09225a3c4df08c62d1a5aac4dd16a92d8e5ac827c96c315dc29fc5ed0a7d2d7e148829306f52d761c7844d09dd2d6e092838f02612d662f5857696af03dc09c4b55871e13b25a9c405054115fe2a284798bce153a23bc47707a611e205cc0b9002a02ea295c52b0afd158e2958562969f2d3c2804b518bb217f25a7c5fd0ac317642b0455f8bf2157a5a6c0d7004d2d2e18583268bab121427785d50bd717b42f54b498bf217da5a3c26f075214045a2c27f0bee17e42ba4b4384c204f2294c5290a850a0e1d083b28277049c09d4281850608941404b41824a0e0c128814b0261) (ReplayFast.packedGroup 6 0xf92532c3d308ad285650a8a6486ab2f0c198835495db2da4262435786ae165a575c42717052a7654c8a698b8e2f32533cb790b9202b2527c3eb08650fd61fa8c2a944703fc0b84a1d87fa074a2c6c33114d10d562c68b9306a90db61b683ba942b0ccc19a8af2941f08145a349fd86422d4a488c06f055d171603785c48bf3017c61045ed8826055a2f3c40103a5178e28c83be8bc30e5409c45d986d60c9a2eac5910aae055a2e8c42d0565171621082b28b7f01a45c745bd85822f822c0c1270b0116d626e85d48b67049c5ab45b184ba2f3a2d7c04f176d168e15e8c1e8a4b01645fb42a782aa1492098c4dd14390496092813082cb05540b24133824a04ca0b8c287054d055e0ab817082df055c0b744ff89be13fa27ec4df09f9166626e8b5c89db137427644ef89ba13ba280c4df0a01165e16185e68b2b16fc2de458f8b7e168a2b9c5bf0b3114ce2b985328adf16d42c7408f8bb2023a2b6c5d90b2d14de2ec85368a7317b429c45358bda14d22a9c5ed0b2914ee2fc853a8a7b17442f043c78b8a0f1a1afc5b306bd14ee2d7835e8a7316c41af42318ade08c229ac56d0461023e29a808e8a63049c57a451180ce2fe2287c2bf1801142e1478bd282c70fcc0b144418522110227cc28d141d13d60938b42892f139424b44f389c6142a25ec4e30a1d0f16271851085d70a441754137824e04da09cc127027104fe093813e82d705640b5429d851a0a7219dc4e109e90c4627084f285670a3c159421182be0842150c29306210a7e27084f88537097c5aa41d3851a0a7a0bac28d0535041e215833a81770a345cc406d86160cf2001c1d315e201b40338aeb020e000c25e8061144601ac0ba80ba83a7074c001810700d62dc408381d3000601ac25e8aeb08260234021803f15de293c14cc2c3054108d6142829882e7104c0ab810302e5074e25e8003059e2bbc15b810700d6284c57e840f05422e2452741cd839a08d40e9410780060624083417583c207ac6118aec820f299c604891114ce2bac03184bd0826055c2988afd066a041c29d853d0ba215cc2a985e302ea14e41e2491194ce2444575429985320c4c07b40d580c6055c06a8bd517ad173e16185ce93af10ac5c745e78072173a2d6c06f07cf109c5c742b5887a115a036c2b5181a000c25e803f00da0f9c1f583ed15f62bbc2c4c321178d01b60368a6701ae000c03584bd15e20af40f1c4110b5a078c5e6406d897a2bc415e806d056a153c5f18c2c8ae310042c1454f82ae10441438bcd0b8e179c2a78589182a05ca2a1c543046216fc2b8406d95d60ad44eb8a4f000601b46048b8914cd275e60582b48aaf15cc2ab453983aa13ec236847715f10ad629c84bd15e20af42088287056a299c19982a70b1a174429d810712232fcc57f473b86c60cf215acaf1097a0af400182b5007e104403580d70b5a179c2e380ad183e2f2c5778afb15ee0a341908b9e8b5b0a1c2c482a7065e043a29cc00303122baa15acaf1149e0ad457e8531899e2bfa15ac4bd057a0cc45e185890bce169c1a9831b18490a8e1d78080854300e40568b6d0b9d07961d18a1482072a742194007801a02da001c9d7097a0b244eb8c0f15d6016425e8c0f15d6104c150828f13ae16b4527800314ce001c57782a30b9a16d4298891103c9001e25e89111789000e4eb8c0f15d612f42098c0515da046c5e28aef000610cc5e583eb15ee2bec15a89fd0e76021a001c9d7000e046c19785c70b9a179c2da85390a62021c00181028b5b275c003832f185214cc2b985ad182e309239dc5310b6a15545ed84cb15f9173e14283ed17c90a86003832f13ae12f42188af105c20a1c208805b054e163c2c485b50bce17342968c1f18522bec5278bcd015a0f9c577828d009a0a82151c04d097a10cc1f383eb15f60c8415142b5970213c457f4007821a001a082c05908660414614400793ae12f45338057181e2bac15a8afd066a087c00342b594ce275c08d8057181e2bac2e7808713fa00a458284bd14ce1cec2158c0f15d6104c4eb805702362f14577828d05691cee4eb84bd08622bc4170873a8b9f12f420985330a6215cc2da85cf0aaa10cc5ed8c2d87d62bf42658afa981f30140c28aec97bf0a1c6074bc580622f7c0564b81838a2f12547c07b170107960438a8f03ca03140388a2298570a1414c4bef82ae05ca582cc0515da12f400a8bef17da2c12003c41302ae05cc2ab85730b9e178c0034c29805a309e08f8086984b2bec26a8afe980b30144eb4beb82ae2faa611c48115f130862098bf6983f0fac5e64ba7887a2e9a60ec43f06f52efe5b68bcc976710f45d94105977e14ca06ac0d5022a041260dc07517510cee147807906760aca158c28f00de0ac2150c3210541306600e80bc8ad717e42b58230982f047c18d835297ef055c5fb4c1581fe0a9a609c3db08e9304601f808c981f0ccc153432d851e108416a82b086530ca41b1832c981b293c605c11d151d302608c8a8e980f0a341504af5873204e22f4c3cb08e912f625e8af48b530a3402482a28b070a34024829e86af160c18c85e90b520d5a5f8c3d707b2009a5f1c287043e2f8c5fc8bf10b1d30160688a8e980712fc1f24c0180b62f0a2e1c5e90b860f1a2efc5e70bbd2ffe21e845a97fb0a140188298953f10f423a44bd89b22bfa25cca9f0b05)) (q (ReplayFast.packedGroup 6 0xc241d285390b3e0bfc05781d703da18cc04f868a92d3019c20d812b0aaa17e4486c15717ea227a34ec1290256056c013869d10fa243448b818112bb0334427490d824e06c434b809b0c5d1a7648681b30d2e2574613836903661a5c4ae823708961a74445495d83660a3411b836905e2120c4ae844b12d21a7634e84d3053d24361468c2d036a1a5c178890d030630be241895c985b21a40c18c27890621e2612c12902561a2c3448026984706cc4344c218256031c05a886096c7027c099457988020ffc191456987022d8c277422184d6088413e85690af1306e1c18564983317bc0228bf883f7068405881fa969f0e7c1d1881683f707ec13a846d169d305e12d8099026530561d187b09827052431b4c0f8732146c2578c0d84ca0cea5f0c39b17c12fe61cd8bf8847709dc0fac4c3075e12f20f8c1f5047607c2605c3090a7530262278b9e980f0eb428c8c0584ee0f12600c51b16f52fe6132813a8463025417b41df83be08c417f4bf3871613ba5f5c07717112f961c882e897c709cc541455f8abe077a5f0c26516f52f7e1d68519077904c61c5813097af133c1a14bd585ca0bda5dbc3ad07792e7e13785d388c60ea42e945c58b8a1e92541c3a915052d5612c849f09d92d36152833c967312bc5894b2996b213ba589c2630a360e4c19d4b0789de2c0610d82f295f30eb428b83bc95ef083c10cc259043213b2576c39502752a6e1d683ba9507118c2804a338bde0e6c0e28b7a890f175c2434a0386160cfa4f6c39305d1267e17282fe93370c0c1df45d38ba6140238bc42515d917160a687168ae711b4280456581ca049210cc5650431158e28085a105fd1446185832289ff12bc19d42f5896a13fa174c3ab0779087610e82f485ab0e441de42318ac6169210ec56d0a81086e2b985f2835f0bac1bd41a9872a04f20ccc059057e106c0438a9b02e104061fc8af8811f0b542e2400982aa0a1c297852d0b5611e454c8a8d0a2205c40d781a9043a086c080823100120ba404740b380e62f4a02ec05d033202ca2b0c0711699148e20d815682c301cc29140b38166058458041e183aa044e0388c1902250176589805d173e27b20b0c05d13da063c5db40b3967228cc05781e108c201744f6899b133e05840178bd51652016c16080b300e62c1c0cf81f90ac2280c043456187de00bc297852d0b5611e415381650bda09540d08560940728cc0388af7150502ce0598b55140502ce02e8161146602cc0f04bd582c228cc0f0805d00ea2d5450180b3812202cc0cf8bd383d602f2002c005010d2d5602e8b5513d9158620980590bda2fbc107827103be15841184bcf83aa02e22e7c3ad0979149e03a83e6897300b461484b90b9d0fd618e83f486bf149c1af4bc5882610ca5d7c41301592e5620982c908652d5e5ca8156967f0f546094b3b805a0b1454e40fd881203f211ac3f90469124624882109667012414e4b1f87de2be256fc409009e2f1a220c093088128ce56f8a32960b00c40434aff85822f320f0c05d13da07845ab40fd809e301a04bc28702aa015c01585c90b8e17342d58a9917ba0a9c0b8808701fa025c00441e1978a2ce402e89ed059207820e0cbdd038107860f08b2915be306c5194adf80ba2ccc4f64a5183ba17b22c8c2cb0b0507860f08029008e01145808a5100ba27b402d859117ba309a2c8cbc516722cec2408b130aaa152c15381a7041a06140ea85ed160d078659d8aff16762f1459c840d00ba27b40488adf0b2207840178031005a2c0458f8a51175e16bc03880651505078656f8591012201744f6805b16762f1459c840d024201940438a830a5a01c405b8af1160e0784582459180ba27b402d85910ade14cc2e68b3f0242021a59fcbc5167201744f6802f006200b45808b1f14a210245e383210b462cfa5e2c05d13da06645dbcb13173f034456f4b9987fa0b5c2c149fd809a27f25c0c3f715f12d0e1fe8b4296e310545f54b6980f62e825aec07916f92d5e5aa8a0296a710845a94b5581962b7a5a9c2d10a152d0e16681d29667031456f4aff85f228ca003c00701192bee034809115e12be601981b115192bbe577854495eb0d841a0455786d60eea0f4c31903622bea02ec05d0aae2ca457a81e9033a2ce254ec319185507a658081e9032e2c4c0148043007e00f458f8a5114060c640d885d483d30fbc035808d03122c1c03382bd082201ac54e81e3163e035c0f44af58aae2ca402e819516722bd40c08b0695eb010415e806b00ce2bd452880d7011a078c54e83ed163d2bd6020841105322c7c20481d3153b0b6459945d585862bea02ec05d1652155e0378af9140600f457a405d95062bfc519805d15f2280c1998b430aae2c1c0c68b390302104415e8b0102e20fbc54e45578666017401e81971626075c20d85d516722d4c2c8855717ed2d4e19981710572287458f45d588360af42ea817096870adc5418333146601745a18b39082205c42b785cd16660b640568b1e96870b6c5994b0589022c4a57fcaf90ace280a57ec04103992bee1fc8a8d16ea30aa57cc1971626033c56f4af782322b7a57acaf501190cb6037832c95eb0b4c599456780d22ea20f4c29914a102ce0f480b2846b00ec11a42238a6a159c1114af380b230a2578c41b00ce2bbe23c8bf502ad1636199858c80cb01945ef41a5834a) (ReplayFast.packedGroup 6 0x165e15b83e70592211415d88408a67001416485328b17090c11e812b017a2e34285458788022ffa2b7c0d1019a21922a7c0c7019a2182299c853090200a2263c5c51061123e25e8472800b00a4094812b000a131c4138841174620d458f84810b56214c2e4812b02522e8c41a83ef179a21142478848898f18bc014448f85960f9a0e7cb9b025d00160148005015d058602d8170800b00142978bdd16f217340e780ac800b123c01883ed098e2de42e48481015a04bc5e6840b082600144398973124202fc0b08898800b04ac002892b134e22245e980bf114900165098533174e220400288ca8a672344002888a898f00c41f6859718560c4c066812701ea218a247c827091e104c41c817f106a2c7c2a58585039d123e01a83ed0252049c21982990b9220ac5bc85ab185604041898835009603e20e7c4130822103c206840b039e123c4298859174e2172247cbfb091e268c4d78ba71361123e1ff848f134e2ecc4da448f87fe123c26389ab125e10f455041cf851e21144bd897f17f6131c4bb4051882202b2014c129021204a409588c30052073c1468051004e056c48e41cf82520da41ba812b1266018c45783250632045430b8615004d018e094812701e10146461806300a224fc0578029039e21b41218129046e049c095828d1746009c0e4890907de198c299811b107a0b3c2a789368a67182404c85fe839f0adc16185e7126500a64618051127e21b42b7891d00520b24161883d008624ca014c413039e21b421980290b9217345bc8bdd0a6620f4002c11b000915be0c4856f126e10b449f802911860dc41ba883d0592046c2c389330b160d045c1458b800a14bc5bc83450996252a2c3c0570592073c014804f009a24244578c290a5e2f742d585cd02ca085c4a5812f0996253a2b7c8c3127e049c1b88375054a104415e833300ca0cfc2c58b790a6620f408d870b01361cfa299c043007e24cc2cb88ae87e30f4c22d41cf87da0fbc499804f121104be207843280a304ac0948051039e009c1ee80af07f6090c11b8193025d073e0578159046e090c0e483df07f6116a091c12902562fc2028c0af07f6090c11b8051087a048c41e8041025f072422d412380a2107405783fb0022004c21e83e5024624cc014886d058a24ec5cb8937025e016c162852f0a5a2de454c8bfb1786252c247894e80a3048c49981cf107a0b1401480af10da090c11b805100960724097852f16f22fec4a5845d09e2254a097c00502422372028c123039e20f44368243047a01440c181ef025d073e091893310da090c11b836906ea010401f81c9115e0c9418c818d128e090c093823d123a07bc34e889503ba1f6404c875c825f04ac05f8696824702bc1218237009e072409182d71275048e026836906ea13e422e84af064d02be0578123128621b40978933008620f41f882b7057e0b240e743f1808620f402688af023e013c4848029065715bc0b1412f824621b44a180af00520fc409781b712120104025883d115e0b1408f8b3b0b0e14cc00241cf865624fa097c12310da250c11b8243039e04ba195cb7d126d048e091887d0186076e5b5889e83af17144794123815e08dc12181cf06d20dd4091862f03ae0cac021803f064a076c319895b05b630ba319c1b505e21fa418c80c316d6223a0edc37506d2010c01f832503ae06d431982f10fd20c640ed83e7116518ce021830312b50cae31780af046e090c0e781d70256030c05a882883b70ae43f341d7904e010c020803f03b6120c43c81d709a6222a0ebc86310d221c41b48375110a0cac0eb462f819a30822b7c54b17ba00121bcc49f01d622f20ebc31d042e1f72091c243047a048c5b581f2824702bc11b8243039e048c23f81db03ae010c429837906e20da41ba812b018e02f445041d79102258c097c2f10ee9048e05782370486073c094812702562e8c025847f12c6220445d82f1036a1d6409788f6815f04a409580af03ae056434a8027024615bc0da88248adf090c093823d10fa264c2b781ef124e0764353809f0c6515be0c184811319075e05782370486073c094823d025615bc0ed868b03ae07bc0ad80270c5e1944412c47f1101194617888248c5f076c093862f013621f20ebc1db184a04ac05e81290256075c0ad8650904b0a3423f896283b7076c611887c83b706c40da891683af20940ed81d7125120961bc837106d20dd444981d911411a7609580bc8adf08dc12181cf128615bc4364697817a2252057c2370486073c057894310da1a542b7c909036e04a4095868b05e224ec499828d004e056c1e8856f03a51a564368943046e090c0e78129024e04ac0ac8ba3004e24cc1788697013218fa057c0af046e090c0e7869d025204ac09181b3036a21a40ac802716d60f741eb8243047a2a22091c2370486073c091468b825204ac34a8697004d19463288026824704a409586510c9e009a057c129025621f4057802702b2245c0d8887d046e090c0e781228adf0b5c16c819e8a730b3c166819e8247049c316809b0d2902be11b8243039e1a74493887d08c204ac146828f12c225bc01a841b00ce02bc48b81b107f22a340918544815f02bc4c6819512b9048e23c8bf7121902be493828f12de019c20d828d12c200d441282430246049c11e82bb07da25a42c2856f18560a5c0b8838505da))) (q (q (ReplayFast.packedGroup 6 0x18f629483788ab70e3c277421b871e097c2ad8124826304c410d84508ab714a414d45418ab615022c7c58f0af918be04d862e8b2f2d8413f4451871611442cb45e9879217a231dcae515b611f457042a389860a8a319c20b0c63082455c462f8ada2f52315c38f0ea906965b281a50491185e135879e8bdb01d416f45e7827a04ec0228b0e8b0f080c2c345d581621e222e8c2f9158d16f61828b108b630c1456b447188e20f922ccc1fd0845165e04e8bd48b1714ac13e45898536038c24c83288b0f094c09885b10bea08ac2bfc52b04fd15ce2258bf28ad316641c78529182d079626f81e481e70b14079432b84a615a2019c033065512e616184b88adf00ec2ea435785860d5a2b2c2750ae5153e1f5812e847b0fdc11e452f828a306a0fdc3a903f514961318a328a47095c2b244d385922bca1d3c05914a100e601c8a9c80bf017c5fb425b84b60e9a17ac27305e90de612f83788993019c29144c7870e2d521fac03907e9100e1c98af8808f100c02342a5880a0a9224bc39b1819124603d85d0891f0dfc1d943a7871a2d8a077c0ef027d0bd61d382f488bf093c101827a883b172409741c7871a071a1bcc38f0265071e04d813282d713046014047808e071c0b54371805e0fbc2de40d981b2124216bc0590bd908d65bc8234854b01342c4424380760fe46154241884e11ca11ec21702c908de0058b8e83d3238c15c88e683b72e740eb41d98836019c23c8b5683af00ec1fc8a8c8257006c5c840f985ae179a079c11f0e71025e20d852480c70b2c05d404f96ee13ba020c1270cc200ae0a3862a800b00144c2804f109e0b4c4b782db131a00ac4b08041122e0fe415b8bbf000a013c427802b12c2010448b83f900760adc094812718562a7418988b7007e03e2027c04f12de016c01589610082245c01d8005056e018c464811b010e001403f804f00560b7c4b78961056e14bc2968b7915322fec287824080c7018c44f807116d5018e06288f2809f00ac4b08041122e00ec00282b7009e018c043812111e5018e03188b70082245c002802b12c20fe401d82b7024e14bc5bc8c2b062603d2031c985000a0b444c6802b12c20adc25c804f80a601540ed4041809e0104427804706e221f2027c04f03262632027c005130a013c42782d312de1044015896100c60a6445b404f805625841f68159000a0adc0948127025600c4027896f051e009c02980790972232445b811b010e14bc5bc8c2b062603e2027c02b00fe10c400282a505bd00ae015841d10f900ae4c2800505b2213c02788b7023e025c48b812b02522e8c01582cb12de016c16b898d08220adc043852d08f22a6403288c900e201dc44f89270bf2063c4a1404f812e245c0278062812f261400282d9109e00ac0eb88b7009a261400282d9109e00ac0eb88b705ae2634165896f08220adc09380f3132e168c04b845f119103ce0eb88b70252049c19080f283af261400282d9109e0b5c4c683ef059625bc091c11f0b79001600281d70246227c03a806903b1048e0918961083a21f406088f283b325bc15f884e8247075c09182c5109d048e002806f057225ba002c005131a048c4b082c303ad048e091887d000a26341218129046e049c095828d174607440ec802716d607a41f3896f057a18ec04c869283d3227c0ad89270486049c11e899303ee077431880990d110766021884f024621f45b580bf113d048e002898d083a2584091803d109e0b1c0eb4123800a26341bc896f07ce264c206828f083a25841f68129024e04ac09180a503d2009c28581a7124e056444f891700be077401d81d886f300144c6837903ad10760248bac86f30b04427803d175900164c28b9712de23cc2e282bf000a213a1b8c0cb11e500161218237024e04ac0ca819b000a072c01e80a48483265c264899c83d304a4095815b00f6009a0ecc3711519033e1c7825f09dd02be2138a9e8117130c19e402982360ccc0cc4005800a06440ec8005019e02bc14b808b056e00a409380631762219447188d5115600d40f440cf80520de4067802906f2030c20e410180760fe41208100883b2dac448437990ca00a42e283790d3a03244304379815e00140ec8297048608f420e81f303de162c1bc441d815e00140ec8297048608f45b583e703da0de60c6887110f20aec43942978802010c16c81d284832dd414b41d990ee00a406788ea817b12a419d4005800a00a42478241048608dc11e81d9039202f44298379108a060c0f782f90d3a20a205ec0bd0a9e00a21fdc73505050de60ac812902560de205ec237048607640e482410256090c11e80bd030607ba0ecc0290ade00a412088270326062c41a81b110a6090c11e883903de07643b643718afe055a120c0af087a090424b83fb08b2107411b8371047a0da423985150676132425e4497800a00a4247c879019a212a120c0050052131c12080cd10f10de61478b5086eb0cbc0b04241883a02bc21e8237048607242c38371047a13442478375083a04ac0948237048607245d180af0806056421e83690482134c191849707ca11cc00984d30a2a04a409380f908761b6c36e86ad06f218f2263c005046e090c0e48587109610ec2634587825604a45d182b707ce14cc42282b9108114ce16282bf12ad00160578243025208dc09580050a66165c5d181c90b0d) (ReplayFast.packedGroup 6 0x11e42e3855517ba15445bc8917031e018a1fac4d31181018e03182c711862e52163c4e509c2101c259831309aa25ac08bc3ed058e2ff2031c3f500c6164426a811687eb104c35680ba874f120c4b84031922e0b24018411791aa09044c0406387d6262403189788097139c27188d08063063c48b83a70062080416b40318826016449a803107da10bc4a6843307da17242e68b7917ba2ff41fa8909062622c402580f701ae231408b88e0885f0fb427284e1080e12cc1898c2b16da2f121d3c9170326063c2738377048e0dbc1b38159051a102421783a7093a124c4a8854f129a13544aa449d874e232c16b81d51272307c4a684cb0939164620484e509c212cc19084d311610e9e46585c715320e9c4a48427084a24e42878950874f0e9c44b893d0b8e104c2c8886f019623822c8ca9908121644048893900ca2bc403888c4885f01645b8842f130e233448b442f922e104c2fc805916e210bc2e380cd1106233616b88a383aa2f02441ca990812228c4418591012225d4578806500e22332217c05916e2232c204828d122e064c2738377048e0dbc1b38159085e109424989750b46132c4d2442f919610bc213891c885f232c031842e923b232c16b81d5093b138c24e447b89ce091411f84e3084e149c0f6847a922f064c0c8818f109a250406888ee8fe7118c3f9490d805a00a2120c4e709c60902484c2c7160923ce4798843057e2562479c2b9058a211a475c48111f1239e15e82c312b1235624089ac91a3109c23d48cb89ce13940ac828d08120f92464c4110826248a461c3ed07d6259a45ecaef03ad22ee0d98a8c916f112c0274465828e071a0f2c46503c922ce12e844d009d151e0d98546915f22bc4f382c5163122be15c82bf13c122ae034808c914b106c5bf45979682052c2cb48a18a7e16e4141489f87220c8a44cc3ab140522561b583b89127146c24b45798af2115c2738c1c85eb083c17a48918746094c137858b8766162c2e0488f88c60a0c24285d70b75143613b850c9117108415648898a560a02188c263062108f601b823c8a5f095c297400980ce00220f1c06703c5013e1c0804e910b0e041c1864a91030e8c1cf87d090fb10145e34877885a0f9240fc81f142d21ce1788aa890db007400780a8906b056441a485d87360a7a41ec26f03c920d60ae81ca8df30e041be86f89053094c4144827836606c4500481387020df4409482581361d12344c20303fa1a2240fcaad018e2732403c40102e916a620085a88fcf0bc43f347fb813a02643a747e596b20a023cfc253104a1a4a3b0c38106fe0df440f475587622ed2255c4ab10b91a9e12d8b610dd119261ff845a8ab7097c29f85eb06f2156c04a886c8c8b119c51345bd8b7a1e7a2a3c0870a8e2a322eac399027907d65da81f48443113424241f58baa088413b81f50f3e04342de8a628bab2ed42ea461790e6209a2dec8350e3d059e0b386a689ef191c0a386d088ab003400580b486231154256831084431f5430b87ad044213dc29282090b7913de30b822117c2110c3d6826f0fca174a110c4f7044118c61cb83228c2f1f4c3d682530412185c3df462b87fe12ca30bc4630b6903be1cc8261014603ba110c7d50f5a088430b826f041220f45f046178f5a082430b880704a61fea30bc7ad0a6b08243bc450384a613ba249c42b0925128e006801d01ed127623b842e89372fe460c80f6888b17ac2b941b98ab214d410981b8856b17dc15a42218c621d5428a87d30f261754251820b0eaa18c43d682530936082430b879f0e3e140c55b846104422a5c10f862b0a461112110c16d0312088408d89ca89371eb4105861704a609f42bb85eb0c5613bc1048ab309b221da222c2530c621754251820b0c8a19243b0820904422ab455b8281060e10642bd84d909aa0adc2eb8aaf156a153c242849d0936172422285c28c631754251820b0c6102f613180bc8c6318c43d6438987122d6a43cc0e501e228fa43bc47d155d17562ea80b9060a285a439c01d002e02da438c4c317cd21b622181cc8e73097c39c4869808a03c23aac7d50eaa1e4c12b87ad168e08243d64221841e0882258c325064e12c40e9486387b20f7c23947d9803a003c0534387893e0e1c07482188bcb2d6c14d80e30bc91de61268b468a5309642b94125824a14a426345238fb2148a27fc39709fd0bd607f82f489471de43aa80ab0132128a3fdcb470ff5218623382fe8bcb12645a544b584d6117a17ac273096a179417a462f8c5e17c21c4c2170535049612b838901d6049239cc7390a5215ca42ec4b107c9216600f8011014d129e149828d0645128e18289f48787129c1e184a290a709bc541447188de11c2427c24f0375212e00a800b015120f622185d290732e2409d427b84d609ea3f2c209040e1f9241ac0ff0f9920c60bc81f08dd3093c13f46e58dca1ba4013482b8a8206ea414c26f04fd209e0388108904b2d6413f47e986e60d9c19247dd8a4a2ae23eccb6104f9034e05880d28f13068c10581ca8edb110c5ea45638752158a3aec30515591cfe5e38adf0092072239cc25f038d1cd612f8b5a8e1702c450f41dd952e28440ee8ab28dbb01ac08446db807a0232356c2b708651a9e05181c88d3b09ac13e469784a22d1a34acac509491a4e12984ec8d1708245a3466386c60cfa328c90516c9)) (q (ReplayFast.packedGroup 6 0x4ac42f83fd058a25aa067c42b019e0ac442f40cf820e234c08d8001123600bc1648057010e2f742e683ef178a2fa4498408b93fa2302028c42509ca138c262832f02e20af4268899080830f9c14b847b135900ae4b589a10002246c1228239111a07440db87e6804b21cc4f9401395ba174450d4005800a00ac118812d002618041a786430116014432688851122192a009c12d00260a3414d8bf9004a1be404580cf04de0e8c118858a804b094c12686b4802712641e7802500260f8402080f717f212ca020c21b0d02022c096823107021a4c2f985f50b2a14ac02081e907461b0a0f4c231076504b6118802b0c2618e41a7808b0d9a1b6410d828d07461aac36a849904b20e045bb84ec80a3009400980f100a100ae015812d0c260d3c366412d8056022c0a482510d16033e312834f0df900ae0458149019e0e0c096847304a2086c0f4802b04de148c35a44738292033c10d86d488db093413e4275875a13ca0f2c27503c90f761d183b287af0e84459439d836e06c4586439784ea11b40588562863b26840d989548527115c3c44291844a15ca015c02b0e090a3e561833314b10a361cc84a683d3187c06786008117022c0f44231829e181a0f4c607069619d209fc56d0b750306132813e80a30a34149839706490106129869c8057033c3264005800a19ea010c0c1018a26e200dc9bb019627ba002c533087607a433283dd079e0a3c009828d00420b7400d845700561b2436a844b000a0104271886f063a0e5405385470c71010600283dd07ae11cc36c8463167a265418e402b87ba0f3c22b8209005601040288589173d0146129820908c616d433540418e0a1bbc12980510716112c17285730262051c2f8869f0c9a15b411884f480571a042718051008221bc18e83950c61006e201868708c60f74146828f05ba0f5c20184730726138400d82910526008431f804106f60c741ce80b5146e1984137802b0a022f842fe84430bae0324242463f95ca23dc18e46318036008405a86810026008405380510c62112c3354631940a030451a45898dd6112c340454781362812299c1e90cc912761d5833e83d3006c00982b7011a07a214dc02500260a34149829b01ed0c5e15f82c9058a2c5a178c2b9057a277a10dc4af04350a6e191839901e1086e14682930c6107a60f482b7060e086a045c3af011507a6146828f11e6086c14d82b9057e21040f442bb8586279214dc21b051a0a3c479829b108a07a214dc21b051a0a3c4798533058a0c7458c41e9863a22ba028c0cf09d20f741e782bb00a20e5422b863f08962b3a028c2bb09d2033c1df829b03d221bc1ee83d7051e0a3456183bb05ba11cc1d58ad1099a2b54198805083d307a433242bb89d2033c14d83dd07ae0aec31f839510de0bc4377847308c623e215dc4e9019e0a6c1ee83cf08ae112c15d42f187ba0f5c4378473051e006c010831d15962b9417c80b514410aee57088f506390a6e1ee83cf00260a34010812711c6029c31f845710ca0bc400241e9851e0a3437f829b03d20c5a14dc28f11d20aec14d88ee862f0c5c18e828f0536127218ec29105260ed41db837a862f1bfc14782b915950a6e147829b09b22b2a14dc2b9051a1364560421b84360a3c14689dd0572278a10dc2c50a8d033e14d8317019e1ce437040cf8436033c359408b851e0a4c04540cf863a0a6c2c485b90a7e17ac1bc82f1019d16261c78282863b0e3c18e83b3073a1b8a18ec29b051a16e418e85890dc11b8e147829307660e7c1d186e301161bba359c0250036004c01087390dc90a6e37f825f071e009400d8013051a008414d85890b720a0c37282e5038e087604d821c85370a6c37f88830de90a6e37f838f024a1acc1d083b30b7214fc2f5873506360a6a441c6e104be0e3c45b857308960d7458046ff91061bfc14683b5076e23944718b5e91070a3455d487788760b722c4c53f0bd6162439a431d8a7e17ac39a831d0535086e1468293072221dc192849901c6086a43bc28d0526227a437c4e3075a2d7a31ec63d019d0c5e18b831904351bfe1468ac08a8f0a3c14682bf16290fce1f9854687e30f241f8459188f22a645118bee8aab155452b833515911556199833114c115462a88a41062e29222a8c31b06322af2269c3f31175127656682bd1585124e01d8c2a88f711f44d0442f859e2442203c3bb0a390fd64ba833113510d1649c833112a10b1e533834481a3120442a40638b8a2412028c4630dfd012e15e88468063139c272828f10ed00060bf8001031e247c0c8883b01a22362000c031032201442e38479031e20fc000884700ce2dc442a88a3099100060188191122e01442e384790826139c2728159051e018c16384270096232c1f281d51086101c0ab8001062e215a163c031032221540c7883f0902245a031c0310322245c15b82c30176210a028c031032201444218409122e104c27384e100c62f2c22b885080c700c40c8805110860adc05d40518322063c018883f122e104c1f680510866211c15b848108f62152018c917006215445bc83f5058e245c1fa88c3122e00c423c85c715fe018a1fac91700c60b0401884790b8e15545ee818f07ea10bc60f894c885f245c018855517ba11e42e3806307ea033424185a3110e011c4cc43f58812139427084b3064213541fa40638062) (q (ReplayFast.packedGroup 6 0x8e413080d594320dea009c013176200841c88023002203c406a81fb09ae218c1ef83d1004b115c31d40218046004407881fb07a20f8c2598021004a2f1c2a840258d9604b4357401380260efa010c21b0c29004e5d88019003e02d41d682d507a20f8c0fd84b309c60f7c1ec815b0022057400c815f02b2007c22b80a7178e0c0c5ef83690876136c2618b8305be065c0e68267049209dc28480210d12004c0ee8024853f15cc333429b87be0f44130820188ae20d2012c0250d490086351820107be0f6400c801f016e11d405886448037008400d429987222f7a096c6f70c8204b437d428d875600640118109140509ce1ec8019141908d6338868305ea196a118c4c716b211b210dc1fb0c16187409285fe83fb039c074863483bb07f40ee41fb8a360e4c17481fb0c0619b41a486708433163450a41fb8a360e4c0088023095e303c07880d483df146c4f641e9836206920ecc3af10e106d609384e104ca2d920d2c68d0c120394316417182e2193a0bec0bf13a905c632981fb0d0505b60b68a9103622ac20b6c1b7036a2a2a0b5c09d01361d6a0b0c2f113b5041e28c810682ab094c594827e827f14fc2f585e4825f0ecc09f82f2825b09bc0a1824d071e148a095c39b17c2125c07d864882270eb41c984bd01160f12083c395176d00160488045000903ee13180bd06222dec229807e811710945bd843d011501b61d5806c81ab176416a40d1809216a45e38405053d024e21f809305d500160028560819f001423840cb800a0692064c00502d503160028b86811f0014550408b800a03ea03fc00507c9009e002802680c72e3c1e982ea80c30ebc26184f280b7010c14e40538002235a025c0d7007e08d2018c031089a112c3ed40319002113c3ef402b88c6200a003c02b00c600c4025884d000e065c4b6804b109a250402980690002245436d808d031221ec0068043124a06c44af841b00ce22f2029c94100a62272003c03100c600ac025884d000e22740cb894100a703244774007832e022c003404b89c2138c28e84cf076223bc4c78121009625b42e282c512be0314065889d10f604ac285404b80b60afc1aa403180c200c40fc800100c6012c03f819e809700c4047804b00a609042e288ea800f01bc0034053848203442408483132a0b0c14b8964809700c404780530096239c14b82bd074d014e018806100c600ac464836f06e6135426780d5067a033c2e384791532014c496897d0bf2132403288a703aa044c4674053820e000406785c90b8e16ac23c8053121e248c58f85f910ea226c01e88aa80a72a6400083311786229402989070db62c7c435410783f2041a030c02b0002133c0c48be9025a20dc42d884702aa0fbc2078287009613545e688570b92171c24483311532177c2e184bb096e05c4139806108d20b9c2b1412d97d20b242e2802b099e000446b890111d20fbc2878913025d04ae1e48582821f103c14c4031811e018c015812b0062247c0878189107d043e267810f12a20b2409785c71532143c5f48938806300040b6819f0826043c09684330b8e00c454c84e7048224e40ec88a5084a0d12018c12d02da091411f84e3129207bc018412d857a0b0c49c893504820a5c4a4847d128904ae015812b021e04b40b082c9032e139c27082bd0586211c421824110aa11f4428840108ad058620984330b92171c2d5847902c217140cb883282c300bc16b82a703aa05f2096c12d0b8a061446c412d859206140cb883a8257000448588d70b8a00041648197106d043e26a80d4820f00040cf40d580020fbc1f58918819f2f14219840f1259023e015836f06ce138427184068117091411f852703de10b42df406389b200aa028c46708c61fd2018c4670fe500ae01889910056260403182bf033a217a020c03b16f216ac249849f02c900c6015898106de138c1b982bd006226b402089b7067a0cc4231881c808300c44d6802b13020af4208800112360fbc2658433136617242e385ab153208f403282f91182234c45480d700e2078c0878931065e06240b0885e806300ac4c082bd082213942718031126210a402081890996131442f89b3065e058448985a28083001427284e7005626040188931154210a40ad82bd08620dbc2708373136e0cf4198881b09b6126425584050ffa20644b5831506320864107880880630af4000891b07de019c01889b7025e244c5e1403180ce000448d82bd08220fbc5e285c715320142015c0cf136e0dbc1b9803112d600ac4698341066a1244498821f10120b0c1628991011e217a015c031019e26dc0158b5d132100ae000891b12d60fe401d84e509c2103c16182c7053202b44d988c10b92035c5bc823509260114189862b005500c60188421084e26444d680410592217c0cb848112a901060678031085a10840208931025a04ac42f4041936e264449888d3066a087c06a808b09b500c606789b70002246c1b78373020e26441f78041025e171c23c803111a60d045ed8491126100c606789b7020e2644000891b07de010409785c90b5604ac42f802f054e04b4498815b00620614200831c825b000448d89b713220fbc097802f0b9a2f7402c808702422412095c07900860232020c10713220b2442f898b00de0102083c4e709ca0ff40958b8e819f018c06789910856275c27384e500de) (ReplayFast.packedGroup 6 0x14b423c81e1099100ce5258033154a061c55b8ad5173227e4066818d13a500ce04b8009156e066c4e9803715aa2e644fc811f057e016404380330a5a0174578800d01f102ae0048ab70336274c017807100ea29840148ac880cf1204571400980122b2403389d300de2b540da8ae3172e120456c406780ce02ac56c406780122b242418067090201740ea80af15c506761658ad4820327e42b8805c815702ac05bc0c7143d02ae004809795922d4c56a406785ae11e410740098012019c0ce89d280cf2b5403380cd13f1019e017800917322afc1fc80670a8a031c2698a8d143e01740d380aa80cf106c033847902ae017c0ea80b9143d002656c80b7012e274c0668008812f2b6405b848111fa23fc56a8097163e15142a5848308f22a642c2805d0bf2229414b83a5157e040412182ef05da267c184835e816f0af456c409795b20af4004c9f907de106c03388fd11fe08044e9802f041e11e404b82d7143e075404880b700e229842c88009010d083e01783ef0a8a081c546420187de29a40fec47915f617e450f40ab961e117460c80aa83f7047c08d8a4b000a29820f4c26510b9079e12e82050fca13ba047c5f7011d077e1d784c30a2a09dc25e41dd873a27fa0e7c2bf05e107361c881dc838f0e4428841b984a211920dac2d30b5906ce12a81b88363145427f41ad861a0c92099c26d06b20d6c17f81df0b4a089c2bf41138a2e044a04dcbc9013608240ac81f9003e1b4c099883504c218dc2ad838f0b72008414186d0835309dc124415d84c220d4099c3df07a2007c22b409b83f20572012c1d507be0f6423a846715c900660128ae901360062012c13308c20f7c1e884d1004900660ad8aa70032008c0d4821f0212298a0d4c13308c61b02099c13315ca04cc0ad8aa3003e006401181a904ee141457181ad043e042452e41ad803e09a435b86a10d7e07fc129827f0aee17ac2b986b88353008428e41338266141c43141338266007c11983df07a208040ac8a951572007c1ef83d108b22b840d9815d80821a42099c3df07b2079c23a40d38c6e1aa4008802310f2183a04dc2770ca5007e32e8021028a082400f85ef012a06d404d824f003e06d4010815d0c9e052c3ae409b84d209fc2ba857b169214dc069865310a609dc341401f8c4e197400f8021034a0e0c128809b114204ca04dc09b0ccd007e01081a503ea191c368801f0d2e145438141a589ee054c609415d8bde0f7c1e8815d0fba116a0aecbe110b1029e12b81c6803f004400f80a702ba05640fc81cd04c607220a5c1f9028a082c13c85150cba194c33e8253084615dc2f5829e828b06c432e414384be0e042cb82170f3d04fe0fc8764825b09440fd827d0aee17ac29f83890032008c0ac8109025a2a54185813f099e2bd2096c3830aee15f429f85950a5e18641cf83b2824b189c096867d0cae052c092866c825b008431387010d621bc40a38124814b0fec140404182b6004400c802302b2007c02080a501e20084290814309aa133c26c812d033e023415b81451492291451e8a4b13e20fdc0e78b80828b080c0d24143804600440788159152a2ae452681e913f504b6020802102862ad402080210286008c00880f1147e04b418981a511ba056454588df11b623840a283f7042e08f431a85490bba0f0c25284e90352122c1338ab102da2d940d6837904d2150a0a1c1430bfe052c30d40e395162ad455b8a3f07ee122418d82170d2a08f2020c15b00220064011815901c6083c0fe81cd15722a5c55a8a8b099e13641fb8ab7033e2abc04682b70a9e17242e3804108f22aa45ed853914a6078c55541fd83fa083c18980e3039a056c008801902b22ae455a8a8b099e13641fb8ab7033e2abc244808d09420adc2ed841c841f00840d841fd81c60084011849b041e07f4301420f8046126c0a28229041e182c358834f0d5d08a6380861d069e1bda107c20f093e086c55a82030c11083e26e81590d761a64378826b096a083c101832b0aea236c54581ad0ad5086e1188229070d07f60a886b10e021bc435e820f070d06c60a681530c35038e01180e3095e126a071c3d107c612cc1898499004200440ac801f09aa135c054853101c60c840d883c102a21874305860d07022bda0d8ca9513f62b6c55c8ac1036215ba0fdc26b0cb507761d583b8828b0934127868c825b04b40a28614825b07f409686ae81830e6c06041cd8412081c34841a987be0f4422c41458352182a0a1c14302a2051431b41438c8e050c36841a981d617fa0b8c11d024204644de412d81ca1902010c0130a320f440088bc9025a00842fd8171022209cc1468bc68043004c28c8bc9025a00840b880110046007c05380a9072a098409d80f709aa14420b8c2350cad04b6305860f0a6a1882010c0130a32218c00c801f016a056c0ae812d004213d40d4820d046607da010cbb10046004407880130a32008426a8328825b07ec1ef83d102b204b422b81cc825b056c00c801f016a004c28c886303e205c2009c15b02ba006400f8013025a0eb405a886303ba13d40d4823303ee05c20eec3bf002604b41d6839505d20f6400883e3003e02a413081dd17322eec26284da83bb07ec0098011003e0e5417480a905360efc181801907b22e0c21d819705bd04b61ca82e9024e004401183e305aa03dc2d982a10276))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae0a8865e813716dc2ce828705120e8417d409780aa025c37983850dcd025e1be837f0dbd01662db859d00b100860108530812314740fa408b84ca0e6c06880c1009a0a945e3840103d1021e02a867880ff001c1bd4077855a0abc1e4800b03a501ce037808c80cf09dc013405d83fe094c23385b480ab197c33480550cfe094c1c5805c80ab197c032868500aa18a414282870512145c1328be1004e110c13b86550162119c17e859f0aa60bcc1c284ff0cdd01961378a830b42016202ec2850512112c583405987520a1c144846305f5015e132802680ab0a1414481b9071a0872027c4630ac5012e10480478716112c0aa4041816209b40a983a102661d9414182270abe16da01cc1e506b60e5a01bc82703b900d600980f101ee02842ea403384c204f2017c51904e90046008808a805b004407d4029802204aa013c0110225009600880ce8047004406440218022031200fc01100fd004e0138011802600440ae80410cb9004600f8bc900260044011815901e2008426a8041034e026c26780e28043004c0108ab8803f007c31b8bc900260f7c1e881590da6009400981a70136034a012c69108b211340b6863c8043081404d401984ca06c2009c013003e19f2009c0131792197400f86270042195c092812d0ced004e00f80130032008413081270a3a138c0a58b648033004c00f8029004207d40d2865d02b22a54482890302b62a9c0fc815f0c4e009400c8b65037a070c4fd865715c2058c0a1854504d611e4140816f0af6104c20a84868053007c00983df07a2049c1308457004207d40148153004a006432840298d8a112c01740138052004c014801f07a20f7c22c81f50066094c0a98ae1089a00b2019c691089a00be0a28ae0805300a4106801f07a20f7c22c80210a3a1974271812704ee2d94125802d089a00bc13586bd02a60e84027402f889a138c093827716ca07e40a2824b09ba056454888f104fe05542bb83810bd61ac427581b3042e06ac523813513ed00b634d868f0702054c13583a10b1500a601081a500521a442b486368053094c313838f0ad21a6c347826b074204fa004ca2102fa27ea002c02915b2001455f82c300122adc0148ad9012e001455f802915b20fb4081802915b200b44e98009156e00bc50f8185154a2f3c16b402f80522b640028abf005a274c1f6802f022e0c4c0e0802d13a600a456c8005157e015425c8a4b017e24244fc811b008a2ef4530402f80522b640028abf07da2dba004c02915b21204571807300520014016802f05be002455289d3015e07ac05b4009800a2afc0148ad907da2f1401689d3000a2afc0148ad900122a4c0ac80590b8e173423c8bdd0bf224240668a1f03f627e2016c02915b2001455f802d154a2ebc0178ad505a62b240148ad9005a2a942098197156e001455f85c7006e07f401a89f8805b00bc0148ad9005a104456482d315a900b60cb8ab7000a2afc0148ad907da00cc2408ae315aa06d40168037800a2afc0148ad907da17245bc8c2b0626171c54c802f05a62b2401c80651496298402580d70a9a2a4a019c005157e00ec0c08a92805f0c0c56a402989b22ba2002c02913a6001456c802f031a2a92017c00515b200a44e9819b032a2adc0048a92800b00a44e98187000900b65e68ac8805300cc56c802903262a4a014c03315b200a456482cd16d22a9401680ab16f900b6019803715b100a60148aa50066062c56c4029805a00cc56c802f009a00a45308ad5173203e44fc805d02c6151423c80bf0992287c0ea8616806700b400282b7008e2a940198ac908220a94573805715260dc42d1811b0b8e298454c807706ea020a02bc04702fe2a92023c05700b2001415b802d008e2a4c1f7802f010e2b541658ac90236298406b82a515ce168c2e381e308f201c438582d6808f063c55b80cd13f2011c02e818f09062ada02bc413000a0adc0168bdd0b9a293c1528ae680670674002c02d13fa2b9c1f580331526056407e8313031e06440bf8ab713a62a941648bc50902171c2e58ae308f22e4c2fc80cd143e27e4293800503f615541a9403380ce2a940c489d3005e061455b8033005a2fac5308057023603341f9810080cf00cc01689fd15ce0fac47e88ff0826002455b819713a600bc02c8bc502e617242e385cd0b5611e45ee82a702ca055c0438213042a09c40d0811b044500ce0198aa500122adc0cb82c913a500ce0c489d30582060a016c02d156e02440198ad9005a2adc04b806713a60b2452583ef0166041455240b3805a061455b4097882606145524091831e2a4a033c02d032e2ada016c02d030e024405d8a92805b025c50f8033005a2b2456c8ad500ce02ca016c9d30332292c016803302462b620ccc03315b20244549848115c610241f583e915ce017421e845709e22ba2059c2cb0a15024604b8a1f006606644e98009154a2b64066848113f22b8c04880b283332b64039829715a9025e04b80c713a6061e16c8ad4812f00cc56c80c3012e27e20c1cbe91591025e2b8807389060172033c42700cd00ce0398ab70066287c56a8b99018627e2039c0730336274a039c033006f2b5450f8b99017e27e2019ca4b006601c4034807500e629844e98ac9121a2a92019cba1159200cc549819513a6060c5528a4b023e00b402c802903320afc530832f010e) (ReplayFast.packedGroup 6 0x8ac04f409d8eaa027401a80970762077c182845d028a2b3a04ec755006a02743be820700721ec204ec03506fe0e8c1d985b90aa602741d183b30b8214ac07c409d813a113c5ea40f98ee203e43b7414b849e1d1204fc25b013e20aa0a4c09d10490516225844f0ef5050e23184670e5104fe231878a826f093c12987ea8257098409540238a2a008a07cc15101f104d601a80288267054c2c5412f85860b1a04bc035012d039e07387f88203112c3f740978eaa0ec4182820d012e0402039c073018300f4060412d899e0d02095cbb901910496185812b024a0232095c043007e0c92092c06b00de280a091c169033d045e16e82e1008621f2089cb5d0679043e1e48a64820b2c2c0828b2b09022cc2082c47f09062cb2019c30b0065040e16482c313b903f607e8a20820302e450b80fd81621e02079c253116d032e185833d00f22f9a053c26f04d61e8a01ac0350eaa032c079874b07060a0c2dc853f014e1e9a079c78d019700d43aa80f301960e0c14185b90a7e06e429787188197032c1bf874e81970e841d985c10a56032c3a440f3806a1d543a38383050616e429f81b90f1d03be56683e7171e2b441e483d308fa115c56740dd965e11f459a40a589c6068c0d440718896140a024c071171100d6052804903b2130c1d7830b067a01e41cc80ef04c2028c07680348147098409d4049814a130c1d782610eaa0ec4024830101ba03f409b813b1486028c599836315760cf40798079011a273207ec3af01fa01e45c440fd80660cf206ec4c3075e03f2024c0a509860ebc2718261024e1d5407e8ba5020204dc09d80a306c60cf403c80c91752037408180490b520b3c5a184db103e06f42838acf159a11f456841038986001421d8abb1486043c5664101875e130c07e80d70a260ebc26180fd01ae21dc03c810881fb00cc1a040fb86c62bd207cc26f08d903c60d1820b039103664f5811b14f9007e21a8439003d018e031837a819f068c10580ce818300fc060401381ee004c05080c081a3007418781ae819f09840b340cb849a1a72064c0a1019100ce1308363061e00cc09d80a301ed02ae408880d098e1fda052c7550156082406587c306fe0292065c0ab0eaa1a2c12680f90f1d02ae1308755182a1ec43d3837f07ba16e42a980ab073200cc3c6809501361ebc3b6870c81571c541a787a8812f08245564017802e002c07b408187360202043c4630e8500a60148087012e1eaa014c7ab010e00a4055868b0fa100a6014840300a1021e3d580510052146c132808700ce2f842218209173e1f42043c0510052146c04380b9181e022c5f087ab04120e4c5158a29145e083418181a7005a06fc15b84350816289451883f903b5008e18880228193028c0094081804a09dc132812709c2145424b8be1095212b41f880cb01b2084443680c0804b1454188802d017a0094260850c805303ec01487ab01e2020406780c90eed018625f80248073093c1bf809d089e0184247835d05ee166c295855d0071018612785b90b8215642958039807208ac22f4039813a113c0dd402981a21f3401480fb0f56018401c808111021d94055c2510ea50186069805080730e0c1bf8766805303ec01c8029041604342de8a528053018407d80ab005103e61bf8054815702941bf88210ef21ffa014c0fb101e205c5a7837f076616dc2ce8b4909be1b3c5f18a8305ca2d9c44780ab045a14ec2248447091a00a2030c05101f61454292875c807303ec07887cd00721e1c44080f9049a018207dc0fb0e82053440a40fb82a6053c39940f9900a1ffc1bf81e480731fc401c881681e30144071cbb501a714542d840cf819e081c3f140d184121eaa05bc25f071e112c3178572812f051c3a9408781621e1a028c7cf0e3a02dc02887ab012e021c3bb814d04060204064c0c90dd1021e3bb8253029a080c043857b0bae0eb428c8c0508c20882043c08704fd033e1018776816f025c3d58051016e08241298081029a09fc064c5751692214c3e840b7829a1464319408184de1f42014c4bb0a7a00a2030c0610fa100a601483c680a31eac04b8253041202041d680510b6a1ef2040c14d04a6082406480b70aee17ac04040c9829a14643de820904a60e2c22585b502aa118413483c4809f267c027859f044a1112062c11b14c502ee225838b17aa164c2b68b490be20a4454140b78b3220a43fa40af829e0e0406240ab88d613f420b82fa8083082423380408137096445b40978f9a1f3c5da87ab0742094c45b87bc810f09ac3ce40818ae61ef2013c263004d0196353844f013e096c1158541109d018613781ff168a159202cc24f141d0156231883c8053021c05d80590d0a0ebc26180590d0a015401480870706026c23084670102195202cc065010d01560148149010d00a602a86790c5202ac04b802901920e8c02c83b280531a1405b80ab0cfe033c057851500c22f84213851500c210f401440cf8a2a2f8414282870bde16a458c40ab816e019433f826503621c3436b84430c46054437683a1019d019605580650c21033e142828906fe04ba055c0ab00ca1b1c231837f013502de05b80c981561812062c44d03cd02ee302834b0ce502de1c084dd0742196432f828305160a242db85c10a7614ac116846c816722242e0409b81360a0a024c049177502be33983470cdd)) (q (ReplayFast.packedGroup 6 0x1f2c01280810f361f143c280b101d60e942c7886082cb1eec0ad87c9009609ac3cd415b829a1c6a0a3c251028e1a2a0acc74b0f4e02dc3d74155899e0ef20a9c33514b5053e0a983ab029e04b4169810a82a70eac1df83bd05a6198a0a7c3ab029d05461c884b0829f0cfc1b18bd705d1051e0a387a8826b0adc61540b3856e02ca013c2c3004d04561a6802682070af401341018572009a07dc2c9004d03ce08080f281df040c08a40df872a178401f85b2805f2444445809e804b03bc0aa802f0a32130c5f282e90bc6037c07d8079172e136c0f7802481df04d4185803509aa13641d784c3067a032c0718bb5000a13ec0a7830701dd053e189832f056e0c145698acd091202cc20785a70bbe12da09ac02301c62ed40208039018a086c057411397ce0c2c089412986660cc4538410794de0cd458440f394ee0cd459340df875604a204cc45d01e627dc0a4809880f710b403d83ab1705026604c87ec81b7036c06f81348207048408c89c4813f040c171802680e32b3c56684831559019e1708067004d017603c8aea80af056401340478fb221a2013c7a5008e1ee402b805d004d015e2018070804f1e0c02387b9004e01c42e280570f6e15a4083874c80af009c03882770b8a015c3a6809f0f65009e3b9814f004e1d340838070804f053c0388277004e1edc2e287390f65053e3dc8047829e082413785c5008d053e038851b133505161b18894826b025400441338606021a023c7b7008e1eca074c44f02a102660d3809881cf039c074875e81bb037459b41318db62bf2094c73b0779021e1d5808680cf019c16482bf164104564e8811b14b9042e1b1855682030cc41998a7e81fb053c3de409582e2025408f8115138101763db805d0f6503de1b2836c81a30c2c18780f6817f03441bd401b8036273c4fb80bf143502660b580990ed503ce080844f02c903860a28775089a1f0200cc2db0605002600c800881a700642de40c580321c7a059c01906a102be00c87c68157231c199896c813701a42f6409780321efa048c0c513a9021e1c9851b0771018628c8061010d00b61c9802c810f09dc2e7406180c2301a038c0190f69016600c8090805b146c016405580321f52020c0190f2500e600c87d2806b00640fa40238f5a00663aa80970e2a006402a837f0a6a1cb200cc723004600640a9878c8047008c01a801900721c443b780af0f2900e60118035003204d41cf878f01e61e52011c0350082006401180970e4a00e43964041803200d4020877e806b1e3400cc09700320ec4290803509d2016409a813080b300d438a839f0702082405983b2806b02ac39040198136016400c80350eaa025c0ad870f0b0e1c6201ac0590032026c01a8029012e0e7c3aa808707020ecc2dc85eb00e1021e02c809700321c8202cc0590052026c0a9839f013609340558087068e0382043c39f0ec20ecc2db824d0f821f2409982e5045a021a055c3b101a5026e3aa805902ce02ac00c87af01361e9a055c0fd102601640b383b30b7217ac055809b0f5d03f604080b90a2a03f2043c22f010d02c6058878481d7093413d40e781d6039c074c0e501d21d8a070c8b70f7502560b8809481a30384085403782520342001c0370005059e1cf87aa8073054c01c4165889a208a09fc467027d058e53d8333164505862268770820304043f6415f82921fec3ba40718e3201c4390415b812e1c82098c1310e1d05660ac8317039e0aea0abca7d06662c920a1c3cd07921312098c3d70e41042e24a82108207040c0ab40f9939e047c52340959472046c4df406793d20af44f1404d809a074a032c0790215009659f85e90965008e13b8515004a0d8460284bd08de008a004c71f0012019c0324087874a302a033c7150e322ec427a809504c20e541048bdf0e4609bc05d85d30e42110c600406580ce1c64032872709d204c2032c4e9071601c42f8856d00ca1c3a033c7190e3e1c54033870f040a1c54604870e80cf1c8c201872080cb114439040098e3e03e4004851b00ca100c0a140658e2a1c64104806700ca1c3a033c7070a36224c5f084ad07e2116c21e8893095209940338c0f0a360e4c5fc8c1905d22ef400b8b83098a00145728a63010e2b2a004c71901f2146c0044087866e021a0abcb1b058a27a2004c0f90726055c00480bd04c62dec229815b003e098c27f839317f230643ee82e915b62ef4014848114c62b9419a80110009057628f801282b7149413184ff01160e4c5bd84430606056c5888b1d052a0824398415b8e5e1cf45cf82090e5d00260ab814301f2098c27f80f5072602f45bd845306760ffc0d1899b077e007c0ae81c501ea056c16c8bc708aa00220aec73f02b72934560835715b5050e23b814315c9056618b816081d71c2439880eb0e55055e20180f98e421c5438c80f90e25055628c823a805f130c01741518ed211343ac414f81fe1e6209bc86d1096042a04ec0ff0f2d025e1a5802900b3027438c809d012e053c0a8803500b20ebc0ef82a3098604dc230815704d61a742be859505060d6c3b0815506162d320abc7e1015e202a0aac13704fa15d42be859d0b2a0a0c1ac82fa80b300d40a7809d02a21f0c02c8774829f02743d3413182621cda04fc44f040a027a07cc26b0095027604e8715006a1d543878039840600e204fc24f0d4e) (ReplayFast.packedGroup 6 0x5419884cb150d00fe01e89c9001200fc03e8a6b00b229f41698a7905b229cc00c8a81007610441f680ad0b922de40268135069200a203ec03d0322272202cc30314f9006653e8019139200f602c8008801f003c01e80aa80ef04540044063813a1eaa02dc457014a116a026c0d1017900d604d812c805f2b2c1998a62800308e4000401f808205ea003c09f000e019a00ac0b316e604d2006c0a30152022a005c303001601a408782b1003d002e26c830300ce027c0178806800f001c01a8b7c800f016c03b8007061601fc03e80fb06f600540e9804d0016003202dc4f902ea016c14e83c9046e019a00fc009022a00a403f801f00c6009a00fc07f003e019c02d807d0249007e00f84f8805f021c03b802e80c7018404d8164804f009c58d81011641009e08180271629003603e80b901f600340314023829e008a058c0b1004502f624e802281730544011407b80f6008a055c0df0045029659c802281430a64011409b8216008a04cc0f7004501b603680228127071c011408f9336008a045c5e10045021e5e8802280ff0eac011407d8722008a03ac3ad004501a628d802280c30efc011405f877a008a029c3bb0045011e1da802280830e54011402b8726008a00fc02307560734266811280232f7c011400186ce0004015813b027a01142f3884b10da004427084e301d50046011823f06de0d9c1de84e7048a13942718011030a07dc2678197001209040168109005215540908040802307b404781f2800300ac008802306ce00ac09d813d06ee091c1b9836f077a01fc011836f06ce0ef42678009008a00040cb801f177a2e24065810c803f138c071400189c2138c26784e509ce007c05c8477034e01140008245048e0dbc1b383730396043c2bc85a9177a005c0968b8b00522e0c05583f5081a017a018c0e1003500ae123837306de0d9c0048001048a1384271802b006201d402380f50af20744030883300a6026443388f5019a05240db87eb02960582030c14102420182018c11d023e20ca015c02306ee091c1b9836f06ce0ef4004807f09ca138427182d305b201f43f48031010e0ad4315806900a622b447d855111f2085c0154069829a039c034408180520d240404087800209140cb81ca8063138422e8087006203a40a080e51159021e47a811d117101f61b783670002091412384e106e6011c07a857903a2057c070887e80eb22b4090882c80d3008c1b78367077a0dcc45a84cf067a22fc198802880c31384074845d10a101064178333108d00ce06480c4805b008c1d58b89010d004601184f5004600440bc8061006601a403a84c507b6050c0168261008206041494075804609841ca812709c60eb405f80a48083008c0bb80c902f209841ca817f0316132c3c480410b5203b40ad40698022098403480c480c301840194069812605fc3c4406180460eac1ca8154806700cc0628023075600440bb8261072a03241878839068100ce008817704c206240bf818b01e21e2409585a9151e015a008c02304c20e5409d8023072a00cc54d820b0022098409e83bf0222002405084d900ce027c0cf85af00ea022c0f840338046082c0088261072a0c0c21d8123033e00240308001027a02840198adf0b5e0c7c165807d0092226401480690aaa133c048407d80460e54093807d03e2043422080bc8067008c008820b0876067c1308395027a000409180610012049c019809b03e2110404580bd87560dea045c029021a022c38b80ae8137026c5d44033804610ec1308395027a00241b580db00660ef40648029021a133c04d80af011701a406383351381021e068834080e7053404e401184160042034c14d0f2e1ec417a878c8023008c13081a3072a04f42b381ed04ee008c1308395027a159c0f88011056a06443c4403780de2baa009c02304c22bb2008c011006e01cc0094037804600b42138c0f0556033c0ae81288027008c008802d181e022c2108303013d0046011802d07a6303c04583950a3602f4004801100ae107c00f801302660432009c343022a00a2008c023002600b400881288027008c0608c0f00d20572008c023072a0984607808b0182021c016843704160f4c205851b09c2069c00883030322022407880131752017c1d5803680bf00a4086810701e608640a283ef0d5a17242e385ab08f2075c02f8b03066a29b2043c023005a10dc589851b010e045c014810d115604a4008814680af0b7c02b40c589ea008a02cc12114c50156207841902a604844ec404180820acc02b404197060b7a01cc06f00d62f5a01ac00b14390086006800b007a0082011c0c5006a008c0148bb5022a034c0868039099e136426a834900b2001452d8a5f09d2103c24483eb17561ab2011c02500aa2ed40118535008103ae23b845d01c204fc4ca40c78236048450380c714a5038e23b8097827e03ba01cc0eb176a038c011803900820a042bb85eb0a52025a094c20b106103ee4c180fb1091041e094810680ff0edc03f40158792058c00a8b8e8297052c5a34165899a0cf20b1c3cb05d503a60748744829709440a5415b861a0c9a0a3c163066a0cc453a4145828a0cd41988a08828b28b41998a0a81d7082401140b1828a1272057c005024204644e340818f5202bc3dd816501020e4c3a8814717be1f2a040c791049a08240ad868b05ca))) (q (q (ReplayFast.packedGroup 4 0x5e0048361002e028c09c8035003e025201ac027003a01fc017c91105a613540304017804e007403d800900fe01d400b84a301062e0c57582af016a0f541e484b300d22f8460c85ef00c22fb416981f1012d009e00e807f004e005c0418b83170a0abc21a84db008e001a013c01d001201fc011809512220cb41698006803b008c00e807f00520a3c011801d00fe00a4023802e804701fc086401f80fe04da00ec07f021a007c0238009002b046400a400d803a003200fc07f00520184267810d028d002e028806301fa03fc053804b0f41001e00480070052002c00f80d9099e02bc19a8a58803f01cc09089c28017000c0038029001602240cb803700322e0c034810f0209002e0a384cf02ad001e001802300fe00d400a89eb02360022001c30300c200ec001830300ce001c01480270086023403584cf028d001e01d80030606019c0138043011a01ac01c80b08007000c03b8028800700ec03f8303007a001c0cb819100de026c36d8c11003e018400486db011a002c0988071000605043a24007860600ec003403d8606026201dc4d9011d006604782d300c1005653e80191502016401e89c905b20b4c5398a79082201f4535803b002a04bc542401594fa016401e89c905b229cc03e8a6b0076006454082d314f20fb401f8a3b0632) (ReplayFast.packedGroup 3 0x2f6400b8083026e022a00bc003024e0104049833901aa005a00ec0450061005623183a905ca005402740078032001c004801d01420094040401d8fae1d5c05b87c2800f00640ac80070d150066001802b00d2017a00bc0410b01001e1288006801f00840074001800223b200ac463089602ec06185d3044a16d2003c24d0e8d000e03f836106d6007400b801f0006001c03c806500ba020c5c181ad064e0f241e982cb09aa016c06e4007803a005c00f80190012001c02380150121006603f836106d610bc19184d50031007e00b801d00fe0d841b5888b059a135c1914017803a002403f8027002e03d4011802f0129)) (q (ReplayFast.packedGroup 2 0x4ba007c003000e0004020805f099e2f5c2aa8028801b1ebc3d880150f4d0006000806b001e010436e8b890019000600480190002117407080f900922e24425801a8003000402080130006035c02f84d9099e015c086806d0a25000603c80010026035c0194001800601e4020805306060b2c02f800109aa) (q (ReplayFast.packedGroup 1 0x104029830305a6025416582d100be004400c84d5099e001400582a9025a0c3c019845d005a115400e400b8052002c54781531382297c52a8055010a) (ReplayFast.packedGroup 0 0x1003200245d8814d008200440064001800e003c00180090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17156 : (runProg 6 (evenMask 217) (s17156,get4 s17156 0) p17156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h39 h44 h56 h64 h72 h79 h80 h84 h92 h102 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5623 u90 90) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z7011 u40 40),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,(R u113 Z2554 113),(R Z4052 u76 76)⟩,⟨⟨(R u8 Z146 8),Z6086,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7387 u64 64),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u56 Z2847 56),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨Z528,(R Z6344 u80 80),Z528,Z528⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z7559,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,(R Z3235 u64 64),Z4702⟩,⟨⟨(R u84 Z1018 84),(R Z6600 u64 64),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u45 Z2332 45),Z3620,(R (R (R Z5224 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5806 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1381 u28 28),(R (R Z7081 u64 64) u80 80),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2604 113),(R Z4118 u76 76)⟩,⟨⟨Z281,Z6154,Z281,Z281⟩,⟨Z1762,(R Z7418 u80 80),Z1762,Z1762⟩,(R Z2967 u60 60),(R Z4374 u91 91)⟩,⟨⟨(R u44 Z583 44),Z6414,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z2182,(R Z7770 u40 40),Z2182,Z2182⟩,Z3320,(R (R (R Z4935 u15 15) u76 76) u79 79)⟩,⟨⟨(R u29 Z1044 29),(R Z6688 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3684,(R (R (R Z5256 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5990,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1494 93),(R Z7192 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2719 113),Z4162⟩,⟨⟨(R u8 Z355 8),(R Z6232 u64 64),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1828,(R (R Z7452 u64 64) u80 80),Z1828,Z1828⟩,(R u124 Z3030 124),(R Z4510 u91 91)⟩,⟨⟨(R u8 Z788 8),Z6472,(R u8 Z788 8),(R u8 Z788 8)⟩,(R Z2238 u108 108),Z3455,(R Z5042 u76 76)⟩,⟨⟨Z1135,(R Z6764 u80 80),Z1135,Z1135⟩,(R (R Z2487 u80 80) u108 108),Z3764,(R (R (R Z5283 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6030,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1534 93),(R Z7305 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2787,(R (R (R Z4212 u15 15) u79 79) u96 96)⟩,⟨⟨(R u65 Z452 65),(R Z6304 u80 80),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1869 u108 108),(R (R Z7482 u64 64) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4596 u102 102)⟩,⟨⟨Z883,Z6550,Z883,Z883⟩,(R u109 Z2313 109),Z3540,(R Z5133 u91 91)⟩,⟨⟨Z1180,(R Z6847 u64 64),Z1180,Z1180⟩,(R u113 Z2518 113),Z3855,(R (R Z5445 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5666 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z7059,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,(R u113 Z2558 113),(R Z4062 u76 76)⟩,⟨⟨(R u84 Z177 84),Z6094,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7398 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2895 49),Z4314⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z6354,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨(R u45 Z2084 45),Z7658,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3255,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z6620 u40 40),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R u45 Z2336 45),Z3642,(R (R Z5230 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,Z5958,Z35,Z35⟩,⟨(R u29 Z1473 29),(R Z7117 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2614 113),(R (R Z4123 u15 15) u79 79)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z6168 u64 64),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1800,(R Z7424 u80 80),Z1800,Z1800⟩,(R u124 Z2973 124),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6434,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z2186 u108 108),Z7789,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3337,(R Z4978 u76 76)⟩,⟨⟨Z1096,Z6696,Z1096,Z1096⟩,(R u45 (R u39 Z2396 39) 45),Z3726,(R (R (R Z5261 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5998 u40 40),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1499 93),(R Z7199 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u56 Z2746 56),Z4171⟩,⟨⟨(R u8 Z361 8),Z6274,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u44 Z1838 44),(R Z7459 u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u124 Z3080 124),(R (R Z4520 u96 96) u102 102)⟩,⟨⟨(R u8 Z792 8),Z6480,(R u8 Z792 8),(R u8 Z792 8)⟩,(R u44 Z2246 44),Z3493,(R (R (R Z5061 u15 15) u79 79) u91 91)⟩,⟨⟨Z1142,(R Z6778 u64 64),Z1142,Z1142⟩,(R u113 Z2506 113),Z3794,(R (R Z5296 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6046,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1553,Z7318,Z1553,Z1553⟩,(R u39 Z2801 39),(R (R (R Z4219 u15 15) u79 79) u102 102)⟩,⟨⟨Z475,(R Z6316 u80 80),Z475,Z475⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z7488 u64 64) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z3158,(R Z4604 u102 102)⟩,⟨⟨(R u84 Z922 84),(R Z6566 u64 64),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u109 Z2317 109),Z3575,(R Z5163 u102 102)⟩,⟨⟨Z1184,(R Z6857 u40 40),Z1184,Z1184⟩,(R u49 Z2523 49),Z3868,(R Z5474 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5723 u96 96) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z7070 u80 80),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u49 Z2578 49),(R (R Z4079 u76 76) u96 96)⟩,⟨⟨(R u65 Z221 65),(R Z6110 u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7406 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2928 113),(R Z4326 u96 96)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R Z6370 u40 40),(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨Z2133,(R (R Z7666 u40 40) u64 64),Z2133,Z2133⟩,Z3261,(R (R (R (R Z4924 u15 15) u76 76) u79 79) u90 90)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z6672 u64 64),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R u109 Z2356 109),Z3651,(R (R (R Z5240 u15 15) u79 79) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5970 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1483 29),(R Z7162 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2628,Z4134⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z6188,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R Z1814 u103 103),(R Z7429 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 Z2986 124),(R Z4450 u90 90)⟩,⟨⟨Z694,(R Z6448 u64 64),Z694,Z694⟩,⟨(R u44 Z2197 44),(R Z7808 u40 40),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3357,(R (R Z5005 u76 76) u96 96)⟩,⟨⟨Z1107,(R Z6706 u64 64),Z1107,Z1107⟩,Z2435,Z3735,(R (R (R Z5267 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨Z87,Z6012,Z87,Z87⟩,⟨(R u29 Z1503 29),Z7285,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2754,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨(R u8 Z370 8),(R Z6290 u64 64),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1850,(R (R Z7464 u40 40) u80 80),Z1850,Z1850⟩,(R u124 (R u92 Z3087 92) 124),(R Z4534 u96 96)⟩,⟨⟨Z796,Z6488,Z796,Z796⟩,(R (R u44 Z2263 44) u60 60),Z3500,(R (R Z5066 u15 15) u79 79)⟩,⟨⟨Z1146,(R Z6789 u80 80),Z1146,Z1146⟩,(R u113 Z2510 113),Z3823,(R (R Z5302 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6062,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1564 29),Z7341,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2831,(R (R Z4230 u15 15) u79 79)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6329 u80 80),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1943,(R Z7531 u40 40),Z1943,Z1943⟩,Z3195,Z4654⟩,⟨⟨(R Z959 u20 20),Z6584,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2321 109),Z3595,(R (R (R Z5211 u15 15) u79 79) u96 96)⟩,⟨⟨Z1197,(R Z6902 u80 80),Z1197,Z1197⟩,(R u49 Z2528 49),Z3877,(R Z5536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5768,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1330 u28 28),(R Z7076 u80 80),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u49 Z2590 49),(R Z4098 u76 76)⟩,⟨⟨(R u8 Z261 8),Z6134,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1736,(R Z7413 u80 80),Z1736,Z1736⟩,Z2946,Z4342⟩,⟨⟨(R u44 Z572 44),Z6392,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u44 Z2151 44),(R Z7740 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3296 124),(R (R (R (R Z4928 u15 15) u76 76) u79 79) u102 102)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),Z6680,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R u109 Z2362 109),Z3677,(R (R (R (R Z5249 u15 15) u79 79) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1488 93),(R Z7173 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u124 Z2668 124),(R Z4148 u96 96)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6216,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u44 Z1820 44),(R (R Z7433 u64 64) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z3022 u60 60),(R (R Z4478 u91 91) u102 102)⟩,⟨⟨(R Z719 u80 80),Z6460,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2230,Z7835,Z2230,Z2230⟩,Z3422,(R Z5014 u76 76)⟩,⟨⟨Z1117,Z6726,Z1117,Z1117⟩,(R Z2482 u108 108),Z3759,(R (R Z5276 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6022,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1507 29),(R (R Z7299 u40 40) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2782 u120 120),(R (R (R Z4203 u15 15) u79 79) u90 90)⟩,⟨⟨(R u65 Z440 65),(R Z6300 u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1857,(R Z7477 u80 80),Z1857,Z1857⟩,(R u124 (R u92 Z3096 92) 124),(R Z4552 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2297 45),Z3528,(R Z5093 u102 102)⟩,⟨⟨Z1155,Z6812,Z1155,Z1155⟩,(R u113 Z2514 113),Z3830,Z5424⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6078,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z7369 u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4235 u15 15) u79 79)⟩,⟨⟨(R Z510 u90 90),(R Z6336 u80 80),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u39 Z1996 39),(R Z7542 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3209,Z4668⟩,⟨⟨(R u84 Z969 84),Z6592,(R u84 Z969 84),(R u84 Z969 84)⟩,(R u109 Z2326 109),Z3616,(R (R Z5217 u15 15) u79 79)⟩,⟨⟨Z1201,(R Z6944 u80 80),Z1201,Z1201⟩,(R u49 Z2532 49),Z3881,(R (R Z5601 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5637 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z1215 8),Z7029,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u113 Z2555 113),(R (R (R Z4054 u15 15) u76 76) u79 79)⟩,⟨⟨(R u8 Z148 8),Z6088,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7390,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u56 Z2853 56),(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R Z534 u15 15),(R (R Z6346 u64 64) u80 80),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),Z7595,(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,Z3242,Z4706⟩,⟨⟨(R u84 Z1019 84),(R Z6606 u40 40),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u45 Z2333 45),Z3633,(R (R Z5225 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5816 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1383 u28 28),(R Z7087 u40 40),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2605 113),(R Z4119 u76 76)⟩,⟨⟨Z290,Z6156,Z290,Z290⟩,⟨(R Z1763 u102 102),(R Z7419 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2969 u60 60),(R Z4378 u96 96)⟩,⟨⟨Z618,Z6416,Z618,Z618⟩,⟨(R Z2183 u108 108),(R Z7774 u40 40),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3324,(R (R (R Z4936 u15 15) u76 76) u79 79)⟩,⟨⟨(R u93 Z1070 93),Z6690,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2385 45),Z3686,(R (R (R Z5257 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5992,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1496 93),(R (R Z7194 u40 40) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2734,Z4164⟩,⟨⟨(R u8 Z356 8),Z6246,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u44 Z1832 44),(R (R Z7453 u40 40) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u124 Z3031 124),(R Z4512 u91 91)⟩,⟨⟨Z789,Z6474,Z789,Z789⟩,(R Z2239 u108 108),Z3456,(R Z5046 u76 76)⟩,⟨⟨Z1136,(R Z6771 u40 40),Z1136,Z1136⟩,(R u49 Z2492 49),Z3767,(R (R (R Z5284 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6034,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1535 93),(R (R Z7306 u64 64) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z4214 u15 15) u79 79)⟩,⟨⟨Z459,(R Z6310 u80 80),Z459,Z459⟩,⟨(R Z1870 u108 108),(R Z7484 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4600 u102 102)⟩,⟨⟨(R Z906 u20 20),Z6554,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z2314 109),Z3543,(R Z5141 u96 96)⟩,⟨⟨Z1181,(R Z6848 u40 40),Z1181,Z1181⟩,(R u113 Z2519 113),Z3857,(R Z5458 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5678 u91 91) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1228 84),Z7066,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2575,(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u84 Z183 84),(R Z6098 u64 64),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7399 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2902 49),Z4316⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6356,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u109 Z2110 109),(R Z7661 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3258,(R Z4915 u76 76)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R (R Z6628 u40 40) u64 64),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R u45 Z2337 45),Z3644,(R (R Z5234 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5962,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1474 29),(R Z7136 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2615 113),(R (R Z4124 u15 15) u79 79)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z6174 u80 80),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1801,(R Z7425 u80 80),Z1801,Z1801⟩,(R u124 Z2975 124),(R (R Z4428 u90 90) u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6442,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2187,(R Z7803 u40 40),Z2187,Z2187⟩,Z3339,(R (R (R Z4980 u76 76) u90 90) u96 96)⟩,⟨⟨Z1101,(R Z6698 u64 64),Z1101,Z1101⟩,(R u109 Z2409 109),Z3729,(R (R (R Z5262 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1500,(R Z7200 u80 80),Z1500,Z1500⟩,(R u56 Z2748 56),Z4184⟩,⟨⟨(R u8 Z364 8),Z6278,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1845,(R (R Z7460 u64 64) u80 80),Z1845,Z1845⟩,(R u124 (R u92 Z3082 92) 124),(R Z4526 u96 96)⟩,⟨⟨Z793,Z6482,Z793,Z793⟩,(R u44 Z2249 44),Z3495,(R (R (R Z5062 u15 15) u79 79) u96 96)⟩,⟨⟨Z1143,(R Z6781 u80 80),Z1143,Z1143⟩,(R u113 Z2507 113),Z3797,(R (R Z5297 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6052,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1554 29),(R Z7319 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u39 Z2804 39),(R (R (R Z4220 u15 15) u79 79) u102 102)⟩,⟨⟨Z478,(R (R Z6318 u40 40) u80 80),Z478,Z478⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z7493 u40 40),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R Z3180 u64 64),(R Z4616 u102 102)⟩,⟨⟨(R Z934 u90 90),(R Z6568 u64 64),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u109 Z2318 109),Z3589,(R Z5164 u102 102)⟩,⟨⟨Z1193,(R (R Z6862 u40 40) u64 64),Z1193,Z1193⟩,(R u49 Z2524 49),Z3874,(R Z5479 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5736 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1316,(R Z7072 u80 80),Z1316,Z1316⟩,(R u49 Z2579 49),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R u65 Z227 65),Z6118,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7409 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2933 113),Z4330⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R Z6372 u40 40),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨Z2136,Z7680,Z2136,Z2136⟩,Z3263,(R (R (R (R Z4925 u15 15) u76 76) u79 79) u91 91)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z6674,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,(R u109 Z2358 109),Z3671,(R (R (R Z5242 u15 15) u79 79) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5972 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1484 93),Z7165,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2652 u20 20) u60 60),Z4136⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6198,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1815,(R Z7430 u80 80),Z1815,Z1815⟩,(R Z2997 u90 90),(R Z4452 u90 90)⟩,⟨⟨Z695,Z6454,Z695,Z695⟩,⟨(R u44 Z2198 44),(R Z7810 u40 40),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3359,(R (R Z5006 u76 76) u96 96)⟩,⟨⟨Z1108,(R Z6708 u64 64),Z1108,Z1108⟩,(R (R Z2459 u40 40) u64 64),Z3738,(R (R (R Z5268 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨Z88,Z6014,Z88,Z88⟩,⟨(R u29 Z1504 29),(R Z7295 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2769,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R (R u8 Z377 8) u40 40),(R Z6292 u64 64),(R (R u8 Z377 8) u40 40),(R (R u8 Z377 8) u40 40)⟩,⟨Z1851,(R (R Z7465 u40 40) u80 80),Z1851,Z1851⟩,(R u124 Z3089 124),(R Z4546 u96 96)⟩,⟨⟨(R u8 Z797 8),(R Z6490 u64 64),(R u8 Z797 8),(R u8 Z797 8)⟩,(R (R u44 Z2266 44) u60 60),Z3503,(R (R Z5067 u15 15) u79 79)⟩,⟨⟨Z1147,(R Z6791 u80 80),Z1147,Z1147⟩,(R u113 Z2511 113),Z3826,(R (R Z5305 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1566 29),(R Z7361 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2834 u103 103) u120 120),(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R Z507 u76 76),(R Z6330 u80 80),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1945 u40 40),Z7537,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3206,Z4655⟩,⟨⟨(R Z960 u20 20),Z6586,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2323 109),Z3613,(R (R Z5212 u15 15) u79 79)⟩,⟨⟨Z1198,(R Z6934 u80 80),Z1198,Z1198⟩,(R u49 Z2529 49),Z3878,Z5550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5777,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1374,(R Z7077 u80 80),Z1374,Z1374⟩,(R u49 Z2591 49),(R Z4102 u76 76)⟩,⟨⟨(R u8 Z262 8),Z6136,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1759 u102 102),(R Z7414 u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2953,Z4350⟩,⟨⟨(R u44 Z574 44),(R Z6400 u64 64),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u44 Z2152 44),(R Z7742 u40 40),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3302 124),(R (R (R Z4930 u15 15) u76 76) u79 79)⟩,⟨⟨(R u84 Z1034 84),Z6681,(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u109 Z2365 109),Z3679,(R (R (R Z5251 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5980,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1490 93),(R Z7187 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u124 (R u84 Z2674 84) 124),Z4150⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6218,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1821,(R (R Z7445 u40 40) u80 80),Z1821,Z1821⟩,(R Z3023 u60 60),(R Z4486 u91 91)⟩,⟨⟨(R Z720 u80 80),(R Z6462 u40 40),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z2235,Z7844,Z2235,Z2235⟩,Z3427,(R Z5015 u76 76)⟩,⟨⟨Z1119,Z6743,Z1119,Z1119⟩,(R (R Z2483 u80 80) u108 108),Z3761,(R (R (R Z5278 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1508 29),(R Z7301 u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2783 u102 102) u120 120),(R (R (R Z4206 u15 15) u79 79) u91 91)⟩,⟨⟨(R u65 Z441 65),(R Z6301 u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1863,(R (R Z7478 u64 64) u80 80),Z1863,Z1863⟩,(R u124 (R Z3099 u108 108) 124),Z4564⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6538 u40 40),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2299 45),Z3531,Z5101⟩,⟨⟨Z1158,Z6839,Z1158,Z1158⟩,(R u113 Z2515 113),Z3843,(R (R Z5434 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6080,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1627 u28 28),(R Z7375 u40 40),(R Z1627 u28 28),(R Z1627 u28 28)⟩,(R Z2839 u103 103),(R (R Z4236 u15 15) u79 79)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6340 u80 80),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7543 u40 40),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,Z3211,Z4670⟩,⟨⟨(R Z988 u91 91),Z6594,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u109 Z2328 109),Z3617,(R (R Z5220 u15 15) u79 79)⟩,⟨⟨(R u8 Z1204 8),(R (R Z6945 u64 64) u80 80),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u113 Z2549 113),Z3883,(R (R Z5603 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5642 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u56 Z1216 56),(R Z7030 u64 64),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u113 Z2556 113),(R (R (R Z4055 u15 15) u76 76) u79 79)⟩,⟨⟨(R u8 Z152 8),Z6090,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7396 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z536,(R (R Z6348 u64 64) u80 80),Z536,Z536⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R Z7597 u40 40),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,Z3244,Z4732⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z6610 u40 40),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,(R u45 Z2334 45),Z3639,(R (R Z5228 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5935,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1468 29),(R Z7094 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2612 113),(R Z4120 u76 76)⟩,⟨⟨(R Z294 u72 72),Z6162,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1765,(R Z7421 u80 80),Z1765,Z1765⟩,(R Z2970 u60 60),(R Z4386 u102 102)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6428,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z2184 u108 108),(R (R Z7775 u40 40) u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3328,(R (R Z4953 u76 76) u90 90)⟩,⟨⟨(R u93 Z1083 93),Z6692,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3688,(R (R (R Z5258 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5994,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1497 93),(R Z7196 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u56 Z2736 56),Z4169⟩,⟨⟨(R u8 Z358 8),Z6248,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u44 Z1833 44),(R Z7455 u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z3051 u91 91),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨Z790,Z6476,Z790,Z790⟩,(R Z2240 u108 108),Z3488,(R (R Z5058 u15 15) u79 79)⟩,⟨⟨Z1137,Z6775,Z1137,Z1137⟩,(R u49 Z2496 49),Z3771,(R (R Z5292 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6042 u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1536 93),Z7311,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u56 Z2796 56),(R (R Z4216 u15 15) u79 79)⟩,⟨⟨Z471,(R Z6312 u80 80),Z471,Z471⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7485 u64 64) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4602 u102 102)⟩,⟨⟨(R Z907 u20 20),Z6556,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u109 Z2315 109),Z3566,(R Z5143 u96 96)⟩,⟨⟨Z1182,Z6850,Z1182,Z1182⟩,(R u113 Z2521 113),Z3861,(R Z5459 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5718 u96 96) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z7068 u80 80),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,(R u49 Z2576 49),(R (R Z4074 u76 76) u91 91)⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z6100 u64 64),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7402 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2907 49),(R Z4318 u90 90)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z6362,(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨(R u109 Z2116 109),(R Z7662 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3259,(R Z4916 u76 76)⟩,⟨⟨(R u84 Z1025 84),Z6654,(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u45 Z2338 45),Z3647,(R (R (R (R Z5236 u15 15) u79 79) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5964,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1475 29),Z7143,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2617 113),Z4130⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z6176 u80 80),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1812 u103 103),(R (R Z7426 u40 40) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u124 Z2983 124),(R Z4432 u90 90)⟩,⟨⟨Z671,Z6444,Z671,Z671⟩,⟨(R Z2188 u108 108),(R Z7804 u40 40),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3351,(R (R (R Z4982 u76 76) u90 90) u102 102)⟩,⟨⟨Z1102,(R Z6700 u64 64),Z1102,Z1102⟩,(R u109 Z2411 109),Z3732,(R (R (R Z5263 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1501 29),(R (R Z7201 u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u56 Z2749 56),Z4188⟩,⟨⟨(R u8 Z365 8),Z6280,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1847,(R (R Z7462 u40 40) u80 80),Z1847,Z1847⟩,(R u124 Z3083 124),(R Z4528 u96 96)⟩,⟨⟨(R u8 Z794 8),Z6484,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u44 Z2251 44),Z3496,(R (R Z5063 u15 15) u79 79)⟩,⟨⟨Z1144,(R (R Z6785 u40 40) u80 80),Z1144,Z1144⟩,(R u113 Z2508 113),Z3799,(R (R Z5298 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6054,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1555 29),Z7322,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u39 Z2807 39),(R (R Z4226 u15 15) u79 79)⟩,⟨⟨Z492,(R (R Z6320 u40 40) u80 80),Z492,Z492⟩,⟨Z1931,(R Z7504 u40 40),Z1931,Z1931⟩,(R Z3181 u64 64),(R Z4619 u102 102)⟩,⟨⟨Z936,Z6580,Z936,Z936⟩,(R u109 Z2319 109),Z3591,(R (R Z5208 u15 15) u79 79)⟩,⟨⟨Z1195,Z6876,Z1195,Z1195⟩,(R u49 Z2525 49),Z3875,(R Z5480 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5738 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1325,(R Z7073 u80 80),Z1325,Z1325⟩,(R u49 Z2588 49),(R Z4094 u76 76)⟩,⟨⟨Z247,Z6122,Z247,Z247⟩,⟨Z1723,(R (R Z7410 u64 64) u80 80),Z1723,Z1723⟩,(R u113 Z2939 113),(R Z4334 u102 102)⟩,⟨⟨(R u44 Z569 44),Z6380,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u44 Z2147 44),(R Z7733 u40 40),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u124 Z3291 124),(R (R (R (R Z4926 u15 15) u76 76) u79 79) u96 96)⟩,⟨⟨(R u84 Z1031 84),Z6676,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u109 Z2359 109),Z3672,(R (R (R Z5245 u15 15) u79 79) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5974,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1486 93),(R Z7166 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u124 Z2662 124),(R Z4138 u90 90)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z6200,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R Z1817 u103 103),(R Z7431 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3018,(R Z4464 u90 90)⟩,⟨⟨Z714,Z6456,Z714,Z714⟩,⟨(R u44 Z2199 44),(R (R Z7811 u40 40) u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3366,(R (R Z5007 u76 76) u96 96)⟩,⟨⟨Z1111,(R Z6710 u64 64),Z1111,Z1111⟩,Z2469,Z3756,(R (R Z5272 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1505 29),(R Z7297 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2778,(R (R Z4199 u15 15) u79 79)⟩,⟨⟨(R u1 Z408 1),(R Z6294 u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1854,(R (R Z7466 u40 40) u80 80),Z1854,Z1854⟩,(R u124 (R u92 Z3091 92) 124),(R Z4548 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6492 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R u44 Z2267 44) u60 60),Z3505,(R (R Z5068 u15 15) u79 79)⟩,⟨⟨Z1148,(R (R Z6792 u64 64) u80 80),Z1148,Z1148⟩,(R u113 Z2512 113),Z3827,(R (R Z5306 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6068,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1568 29),(R Z7362 u40 40),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4232 u15 15) u79 79)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6332 u80 80),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1946 u40 40),(R Z7540 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3207,Z4656⟩,⟨⟨Z962,Z6588,Z962,Z962⟩,(R u109 Z2324 109),Z3614,(R (R (R Z5213 u15 15) u79 79) u102 102)⟩,⟨⟨Z1199,(R (R Z6938 u40 40) u80 80),Z1199,Z1199⟩,(R u49 Z2530 49),Z3879,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1377,(R Z7078 u80 80),Z1377,Z1377⟩,(R u113 Z2602 113),(R Z4114 u76 76)⟩,⟨⟨(R u8 Z263 8),Z6148,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1760 u102 102),(R (R Z7415 u40 40) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2964,Z4364⟩,⟨⟨(R u44 Z578 44),Z6402,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z2156,(R (R Z7747 u40 40) u64 64),Z2156,Z2156⟩,(R (R Z3314 u96 96) u120 120),(R (R (R Z4931 u15 15) u76 76) u79 79)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z6682,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,Z2382,Z3680,(R (R (R Z5252 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5982,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1491 93),(R Z7188 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2708 113),Z4152⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6222,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u44 Z1826 44),(R Z7450 u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z3024 u60 60),(R Z4494 u91 91)⟩,⟨⟨(R Z721 u80 80),(R Z6464 u40 40),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z2236 u108 108),(R Z7845 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3430,(R Z5020 u76 76)⟩,⟨⟨Z1124,Z6748,Z1124,Z1124⟩,(R (R Z2484 u80 80) u108 108),Z3762,(R (R (R Z5279 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6026 u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1509 29),(R Z7303 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2784 u102 102) u120 120),(R (R (R Z4210 u15 15) u79 79) u96 96)⟩,⟨⟨(R u65 Z446 65),(R Z6302 u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1865 u108 108),(R Z7479 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4584⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6546,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 Z2303 45),Z3534,Z5108⟩,⟨⟨Z1167,(R Z6840 u40 40),Z1167,Z1167⟩,(R u113 Z2516 113),Z3847,(R Z5436 u90 90)⟩⟩,⟨⟨⟨Z139,Z6082,Z139,Z139⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7376 u40 40) u64 64),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u56 Z2841 56),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z516,(R Z6341 u80 80),Z516,Z516⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z7544 u40 40),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,(R Z3232 u64 64),Z4672⟩,⟨⟨(R u84 Z1016 84),Z6596,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u45 Z2330 45),Z3618,(R (R Z5221 u15 15) u79 79)⟩,⟨⟨(R u8 Z1209 8),(R Z6951 u40 40),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u113 Z2551 113),Z3884,(R Z5611 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5645 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z7053 u80 80),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,(R u113 Z2557 113),(R (R (R Z4056 u15 15) u76 76) u79 79)⟩,⟨⟨(R Z165 u20 20),Z6092,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7397 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z4252 u15 15) u79 79)⟩,⟨⟨(R Z537 u15 15),Z6352,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z7625,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3246,(R (R (R Z4904 u15 15) u76 76) u79 79)⟩,⟨⟨(R u84 Z1022 84),(R Z6616 u40 40),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u45 Z2335 45),Z3641,(R (R Z5229 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5954,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1470 29),Z7114,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2613 113),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6164,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1789,(R (R Z7422 u64 64) u80 80),Z1789,Z1789⟩,(R Z2972 u60 60),(R Z4388 u102 102)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6430,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z2185 u108 108),Z7785,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3335,(R (R Z4955 u76 76) u96 96)⟩,⟨⟨Z1095,Z6694,Z1095,Z1095⟩,(R u45 Z2394 45),Z3725,(R (R (R (R Z5259 u15 15) u79 79) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5996,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1498 93),(R Z7197 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u56 Z2737 56),Z4170⟩,⟨⟨(R u8 Z359 8),Z6272,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1834,(R Z7456 u80 80),Z1834,Z1834⟩,(R u124 Z3079 124),(R (R Z4519 u96 96) u102 102)⟩,⟨⟨(R u8 Z791 8),Z6478,(R u8 Z791 8),(R u8 Z791 8)⟩,(R u44 Z2243 44),Z3489,(R (R (R Z5060 u15 15) u79 79) u90 90)⟩,⟨⟨Z1140,Z6777,Z1140,Z1140⟩,(R u49 Z2505 49),Z3793,(R (R Z5293 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6044 u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z7312 u40 40),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u56 (R u39 Z2797 39) 56),(R (R (R Z4218 u15 15) u79 79) u102 102)⟩,⟨⟨Z472,(R Z6314 u80 80),Z472,Z472⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z7486 u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4603 u102 102)⟩,⟨⟨(R u84 Z921 84),Z6560,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u109 Z2316 109),Z3574,(R Z5159 u102 102)⟩,⟨⟨Z1183,(R Z6855 u64 64),Z1183,Z1183⟩,Z2522,Z3866,(R Z5464 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5719 u96 96) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),(R Z7069 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2577 49),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z218,Z6102,Z218,Z218⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7403 u40 40) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2921 113),(R Z4322 u91 91)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z6368,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u109 Z2122 109),(R Z7663 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3260,(R (R (R Z4922 u15 15) u76 76) u79 79)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z6668,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R u45 Z2339 45),Z3649,(R (R (R (R Z5238 u15 15) u79 79) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5968,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1476 29),(R (R Z7151 u40 40) u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2626,Z4132⟩,⟨⟨Z300,Z6186,Z300,Z300⟩,⟨(R Z1813 u103 103),(R Z7428 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u124 Z2984 124),(R Z4442 u90 90)⟩,⟨⟨Z682,(R Z6446 u64 64),Z682,Z682⟩,⟨Z2189,(R (R Z7807 u40 40) u64 64),Z2189,Z2189⟩,Z3352,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z1106,Z6702,Z1106,Z1106⟩,(R u109 Z2420 109),Z3733,(R (R (R Z5266 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6010,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1502 29),(R Z7207 u40 40),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u56 Z2750 56),(R (R Z4194 u15 15) u79 79)⟩,⟨⟨(R u8 Z367 8),Z6288,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1848,(R (R Z7463 u40 40) u80 80),Z1848,Z1848⟩,(R u124 (R u92 Z3085 92) 124),(R Z4529 u96 96)⟩,⟨⟨(R u8 Z795 8),Z6486,(R u8 Z795 8),(R u8 Z795 8)⟩,(R u44 Z2255 44),Z3498,(R (R (R Z5064 u15 15) u79 79) u102 102)⟩,⟨⟨Z1145,(R Z6788 u80 80),Z1145,Z1145⟩,(R u113 Z2509 113),Z3800,(R (R Z5301 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6056,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1557 29),Z7334,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2828,(R (R Z4227 u15 15) u79 79)⟩,⟨⟨Z503,(R Z6328 u80 80),Z503,Z503⟩,⟨Z1942,(R Z7523 u40 40),Z1942,Z1942⟩,(R Z3182 u64 64),(R Z4620 u102 102)⟩,⟨⟨(R Z958 u20 20),Z6582,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u109 Z2320 109),Z3594,(R (R (R Z5209 u15 15) u79 79) u90 90)⟩,⟨⟨Z1196,Z6896,Z1196,Z1196⟩,(R u49 Z2526 49),Z3876,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5742 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,(R (R Z7074 u40 40) u80 80),Z1327,Z1327⟩,(R u49 Z2589 49),(R Z4096 u76 76)⟩,⟨⟨(R u8 Z250 8),Z6124,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1735,(R Z7411 u80 80),Z1735,Z1735⟩,Z2942,(R Z4336 u102 102)⟩,⟨⟨Z570,Z6382,Z570,Z570⟩,⟨(R u44 Z2150 44),Z7735,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3293,(R (R (R Z4927 u15 15) u76 76) u79 79)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),Z6678,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R u109 Z2361 109),Z3675,(R (R (R (R Z5247 u15 15) u79 79) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5976,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1487 93),(R Z7169 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u124 (R u84 Z2663 84) 124),(R Z4146 u96 96)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6214,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1818,(R Z7432 u80 80),Z1818,Z1818⟩,(R Z3020 u60 60),(R (R Z4470 u91 91) u96 96)⟩,⟨⟨(R Z718 u80 80),Z6458,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z2209,(R (R Z7814 u40 40) u64 64),Z2209,Z2209⟩,Z3395,(R (R Z5010 u76 76) u96 96)⟩,⟨⟨Z1114,(R Z6712 u64 64),Z1114,Z1114⟩,Z2475,Z3758,(R (R Z5275 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6020,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1506 29),(R Z7298 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2781 u102 102) u120 120),(R (R (R Z4202 u15 15) u79 79) u90 90)⟩,⟨⟨(R u65 Z434 65),(R Z6296 u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1856,(R (R (R Z7467 u40 40) u64 64) u80 80),Z1856,Z1856⟩,(R u124 (R u92 Z3093 92) 124),(R Z4551 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R u44 Z2268 44) u60 60),Z3506,(R (R Z5072 u15 15) u79 79)⟩,⟨⟨Z1154,(R Z6798 u40 40),Z1154,Z1154⟩,(R u113 Z2513 113),Z3829,(R (R Z5312 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6070 u40 40),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1594 93),Z7364,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6334 u80 80),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1948 u40 40),(R Z7541 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3208,Z4666⟩,⟨⟨(R u84 Z968 84),Z6590,(R u84 Z968 84),(R u84 Z968 84)⟩,(R u109 Z2325 109),Z3615,(R (R Z5216 u15 15) u79 79)⟩,⟨⟨Z1200,(R Z6941 u80 80),Z1200,Z1200⟩,(R u49 Z2531 49),Z3880,(R (R (R Z5599 u90 90) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5800 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1380,(R Z7080 u80 80),Z1380,Z1380⟩,(R u113 Z2603 113),(R Z4116 u76 76)⟩,⟨⟨Z267,Z6150,Z267,Z267⟩,⟨(R Z1761 u102 102),(R Z7417 u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2965,Z4368⟩,⟨⟨(R u44 Z580 44),Z6404,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z2171,Z7761,Z2171,Z2171⟩,Z3319,(R (R (R Z4932 u15 15) u76 76) u79 79)⟩,⟨⟨(R u84 Z1038 84),Z6683,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u45 Z2383 45),Z3682,(R (R (R Z5253 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5984,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1492 93),(R Z7190 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2713 113),(R Z4156 u102 102)⟩,⟨⟨(R u8 Z354 8),Z6228,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u44 Z1827 44),(R Z7451 u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u124 Z3026 124),(R Z4506 u91 91)⟩,⟨⟨Z722,Z6470,Z722,Z722⟩,⟨(R Z2237 u108 108),Z7846,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3452,(R (R Z5023 u76 76) u102 102)⟩,⟨⟨Z1134,(R Z6749 u80 80),Z1134,Z1134⟩,(R (R Z2486 u80 80) u108 108),Z3763,(R (R (R Z5280 u15 15) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6028 u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1510 29),(R Z7304 u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2786 u102 102) u120 120),(R (R (R Z4211 u15 15) u79 79) u96 96)⟩,⟨⟨(R u65 Z447 65),(R Z6303 u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1868 u108 108),(R Z7481 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4595 u102 102)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6548,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2312 45),Z3536,(R (R Z5116 u90 90) u96 96)⟩,⟨⟨Z1172,Z6842,Z1172,Z1172⟩,(R u113 Z2517 113),Z3850,(R Z5441 u90 90)⟩⟩,⟨⟨⟨Z141,Z6084,Z141,Z141⟩,⟨(R Z1630 u64 64),Z7386,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u56 Z2844 56),(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z522,(R Z6343 u80 80),Z522,Z522⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7545 u40 40) u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R Z3234 u64 64),Z4692⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z6598 u64 64),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(R u45 Z2331 45),Z3619,(R (R (R Z5222 u15 15) u79 79) u90 90)⟩,⟨⟨(R u56 Z1210 56),(R Z6974 u40 40),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u113 Z2553 113),(R Z4050 u76 76),(R (R Z5619 u90 90) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17156 ok17156)
