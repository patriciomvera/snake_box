import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s17016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214255660) (lf 57349) (lf 57349)) (node (lf 64324987297813) (lf 1062950676525318156) (lf 64324987297813) (lf 64324987297813)) (lf 1827031) (lf 3416479)) (node (node (lf 9740205152083657170948) (lf 117659958689846) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094074925) (lf 127556503011396) (lf 4094074925) (lf 4094074925)) (lf 16577781927) (lf 1597516)) (node (node (lf 1237015) (lf 2056376) (lf 1237015) (lf 1237015)) (node (lf 48933703852103) (lf 1062957276547874884) (lf 48933703852103) (lf 48933703852103)) (lf 7986815065) (lf 7896107267041817853976)) (node (node (lf 999903581552459926) (lf 828739306377019400) (lf 999903581552459926) (lf 999903581552459926)) (lf 122610110881991) (lf 3326259) (lf 9298167905236374257692))) (node (node (node (lf 872488965) (lf 1008923970718318636) (lf 872488965) (lf 872488965)) (node (lf 65424633159703) (lf 9932767252) (lf 65424633159703) (lf 65424633159703)) (lf 843877) (lf 13087473688)) (node (node (lf 42333143932933) (lf 13422395464) (lf 42333143932933) (lf 42333143932933)) (node (lf 516151) (lf 130856380121176) (lf 516151) (lf 516151)) (lf 68726792233005) (lf 7895909108658213191704)) (node (node (lf 118207768879239) (lf 16846340214) (lf 118207768879239) (lf 118207768879239)) (node (lf 119310502125765) (lf 140750642348100) (lf 119310502125765) (lf 119310502125765)) (lf 9445872513899808129212) (lf 8264852999531353325596)) (node (node (lf 88255274378863047984037892) (lf 828752500516749320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 53332287234073) (lf 3178821) (lf 1008893184392413214))) (node (node (node (lf 11074183301) (lf 13422362670) (lf 11074183301) (lf 11074183301)) (node (lf 9076626847213796245654) (lf 91270471270436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7047258181) (lf 13087522846)) (node (node (lf 10671480967) (lf 1130493675550572552) (lf 10671480967) (lf 10671480967)) (node (lf 1614019) (lf 17181868148) (lf 1614019) (lf 1614019)) (lf 17248919785) (lf 83567179038744)) (node (node (lf 101715094462601) (lf 140754334040102) (lf 101715094462601) (lf 101715094462601)) (node (lf 59928820162629) (lf 1153055660595642472) (lf 59928820162629) (lf 59928820162629)) (lf 3514795) (lf 85766202310684)) (node (node (lf 126455045701766) (lf 891787498379329544) (lf 126455045701766) (lf 126455045701766)) (lf 1810643) (lf 3539291) (lf 138549069316126))) (node (node (node (lf 11208302727) (lf 12080218164) (lf 11208302727) (lf 11208302727)) (node (lf 1548459) (lf 129753513033766) (lf 1548459) (lf 1548459)) (lf 15369543845) (lf 360483)) (node (node (lf 15944596496389) (lf 16845471756) (lf 15944596496389) (lf 15944596496389)) (node (lf 12027664485213765386246) (lf 9003056033251550101540) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1135041812513980596) (lf 7896017195049270280216)) (node (node (lf 1269907) (lf 138003205521488) (lf 1269907) (lf 1269907)) (lf 184723389907016) (lf 3408159) (lf 9297978754052024352796)) (node (node (lf 11068532865973856059404) (lf 675616915288408076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8389369933) (lf 3309929) (lf 963880277192015912)))) (node (node (node (node (lf 1204357) (lf 117653516058668) (lf 1204357) (lf 1204357)) (node (lf 103916265447589) (lf 82472901722126) (lf 103916265447589) (lf 103916265447589)) (lf 12986944728738600517712) (lf 3359103)) (node (node (lf 13490135177) (lf 13422362688) (lf 13490135177) (lf 13490135177)) (node (lf 8389107757) (lf 13288210502) (lf 8389107757) (lf 8389107757)) (lf 7047274537) (lf 15033983072)) (node (node (lf 30238650343447) (lf 16845946950) (lf 30238650343447) (lf 30238650343447)) (node (lf 48933166964745) (lf 129754720993360) (lf 48933166964745) (lf 48933166964745)) (lf 206715971502168) (lf 1008889885857775640)) (node (node (lf 319523) (lf 82472499068936) (lf 319523) (lf 319523)) (lf 135804116066455) (lf 3408183) (lf 963857187447570462))) (node (node (node (lf 1409392645) (lf 12080021550) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503480342) (lf 135249863294996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1990885) (lf 85766202220572)) (node (node (lf 10537246853) (lf 138551887888456) (lf 10537246853) (lf 10537246853)) (node (lf 12819292319) (lf 129757942218856) (lf 12819292319) (lf 12819292319)) (lf 16980484325) (lf 711652307095502872)) (node (node (lf 118208171532423) (lf 1130512369127571492) (lf 118208171532423) (lf 118208171532423)) (node (lf 128106595147913) (lf 9003074065242245660740) (lf 128106595147913) (lf 128106595147913)) (lf 210014103650366) (lf 10469310492)) (node (node (lf 125355399856260) (lf 828753600028393480) (lf 125355399856260) (lf 125355399856260)) (lf 123709622509721) (lf 3162439) (lf 8264961087021922041886))) (node (node (node (lf 1105927) (lf 138546787221550) (lf 1105927) (lf 1105927)) (node (lf 12416630964) (lf 11006509092) (lf 12416630964) (lf 12416630964)) (lf 7315693605) (lf 100066497314856)) (node (node (lf 9530605704) (lf 1130512367248523272) (lf 9530605704) (lf 9530605704)) (node (lf 1613893) (lf 9002758795676143108132) (lf 1613893) (lf 1613893)) (lf 140753462198504) (lf 1008889885857513496)) (node (node (lf 119307280490633) (lf 1130512371275055172) (lf 119307280490633) (lf 119307280490633)) (lf 16040681671) (lf 3293449) (lf 1134992876326207516)) (node (node (lf 57727112241189) (lf 9002902895471056437256) (lf 57727112241189) (lf 57727112241189)) (lf 1827019) (lf 3440993) (lf 360488))) (node (node (node (lf 13355835527) (lf 8265105214304626065460) (lf 13355835527) (lf 13355835527)) (node (lf 1564843) (lf 13154844740) (lf 1564843) (lf 1564843)) (lf 7986864231) (lf 1335342)) (node (node (lf 86321931657363) (lf 1130531059214909452) (lf 86321931657363) (lf 86321931657363)) (node (lf 14430052551) (lf 1153055656032239652) (lf 14430052551) (lf 14430052551)) (lf 2023543) (lf 7379517368183718068248)) (node (node (lf 10478164998020038606860) (lf 138005219033168) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 16309215443) (lf 3178789) (lf 1008892084880932892)) (node (node (lf 11142112669538808283150) (lf 107761535320076) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 15101304989) (lf 3162479) (lf 15033172008)))) (node (node (node (node (lf 1204359) (lf 1008916274136809516) (lf 1204359) (lf 1204359)) (node (lf 6936804533563976614036) (lf 129751902421006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1585320401323098192) (lf 3506559)) (node (node (lf 11476770955) (lf 117653516156992) (lf 11476770955) (lf 11476770955)) (node (lf 16980091037) (lf 17181491270) (lf 16980091037) (lf 16980091037)) (lf 15638257865) (lf 702645107438092312)) (node (node (lf 84023517546404981246148614) (lf 15570526312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 44535120437257) (lf 1108019661100728436) (lf 44535120437257) (lf 44535120437257)) (lf 2072701) (lf 138548666662936)) (node (node (lf 1368227) (lf 107761266884616) (lf 1368227) (lf 1368227)) (lf 9076770979996205891734) (lf 3350935) (lf 10603560990))) (node (node (node (lf 4630683653) (lf 12214255662) (lf 4630683653) (lf 4630683653)) (node (lf 135802505339063) (lf 108861718052886) (lf 135802505339063) (lf 135802505339063)) (lf 1892547) (lf 10469531676)) (node (node (lf 25840603750407) (lf 16912449612) (lf 25840603750407) (lf 25840603750407)) (node (lf 175926223028284) (lf 17181769832) (lf 175926223028284) (lf 175926223028284)) (lf 7449927727) (lf 7895918115857467949080)) (node (node (lf 7896026205551422750854) (lf 138001058676774) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1044953874296258756) (lf 1062958370958999622) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 3162371) (lf 819740897712635932)) (node (node (lf 30239724216359) (lf 101164197216264) (lf 30239724216359) (lf 30239724216359)) (lf 123159866687640) (lf 3178833) (lf 963857187447767070))) (node (node (node (lf 4764803079) (lf 1008923970718318638) (lf 4764803079) (lf 4764803079)) (node (lf 516157) (lf 130852890460196) (lf 516157) (lf 516157)) (lf 16443580645) (lf 10939367464)) (node (node (lf 10134659219) (lf 1130533257969762312) (lf 10134659219) (lf 10134659219)) (node (lf 11953940561512599404548) (lf 140749837729828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16577896691) (lf 83567179055128)) (node (node (lf 972861642219094152) (lf 1130533261996294212) (lf 972861642219094152) (lf 972861642219094152)) (lf 130856783528134) (lf 3162391) (lf 98966515908636)) (node (node (lf 1333122667058085924) (lf 1098953083654373384) (lf 1333122667058085924) (lf 1333122667058085924)) (lf 2056403) (lf 3539297) (lf 98960341893160))) (node (node (node (lf 7305658333200028598407) (lf 12214337590) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2056371) (lf 15570763880) (lf 2056371) (lf 2056371)) (lf 6912794663) (lf 548928)) (node (node (lf 99516339658901) (lf 1130533258372415502) (lf 99516339658901) (lf 99516339658901)) (node (lf 15503909063) (lf 140748629082150) (lf 15503909063) (lf 15503909063)) (lf 7986667575) (lf 900803493190172696)) (node (node (lf 990878240020267148) (lf 1130538760896692312) (lf 990878240020267148) (lf 990878240020267148)) (lf 65426915254343) (lf 3326247) (lf 963856087936237596)) (node (node (lf 3557187603) (lf 129751768203276) (lf 3557187603) (lf 3557187603)) (lf 794719) (lf 3252619) (lf 376876)))) (node (node (node (node (lf 1335443) (lf 138546787221548) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424645268) (lf 140747018469390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709958095064) (lf 89620398538776)) (node (node (lf 7453250302387237781643) (lf 15033172032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362592287) (lf 16509747280) (lf 4362592287) (lf 4362592287)) (lf 9224444023324234301610) (lf 6715317487938654404632)) (node (node (lf 87421443301511) (lf 15973179502) (lf 87421443301511) (lf 87421443301511)) (node (lf 57730333810761) (lf 9002902928456405270596) (lf 57730333810761) (lf 57730333810761)) (lf 141304224719069) (lf 711654505984540700)) (node (node (lf 29140078370853) (lf 127552476479496) (lf 29140078370853) (lf 29140078370853)) (lf 6510288983) (lf 3473729) (lf 900806791724908574))) (node (node (node (lf 13221568645) (lf 524334) (lf 13221568645) (lf 13221568645)) (node (lf 105015642742935) (lf 129752439291926) (lf 105015642742935) (lf 105015642742935)) (lf 1990819) (lf 107212987285534)) (node (node (lf 10671480967) (lf 138553498501216) (lf 10671480967) (lf 10671480967)) (node (lf 565315) (lf 17181802604) (lf 565315) (lf 565315)) (lf 1958125) (lf 900803493189976088)) (node (node (lf 48929945346057) (lf 1130533259983028262) (lf 48929945346057) (lf 48929945346057)) (node (lf 1044953874296258696) (lf 1062968266563715152) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3227907) (lf 963856087935975452)) (node (node (lf 88859811120682653817520134) (lf 7969876220142187741192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 761939) (lf 3424599) (lf 10603823134))) (node (node (node (lf 4764917767) (lf 963869282075672628) (lf 4764917767) (lf 4764917767)) (node (lf 417835) (lf 12349390886) (lf 417835) (lf 417835)) (lf 15906676933) (lf 138549404860456)) (node (node (lf 7748434236364146507923) (lf 140754333794312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026930679425286276) (lf 9076689887159191650340) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389566517) (lf 1008889885857529880)) (node (node (lf 237595) (lf 140754334285892) (lf 237595) (lf 237595)) (lf 130856783495310) (lf 3391773) (lf 819740899189112860)) (node (node (lf 128654337392778) (lf 9003056017858387312648) (lf 128654337392778) (lf 128654337392778)) (lf 1810525) (lf 3309923) (lf 117653516058664))) (node (node (node (lf 9740205143286557491204) (lf 900819986133090358) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362575925) (lf 2097336) (lf 4362575925) (lf 4362575925)) (lf 16577847527) (lf 963880284506996808)) (node (node (lf 810733705035423890) (lf 1130533258775068692) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 44535120453701) (lf 9003056034351061729318) (lf 44535120453701) (lf 44535120453701)) (lf 135805928128694) (lf 1008889885857677336)) (node (node (lf 10551960982613777399830) (lf 1130537662727225452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 103366625961301253300994070) (lf 3440941) (lf 123155772080156)) (node (node (lf 12148170899) (lf 828752500785184780) (lf 12148170899) (lf 12148170899)) (lf 778271) (lf 3187075) (lf 12080021548))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963870381587218476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950764785700) (lf 140749837533196) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 14967038111) (lf 3473789)) (node (node (lf 10268778631) (lf 123157516910646) (lf 10268778631) (lf 10268778631)) (node (lf 4094074909) (lf 129755526299716) (lf 4094074909) (lf 4094074909)) (lf 15503777959) (lf 14362632278)) (node (node (lf 17044108140563) (lf 13154607172) (lf 17044108140563) (lf 17044108140563)) (node (lf 57729796874311) (lf 140750643200068) (lf 57729796874311) (lf 57729796874311)) (lf 7852597337) (lf 9298059816646293913624)) (node (node (lf 999903581552459918) (lf 7305541231908302716936) (lf 999903581552459918) (lf 999903581552459918)) (lf 135804250415303) (lf 3391797) (lf 86864505929758))) (node (node (node (lf 1409359877) (lf 1135024762163740716) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578662) (lf 118757188632596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 106994141370981130044981282) (lf 963853888912908312)) (node (node (lf 42334217674757) (lf 1008916274136842312) (lf 42334217674757) (lf 42334217674757)) (node (lf 4228243487) (lf 134154915053656) (lf 4228243487) (lf 4228243487)) (lf 13429788191944845590604) (lf 8264843990133075312664)) (node (node (lf 118209782161559) (lf 2097179) (lf 118209782161559) (lf 118209782161559)) (node (lf 128106595147973) (lf 8560262135479863541828) (lf 128106595147973) (lf 128106595147973)) (lf 9335178535360133824700) (lf 85764860084252)) (node (node (lf 88255274414891845003001860) (lf 7969732104954111623176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6510288921) (lf 3195205) (lf 1134993975837835294))) (node (node (node (lf 13221666949) (lf 1008916274136809518) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 12349374500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047258149) (lf 963877533244899358)) (node (node (lf 1171597) (lf 1130494775062216712) (lf 1171597) (lf 1171597)) (node (lf 1630403) (lf 17181884534) (lf 1630403) (lf 1630403)) (lf 1941737) (lf 83567984345112)) (node (node (lf 119307280507017) (lf 138001864130628) (lf 119307280507017) (lf 119307280507017)) (node (lf 44535388872717) (lf 9076897093423981297774) (lf 44535388872717) (lf 44535388872717)) (lf 3547567) (lf 85767007617052)) (node (node (lf 1035927981061849222) (lf 7969885227341442498568) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1810635) (lf 3318163) (lf 8265105202209998159902))) (node (node (node (lf 13355786375) (lf 1008905279020564532) (lf 13355786375) (lf 13355786375)) (node (lf 1548443) (lf 130853024677926) (lf 1548443) (lf 1548443)) (lf 7449944167) (lf 548908)) (node (node (lf 29139004497941) (lf 1130494775330652172) (lf 29139004497941) (lf 29139004497941)) (node (lf 12027736542807803314182) (lf 1153049058962374692) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 138554908754100) (lf 8264952076524132401176)) (node (node (lf 1269899) (lf 138004279394384) (lf 1269899) (lf 1269899)) (lf 184724396580940) (lf 3440927) (lf 85767007764508)) (node (node (lf 61026049810471) (lf 90169349013516) (lf 61026049810471) (lf 61026049810471)) (lf 6241755165) (lf 3342697) (lf 622632)))) (node (node (node (node (lf 1335429) (lf 123151745286188) (lf 1335429) (lf 1335429)) (node (lf 101716973625493) (lf 90169483231246) (lf 101716973625493) (lf 101716973625493)) (lf 1585320401457348696) (lf 3383707)) (node (node (lf 900803497552822404) (lf 963880277192015936) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8389107741) (lf 118760544075846) (lf 8389107741) (lf 8389107741)) (lf 57731139051561) (lf 16912449603)) (node (node (lf 47830836387863) (lf 1269840) (lf 47830836387863) (lf 47830836387863)) (node (lf 57729259986953) (lf 17181376592) (lf 57729259986953) (lf 57729259986953)) (lf 2072827) (lf 1134990677303197720)) (node (node (lf 352291) (lf 90169080578056) (lf 352291) (lf 352291)) (lf 9076798002144061571270) (lf 3424567) (lf 1008893184392364062))) (node (node (node (lf 2483134469) (lf 963869282075574318) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957927) (lf 17181081620) (lf 101717107957927) (lf 101717107957927)) (lf 1876163) (lf 89620667170844)) (node (node (lf 85771370446980) (lf 9298167929425630068808) (lf 85771370446980) (lf 85771370446980)) (node (lf 12819284126) (lf 130857453863016) (lf 12819284126) (lf 12819284126)) (lf 138554371817700) (lf 711652308303462424)) (node (node (lf 118209782210711) (lf 1130533259848810532) (lf 118209782210711) (lf 118209782210711)) (node (lf 128107668906181) (lf 9003083072441500418116) (lf 128107668906181) (lf 128107668906181)) (lf 1720439936224313406) (lf 963856087935942684)) (node (node (lf 1026919682161262724) (lf 7969741112153366380552) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 119311441666201) (lf 3211591) (lf 900806791725056030))) (node (node (node (lf 1006706695) (lf 14362001454) (lf 1006706695) (lf 1006706695)) (node (lf 101717040857240) (lf 118758262374436) (lf 101717040857240) (lf 101717040857240)) (lf 7852564549) (lf 10939269160)) (node (node (lf 1543675923) (lf 137997836746760) (lf 1543675923) (lf 1543675923)) (node (lf 11953940561512800755778) (lf 1153012775078117412) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1990771) (lf 1134990677302935576)) (node (node (lf 119309428007061) (lf 138001863278660) (lf 119309428007061) (lf 119309428007061)) (lf 13624729743) (lf 3326217) (lf 6715425576528734748700)) (node (node (lf 57727112241161) (lf 972852292208951304) (lf 57727112241161) (lf 57727112241161)) (lf 2056415) (lf 3473761) (lf 123151745122344))) (node (node (node (lf 11208417415) (lf 9298167918430513791028) (lf 11208417415) (lf 11208417415)) (node (lf 1564827) (lf 13289062470) (lf 1564827) (lf 1564827)) (lf 7449927719) (lf 13087719478)) (node (node (lf 99516071190675) (lf 1130533258238197772) (lf 99516071190675) (lf 99516071190675)) (node (lf 15503794375) (lf 1044936279760633894) (lf 15503794375) (lf 15503794375)) (lf 974951) (lf 7896026202248525037592)) (node (node (lf 85837127663780156267462668) (lf 17181925456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 14430134419) (lf 3195173) (lf 1134992876326354972)) (node (node (lf 11142328850567594852390) (lf 9395896332) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 16980353181) (lf 3285391) (lf 16912449576)))) (node (node (node (node (lf 1335431) (lf 622636) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759972) (lf 135249460641806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 141302345490649) (lf 3539327)) (node (node (lf 13624254603) (lf 123151745384512) (lf 13624254603) (lf 13624254603)) (node (lf 1564735) (lf 14496235600) (lf 1564735) (lf 1564735)) (lf 128108541542600) (lf 702645107706527768)) (node (node (lf 87421443301523) (lf 16846225512) (lf 87421443301523) (lf 87421443301523)) (node (lf 57730333745221) (lf 140753998643318) (lf 57730333745221) (lf 57730333745221)) (lf 1711436585662906428) (lf 8265105198911463276568)) (node (node (lf 1400995) (lf 108860778528776) (lf 1400995) (lf 1400995)) (lf 9076798002144061472918) (lf 3375425) (lf 963857187447603230))) (node (node (node (lf 4630814725) (lf 963870381587218478) (lf 4630814725) (lf 4630814725)) (node (lf 101717107859607) (lf 10066984982) (lf 101717107859607) (lf 101717107859607)) (lf 1892515) (lf 13087506460)) (node (node (lf 1215997189164187654) (lf 1008923970718318668) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 175926223028284) (lf 130857722298476) (lf 175926223028284) (lf 175926223028284)) (lf 1648378493627318318) (lf 8264852997332330070040)) (node (node (lf 1253401) (lf 1130511269750145062) (lf 1253401) (lf 1253401)) (node (lf 972888033719779464) (lf 1098987168514834502) (lf 972888033719779464) (lf 972888033719779464)) (lf 3187075) (lf 85766202294300)) (node (node (lf 30239724199943) (lf 1044936277747367944) (lf 30239724199943) (lf 30239724199943)) (lf 119311374549144) (lf 3211601) (lf 1008893184392560670))) (node (node (node (lf 1543626759) (lf 1135030259721961518) (lf 1543626759) (lf 1543626759)) (node (lf 499739) (lf 134151425392676) (lf 499739) (lf 499739)) (lf 15638241477) (lf 1597480)) (node (node (lf 12013707411) (lf 1130534357481406472) (lf 12013707411) (lf 12013707411)) (node (lf 125357748953282) (lf 1153029267752779812) (lf 125357748953282) (lf 125357748953282)) (lf 16577880275) (lf 83567984361496)) (node (node (lf 7969822186296669536392) (lf 1130534361507938372) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 122059348295822) (lf 3227927) (lf 7896017197248293535772)) (node (node (lf 1333122667058085896) (lf 140746615816200) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 2056395) (lf 3162467) (lf 12080021544))) (node (node (node (lf 1122313) (lf 963870381587300406) (lf 1122313) (lf 1122313)) (node (lf 2056363) (lf 15839199340) (lf 2056363) (lf 2056363)) (lf 16577798375) (lf 1597504)) (node (node (lf 99516071190661) (lf 140754333843470) (lf 99516071190661) (lf 99516071190661)) (node (lf 14430036103) (lf 8560262118987189125158) (lf 14430036103) (lf 14430036103)) (lf 7986667575) (lf 83567984508952)) (node (node (lf 990895282651873428) (lf 140754334449752) (lf 990895282651873428) (lf 990895282651873428)) (lf 48934106488855) (lf 3375401) (lf 1008892084881031196)) (node (node (lf 7717953587) (lf 130851279847436) (lf 7717953587) (lf 7717953587)) (lf 6510338079) (lf 3424633) (lf 123151745138732)))) (node (node (node (node (lf 1597587) (lf 14362001452) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 9076897040647423164430) (lf 1499191) (lf 1499191)) (lf 140752589668572) (lf 83565836787736)) (node (node (lf 1155085) (lf 16912449600) (lf 1155085) (lf 1155085)) (node (lf 532543) (lf 2097232) (lf 532543) (lf 532543)) (lf 1941613) (lf 702645109048705048)) (node (node (lf 100615985504407) (lf 16846274670) (lf 100615985504407) (lf 100615985504407)) (node (lf 48933703852041) (lf 972885277557784644) (lf 48933703852041) (lf 48933703852041)) (lf 9445872513900345131228) (lf 711654507326717980)) (node (node (lf 55528894308389) (lf 129751499767816) (lf 55528894308389) (lf 55528894308389)) (lf 53332287348761) (lf 3506497) (lf 86866519244830))) (node (node (node (lf 10000375941) (lf 117653516058670) (lf 10000375941) (lf 10000375941)) (node (lf 7010591510958326464662) (lf 135249997512726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8929278100447367282850) (lf 900827138461597726)) (node (node (lf 1171591) (lf 1130480481410842632) (lf 1171591) (lf 1171591)) (node (lf 581699) (lf 135255903092846) (lf 581699) (lf 581699)) (lf 17248936169) (lf 83565971079192)) (node (node (lf 48929945329673) (lf 1130534359494672422) (lf 48929945329673) (lf 48929945329673)) (node (lf 1044953874296242312) (lf 1062977062656868432) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3260675) (lf 1008892084880769052)) (node (node (lf 88859811120685952352403462) (lf 8560172030501967134728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 778267) (lf 3490135) (lf 1134993975838081054))) (node (node (node (lf 4765048839) (lf 1008905279020466228) (lf 4765048839) (lf 4765048839)) (node (lf 11584834534455200006170) (lf 11140726822) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15906676901) (lf 10939121708)) (node (node (lf 1220629) (lf 1130481581190922252) (lf 1220629) (lf 1220629)) (node (lf 125357547602052) (lf 1153030367264423972) (lf 125357547602052) (lf 125357547602052)) (lf 139104664576181) (lf 1134990677302951960)) (node (node (lf 253979) (lf 138001997496390) (lf 253979) (lf 253979)) (lf 1071978770662473870) (lf 3473693) (lf 100066027552796)) (node (node (lf 59926403915789) (lf 1153049057083326472) (lf 59926403915789) (lf 59926403915789)) (lf 6510321741) (lf 3342691) (lf 123151745286184))) (node (node (node (lf 9740205152082650513412) (lf 12214435894) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362575917) (lf 108864805060676) (lf 4362575917) (lf 4362575917)) (lf 16040911047) (lf 1135017070347386952)) (node (node (lf 810731505810817156) (lf 16845553686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 48933166964805) (lf 1153049059096592422) (lf 48933166964805) (lf 48933166964805)) (lf 135805122822326) (lf 1134990677303099416)) (node (node (lf 10551960982613777399822) (lf 1108019659154571380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 103367511432038389123694614) (lf 3457325) (lf 138548935098396)) (node (node (lf 12282388627) (lf 882806691430170636) (lf 12282388627) (lf 12282388627)) (lf 15101321431) (lf 3219847) (lf 1008905279020367916))))) (node (node (node (node (node (lf 1106053) (lf 1008906378532012076) (lf 1106053) (lf 1106053)) (node (lf 11363716799950764670996) (lf 891789697402585100) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1826975) (lf 3506557)) (node (node (lf 10268778629) (lf 8265105215404137693238) (lf 10268778629) (lf 10268778629)) (node (lf 8389107765) (lf 135253084520516) (lf 8389107765) (lf 8389107765)) (lf 9076870068535266164902) (lf 14362001475)) (node (node (lf 30238247673875) (lf 16845930564) (lf 30238247673875) (lf 30238247673875)) (node (lf 44535120453641) (lf 108863999836230) (lf 44535120453641) (lf 44535120453641)) (lf 206716105818200) (lf 10201169944)) (node (node (lf 1335331) (lf 8559919828922833928200) (lf 1335331) (lf 1335331)) (lf 119311441649815) (lf 3424565) (lf 819741997224230942))) (node (node (node (lf 2483101701) (lf 1135030259721961516) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578646) (lf 127553281785876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1892581) (lf 963877532842246168)) (node (node (lf 42334217805837) (lf 117661166649416) (lf 42334217805837) (lf 42334217805837)) (node (lf 516143) (lf 135254426697816) (lf 516143) (lf 516143)) (lf 13429720636300764741676) (lf 9297861658262689251352)) (node (node (lf 118208171532435) (lf 2097403) (lf 118208171532435) (lf 118208171532435)) (node (lf 110514274869385) (lf 9003056050843736145988) (lf 110514274869385) (lf 110514274869385)) (lf 210014640652350) (lf 85766202261532)) (node (node (lf 98967120789636) (lf 9002749773083725561864) (lf 98967120789636) (lf 98967120789636)) (lf 5973286937) (lf 3227973) (lf 7896017198347805163550))) (node (node (node (lf 13221798021) (lf 622638) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 107763145932836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852630117) (lf 10939105320)) (node (node (lf 1171593) (lf 138001058430984) (lf 1171593) (lf 1171593)) (node (lf 1663171) (lf 828753601907441700) (lf 1663171) (lf 1663171)) (lf 2105581) (lf 10200907800)) (node (node (lf 119309428007063) (lf 16845832272) (lf 119309428007063) (lf 119309428007063)) (lf 59928820162573) (lf 3178761) (lf 10469359644)) (node (node (lf 1035927981061849222) (lf 8560181037701221892104) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 2056413) (lf 3375457) (lf 9298122870339612098590))) (node (node (node (lf 10134610055) (lf 117659824472116) (lf 10134610055) (lf 10134610055)) (node (lf 2056381) (lf 135251071254566) (lf 2056381) (lf 2056381)) (lf 7047274567) (lf 123151745122339)) (node (node (lf 29139004465157) (lf 138001058463756) (lf 29139004465157) (lf 29139004465157)) (node (lf 98531217821732469624815622) (lf 1153051257985663012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 134706416615604) (lf 9297969744653746339864)) (node (node (lf 1286173) (lf 138004547862608) (lf 1286173) (lf 1286173)) (lf 184724396580936) (lf 3490079) (lf 10469507100)) (node (node (lf 61026049810447) (lf 91268860657676) (lf 61026049810447) (lf 61026049810447)) (lf 8389369885) (lf 3178861) (lf 123151745384488)))) (node (node (node (node (lf 1597573) (lf 138546787123244) (lf 1597573) (lf 1597573)) (node (lf 134702591025317) (lf 91268994875406) (lf 134702591025317) (lf 134702591025317)) (lf 1585320401457348688) (lf 3408255)) (node (node (lf 1006739467) (lf 1008916274136809536) (lf 1006739467) (lf 1006739467)) (node (lf 12685058205) (lf 127556637229126) (lf 12685058205) (lf 12685058205)) (lf 7047028777) (lf 16913031292)) (node (node (lf 30238650327059) (lf 2056272) (lf 30238650327059) (lf 30238650327059)) (node (lf 48933703852101) (lf 140751985377368) (lf 48933703852101) (lf 48933703852101)) (lf 2056435) (lf 117657945423896)) (node (node (lf 417827) (lf 91268592222216) (lf 417827) (lf 417827)) (lf 8191327264458147414166) (lf 3359035) (lf 86865713922078))) (node (node (node (lf 4630618117) (lf 1008905279020367918) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091751) (lf 101165002522644) (lf 105015777091751) (lf 105015777091751)) (lf 1925351) (lf 900827138327379996)) (node (node (lf 1171471) (lf 14362001484) (lf 1171471) (lf 1171471)) (node (lf 175926223028284) (lf 134155988795496) (lf 175926223028284) (lf 175926223028284)) (lf 1957999) (lf 711652309108768792)) (node (node (lf 7895918115861830975622) (lf 1130534359360454692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 119310502109321) (lf 972886377069412422) (lf 119310502109321) (lf 119310502109321)) (lf 17249050849) (lf 1134992876326158364)) (node (node (lf 1026919682161262724) (lf 9002758780282980319240) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 123709622395033) (lf 3260743) (lf 86866519392286))) (node (node (node (lf 1543577607) (lf 15033172014) (lf 1543577607) (lf 1543577607)) (node (lf 12416630936) (lf 127554355527716) (lf 12416630936) (lf 12416630936)) (lf 7852564517) (lf 109962102112296)) (node (node (lf 3422724115) (lf 1130522262853320712) (lf 3422724115) (lf 3422724115)) (node (lf 97926681079912863791333380) (lf 1044936279626416164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852679219) (lf 810731499300438040)) (node (node (lf 119309428007049) (lf 1130522266879852612) (lf 119309428007049) (lf 119309428007049)) (lf 14966907023) (lf 3244303) (lf 810733699129049116)) (node (node (lf 57727112224777) (lf 1044909887320621064) (lf 57727112224777) (lf 57727112224777)) (lf 1826971) (lf 3490145) (lf 4295344168))) (node (node (node (lf 13355901063) (lf 900819985864589366) (lf 13355901063) (lf 13355901063)) (node (lf 2056383) (lf 1507408) (lf 2056383) (lf 2056383)) (lf 7986798663) (lf 109964249595968)) (node (node (lf 99516339626131) (lf 1130494775464869902) (lf 99516339626131) (lf 99516339626131)) (node (lf 13490512007) (lf 140749837746214) (lf 13490512007) (lf 13490512007)) (lf 974935) (lf 8264961083723387158552)) (node (node (lf 121506572181645) (lf 1130533263338471512) (lf 121506572181645) (lf 121506572181645)) (lf 1089988771729391762) (lf 3309861) (lf 109961632350236)) (node (node (lf 1466419) (lf 118756651761676) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 3342703) (lf 1008923970718318632)))) (node (node (node (node (lf 1204363) (lf 117653516156972) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759956) (lf 17181032462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 141302345474265) (lf 10939293736)) (node (node (lf 11476787339) (lf 138546787221568) (lf 11476787339) (lf 11476787339)) (node (lf 4362592311) (lf 15570108496) (lf 4362592311) (lf 4362592311)) (lf 7449976939) (lf 702645107840745496)) (node (node (lf 100615582834835) (lf 15838961772) (lf 100615582834835) (lf 100615582834835)) (node (lf 48933166948361) (lf 891820483728162884) (lf 48933166948361) (lf 48933166948361)) (lf 1711436585126035516) (lf 9298122867041077215256)) (node (node (lf 1466531) (lf 9127460872) (lf 1466531) (lf 1466531)) (lf 9076798001593970114710) (lf 3408193) (lf 1008893184392396830))) (node (node (node (lf 10000343173) (lf 109955995140142) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669479) (lf 118757322850326) (lf 135802102669479) (lf 135802102669479)) (lf 1990891) (lf 89620801191966)) (node (node (lf 10671480971) (lf 123159664394326) (lf 10671480971) (lf 10671480971)) (node (lf 21475369022) (lf 134156257230956) (lf 21475369022) (lf 21475369022)) (lf 1958123) (lf 9297870665461944008728)) (node (node (lf 13745439023113) (lf 1130522264866586662) (lf 13745439023113) (lf 13745439023113)) (node (lf 1044945627757707400) (lf 8560262136579375169606) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3195139) (lf 85767007600668)) (node (node (lf 56628540203047) (lf 1062950676256882696) (lf 56628540203047) (lf 56628540203047)) (lf 123159866572952) (lf 3244369) (lf 1134993975837982750))) (node (node (node (lf 2617368583) (lf 8264961099116549947444) (lf 2617368583) (lf 2617368583)) (node (lf 516147) (lf 135250937036836) (lf 516147) (lf 516147)) (lf 15638241445) (lf 117658683621416)) (node (node (lf 14161191059) (lf 1130537656016338952) (lf 14161191059) (lf 14161191059)) (node (lf 109964384813188) (lf 8560181053094384680996) (lf 109964384813188) (lf 109964384813188)) (lf 2007157) (lf 10200924184)) (node (node (lf 972878684850667656) (lf 1130537660042870852) (lf 972878684850667656) (lf 972878684850667656)) (lf 130855441318030) (lf 3277079) (lf 9297969746852769595420)) (node (node (lf 1333122667058069512) (lf 8560262102494514708488) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 1663131) (lf 3195235) (lf 963870381587218472))) (node (node (node (lf 40133852209159) (lf 1008906378532094006) (lf 40133852209159) (lf 40133852209159)) (node (lf 2056347) (lf 16376070260) (lf 2056347) (lf 2056347)) (lf 15638257863) (lf 13423108168)) (node (node (lf 99516339626117) (lf 101165002088468) (lf 99516339626117) (lf 99516339626117)) (node (lf 8486466154191170060422) (lf 9002983976757023670310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 135805928259798) (lf 10201071640)) (node (node (lf 990895282651873420) (lf 1130533264412213352) (lf 990895282651873420) (lf 990895282651873420)) (lf 65426915254295) (lf 3457321) (lf 1134992876326453276)) (node (node (lf 92487031301390908245950482) (lf 135249326424076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 778327) (lf 3449251) (lf 138546786975788)))) (node (node (node (node (lf 7158066364012550996100) (lf 15033172012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424633258023) (lf 82473304375316) (lf 65424633258023) (lf 65424633258023)) (lf 140752589668568) (lf 83567178965016)) (node (node (lf 24740957888523) (lf 1135024762163740736) (lf 24740957888523) (lf 24740957888523)) (node (lf 4228309039) (lf 127557845188696) (lf 4228309039) (lf 4228309039)) (lf 68726792478765) (lf 7379400274593406222360)) (node (node (lf 118208171548823) (lf 16509747227) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729796874249) (lf 1044942872669454404) (lf 57729796874249) (lf 57729796874249)) (lf 9445872513900345131196) (lf 86871887822876)) (node (node (lf 29140078338053) (lf 135249057988616) (lf 29140078338053) (lf 29140078338053)) (lf 5973401625) (lf 3522881) (lf 10603577374))) (node (node (node (lf 11074117765) (lf 123151745286190) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925158) (lf 101165136740374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876069) (lf 107212987531294)) (node (node (lf 1302671) (lf 1130481580922486792) (lf 1302671) (lf 1302671)) (node (lf 614467) (lf 17181818990) (lf 614467) (lf 614467)) (lf 1958121) (lf 810731499300421656)) (node (node (lf 84122774184073) (lf 1130537658029604902) (lf 84122774184073) (lf 84122774184073)) (node (lf 1925323) (lf 1099005860212703312) (lf 1925323) (lf 1925323)) (lf 3293443) (lf 1134992876326191132)) (node (node (lf 100066766635142) (lf 9002893888271801679880) (lf 100066766635142) (lf 100066766635142)) (lf 12765570287955020955674) (lf 3359067) (lf 117658348077086))) (node (node (node (lf 9597689991) (lf 1135006070465888308) (lf 9597689991) (lf 9597689991)) (node (lf 1564861) (lf 118758396592166) (lf 1564861) (lf 1564861)) (lf 16443547845) (lf 10939269164)) (node (node (lf 15944596496403) (lf 1130484879725854732) (lf 15944596496403) (lf 15944596496403)) (node (lf 1630279) (lf 8560262117887677497380) (lf 1630279) (lf 1630279)) (lf 139104664461493) (lf 810731500105793560)) (node (node (lf 1286299) (lf 1130522267014070342) (lf 1286299) (lf 1286299)) (lf 53331750395977) (lf 3490077) (lf 7896026204447548293148)) (node (node (lf 11068316684945203691532) (lf 1153055654153191432) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8389402717) (lf 3178857) (lf 109956263641128))) (node (node (node (lf 79791760605869319544422404) (lf 963870381587398710) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362575901) (lf 13153992772) (lf 4362575901) (lf 4362575901)) (lf 16040911015) (lf 622627)) (node (node (lf 810733704834072708) (lf 11141341222) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729259987013) (lf 9076897053841562697766) (lf 57729259987013) (lf 57729259987013)) (lf 7986913385) (lf 900803493458673688)) (node (node (lf 855771350710796430) (lf 140754334679156) (lf 855771350710796430) (lf 855771350710796430)) (lf 119311441748167) (lf 3359023) (lf 8265105201110486532124)) (node (node (lf 1482805) (lf 101164465651724) (lf 1482805) (lf 1482805)) (lf 1843423) (lf 3375485) (lf 1135006070465789996))))) (node (node (node (node (node (lf 1138821) (lf 524332) (lf 1138821) (lf 1138821)) (node (lf 134702591025331) (lf 1044912086343876620) (lf 134702591025331) (lf 134702591025331)) (lf 1843297) (lf 3539325)) (node (node (lf 13490004101) (lf 109956263641152) (lf 13490004101) (lf 13490004101)) (node (lf 4094009373) (lf 17181474884) (lf 4094009373) (lf 4094009373)) (lf 1908841) (lf 15033172035)) (node (node (lf 17044108140551) (lf 13288824902) (lf 17044108140551) (lf 17044108140551)) (node (lf 57730333745223) (lf 127555697705040) (lf 57730333745223) (lf 57730333745223)) (lf 206716105719896) (lf 963853888912982040)) (node (node (lf 303139) (lf 81372987424776) (lf 303139) (lf 303139)) (lf 135804250415255) (lf 3359031) (lf 10603528222))) (node (node (node (lf 4630585349) (lf 98961147199534) (lf 4630585349) (lf 4630585349)) (node (lf 11437512780695877238806) (lf 129752305074196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1925349) (lf 89620667023388)) (node (node (lf 10537246859) (lf 123158724870216) (lf 10537246859) (lf 10537246859)) (node (lf 516127) (lf 17181638744) (lf 516127) (lf 516127)) (lf 16980484331) (lf 711652306961285144)) (node (node (lf 100615985488007) (lf 1130494776941264932) (lf 100615985488007) (lf 100615985488007)) (node (lf 119310502125705) (lf 1153049061109858372) (lf 119310502125705) (lf 119310502125705)) (lf 210014640521278) (lf 85767007567900)) (node (node (lf 125356406513826) (lf 1153011673687425032) (lf 125356406513826) (lf 125356406513826)) (lf 123709622509769) (lf 3293509) (lf 8264952079822667284510))) (node (node (node (lf 7231862348606289805445) (lf 123151745384494) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107974297) (lf 108862657576996) (lf 101717107974297) (lf 101717107974297)) (lf 7315693637) (lf 10939121704)) (node (node (lf 1155209) (lf 1130511267736879112) (lf 1155209) (lf 1155209)) (node (lf 1728707) (lf 7969741127546529169444) (lf 1728707) (lf 1728707)) (lf 2105577) (lf 963853888912719896)) (node (node (lf 101715094446217) (lf 138004548485228) (lf 101715094446217) (lf 101715094446217)) (lf 59928551661581) (lf 3211529) (lf 1008892084880785436)) (node (node (lf 22542605918217) (lf 8707754990291166740488) (lf 22542605918217) (lf 22542605918217)) (lf 1827027) (lf 3408225) (lf 4295327784))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (node (lf 1564851) (lf 17181229094) (lf 1564851) (lf 1564851)) (lf 7047274535) (lf 10939367470)) (node (node (lf 10182836929063844724740) (lf 1130511268005314572) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12027736550504384708614) (lf 1153052357497307172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 138554908639412) (lf 819738699360550936)) (node (node (lf 10478164998020038606868) (lf 138005084799056) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1513262256791060552) (lf 3522847) (lf 963856087936139292)) (node (node (lf 61026049777679) (lf 12349177868) (lf 61026049777679) (lf 61026049777679)) (lf 16980386013) (lf 3244397) (lf 14362001448)))) (node (node (node (node (lf 1138823) (lf 13422362668) (lf 1138823) (lf 1138823)) (node (lf 134702591025301) (lf 127552879132686) (lf 134702591025301) (lf 134702591025301)) (lf 1585320401457315920) (lf 3441023)) (node (node (lf 9597722763) (lf 622656) (lf 9597722763) (lf 9597722763)) (node (lf 16980091061) (lf 135253218738246) (lf 16980091061) (lf 16980091061)) (lf 13282128667113555558440) (lf 5829873772398985314328)) (node (node (lf 47832447049751) (lf 14496784472) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729796874309) (lf 1062977067757174888) (lf 57729796874309) (lf 57729796874309)) (lf 2056427) (lf 123155503644696)) (node (node (lf 1351843) (lf 12349145096) (lf 1351843) (lf 1351843)) (lf 9076798002144061571222) (lf 3391803) (lf 86866519228446))) (node (node (node (lf 2483200005) (lf 100059853537326) (lf 2483200005) (lf 2483200005)) (node (lf 105015777091735) (lf 1098979474081218580) (lf 105015777091735) (lf 105015777091735)) (lf 1990887) (lf 89620667269148)) (node (node (lf 25840603750411) (lf 15033172044) (lf 25840603750411) (lf 25840603750411)) (node (lf 175926223028284) (lf 135255500439656) (lf 175926223028284) (lf 175926223028284)) (lf 7449960495) (lf 86871619387416)) (node (node (lf 7896026202252887867526) (lf 1130538757407031332) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 128106595131529) (lf 1044943972181082182) (lf 128106595131529) (lf 128106595131529)) (lf 17249042656) (lf 810733698323677212)) (node (node (lf 1368103) (lf 1153012773199069192) (lf 1368103) (lf 1368103)) (lf 123159866687688) (lf 3342663) (lf 10603724830))) (node (node (node (lf 2617319431) (lf 16912449582) (lf 2617319431) (lf 2617319431)) (node (lf 12416614552) (lf 129753378816036) (lf 12416614552) (lf 12416614552)) (lf 6778560549) (lf 109955995164712)) (node (node (lf 3422740499) (lf 1130531058946473992) (lf 3422740499) (lf 3422740499)) (node (lf 11953940559313576148996) (lf 1062950678135930916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986896947) (lf 819738698689396760)) (node (node (lf 828746454143238280) (lf 1130531062973005892) (lf 828746454143238280) (lf 828746454143238280)) (lf 16040648847) (lf 3277077) (lf 810733699934355484)) (node (node (lf 1333088032240467976) (lf 1062924286098538504) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1728715) (lf 3514795) (lf 123151745138728))) (node (node (node (lf 13356032135) (lf 100060658925622) (lf 13356032135) (lf 13356032135)) (node (lf 1466523) (lf 14497022040) (lf 1466523) (lf 1466523)) (lf 7986798631) (lf 10939367488)) (node (node (lf 86321931657349) (lf 1130511268139532302) (lf 86321931657349) (lf 86321931657349)) (node (lf 118210990497927) (lf 9002893904764476096550) (lf 118210990497927) (lf 118210990497927)) (lf 974903) (lf 9297978751853001097240)) (node (node (lf 846763051944411276) (lf 1130537661385048152) (lf 846763051944411276) (lf 846763051944411276)) (lf 1761367) (lf 3162407) (lf 10469605404)) (node (node (lf 3691421747) (lf 127552744914956) (lf 3691421747) (lf 3691421747)) (lf 6510338135) (lf 3482023) (lf 1135030259721961512)))) (node (node (node (node (lf 1335435) (lf 123151745384492) (lf 1335435) (lf 1335435)) (node (lf 9002839869819446395028) (lf 9002893891570336563214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1153045214564942040) (lf 878288798956634136)) (node (node (lf 13624270987) (lf 14362001472) (lf 13624270987) (lf 13624270987)) (node (lf 4362592303) (lf 15838576720) (lf 4362592303) (lf 4362592303)) (lf 16040960235) (lf 6641530511643681980440)) (node (node (lf 118207768879251) (lf 16846258284) (lf 118207768879251) (lf 118207768879251)) (node (lf 57729259970569) (lf 8560181070686570725444) (lf 57729259970569) (lf 57729259970569)) (lf 141304224719085) (lf 9298167903037351002136)) (node (node (lf 1351717) (lf 118756383326216) (lf 1351717) (lf 1351717)) (lf 1777753) (lf 3440961) (lf 86865713938462))) (node (node (node (lf 11074084997) (lf 5100797998) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669463) (lf 127553416003606) (lf 135802102669463) (lf 135802102669463)) (lf 1990851) (lf 89620801241118)) (node (node (lf 1171595) (lf 138552827412566) (lf 1171595) (lf 1171595)) (node (lf 21475369020) (lf 135255768875116) (lf 21475369020) (lf 21475369020)) (lf 1958119) (lf 83567179005976)) (node (node (lf 48929945346069) (lf 1130531060959739942) (lf 48929945346069) (lf 48929945346069)) (node (lf 8560262138234951729288) (lf 1044953867785797712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3219847) (lf 10469343260)) (node (node (lf 88859811084653856798556166) (lf 882780299124572168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 778333) (lf 3342673) (lf 109961766567966))) (node (node (node (lf 4764852231) (lf 12080119860) (lf 4764852231) (lf 4764852231)) (node (lf 516123) (lf 17181212708) (lf 516123) (lf 516123)) (lf 16443613413) (lf 123156241842216)) (node (node (lf 14161207443) (lf 1130538755527983112) (lf 14161207443) (lf 14161207443)) (node (lf 1026930679425286276) (lf 9002902910864219226148) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8389566579) (lf 963853888912736280)) (node (node (lf 972878684850651272) (lf 1130538759554515012) (lf 972878684850651272) (lf 972878684850651272)) (lf 130856783528078) (lf 3375389) (lf 819740898383806492)) (node (node (lf 3154485291) (lf 8707908112678497615880) (lf 3154485291) (lf 3154485291)) (lf 9224371956932425629850) (lf 3260771) (lf 524328))) (node (node (node (lf 40134926082057) (lf 1135007169977516086) (lf 40134926082057) (lf 40134926082057)) (node (lf 9224227824150015983770) (lf 16510287990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638257831) (lf 13423370312)) (node (node (lf 702645114753925252) (lf 137998642053140) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1646665) (lf 1153040263003439142) (lf 1646665) (lf 1646665)) (lf 135805928259766) (lf 963853888912883736)) (node (node (lf 8117414155484147122316) (lf 1130534364192292972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103367511432038939215151174) (lf 3391789) (lf 117658213859356)) (node (node (lf 12282405043) (lf 17181016076) (lf 12282405043) (lf 12282405043)) (lf 6376054815) (lf 3539321) (lf 98960341893164)))) (node (node (node (node (lf 1089541) (lf 16912449580) (lf 1089541) (lf 1089541)) (node (lf 65424633258007) (lf 12349243412) (lf 65424633258007) (lf 65424633258007)) (lf 140752589652184) (lf 10201096216)) (node (node (lf 42333143932939) (lf 1135030259721961536) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228309023) (lf 129756868477016) (lf 4228309023) (lf 4228309023)) (lf 59930162339885) (lf 702645109854011416)) (node (node (lf 100615582834823) (lf 16510050422) (lf 100615582834823) (lf 100615582834823)) (node (lf 57730333745161) (lf 1098986069003206724) (lf 57730333745161) (lf 57730333745161)) (lf 9445872513900345000124) (lf 7895918118056491204636)) (node (node (lf 55528894341157) (lf 17180983304) (lf 55528894341157) (lf 55528894341157)) (lf 6510288969) (lf 3547567) (lf 963857187447619614))) (node (node (node (lf 13221601413) (lf 138546787123246) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925142) (lf 1062931982679932950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315726437) (lf 10603749406)) (node (node (lf 10671480971) (lf 10402988040) (lf 10671480971) (lf 10671480971)) (node (lf 680003) (lf 135256305746036) (lf 680003) (lf 680003)) (lf 2105583) (lf 819738698689380376)) (node (node (lf 119307280507029) (lf 1130538757541249062) (lf 119307280507029) (lf 119307280507029)) (node (lf 1663115) (lf 140753058463824) (lf 1663115) (lf 1663115)) (lf 3449251) (lf 819740897712652316)) (node (node (lf 126456052375714) (lf 1153029265873731592) (lf 126456052375714) (lf 126456052375714)) (lf 1827037) (lf 3391835) (lf 123155906297886))) (node (node (node (lf 10134560903) (lf 109963242962996) (lf 10134560903) (lf 10134560903)) (node (lf 1548467) (lf 127554489745446) (lf 1548467) (lf 1548467)) (lf 16443547813) (lf 10939367468)) (node (node (lf 29139004465171) (lf 10403020812) (lf 29139004465171) (lf 29139004465171)) (node (lf 12027736550504451858498) (lf 1153040262869221412) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 138554908754148) (lf 810731500911099928)) (node (node (lf 1302683) (lf 1130531063107223622) (lf 1302683) (lf 1302683)) (lf 1513262256791060552) (lf 3359007) (lf 8264961085922410414108)) (node (node (lf 11068532865973856059428) (lf 78074720927756) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 6510321693) (lf 3211625) (lf 13422362664))) (node (node (node (lf 9740205152083657170950) (lf 1008906378532192310) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8389140541) (lf 118760409858116) (lf 8389140541) (lf 8389140541)) (lf 16577781959) (lf 622659)) (node (node (lf 810733705035423876) (lf 16845684774) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 40136939708425) (lf 107764488208452) (lf 40136939708425) (lf 40136939708425)) (lf 7986913369) (lf 109961363914776)) (node (node (lf 999886538786652302) (lf 76974940848136) (lf 999886538786652302) (lf 999886538786652302)) (lf 119311441748119) (lf 3277107) (lf 9298122869240100470812)) (node (node (lf 29140480991253) (lf 1044936278015803404) (lf 29140480991253) (lf 29140480991253)) (lf 15101321375) (lf 3391869) (lf 100059853537324))))))
set_option maxRecDepth 524288 in
private def p17016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16462e785cc83eb16440fa454b8b22152a29ec5c30a7915d62f785748b0b17d42c2457f8c0215fa12dc60104b5160630585808b0f182c2c3453b8bd614ea2dac5f10b6914c62fc85308847176c21145bd8bb2108a2c7c5d708450ef62e083bc8b0316f41de457f8b7e0ef212dc58f04b507d62c081f48a7715fc0fa40038a76000a29cc539000514c629880028a7b14f40014bc387d22f122aac06d0aa9112602d8be484870b0c12141ad831e06b20d0c4490341035e16380d6971b016c5e14537858214da0ecc2c1171903660b080d88327064c0ec41bf832206fa0b7c15d02dd05c60ae817082ef05740bb41ab831e06aa0d3c18f034d06a60c781a8837b06440de42d585820b5224cc50f0931147e285851e8a3b142c28e451b8a16146a17ac2c305e90db6163836c834b063c0d2417f82be05fa0bec15f02f9148e285852296a70a2c5a9438988fe0e225c5c06b1715306e0338b88970b0b045c241c1803a10c40e04c198226007260bc3c306ad305622e839298270c9c1618383048530461df8c0f87860d4a16bc45905ad2ef60c88bbc838701840e145718b2215c2115c22b04ed303623c84f497732ee42474c0b80720cb45ed4b9387e22e4a5f0cbe1091d30261e78394846b064411a8481037d301e0c881c0838706440e14c0596c20ab25fbc2bb17ed035606a83d6980706440378483038130060c481e7036d0b3e15c82ce837306240dc4bff851e09da5fec23304992fee23282e296ef06445bb4bf9804604ec03e4bf786e60b925bbc23316ed070e24081c28bc7152c2f1848e97eb032c09b811097e3051c5f8434d869a0f5a1c4c2c300da0e2417a4359897a0d561aa83c906b12fce0a48bf1806a022a2f6c4b30ae216442f6432b88a60caa2c6c60b0b1a096a5f7c4d109e92fb617080788843108417142e18a9616442d782bb05c1168e02d85a317c92f8e0c88b768bf704f404545a397c615c216cc2c105b10e2e1e783c9071501fe2d185fb00b601fa2a8c5f90aa10b5e160803f05ad129624a84a497d7032c0884be987ce2e8a2eac5fb0baa108a040c4750646114c249407f8b562f0a000c07f000202020e1c23503852f9e15c8027059d0cae160832a97772eec2d1432b80860caa5f2c18908e206e25c5c47717150cae19582d897c716442d78bc297c32ea42ee4bb1886a137a225c2b908960b3a1c9c2c3064a2ec21c8c391078e0e4a5efc4d108ba10ea5eec3b505d20ec25d9c45d1765174e16085d28a93170c2a44bdb8286017c045424388fe018c17a42418482099c1214bd988a2124a2a6c5f10a99155621b842f070a0bd221cc439085e019c0e042198bd6155210bc21904be085a5ebc40105d20e2a5bbc06f16ed21761fe841a8fef1ff442e82890fed1ff613f827904f61ff25eaca1f027629ba5e9c98f14e207345214bd1831e00f40d244e785320fcc5cf44e389ce10a42714bcf87ce14b420d4bcd8c0615ee2f7857a84c7136444d41ad88c206b20c1c26304ba0ffc0c140bf817e00722f1c5910bc506860c3802b03b606825e5c0d101f513ee285852e89f313e421784fa883f0efc1e1835085b70b0416d441d883e0efc20e4bc987d22e8a2c5c5f50b152f1e160845d05b505d60ae8174978b0ffc20c45a980a216a25e1c47105c70aec17142d385820b4a5e0c2bb00b60b921bfc56f0a89035e06b837f06d92efe1fe8352977b11f403081c0977717ec2a34bb98ade17725dbcba90b6116a615d82e300f616a42fc8544976b0c7418188c897670b041968bb180720b625d7c43b0a1a134c1eb4bad800615a42fc853097570a5c15745f384fa0ac229fc53f0be50b3615c82cc85bf0aec16f4ba98bf216a25d3c18703412e9615c8441061e0b325d1c3fd08312e8606880f696a30aa45a84b9f972e102a5cec15b053e04240bc4b9b8512128428a4b99881a2e5e15985218b9a173c2cd418182be060207fc50b0a3e14842688457087503e607c800901fd2e560c7803708be08340d5453780860b5229ac0030a6e14d25c9c40d172314a45c7c55d0b892e3622982d29717064411981c29713064423b81c0970f07dc11e45e98bf217a25c2c461008a0b5a2d3c5c30b4d15ae2fd856a970707f41254163803a02660b180988a87159c20685430ba12e0600a81308abf2e042af41c5832207125c0c60b0b89153e2f5854e8bcf17c42f34b7f87ce0fa43ba4b7d87ce0a3c5bdc50b0a412de62fd85a296ef120c0e145778c0215da2ddc5cf0b7516e629f85b896e305745b84b75823a05525b8c3eb16e12dce2d185fb0bbd2dc61488174850b1364142851296df109427b4b6d94e2140c53742b5856a18125b5c55d0bf92da63068b678bfe2d8e1418b62832b064c0ca827696cb13fc27e8a9c96c70f9426c851296c316542acc6010ab12d7e5ac82ae8b0718042c14b5d858a0b1c1eb4b5b82b20f940b34b598bfe16525abc28d01e205ca5aac17502e20a3407d4b5387ca144a5a8c15f023606022e9c45d05b115be2fc856e8b3b150c2ce45338a66174c211457d8c1615f25a7c0d100392d360af81828bff18042ff4b4b8b262d26305855e8c1318442b2c5cf0ac9157630586088a830acc15bc6090c16164a15ac5410ab905ce0ae817284a30adc12882b4968f05641ef827d02cd10460ad83f3053205e2207c411076e103a5a2c33d06a1) (ReplayFast.packedGroup 6 0x337e13d82ac99bb0fc42054cdb87de0f7c2054c0f8256303a10ec55d0a5214941dd821d0b19039e046802901cd33661fb810b02f1335e05e80c899ab101405e8b4c99a7102c668cb8f0a4d333e08d82a9047533361f281688a87150c0bd4255852a0ab2114c03718e5089e1148255044d332e02182da999300cc22782ce9773017c068813d025d04b603683890259080610081a2825b0e1409641b7977206da663c903121e0bec483445988b200fc16d4b8382662e0a662c03d18e5330e22c82d2998303141ab4bf988be2fe2171c2ff05c532fe0568352996f019c2eb8cb6997b08cc0de4cbb87f205ea5e2cbc5059932e621f81cb091d32de1ea83cd18060d4265ac3e505161452659cb4b056132c618e8443039a0e022a7c57b0b31039e2a780e6988b0b0c1a8433787f23112172c05105c909be16082c3066d08f621684aa825b0584135826f02be04b40988145047932be1f98c0897d70dbc10d804d026a2faa656c299056132ae10681a6995302940b44ca796e200ec6414ca5824a04a400e4ca387e205641ef857e9943136c26e843a993f0fc462d8b8f0815327615484030256060264dc42f084a139264ccb7107d60a440b9803b05b62f1c2548522992f0aa408d817c992b100c08e817e9927100c08e8180824f0aa4093817c87930f3c1e4838e981305ec2afc55f08150d6e2ae8b49054e31e40bd84ad015a0d6a593c40118120d6a590c311061e276a4dfcb21137e0c745934c9181760bcc1aa4c8f8522147a634c3eb18d1320e1f58c82991b03c410b4c6b84f631aa642c3eb190931d61468c74973701a417a460587b618145cd4c8b815a0322644c59d0779321e1f48b56990b03c4641c29102e531961f38c6499030adc2934579840a15e40ee4c7f890206fa63ec067037931ee1f3885c98f30a9c63bc3f90a5108161408199040931d6078816e98e7116c0d444d389a60db2282c5051882149a638c45b034d07a60d881e898df0fa442e420384b2080a636c45f08b6148a635c1d703c131a61488b7a8b0b0f845cd45798b0a15e2633c3fb08353196296885c98af0cfc62b4c638a7a16f2626c3f5189931862768c5f8536149a62ec55d18b70fc461e4c59818a026262bc0b70131315622c82d896bf2d7c2894c5389d204041204c5187f230f2627c2af16b2145223ec47d037d17de2ce85f6989b13b42934c4b85e210ea624c3a917451816302859108112f365e681de8f330a941538798988f0e642074c45854e149c304817a9887038c0b34c418a7e183a61fc4f30a4d30f615084ef0a4d30ee23b81be8b7716ec3084c3988be069a61bc041034930d608084e9047d30ce22a81a69863069c0d28425000a301a617c3e902e930b622a8b4f806e06a20b6c03b01fa05740b683d680cb01945a74bff89ca137c0fb8bfe9857019c2eb4c29807a06a2613c03f05a93096230804505b5308e2ca82b09843064c13b4435886a109c2724c0d8042012c03d4bf9841a06aa1c0c02108c6178c03d437d87020df41eb4a4583ce29125f0c46317c12fde02185d286470c8c16c434d86960d325f7c20b035529d62278a7486ff11ac02781e700f60dfc0db4ba7980e10940d44ba58412069256cc0610115291e52385de8653115419484750925045e08b80d895af017c0a0808a878f0f1c20c4a53806e0692523c56b0345291623381cb036d16262a385450ad615bc0d18ba7036e06e414081ff03ae0a7412d858904491c0602781cb17f116ce38085f48a9b01645fb41c38386282a210c02d06861082236c40b0afe171a210c3610b6616c45bc8ba908410d662408c06864b0f1c1e7835683870c942a68a4906b2290c0e184c714ad070e02b82f70386295423682e30b562de45268a5314960cb45224359864a291c1ac8bbd06a9291e56b8ad9148d0d661ac854c94a7294c5264ad98a9a0ca45264ad7864a294e5218501038629521acc32714950c962a6832506520d62192c32514a629045258a4d0a9a0cb417b8a49171a16ac5bc8a45948a17d406389e295ab0d045d24a538a9a294c1938a4694a7292c192cad5064a15341cb82c906622934281850114aa2fbc5294ad585ba29342808503181a0d52192ca450a9a0c9456a85010a062b5c56c4c1f87ce146a606ca55181a294a56bcad7181a0d525f7c47f17dd2f865f082e28beb00b42fa4c0d89a2303229cc25d048902ce29c80b296db00e45b64c1d88e6124a2a6c0c70a99303e154817c97cb07e406c41fb83f603622a6c9e314922dcc2a68a45068622822a6c54d148e0be4522454d80c61734522830f149914e62a6853897bf0f2420c4bc58b6a16920b1c17f078e058a5dbc3ff02fd2dce01c82d496db114c16c416382fa05fc1338269079203640b14b55880a05fa53ac3430599108621082cc8e032dcc2fc460b8bf2110401885df16f20b3a300c39907461c022fcc441091d0d965db83648beb0d0c5d245f1878e0f3c1a945ef814e00722f5c3e9051a05d22edc3e902e117665d183fd182d175e23e8c068a9f153c00145cf89060bd22e6c47505e9170e5d183fd181d17060ae8b548b7f2db453a459f85822f7a0b3c15902cd05ee0ad817a8347061c0d1416982b205a20b5c15902d50b2e15c82ca85a30ae4168417982b605e20ddc18903750b9615d82e4836f06240db42e785760b9a2b3c59f0acd)) (q (ReplayFast.packedGroup 6 0x327c3c24b1b87960f4c1a8480d85162032242c2eb0909291e18b8b1a9347268c5234d9399f605ca6c8c27d02d1363e1ed888e9b1b0f6c4224d8784fe06d2255c45b0955291e5498997153a0c74523411786d6045a678c27b03692ec613e8d8693db36044f644df970a0b4c29b845d042d115e22b8bb1095510be678842f09bd114622884550425362e1f8840c9a3f0a3c68f4d898086085a6c3c3f105362e7a523ca9d132e2a7c52e8a4b087e32e40128a469b0b0f7c1ed876e9b0713bc3ae47bd87321ef26b2c3db0d0112a614784a90a46137416d4d1b87b6327a341c3990d0533d6005800d19e70a3c650852299a70fc466944a989520b6a596cd430155222e1cf888a8f9b18d46b2864a8f1b171c2e885590b3a09443d6878d19521c6a0fcc2a30f99045e0fc8116847b109411e4aff84fa139a579cd1b14852bae1ee83df0ef52b7657f8b088ceb0e7c33a4acd87322292563c39f0ed9246601d8cf2922b15646544911965a2cdc18589ca91fb2a744cb89ed0396297246fcc8f042522fe52181db14e50e0648a89191216244447e88bf11be10fc02781cb0701011e07980468e7b09f413d827f0e792b1614b8b6093530e8c4d4455f87e6157c0bc49b38d5e09441f989ab853233d24d4c3990e1926864d589a1039207344d449a19342072c56249ab959a2bac0e389b293472b744d181c9039a26aa4d1c9a303962b1a56ecadd13aa071c5794d8187460e7c35c4aa188ba137a4f6c9ed153a2a4c5508a5d153e265c21f804f070135fe1cc889686db0bd4217836c9afb07e407580d89af704741d5838c8f770f741ed87ba912b0f741ed88949af316442064d77885e109426f46af87461aba5afc27f16bd35d66578d6505460a7c4174d7387e60a642a14d7187461bd26b7c2a3195d35b61cf88889ad70f741ed88b09ad30f0406c4d6787321b1a6b2c3f3053230223f0c399073e1f82677c00f19dd358e05e8c9496c332a45b08cde9ac30a6c2a0c5411899357e1548cd482130a840844d5d83de35526adcc070481138622f84e09ab322e426c88669aaf03bc0b74d4d849629e268ec34f066134162a08c3e98832d645d54c399882141a5d7c0e30ef1147661c8c710a3911be235846f0a49078e2ae8d0503c501c61798070877715746a683bb18792e7605f8d1d0039158e23f8bae82132e742b1858b021135560eb828104b5042627781ef021134a61538d2918992d9e1418b669aa711742724c51856e314269cc2a71a71305e1df8c1699c30a6c6704d5184f206d26a6c1ef1a99353e1748338988730146214d4d89de078a6a2cd450b25352e2c98d498aba31326a3c37302f111d623a843a83ff07fc0ee4b6796ce308a6a2cb4919752d8e5b18b6b1899346e68d8a709a8700f401d82109a2313bc6884c6398c6164a6a0c55d18bd34fe13d81e0931b2e844c64d3d87f20a9c0bc4cbb854e32ea69dc98d006e084269cc2b116962e72697c09b1a5d34de22a8451042d34d61748d0b8802342a697c0db02ed33862a08528931b084469781a8843f0a841fc8ccd043e05e24c5c999131a07244c542e785ce16ac5bc8ce09a6713142914d039692340a625c35706aa0cf46254d319a5e30a41084c3587f20a9c5a4855d186934be108845f042934b627483949a5701b40974d298c22159466c4c638aba33322adc55b03c1088e152857d0445161e2ac8595036b0a6c15941b3836a06cc63141e3853a15742c381e30b19349e0eb81dc9a4b11fc27b4b51880a2d42691c55b03b9025e1e98097067a3082667cccf06b208fa690c98f14b2072c5384d1f87d6320c10785229a3b04645aa4d1b8392296268cc55d18a1345e006801b01ed3456276833696b70a2c5ad4d1385d60d52304c2a707f2182463c4d1189da2212667c1f70475276e174840106a126be4ed89ae941f10045074a098c1a30fa087c3f7054e30fc08786088a570a9462644818236333c11f8481180e019c0be406b80ce01ac504422589d214aa084c10904492e761fc8b9c9a1f0f841a285149a1b01ac5934d0b8be20e324edc9a70392276a684cc810ef904a6094817e9a0f13ec4924d058776149a681c59304a134062748ccc99ff09f413d873a83c7078c2924a0f941e0e3228cc51916ba328267ec2e906a918263048178986b333461a817895ff0d1c57f4c1987b22d5a111c21d03d5030608c8c18817f030405f41e384b2078c111455b8af6156a67dc0ed01ea007267cc2991966336267bc45f09bd33d65a5817a99e703ac00e4cf18426085402081a889330cf424c4a0f879e0d42506ca951492072452d4a0b941a282c0e48a0e988b0b146224cef802a04ba676c0610379025604a819299d70a640bd4ce98b3a0942673c4b5096e10ea672c28d02e5338e200835687030c741c0442185f2108265cc46719712f861818be08b670c3c2d9444d88ba0b4a100c44d04010b8e02882e298870a0c6214701863e1c02522c04f148929d60158a7499c300c41674601873e18020fac18d03e914ee0c6853a99530a1c6544ccd87f2338261fc2a1187d332e1458ccc9957117c655444b8062112a647c45d19952db61f58c8e865f0cbc5b645cf80de173a0d6c04503590e3e1538b490aba0fe4670817909d204041c7420384060772654c3e3195133861538526987f0fd461f4c8187ea0a6c2768c8104a1) (ReplayFast.packedGroup 6 0x85430546018c022432016c02d0f111a0e260896a8c03180434187e28f0b115461488ea8d070d0c1a0868311ca33144a34683841630da300c8f70fc60d041a188f9198a23721e8c3410fc50e4e24788d903962502164c04117dd085617b8215170a0b241c9830505fe252a1c9c8cb05f2231a164c21505ee2e1416488c912920c444ad4273976a232c185895a842b085402e83cb05920f4c1a94215806e0b2417b808b04e60b04215843103560bdc13282710726180410a8bd912be253c17c896284e70bdc01b808b04ca09c41398683128606b2139c2f7006e022c164826504e20e4c5f9814d04e634c40d2427387a609cc62c803705ee09c41e8818f003a2554341c2c905ee2e141c9c3930d06257417c89608d070c3417d895a872725244a5830112990b2617b827307a609c41e8818f05860b243c2893d006e018c1c980c7018a02645c2801d0d0625565ed8bf301b1250e5d98214872711d41c9894e8f0b250c23a82c90f0a253a4a1c2c905ee0c7c5c2880d8a1a253449f880d12ad24fe27e8943041a255249ec2c90f0a231a10acbf3029a0852164c93d061e0c5c16482f711961a0c01b8063011605344a2493d922611d60c7845508e924d60138ad485c30b8403e490f8a1a142c67b48df91be24d4106893d11fa13f449f48fd8a1a203246fc2c30a1e0f4c13a83cb078a063c280893f0ac6117c281893c912314346924833841a2352406c47f070613d229ac441062e2f9a270c317129504160828534841b1434285820d09c111d6287850d058611d23f0c50f07a609d41e583c512ae252416185628f9b008403d478d88ce123a3c4c34705991e1617b8b848f0713b441946838d06253418789608d070c4c18c894a872711841c946018c020c0c18789488c03256c17e894a8bf70d042238bc506cd06de23381b68b13262c0e681cb1481146666e852104a90e0614d83dd070113ee14c83f31731017e02f80350bf512a62388bc0893330145a344859af2317a1c4c25d04be0e242e7823a88730fc466843d58746103a1c0c27f06b72e5c66e42a1881e14840da4277854e3132118c279056108be1f78399081508761528cd2812309f40484201805e0802101c02f0b110656150821c812f0a04101409587f20d6a00bc195002e101c25f84c5098e0e040fb852f09f60a3c11780ad017a02ec0618097012a26cc6b8409591fa243c1168c0704ee10b404a40978a5e0a3c0fb8bdd076a0ec420f83350802276c2548b4507aa025c67a8231045a1212117c4070a5e13ec1aa8c1717ba300c6d1820d087226a428c8ce3046208bc1e4443983fa268a1c0c195002e0932175c2a1105d0aae13e8dac832b12fc0ca426f87e22e442054239870a36920cac4c504de0a3c2638017080e08e41558355083e0ce419a80ad017a030c1cb88df184a07dc5e9819502ea3612155c1fd080e300c5ee82e9067626a461289a2847307f420383b504720d5460b80c91806368c69084dd1b0230a44d14239880e0ed405d80c3047234844f64239880e0ed42858cb70872300c63e8c07083e10942168da3012a2ffc11c8a0f0c0109be203852e840f26e418789d483830e8c6b3419587e21e141538c08821f0d5c19f80aa802f12fc00b4091850e2032023c00f000a02aa00bc4c5098e101c297804703ee2d441238091080232440918117188a32140aa814f1b0a005c1cb80f3015a02dc0ca801d031e26843e64091808e091c5a881f7080e14bc6428d85002e02b405d80b70122055c07980eb032a348408786830fc209bc00e419583220702048c0ad080e14bc6428d85048e2d440fb8397075e0244601810f87e2102c2e28b490aba348465d87890a561e0a048c28f083e0cd46d18c251ae9005e203852f051e07f41aa8c1701920b0c6018da31a862cb426e81a9002e0244448849919420bac68989a2808f101c29784fb021e32446b181bd05561e3428c80b7018610046228117190a0a3c1c088fd032a0074079815702a204040238da30786276c6b682510b2616545a4855908221ee43c88ca90e39011e14784dd040e083404b804713b60b4a28cc401051e0d5460b8ce305e214623c6c4070a5e13ec6b182ab190a36141cb8acd015a0fc43c64acd88020a3c60b8ce31a2614661ea833d032a1462087c4070a5e321414781fd021e101405e8cd519ae2d541ab8355182e099c19e833f17c6368c59684dd041a05146d089a30fc2262c506831b1599043e203810f0a5d22464d08d430351043e6428d8507e2043c6bf87bd04a2164c5a4855d0822317c1ba8c5b1101043e1f8840b0ba216742e385590b8a1574128810f1b6232a441b852b112136c664f87fe9b5f32a43ff4dad980a05a26bacc8f04211e362058d750f19340e6818cba822f03ac08b4dab8aba14aa689c3551a260bc41d748df97ba0ed419a8c2511be084215ac2b50b09336614c8cd8821f1d5c3b3810f0e3517ce14c85f28ceb101c1da42eb8586101c29782eb0cea1f841788cf285d70b0c17582e90d0633ca6d4c3cb07a60d5a6d3c4010719369603682f494df109417a46018c0229ba6d1c28f0a45368619d8d1319ea0b6a6bccd790c213346668840c9b3f0fc462f421384ce09741094d9d87e20a6c13d8b988a330a3c28c85229b370fc414d8b989b33148412849eb868e27aa6cbc3eb0a45365614d8b928f0b))) (q (q (ReplayFast.packedGroup 6 0xeb42b1852d00360a2a2b1c3c50d1221740af83ad00360b9a1e2c3c508eb12fc54d43c586c21a041e283f1095a0b0c1ed835d0c761e6463c826f0c220e5c2b2859102f605e405681011a1608bc33c43c5895a11d431e863907b60a941378397078a0e8c30b447587e212b416182c518f20a9c308856502f602b41a9840108ea35941374475872e0f1423a454186860d044f8450f94fa27ac54b44ab964226fa1d7cb4b195908361d7820c88eb0e8c1cc862488bf34cc5b644558b0e059a225cb59195910ee14d843a82ef0a440bb444785fe266221dc2790a8110de2768b69199910c62018d7a8857142c0ae83eb16b9108613f8254882f0a94137400d8d1a003431943ed8536334a1e8c99f038e299a1e6cb8f08110f1616182c108750dfe14c8b6082bf057c1e8841c85cf0f9c1f4867b001a18b20afc20d05ce19b414d82c3058a0dfc0af83cd02ba18ec316827d056602542c9437f86fe0f9c285844a86ff083414582e785860b04198428b81ee19ea106c28b078a0c0410682e706fd0f16160820d058629ea1bfc2c305820dfc58b831916290dfe183830116390bee1f383fb082d0a2e1618a8b05ee10c4215849305822a7417e8a7e81ef003407b83e90c6503de42e828b001a03dc1bf82fb07890dfe00680f705160dfc16182c106620f4625d82b4878b0dfc00d82c3058a0b1c316866d07d22f0c14d83d70c760fb41fd8c790cf20f1430884ed0aca2a946a38a8e85f712b415ac3fd18890a2e16182c50796249425f835081ef0574319401b85860b0414582b501ee331c48382f900350ad6161890905fa0be4173891281ef03dc14582c5058e0834209841507ad083616182b505ce083207bc28b05862a4407b82fb00362a9a145c3d105860b044828a8714f6240c180837f14fd0036160828b14fa003414582e708420bf454a442185160b0c54442e7898e2a6a15ac30d05f22a2a07bc2c305822a1c17c8a9080b70ad4654400d886e1a24145800d0037242c486837f153500360b2801b001a19dc16182c10666022407b833108420a2c5498621083a0b0c5108a89026e29b451984c117162a5c52d844700b611c41ce82e688970ff45ae443b81120cca21bc681084210dc2e385590bfe332c1a38cb4886f0a2c1f28d8a88430a2c1e8c2c114f90f16218843709e90dfe20a841316b90d8616182c5080a02f41a9428b86c2165414581b50ce50dc61a28a8286c31a0414585590bfe343c665422d87461882115c22d04550b3e0308bf0859b012c18e807a84eb110c24742718072174a016c447005908361068a9d15260c0c5454221844228c41ba8a8e84430dcc1b88a3a842b032c5d6420d841a2a541838a88841b0c641808a8c806700cc167407f984a1804601807e834b0e8c1c0407f834a180423a807f07a20854106894f004e111c1a082cd0b4a16d41b0420d834a01fc1e88215041a24cc0e58cb90bba15bc110834511ce030c4778a4512a612fc4ac42218c0211d403f8073042a1f7419d8397101908361e881a50c0201fc10a893516f2177c65c88df126106963008475058601fc1e882150a1e14340c7820d095625444ba8027068623ac01e822112ee11ec21d845f12f209c449c81cb009e069403d854716f2112c47c820b128d09c62558601044225dc136c06f0bad08862558601044212ac1e8820d12a20d0c475860108ea25d403f8027042a072c1bf80c311e1083630084750ca601fc039860108ea09b419d86010956251c106845484db180423a807f042a1f74255897503960886601893880ff088403f8475185a2322110c07f121217d4341822109562342110c07f031e1084110890f04da140c255897884db0b0c28783d304ea0f2c1e2818f12da25bc22d84fd0ac625c2110c03707a208541368271064e304c3c2878917b62f8c1a188fb10f223fc11089208f13245c66288e08d0717d4329c4ab12e917d62fa86530d06244a3c2c063064e304c0458bdb029a08fa341c91b031e143428782c308f610ec22f8063006e1a0c193808b029a2402341c683097e25ca341c503097e25f2329c5f50586143c286818f119e234c23d843b08be182e46a84fd0a06235c47e88cc8beb0f4424a860b119e231c21f84630682194c45d85f50b4216942f384a30d06300c4614683918e0ae40c48533118a135c4194653895a030c6d4460b895a2d3c212860b00c60f4c17a80c519c5182e256849b07960f14285832709921064297460180fe242222ac97909fa23f455b442192a2116c49f87e087a301fc4ad847512c60e4c10689448727259c27e850312d223f44b0407f921a180425e807f0c020f4416e83d3079611541c984210c16030c47181cb018a22ea305c8ed11b6072c06388bc88430b741e983cb197d0e4e16e83d3079623a4061835280ff180448282dd042a0f4c1e584ab097e11541c98975126e111c03f802c87270f2c1e982dd0c02115448280570bea2de42ef89050882119410a88f3018a0e4a02bc0570841180616e8b1a8957143c28584aa87a30f44482449180ae2fea22acc2b06a50f461e88455042a063c287850d0fbe194c24843d18d06180410a860b07a2258a341c601042a1e144b2868312c6182e232860a8f0b08543c488d90fbe194c46e878512e92376287850d031e331422d88e90923124421d48d986861f8a3c4c60108ca) (ReplayFast.packedGroup 6 0xbc0378270808b00e4196814d15b1000601f8a65004628a40008abf176626740dc82e501ce303451d806b1979000601f8a65004616a45578a29040215a42a88001008a0bdc1858a8f16ee2f8c2e78beb1475000651482010ada15240c3803f14ca08544ce80e7000228ec0998bfc807f0b6401f89f50312309452a85a9155e07241018215133a013c3e682e58b522abc22185e285b306246128a550b522abc0e48203042a26742218a2905b22afc100856b0bbe123a16cc5a9155e0724514802f0046117416c832104e32a642b18a8e842b28a4017802300720cb45d980c5029a302c04580c70c9e2afc5098a3b009227d4100808d0429080e01185a9155e06e4022c99d007201120dcc5a9155e01f618e8a98808b0bdc0a6808b00c62a641818a8e804716a45578aa514ee01142d48aaf00fa2a3c53b826d154a09c44ce8a290046247422181cd05ca299402787010406151c2a281010ad615bc0a881a3037207f410d824a85cb01f46018a8e84db119c2318a6504da2aea03eca770b522abc5148aa504e2267403e804594aa01145fc864280fb014423282dd02760c7c011891d0886073403e85470a8a15ac5d481a305ca15340fe822104062994119824884e32a942d48aaf145219ac52a8653151e29dc33985ad0b5e08642b8827106e628ec0a08bfd049a299410d81c908910dce02c837317ea086c044824c84e32a942d48aaf0a0609c455f46738b522abc336c0c5153212445094653954a16a43298aae8cd716a45578aa514ee2e543214653982a190e2818abe85870c2c161404b809601e42a28ba9171a2e2453245e99426012c0378a8f04420c245f645a9898e2b0a2b1c3050b5112ce2598abf195629da259c46308820ae426b85bd03120d7e6018a6485bf0d04231830f08820b2c24a85a10b4a2ea42f485e70b6a0b7c25984a306be0a941ee856280c3018401b8ba68c832a942818a77157e2e5452a81c914ca300c243833083430a446cb417d82fe05f41df81a0825f0024002812e8c7b09f45cf42d187862172018c03105a112461818490836706240d942c788020b1a1c9c28d072507e614c81f88c770644533818f14ae079c50a80c50186267c4fb8a9b038e013c65886451562076c2618ab88c73064453384bf14c518ce1f182aa83c713bc0f1462d85362d82312c191031e278c4f289df13de27cc0f381c90c8d126613e849888bf0a441f5845e8c430e9c5d1420f841e092a30bc191031e298c52881c9155510ce13e83e302cd004e5aa84330026006406483550c2e04bc04482f48c2f002c009811d05d2022a305c0bd0bb1112e0c8818f0b110a161ee827f08960a12304c3a7083918061db8d4082ef0fac0bb45f78bee141a2c4c5891316297c0e38a4c8beb096c61145ef8506310a2eec27b175511e623c82508ba726ac1284523947a28b409a89b08a4332cc0bc450d82160e6c2af44f5817a2d52270c3db053211d625084748953342c1aa8101095a182224bc39b081511e6290840a88eb09fc627445585d2369a227c5c50aba09da21fc27d08a90f4e1198cec801b023c01d800c87972d340d0c25d02e903fe23c8b7b092e03fa073c135034100ce22781a1177600ca032cb5b01ce332a006c00d00c90e4e0068d9286cb00346794361801a24621acc00d19f50cde0068b9c8183003406042c7801a312a162c00d19cd02fe00680be858300346524273801a32820b1c00d02c503fe00680fe803b003400e423f86060d9424841b786b208fc0de41a1804a013403e407f9202249403f82c10342110c21f836083430684162827305820b1c0db88ff009e086c03f83370f1a177c2ee85e10ad62ea42a483cb072624ba1e5c04f00fe224427c836f095224a41c9c02503462e0c03e4337858a0b040d082c709de06da163c07f0396073449341b783420b041398925058a12fc03f82c7125a24ec233804f036d0b1e0d082c104e6249403f8463066e013c0dc82c70ade177465c8361898a24aa19bc2c511fd0b1e23181b7837215bc2ee827483430b1c1608273124a0b1425f807f1186234c46084670886072413a85df0ad606dc45e80c300fe230445d81a1098a2342163c925097e0cda0dbc1e700aa06da160c2c1122509ce1608913124a12fc19b8273058e0d8418e830f118d0d8627088ca84e709cc305831d07250cde1e983cb19810b1e286850b15410b1649284bf18062c6a161c46504e90b0626389248543109427a422d801a02a42f740f788b2354c291400d81ee003423a40f789d203dc277866a81ef03dc11682c3058e048c160420d84f20a8207bc2c501ee0d8419b820d0c750cde2e9800d866e02b400682c306a9174e27680f7058a083433c42c5801a0b0c1aa80ad058a345423a45638732334a162c2c3001a0d5405682c513b619cc1b08d030c8511d61b0864088570fc463043d584fa0952116c22d01ee1a22116c22d0ce636646b28cdc87a30f7c5d843cd9b320f520dac27d0369057e1f8815e878b0e8c64f42e7879a316a160c40107290ad64d781c7039a2bea145c3d114ad057e1d1840a81ef003415a401b96d61612006c00d078a03dc344400d8d1a0f14344800d07fa10aa006c475078a1a24006815f00360b9c42e415f82be003468b82f7078a0b045438a2b006217ec25c8ab8801b0f14344852d0019057e1e2868902be)) (q (ReplayFast.packedGroup 6 0xfdc15f82bb09da08541bb410b874e1a141cb83f7021608562dc860f04ed042e15f82bb02160de2105c4d50a11082614d81d704f617d2101c2bd057e15fa100c3b9076e13b41bb402d80d21732009c013005907e607481be801b076c0ea400b8016003207fc00b01fd06fe005822c8373002c1c9419380160d920c8c00b06c1063e0058358830b002c19b40c1801603020b1c00b058d041600582c4817f002c05f40e780160b02059c00b04e501f6005816280f7002c2cf401d80160072037c16f02e209741df818080d70e7c1c0406387d23122030c4f1000101661ff8bce809b0e8c5cf403f898e130c634402d8a8227a200cc9bf09562cfc18b89d28027143c2a08370801719a400580590322063c5338a570c76072455e84bd1561002e0098059009a06440c784bf098a131c60b802d018e189430b8a0d1416002c00c806100c601ac01f81e7068a29040ed865e80d7196c5b0866680c70a5c14c863680c318bc3138345007d006632e862b014a19ba005c00b003205c42e08191031e051c579402d898e112c02c40139abe0164026818f005a031c00984ad097e12f431c8a5703922ac202cc6470c8a192c14b827b00b201762c982ae80b3016420286470c8a075c325827b009a157402e80610c92088c61f84ad0caa0d541ab82e91ac61944168864d0c32195c1d083db0a3101866af805880bb016432586470c8a013425f865100ba19642c284a10c0615ec6358d5f0136004a02ec52d0cae14ac62d8655181e192202cc05d00b2164a02ec64b0c8a09ec5d5864680b30164263863502b6191c32281d70c9609ec14b8b490aba16341fc82970a5212bc66684cf08d218540c88185031e017469e821f0162079c05780cf1482297c22185bd0b1e14f40ce853a80b318d43258647052e191431d8cdf0b26157463b404d80b202f4056804d0c8a18d40fc805d9a8a337a02cc04d0c95015e144858509422f32028c2b5135e2b2c0e58ae2809b0314016c191031e00b2017c55d16920fe40178178809713bc000404989da0002022c1011a5900fe0c8818f149e298450881c903ce2aa425e8ab28063316c15b83d4805f314c666402d8b12131c145402b89da31341ce8c38804b2bd428b8af68047032c0298530801f014c04680b28003000454285a9155e003c1878a98801f29dc2d480250002008c19a8a85133a009c007804b005617842a4807a805716a4000802f150a003c2fc8aae8047003c0008a850b522abc220802b156e2a641a08023091e177c5bc82ca804716a4557846708c6008c532402b805612e455d402b80022a1400785a9155e118c54c85b30055003e0078ab7005a00c44ce402d805a29942d48aaf123e24840e68a77008a2952018c00f156e00b453280250b522abc0008a850062295453b8641064e2a3c54c80c713ea29d42d08ba917f60f4c02c8a3a8063003c01f402d8b522abc0e581c9133a08a452a400f804a000454285a9155e11040078a65039607244ce8a5514ee190419380c5151e2a6450983410922015c2d589f516f22f44018820b1451003e0128001150a16a4557800f14aa07344ce8641177a0c9c55d8a8f05be2a62007c001150a16a45578441001e175c55d8463092a01845d3899d007a27d401683470b4216942d38ba90bce128c2598048801f247c490800f000a29dc5d281a9084a109c0df81930455011622d8c73034e001c0028209180e10b40c9822b03790096012899d0b522abc0008a85008a2de429a4045804a26742d48aaf00022a142d58045039612245328c030091012e027804d14ca2ddc51d404985c62a3a017c5a9005e2aba022c5df0a8e000454285a9155e1104247846508c62a3c55d8001150a00944ce80270b522abc1a78a13059a2a62012c025151e000454280c713ea03145098057153100961af85a9155e009452a803714ee2e5455f8045151e018c045814d00d501160008a85004a29542d48aaf04522adc06389f5005a16845d4866c807f08a455b402b818e27d2012c5a9155e119c0008a85039200942ef85f8804b2de40008cc91509008e5de8aba800300045578023065e2672000c001004a323c55f40258056008c4ce832d00d5008e0118001007e2abc2298043004a0c8c5474025804a000401f8aaf06562a941848045038e299453b8c1b1716284c51d81390bd2012a022c001007e2abc1958aa50612014416e8025008a28ec110813905c101160228a65007e2abc5c58a76808b2a6401284710ac500fe54c8023007e29946018a8f08ca0734024403f839600ac0008c8f157e140c5528321184a2a3c54c805d14a900ae01f8a770056267403e80450fbd01ae2818aa480bb119c024c0250ac500ae0c380450002010c1678ad717e2051c5328a3b009201740318a13151e0aec0638a9913ea0c0c248808d00561ae42d581050b4501160008a77008a29540e681c9133a0b3c532404588c20b22000c00114ed00fe5c28a54800316a45578001005f11941368a8e80030004011cc2514a90006011803f14ca01144ce85a9155e110c0e6806b0bae2aec017800106422a3c54c805117c100be2d48aaf0046011403e899c800300fc5328023008a267403585d7157616a455781cd000227d416b8ab7092a110c514802f030e193c13a85df0ad6175410081a309962afc0fe8d5280d716a455781cd1452) (q (ReplayFast.packedGroup 6 0x1e5a175c40b04de17142568b4919fa02b40bd87ae85cf1b4435582a51ae208d6657826f015a08d215fc88f03560d7415f83db017a303c17380bd181e0afc1ed8cfd095a0bac1c3c3a304dd02ce14780b30a3d0b9e1e2886c857f02f41658c0f0d361b9c3608ca918ba155a0d5c1ab079a0afa0d5c2bf03561b4c1ed8390857f20e40d5c2bf079a363c0d542c798062bc20d5c1ab05460fc420685c5169205e40808387015a2e4c21c84ad03ce13a45938c0314b506ae0d587ae857f109c15f81ab058e0a5c1f9840d0b8a2d240bc81011ae602b420384011b2a0e4c1b484ad09d20daa163c6ad07b60fc420685d10b3a33c435342bf83560fc437986ab08020f6c1528b93081a0e1c25685c5015a33f41928675071d0ad643b85850ffd06ae15a83cd03550ad615a8d6b03560afc05e8c0f0dde0fc420685d10b3a366c1b2827d0dca049435241ab856a225416380bd181e20bc17581aa858f0ad444a8407017a303c29782a5172612b450c835517c6079c57842b5856a0b9c20180bd058e303c14d843107460f443a18d1b0e7d10c634a86cf07be06aa213c3db0e09108e349817d0d310ad605e8c0f08060b1c17383cd056a1a7c34c84ef07b60e4a15ac3df00620fc415a42e7817a303c20182c7084e0b9c05e8c0f08060b1c21383a307be103c2e285c70aba1564211842d993e21ba211cc5b0845109e37986c107b60fc420685c70ab232a4165869a85cf1d8c1ed82e6884736bc3ab43919b3a1aea15ac2b50d310b16092839082fb316c15b85dc82df09fc1624125880604940b780a9014e02fc073817e82df100c092816f02fa039c05f817682df0a3407a816e85cf1d5c1d183f105cd0dc627786e6835713bc21c4177969a09a41b883ca808306ac020803d02ed0f261da82cc838b2f8c0e284b706a908d62568cfc84670f242008c03046a08cc1ca441988522dba1fac2e918210f5601c8bc687a72f544c743c997c631f423e81bd18fe34321dec38518210ee61ee83db10910ede18f8313136d0e761ef876487270fc4242428b872e0ba435783f305320a2c2544391993a35321c6c38d07220bf42234391951a0c5c4c9438d94f62a041858990871700e40218150856b09f415a438787e6150a1bdc5f107290de621a81a084c7098c42b43779b1e327c417437385360bae15282ea86e30f0c04c43698be20da21b5cbdd05990da66d38395072e13a41f6436584f209521b0c5d10b3a08c21afc22105170a2c11143338f5e1abc15c82ef87b61ee207dc2ef0665034e008800501f5005600a80d318410d6613d8b9e83ff0e8c1e8419f8aee09e414b81d703fe35520cec19d033e0c8a1a3c3db11590cde08882198432000a197cc6307a90cb62778872865713bc3ea425389f2094c000432789b22192191c2d905c90c86277880284a713bc3c1404b809621f203dc2530dd5008e03d8022801f01ec007406580f601920d9c07b0365000e03d800285ef01ec29842e580f616f2171c07b08450b8603d853285b301ec29e42cf85320a5c3cf40138026143a164cc270a6e176a15fc27f07ba366a15ec3f10536013215dc4d916bd002e641800b16e10ae66cc8cdc856b0a5c5cc421f854e056c5a4855d043e1632145c611015a159465d420584fe30f415b8254812f06640e884fd040a34bc04b425389f2012a114c1bf1aad080e1cb82cc80f719c4145807b057e0af46518595036903de27f851280f70a2c03d8630811f30944d0407b84a60b3c12982d9056a094c03d868b01ee0b2415c82bb19062dc465380e904063254047801d00d229ea101c3f1072e18fc0ad82a70452080c080860d0ac2333463c8cbb09d212b405682cd8792338a07bc25300f61a2c14883eb072e0ae415d8b71190a0ba4166863f08620da407b8a7a859b0fc40ad82a70452080c080860d1a020e42164c2cd089a0b240bb42df837e2dc216cc3990d090b5e078811718ea06fc090808302a101be0378c9501de03a405f407b87e20f74288807b057e0af4338852f1b0e248c64442cf8746187a111c5270a5213a4256822280df04746498c9500de099c12e80b902e635a40df42cd80862fdc62a81a084a719c414583f1056a094a165c403058d0b2622c81a0858f0fac05e817f0796329c05380e6858b31042c2412586d604940768be48583045408f81be856b01ec15a868682fb02fc0be4257992e049c05a801c824f02e40934253857e0af420582570b8a094c2c04257857e0af45cf825708d90ad61ed867e851701ec34342278362089a13ac3b3083909ce1c3800080f701ec33842718a5a31ba03dc07b0cfd09b626c83e116bd018610d8060845b0b54169800514dd01ee11682b900f614b4543407b87ce01ec1698cc308ba14b428d422d8d160a6c13f82b10b2a17fc2c28662842b164c6a8407b80f602f410a83a705d2170a10ac671053613d4080868507ea31342dd821480c313e4030407b80f618fa115c3ff07d2106a10ac2bf057613b41bd407b80f60f9c10a422982b60afc15e83bd0ace05e2111c2e90716276a085c3e9083101ee338810b083a1a2c111810b17460f0c1e083fd0d0a0ba44ed8bd70b860e3425d84b7096a347419c807b00720b6c21484f7046e16fa111c10b17460f6414c827f02b60afc15e83f70b020172110c2e9095108565d1810b872e0e9c1d6810b0c46) (ReplayFast.packedGroup 6 0x1b6c385829719e22d842c986a51abe13d42ae8bc30dde14ac27782730e2903d603080f50e161bcc36186d304de1ab4296827b03ae056c1fc8cf10b262d242ae821f0b1a34f465d852b0a52033c05680b1095a079c1aa8111058e154c2da836281eb07b40b186fb0d961b6c35a86e5053209ec1fc82b316c2164c352855d07d20a34295852919ca30bc38a84ad01ea03b40538c910039058e1f3852d04e20a0c14f8209051e2dec24d81630d821a6c14381d70349058e1478b7b0a3e136c26e82a309720ae413e83f90ba63584056816305990ae6349827b07f2174c6b080ad02c61a8214fc6dd0d7a0dfc34b41ed8e2209c414181ed053d0a0e35586a70d1e2b1435441ed8a5a07b4104c6d10d760dfc34a41ed854607b410486c10c360ae2104c28303ae2d8415e81990d6d07b60fe824f02b61a6c3498691041217740cc81ed0b262b4461a825d0a390a7e0ad82c3058a0a7c3628b610de90b3637b8b610d8d0b1637382990dce2d8435f42c38d361a4c34a82b50d310af60528d2319510ad60f7820880c30184384423598a23542030c6c90df21b6414b82b50db21be411a8297057a1bb45b086a300c20b2c38942bd802a2b1435142358d6608d436442b987c60a5c21d8d510c6610fc2c980a1013e2d242ae8200856b1c5c145c3e108e908d636c86f919e2164c2ae82030a561c4a0c7c35706aa0cfc176818e843b0f8c6c842019a7a32ec66680cb016213bc19b41ff89de0cba0afcb1d166e0c544e640979606280c1a18b0a80cb032c032402b801600940af809703fe0d1c1cd840719320ec46c7842b0536183c308802b0b7216442438201188e0b7418183311141081624384c1040907fe6b5809783fe025c10e40158a16005210ec1ff004a002c15e827b102907fe012888e82bf36140af8025001607fc04b877083ff07fc0afcd85004a08740af85c50aba14ac41b421d8016009445641b9817a13d460b835519de3394036818e82bf0fbc24b4025804a0f6c04b8025001606e41ed815f07b633c419081c107d906e6012800b07b6057c1ed8cf11abe1e4c0e081aa82bf166c2c8815e812f0e6c27683ec804b101c005821d074600941ed80971a0e0fc420585c70bfe17142ae8c3f0372005414541b989f208d200acb71014e320c14883eb02ba0aa409381bf0372005425383788517357c15a4097993e357c439402587b6002c1f883a30816172c2ba85c70bfe160c2bb85c50aba0874203828b0f6220ec64f82a71ade333463c8873015a12b40f38c1706aa20242c2889d0522117c3ec8c0309aa025c01788591a3e0ec4012428b851614ac3cb404989f20122145c2a70a1908761ed800b05160e8c10e428b87b6002c1f883a3081617142e3855d0ab20a2c2958838851732a44044235993e0124439421d8ece1d0407bc4ed0439017613f829b0702361c02e85950aba17fc07b8d9e8447080c2c9420b84f609f439a420584160682101c55d199a13a463c84ad169234f40808cbb015a0dac022417984f61c6207fc2e9054605ec0bc80ad02020d541fa80ff06f5069665480a50ab502561528d5c80d71844111404d922a080a022c55d1692100404a8d3d199a0f3c0224031854a1aa2005c1a5001600c4026806b074635ac15c406b8e1601ac37e41a5809a35ac10281a5009a101c29782c4845309ec13f8818834b00c4005804d046a08a40d287748453002c0ff8234844b0024114406186de01820f1c1cd058504ae14e81e2810f0a64290404d801600c4043812b080e08d413783b5009a0fcc200881304f633c46708d030b2612b40568325071d04ae0058031010e0b2c11283a30536101c1da8d8503fe1d0c1c3821d193e12b42748759017a04ac16642258dfa0e7c16583d10d3d021e0058031046a021c137804d07e608942c98cf11025013617783f1009a09ec3c7426f852e0a643cd408780160b2c6c28086846b1c14018c03100160e8c1ed82b883570fcc23c403183560d7437f83db0062081600582050d5e0ae2102c29b051608d2018c3db03560d74005803107e202f40438c0f0e060814374408785d20a6c20080bd19fa0d4c1b484ad067e039c1378087072e12f419c403183560d740058377017a0b2c607869d00621ba21bbc00b07e20a6c05e8cfd095a14a4674861285d709fc13e877485cf0f7c31e42bf898a29ca005c00b057e0b9c17588370f5a1bcc44383a1054622542038caf0abe02b40808387043a12b427483c885d70b9c17581aa84070fcc30685610b8e333463c8d3d1976102c27484ad020202b410142e7857e002c17386f3110e0e8444a80bd181e10b2173c1ab057e002c44a835d017a303c43683c50de10afe0058895057e0b9a112c2a704490afe05e8d71001622546078cfd095a105c1bb400b857e0e4c41b86f30f5a002c44383a11b1e0a94203821d04de32bc1ca855e86f710041bd400b87220afc1c986f30746363c005439187260afc37987ad0ec60f7c1c84395895a02b408084e906d60d52005c00b054e08d2005c2e908021e5c152821d070e13a42568cfd13b60f3c0058394872706ac15f82eb86ba0f6c1754391854e0e8c11a422585d210045a4855d02f605e4056810119fa17c4256822507290bae20382e70f5620d437882a307460e1c6698caf0abe12b427480ad02020f22173c3f105ce0e8c17582a5054e))))) (q (q (q (ReplayFast.packedGroup 6 0x86c1278133009e066452489a703a206bc010830506222b6c0408ad2809f209413688168043066457289a715ce2b2c082804f08d616c42db856f0a9606ec03c80211a4d006600c8015023630c429784e31ab22d0457481cd13b90146405819900ad00660338051035a2f4400c40579016015c4494019802a14bc00c40cb81f6032a00cc019099205ac0604051802a14bc0284105802a06645248367068a04120b5c2010669019e00a84b9047a05ac6018c0700ce0d520b5c01518e21314028413984be14e2093c009000a04c2028c05102371fbc3e587db0fca05bc3e74109821207240e689ac82132be40e389d8820b0a040cc84a1113e214c2ee854f1a4d03ee07d83b702bd03ee1868319063626ea07ac0c5038503665118a1d0272261a067c9cd12220c1c4e040cb840e272a060c8ab1022210c451816f1119015e41e889f03ae015a05fc86b0ff6218c416816f10b502d60db823a814b2e840c0406181060eac07d4043992a045c05f402f81820f041df818102fe099c05c80bf03220362013c0850181005640e8899004e04cc0528015005e010c14d827b056216542ac816b0ef1010e1658d110195009e0178027051e0164030804310fe09ec0508d631165010e0fb8c970236049c12380b501d6028a00ac02f014a005413d829b0562164c2ae804309de149406784ad004e02f46718355182e0cf417884c50325029601780150149033e14d827b0562164c2ca855d0ab231344598ca90ef9029614d8c81193a34245b088b2802b009c00a8125014900be0178898814734ec0a7402f805e028c02c827b019d01be24f806e819f1e8467c819b0319028e2ee85930b2a1564051816b0e42080c68440a380b2009c06781a109ba136c05183eb020a324402d40a38bba164c5a480a319b222d2067c5dd0b2a15dc0eb80ce81a7318c0da402f8266034a013c027026600ba069c061115d00be45780611131009e013802f01a6202c364873b100a0a543fd8d5109de164c30085ee81a7219c069889881db0a0407a85dc81a700bc013824b0e1e03e45d788f511060ad442640438ebe2d8443f402f903a009c017804310b61b8c42a87a704f634e2021c027005e010c3df81091105010e37c86ed046a1aca017c2cb0149009e013802f0ed2202c42d87db0df2093c076402f804e202c42d87db033220f40eb828108be320c5b884d501b6026c2bc4027804e33fc0cf8027049e0a6c02c8cff055a164c021802f0f29010e67f82ad0b26010c017ca79098e29c40178a6c80871e2c39080ed0f4d00be681802f047e07b2013c24f08be320c5b88043018e29a4536898f004e0c442fd82bf14f1010e021845d1796139464d80d309a2356a0cfc29b0562164c2ae8c4d193a22d20cdc22310a105ae65488ae81db038c0cc80ed143d04ae14d8d4b19bd03b661b8a4281972db41658c8309f2083c589404185220fac6368040814b13e46888000814709ec6b087c280df028c1914061909a016403080a500de032c402827d09de35845d585930aba33340cd87948197016403080a5158a01be12d80cb00de09ec2778d610bba1df42c9855d199a358c390406f990a09ec2778d610bba21a42c9806f0aba33343d340cb8ebe321442a40a580c2029440281ef04f204ac10a40a580c2016406583e3014a03b2065c279087617742c985950aba032c1dd88851ac61ea2065c15b18f2333404a84ad1a221d7c1f5829102e62dc464881f880c301640658ac502d61994030416b96a21e52076c0ed04fa05642ac819f02d5032e02c80cb04e2079412a83eb190a0a44653817304ae1e9a138c73b0f2a0fac1488ca702e6095e074825683cb079412acb510e4107960eb8279052e0fac1488ca702e62dc4074809b04ae1e2c0cc825503b9032e02c80cb03ca096e39d8c850ff5079602c877907d63214148817316e207940fc42558aee308a0f2c3f904f60a5c1578d610b2621a42ae81e4819709e4065873b07f20fac148817316e207e414b8bab0b2635842ae81e51041032e0658778841329241a28ace81970fac148817316e207e406582970bba164c2ae83f903cb14a42568c9081972dc404d81d704f217742ca857703ba0664065419b9ac62082065cd610fd9028614d8d048047026c645400384fa0fe414d82b30b0e164c2ca8599043a10cc5a4855d0aea027c0508d3d02f631e466680cb00a6008c25884af03ca079c16c80030a8a096c10f84cf05ca14ec0cd81d1039e122c03c4201869e03220f6cc0314d50786041801c81d703ac079801c834b0eac69a418d995a0ac414b87a082eb062c0c6858c80630a9c018416385d2107c310401b80363132073c22b07d20ffc66a84f5017a357c12e83cb02e602a405380d101ce34ac25f8354822304ac2c940ed8b2a1772067cb710936026c69f406187c60a6c31980a1013e06d421f859316921574295820080b70a3467280ed037e05d202cc70500c2016406783e100b61b4435d827f09420a6c28a85fd0c0e15742ce8c4d04aa1b5c64e86ce80b7016c36240f58776164a02dc16f054a161402d85fd0d3615745e18c4d0dee327427a837104e5033e1f080cf0da21aec14d8474819f1b1414484a103ae05bc30e86ab02b60a8c2c285fd0c062d242ae821f0b1a15ec69e8cbb189a078406780b1015e028c19b405980c203d402c86fb0d96) (ReplayFast.packedGroup 6 0x14c001839d001e0fcc04a8765100e223c06a85570ab22d242ae85c7081a0d7444482211a7a33341ba8896812b000c00783f3073a102c2e3855901b61d92007c0270f5d000e029813300de056c04a800f0cc21fc43e480031025029e00b87f8801f025414c80a70212003c05440af850a22c2054cb611089003e007827d07be0a641f9815b19e2161c2c9849902d22d242ae817501ca037c04e841102f6149c1ba80b104322fd2007c15b056a09f41b2800f0b25029e04a8299002e2d8443040959b0a02543b780a907321ddc05383f3081a0d74110876c814f0a641b0406f80de009c3c8862d0f7101be013871c80a7009c1cb8d85014e014c3d783f30816171c2ac80da80a7029c6c28397004e005c3b1874d0e6618a438d828102b60fcc20585c70aee1d040eb82a30abe32bc02980af082e355425884af03e607c40ce81df00de077206dc80701ab32a444740a79b0a0e5c05383f30532102c2e8859d04620e5c1738094815309e427340a7872e009c0544095802e1d42028c0fd02c20352013c0811abe02546b18159004e0144440881b10960ad444b405182b20144053880110622b1443d40a7987e0adc1b24095804e357c3ad80951ac61dda04acc3f0c2616741b2876480a3357c41c88711412201c04a88708063049c0238b810155005e0fe8027002e0fbc01880510f760dbc3de80db08150146018802f00a23064575403183fa009c01880a7005e321438e4031814e07f400b8031005e3214028839d0e6e33c46d5859281b717142ae852b0061029e1ef81fd002e029c018405183fa005c01882a300a1013e5a4815b02f605d402740c18732206a054c1190151003e1ef8299001e062c10f40a987e20a6c08d407b88a2124a017c1fd005d0126024807a80e330946c44057860a2cd2024c36f009100be0548017005600bc213805680d70f6c028404d873e203a012c08503c1005e00b80a9004e0134035802500e203041ed80db00ba208a06dc16f116d030640d8c8507e60a5c1ed827b158a03045cf407187b601c402e87c480e30a5c1ed8c850e3e09f43de835a804b009435883db0d8e09ec4d484e680d7005c44b404d915a005e06d804d0152002c0358071002e002c07b82a307e6048408e810c802f03dc14783f30242022400b80ff075e05ae13e827b0e6d04861cf8ac7158a203a07bc3db035501c6005811702f101ae06d804d015201c403583f301520a8c07b839706be03c207bcaeb05d6139a035cd85041601ac27380f1873e2282035c28f05460fcc00583ab0112005c07f856500d501c600582a307e605ac1148d6b05ae0e5c5cf404d8152036c0388d8f111e1d94026880680e3363c00580f10546045c5ab82d718ea0f041cb81bf195e020c09080ad029e08cc03840db804e02a406d817701ee1eec02e417996ae31d40df80bb05e630420bbc7c101ef03dc0b5cc850015059e0eb81e8823b1cf41518cb282372e7c173817882330f7c38e411380561bda086c17b082202b408081a482130f7c57f4105816e0d4a07bc7910e3a2b143dc40db804e1eba054c03110510196227822e806300c41ee805d1071013e029806502cd00c60188027009e1e7442780a901b620e2007c3f3169210440bd82ab087e043400740db9b1a0e7c4208397190a02243a281ff1062091c091815301b610fa027c0270f3a013c41f829907e60ee41ac87f4809f20e4027803081530e64425404f87e6321414c82e70e89003e014800e8063009c01580310016363402886d6804f013c0138838809f013c0138856809f009c054804e817f0e6444540a98152358c27a810101660a941f885270c1e162c43882270fad02ce276832c809f009c017c02b0de9009e0178027104e0f6c0598d63009d02ce033882a809f009c017802b0d99009e01780b3004e0f7c02740b3805e002c01586e10a56184c2ce85dd0d79029e1cc80f6810302f42028cd509ea09740898119037e08940bb8184804f009c6b18b5109ea044c08c82df0ea61d2c397827b0141009e6b18b5109ea044c08c8027037e1fdc3a980a10e95013e13e8297004e026c6d6402799aa09a427a8cd718ae009a017c081009e029c0178744814f00ac36a404f809e02a46b18252809f002c01580a7009e1b5a053c6d50736212a040c0810152029c0178d63016602fa060c3990eed02fe39c87310a5613b4307858b09ea04041138722816709ec0be8d610eb9029e05384f9000213bc276887d158a0c82054c2a903ee091c24040a780860e5c1e840818056029c005808109ea357c21183eb0372320c25a84b71772005c05940a7814e002c1cc81c1158a1c1a053c3f1052e0b9a040c4070a5e002c1d889a91abe0934586407984f6349a017cb5718ea02a4053802e8087010c0798043023a02140a8404f809e336a033c22f009f013c2e24057852e01461178d490b89013e2ae842a804304244d28ae103962b2200cc0150236006461984c70042005405f8ad100a2066414d804e8033005408d8019018e294c0108015017e014402b8ad113f2131410488ae80af0a6c00a8199009d008600a80bf0236014414d804f0042005405f811b00a20a6c3fe82af0b3215d45298073033229240ea852f049e02240a680c106322b7a010c0150032121c26384c3097a30cc05f811b00a20a6c3fe82af0b2a16642bb85750492)) (q (ReplayFast.packedGroup 6 0x1f468c80f680fb031c03e40fd829a0194044824919da000c039829b01f6031c63a873d01fa06c415785990aea074c0e78487032e28340658a5c809f0c5c02741698626013a0b3c3a5009d0566188804e82a70c3c027407580ea013a094c30b009d0496182804e82270c0c027411185fe013a083c2fd009d040e17c804e81e30c7402740cb8632013a05fc48d009d015602a80ca813b02fc04e40e7979e000a072cbe9000500d61f485db006a1702070c30d009d036e0ab83d300b1022e00480110115034e24184770101009e013833b009d029e1a28adc811b31ec001407780ee013a02bc33900ae013a043c13713f60d044fe4081866a0e34027405d87ee0172031c08101cd013e44480a7009e018c296827500c6021c053406391520a6c450828b101d013e046804f014e0fec62483a900c60f041c7876d0b2617ca046c04f1ac61eda043c3fb179d013e64088a4805309fc14d82b10b26157463c83f9169233ac04385950bfe15645ad83e5196a2d4c5b38ccb088a135c01480d3009e041c081808d09d6125419140cf8a5a0bea05cc403017204a200cc2470031015e067816700ae05a44e140d58f0e1f9c3e98729086e1faa066c4290541032e2358c008183107c05ec4c710b9027600c809d00920a6c09280c102262d84065409d824a012405e8c0f053607f46b180db02b204440a9805900061cf407285930b2a15742c685590bfe11bc06a818916b6332c65a8b53019a038422284cd013a03c40fa849d05c502760c48195095e0b840d985e5013a027c2524111809202f4607815904b2075c08880f082b3000c02641538092358c05e8c0f000603942c9857d053607ac2568c91038a054a06dc00302b2035606d80d481cb33c407241538a5e09345764111884209fc08840398a6e0b5401c815282e32c3c583834513fd05a60b3830313a9059e067805706320c044e24057863a0c6c02b40cf819e244418f8309165d05861e083c682bf28e44cd8135144d056e51b8135144904ee276832a826f2c045848343140104ae1268210824322b4279887a81b303640908135027628d2090c997026e262208ec0b30001046e04a826282330f0c5ef4115884a10ba086cc8700b1037e04180850286052406380c500f902fe05f841c80870ea402140db821a037c060816f01b5039607280e3084203c200ac06b03620422001c0030029016600180588227000c3f9410d80061e02084c00310e9040600188ae81ff000c3df40fd8006220a07dc003109903de00187b281e3000c40240e580062092071c0031015037e001873a81b7000c3b440d580061dca065c003108d0306001874680d7000c41e4041808201aa05fc3fb09ea02f41de841a81630fa467240a78006229a04ac0a7012a0a6c057c77701532d8445640a78256025200cc003003102563fc806f053610ec39c8b67104501be0018c65002901ae5518aad0a020002013c0cb004e01ac0af8311164501ae18e8a4680cf1fac26c87d280cb000c3f440618006207202ec4ed054e1412026c003117101260018898808b0a64033404196ca000201fc4ed1b0500ce5e88c3702e100be64d8bd8802f1bd442b80e30ec9002e08a81fa8007000c01f8017054e00cc001802f0016005c02086df08761c1a020c0030016005c38683db00ca00fa019c6f300d600ca01fc0030666000c00580171abe0122019c00b022500ae14e8166804f0e5c07d4017826600aa007c127029d000e0078807004e0e5c001800f002e35fc6b6805d01120184271826311362b042508ab50982353a013c00f004e005c6c7805d007e138c1318aa300660eac02283f3008101163da804d0f5500ce01f800f00ba363c01380330083102c2e385ff0b0a226a01fc00f1b1e000c0138017008200fc03087af07e6102c2e4853f10ae22243eb848d0332295c1028a4c807f000c6418b7103f2020c64c805d001e009c01f804511110176007888e809b0d7430283f30f5d00fe176803f0669011601983db017e0d7420485c50aba1ebc13b889680670fbc1f987b0801f00cc0078045014e0a1440f4045800600cc14c83f3001e204c1ed804504f20174030804d173d017613c829907e603045cf4045801e029a019c095001f00cc02e8045001e13841f9827b00de0fcc1ed827b09ce13ec2e9839706ba02b469a88a880df0404043400f808a00cc1ed8027001d0116001803300ba005c6418b7103f201bc14c8061015208c417980450b2502a61ed827b10be0e7c273406f80060174019802700c21edc1cf835d081e17442ce85dd0f3901866418b7103f232640304033802e009c01987b9015e2182019c00319062dc40fc8083193201bc1f980170082017413d813300c203c443080a90296021c525899714fe06640198311041902a607888a1041a263c1888a6880df009c3dc4067852e1e8a02ec02704f6005c203805d00ce01bc29784e315820c9c45b406f868e000c64c84e7072e01bc1cf88a480df2dc464181f9010600fc19d4067802e01bc013806700b901be1ed843b10c1019e13d839909cd01761f882ef0f7a102c2e8859d00ce35443d2400f80ba1f02001c0a900de000c056800f07e602c406d400f80de003a058c557169205ec151883881531d94037c00300de0fcc056829902f62d242c98cf10462029a04ac0270f21014e08a801c8007) (ReplayFast.packedGroup 6 0x54041814316e6003c083824301f9003e5c480190481002e0008059001e020c00581430292028a005c083018e03140018161023200ac01280eb001500ae12381f7013209a41308d3b027a333a007c0590002000c086803f001e300c0158002801f091c0018155023e036c075811900ca091c0aa80db01e6048c0078043184a0b6c6478213019a2e1a021c003083a131c19d403f80b2000412381f7000604341d683a909be00fc021808100c600dc29682f508fe0122021c3ad048e07dc021804708e601260428114808f091c0fb807b0926097469b813f047500fe2e780d30102301c60d8046801f173c001803705ea0ff4007847f016e014c120403780d2011a00ec0030b9a0ff400e4009827e0b042ed400782a6013c4e740018006016400383a90012000427c811c8003000c1d483ad072e13e414d8049006e000402540378e6e1cac01f8036800300045b08320809305ac6b04043898e130c5be40418ef62d8440f4031802e0182004c003001204341244007800e00c400181190c1212fc4ed403180120164001841d002a131c01382d308321174020402d89421f1a003c00900b200c400b8003002a107400382d5005900c6004800300b2022420e802d00620224612845300ae2f8c02f4031802e000c044841d000e0b6c016c4c7004d001e0038005024e05440758248803b001405d800e80372f2400140098006016400d800918ca0314001807d018a000c00e83fd18220d5425f841a803b000c06381490bb6020c044824305ea10946bb8b4f042e025408d80b31621003e06480f7021d002600b80590006006c02183ad001e00b4024808100c612fc26284150a5a01fc27c8009003a053c11c8555025a10946bb80d7006206a4646834d00a1007602c801b0006010c1d6802d002e003c0408063082a14b403f800909f2131425f8413009200740648357067e02ac086803309c601464d0806702762d0c55b8afd00aa286a00ec069016e0d2c075801d01d20142004c4f9002e0024002812706da0bd40a78d77007603bc07980c9012a046c1a680b312f5003e16a8537001d018e0018c6f011a217407b84c9182e08f45cd402d8006016402183ad0036131c25e8063005a038a031c003097a0302026c04d163204944de404d82b20412021c01b0006016400b815501b60344098806d0057107426380568037016400183a9083a12fc263801b01b6009c0b185368037000c1d4811907f6330200bc0030036327400b80590086325412480c501fd005e015800307fe039c048801b017232740de83730266093400b82ad14b229b42ca85590bfe01345b0821d1a1e207a026c84510f606c43f14017911e000c00d8c9d026609341ff80e700560594026801700c601ac038c087098a025a035cc2500d5005e00b80f904c628ba035c071042e084c052404d8006006c64e8133049a0ffc07384e308ae0134031808709be323c08440638006006c64e824d005605941ff80c3176e060c5a682671a862632026c00307fe039c00d8457193a093406383d5010d006e6af800307fe039c1b9804d1136223c44b801b100d01361b9804d0055017e27c80010b1204ea026c4f9000204845b084ed103500ae001802b00c61cda01bc0bf0bee337a015c00300c6357c015829b00060ffc07380370e921d0c1f0805e806f00ac00183ff01ce00dc396816f0e4d00de01585dd0b2a17fc01b85850edd00de01580030bba165c29f827b07fe039c0538761014213bc076877f0eaa01340218058805700ac26284c700060ffc05387630e4a01ac05f8aa88057000c115876500060ffc01b80c3169a099c0c18bb7083a08ac04e8059028a04fc698802a813b000c1ff803701862d341548bb7045604cc04e8cef025e02aa01bc03719ad017e3a484750e8500de001841d07fe106c11580a7018a031c5b980df176e060c5a68bdb00be099c14982a9006e04ac3b2824d012e0f645bf82bb0e9d029e00180630006029c1d3876504f635843bb40a78006107425f860a810f04dc053808681b32ce45988239147d02b607089d6810b09745c34039815a000c01c8059083a131c04282d30a6e2dcc26f845d01b208dc0204085815a000c20e84c7010902b60018415015a2a6c08b8153018a2ac425e80e2822f2a6c0ac899e815b000c20a8a87153607645b98ab101e2267a01cc0030752091c08b812300720554012841d016e176425d8085815a0212083c10702822a040818a8c8283054c0898a7a816b2f5c11b84548147091c0fb80a304ba02d2026c1670099041e5448a7d020e2a52084c3a707a504164e4810313a1040605f899881ff0ea45ba4055892a015423581e70bd903f62e7824081f701843b7867d005102165408085153903de23d834f05ea011e02380c881c7305c42e40e1939a0d144c240618f221ebc3dc829b01fe0ff4073828b0f81013605f85068093300c61d8ced0101000e0308003009a012407d816f020100c60a78157010200c406b812d069a0322035c4a101ce1daa015c3a90129005600a8141029a051c20e8161005601aa056c0ad02a605a454940ad94fe032c53e408581c22a52035c025016e01aa03ec41d00d712fc2ec406587fa0412015cd7d03f6092200cc0cd1839005600c8083010a02240328141028e01cc07e810901c601ac00a80bf03a615cc2be802b015a))) (q (q (ReplayFast.packedGroup 5 0x2aa200ac003000204cc00c824d074e093c01c8015098e319a00ac00300020e9c3f180770201001600183a703b22dcc5c282d505a600142128015180e16243f1401580060e9c1698cc3003200745c2853703fa0b24212843d05aa007c6138b7303b2000401080151492009403b8075026a068c2b4856b0bbe00ac0f18a07004e2cea015c39701b2009c4f083851409009e0c381db0e6e027c06e82f6804b2dcc4ca401580060e9c000801501e2044c012838512fe0d140af402593060d144e3401580060e9c00080150159008600183a7144228940788986803b0004099824e8033000c1d38001003207645b9853705aa0b4c6618c27000a10940108171004a26c42918129003900960788981068a26d2010cc07011e1f8a00cc003074e008400c80c714da29a44f38153020629c4535881309860ca445f401980060e9c00c402180060e9c0108019931e00645364021818e01c200ec385160900660ac8a68802b2a540ad8125070a2a32005c08105e6002a008c0010266000c063808b0069003e126824f0072319a005c3e900b5002600183fd016217ac061818e800f005c0308d2900030164000800b000e002400d800301ca003c062802700ae06b4601801109c6025408d80210fad00460b0812302aa0e2c05a82d4801f01f400140098006131c20e4007800601641d483ad001600040038019001208b4008400980b2000400580070032000c1d48009023e003c1d6801500c6020200ac00307520eb401785cd002a130c60f811a8033000c1d48009012a051408f800f075a131c00c80810b9e36943eb8425034e268200cc00f00060ea400e811b00310076001841301cd006600183ad05a611742128c25098e0ea404a80311136301c15380210e4a1f445b187d8800f0164000800b001e000c1d483ad072e001c00c8413098e020461282d505920b4c0028095084a117407380310236301c010805d0fb1006602c80010016001c0084015809a2ccc4e88111163d004600182d1001e0ea400b83fd18de2efc046835109c6046c61584bd0102309401080d4800f000c00a83e9017a000c00a806f09c60fa4019815d075a0ea411685cf001e00640a585db02e6030c132813908fe0bd41fe8c6f0022134c1eb8349098a001c2c48066800f008400340198006005403784e307d200cc1d683a9045a173c007814f04822684074847f0712019c26982f507fa31bc617806900fe05b41a484c5000f001c4ec8b3d02b22c92003c00700322cac5778055142d00660a9804f13a1001e0038b28802b000c1d683a90b9e003c04a8037003a0bd42128c9b034e1f5c0108c650235003e00183a9075a) (ReplayFast.packedGroup 3 0x3ea006c89b100e1284447400b8006001420e84c5097e131c54f8a971552058c0654005800a006400183a7000204cc262800e800b001400c800307f600040998011001a0fa420d84c70016093a006c019001a00040998003049e14b45be400d801a001400c80110026026c00183a707f60004099824d049e00e40fb841b098e01fc040801504a216542ac85ff043a1cdc2c2877a802b0e141c180011136300c122826b06fa024c055803b007a057c2c4802c8023003400280c70025003600c8003074e0fec0008133002e09341278039002a01cc06380110836223c263826f102605ac15687e30b3202fc2ba89ef001a)) (q (ReplayFast.packedGroup 2 0x8c03c400d800a001c3bb800d002e001400382cf0152206a006c007000a225a005c005000e005c40d889700c20a6400d80ae800b002c002800307f6042c0678017001a003c008804500810046005800500060fec085801709421cdc03086610051003e0028003019e002c00688b1002e001400183fb0216) (q (ReplayFast.packedGroup 1 0x14005800d000609442c9855d02660ecc63c84ad0011000e14c8003001a0fa400280071036219411885930b2a2d242bb87e70066212c0cc8cbb01ea) (ReplayFast.packedGroup 0 0x7000a225c00b80610002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17016 : (runProg 6 (evenMask 217) (s17016,get4 s17016 0) p17016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h28 h42 h60 h63 h64 h72 h80 h88 h102 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s17016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5447 u42 42) u86 86) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1327,(R Z6987 u28 28),Z1327,Z1327⟩,(R u109 (R u103 Z2419 103) 109),Z3875⟩,⟨⟨(R Z167 u8 8),(R (R Z5687 u42 42) u106 106),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u29 Z1505 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2616 113),(R (R (R Z4596 u42 42) u102 102) u106 106)⟩,⟨⟨Z512,(R (R (R Z6308 u16 16) u28 28) u80 80),Z512,Z512⟩,⟨Z1823,(R Z7692 u28 28),Z1823,Z1823⟩,(R u60 Z3060 60),Z5015⟩,⟨⟨(R Z773 u80 80),(R Z6720 u28 28),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2220,Z3561,Z5185⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5494 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1380,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1380,Z1380⟩,(R u49 Z2490 49),(R (R Z4096 u42 42) u106 106)⟩,⟨⟨Z265,(R (R (R Z5754 u42 42) u102 102) u106 106),Z265,Z265⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7470 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2754,Z4915⟩,⟨⟨Z547,(R (R Z6344 u16 16) u80 80),Z547,Z547⟩,⟨Z1846,(R (R Z7747 u64 64) u104 104),Z1846,Z1846⟩,Z3208,Z5068⟩,⟨⟨Z906,(R Z6795 u28 28),Z906,Z906⟩,Z2260,Z3632,(R Z5230 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5544 u42 42) u87 87) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1410,(R (R Z7398 u16 16) u80 80),Z1410,Z1410⟩,(R u49 Z2525 49),(R (R Z4228 u42 42) u106 106)⟩,⟨⟨(R u103 Z344 103),Z5976,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2877 120),(R (R Z4955 u86 86) u96 96)⟩,⟨⟨Z599,(R Z6448 u64 64),Z599,Z599⟩,⟨Z1936,(R Z7841 u64 64),Z1936,Z1936⟩,Z3337,(R (R Z5104 u87 87) u96 96)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z6848 u104 104),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u109 Z2314 109),Z3741,(R (R Z5296 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5618 u42 42) u102 102) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1486 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2558 113),(R (R (R Z4341 u42 42) u86 86) u106 106)⟩,⟨⟨Z470,(R (R Z6044 u16 16) u80 80),Z470,Z470⟩,⟨(R Z1787 u39 39),Z7554,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2994 u124 124),Z4985⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6604 u104 104),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R (R Z2053 u8 8) u39 39) u56 56),Z3462,Z5136⟩,⟨⟨(R Z1119 u24 24),(R Z6924 u104 104),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2337 45),Z3799,(R Z5376 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5458 u86 86) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1344,(R (R Z7053 u16 16) u80 80),Z1344,Z1344⟩,(R Z2456 u64 64),Z3880⟩,⟨⟨(R u72 Z185 72),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 Z1509 29),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u60 Z2637 60),(R (R Z4656 u42 42) u106 106)⟩,⟨⟨Z518,(R (R Z6316 u16 16) u80 80),Z518,Z518⟩,⟨Z1827,(R (R Z7707 u28 28) u104 104),Z1827,Z1827⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z5024 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2235,Z3574,(R Z5202 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5514 u42 42) u87 87) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1385 u28 28),(R (R Z7200 u16 16) u80 80),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2508 113),(R Z4145 u96 96)⟩,⟨⟨(R u72 Z284 72),(R (R Z5772 u42 42) u106 106),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1591 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 Z2771 120),(R Z4923 u87 87)⟩,⟨⟨Z556,Z6368,Z556,Z556⟩,⟨Z1854,Z7760,Z1854,Z1854⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z5081 u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z6807 u28 28),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,Z2275,Z3642,Z5253⟩⟩,⟨⟨⟨Z88,(R (R Z5557 u87 87) u102 102),Z88,Z88⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,(R u49 Z2529 49),(R Z4266 u84 84)⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5996,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1712,Z7498,Z1712,Z1712⟩,(R u120 (R Z2887 u104 104) 120),(R Z4961 u86 86)⟩,⟨⟨Z606,Z6536,Z606,Z606⟩,(R u103 Z2015 103),Z3357,(R Z5113 u87 87)⟩,⟨⟨Z993,Z6853,Z993,Z993⟩,(R u109 Z2319 109),Z3760,(R (R (R (R Z5320 u42 42) u84 84) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5638,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1490 93),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2586 49),(R (R (R Z4394 u42 42) u87 87) u106 106)⟩,⟨⟨Z486,Z6080,Z486,Z486⟩,⟨(R u103 Z1796 103),(R Z7565 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2999,Z4992⟩,⟨⟨(R Z695 u16 16),(R Z6624 u104 104),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u109 Z2121 109),Z3488,(R Z5143 u96 96)⟩,⟨⟨(R Z1169 u24 24),(R (R Z6936 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u109 Z2359 109),Z3818,(R (R (R Z5398 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5468 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1354,(R (R Z7077 u16 16) u80 80),Z1354,Z1354⟩,(R (R Z2461 u16 16) u64 64),Z3885⟩,⟨⟨(R u65 Z226 65),(R (R Z5719 u96 96) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1536 93),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u120 Z2660 120),(R Z4905 u84 84)⟩,⟨⟨Z536,(R (R Z6326 u16 16) u80 80),Z536,Z536⟩,⟨Z1831,(R Z7730 u28 28),Z1831,Z1831⟩,Z3158,(R (R Z5040 u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2239,Z3613,(R (R (R Z5215 u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5525 u42 42) u87 87) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,(R (R Z7298 u16 16) u80 80),Z1393,Z1393⟩,(R u113 Z2513 113),(R (R Z4163 u42 42) u106 106)⟩,⟨⟨Z317,(R (R (R Z5800 u42 42) u102 102) u106 106),Z317,Z317⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u63 Z2805 63),Z4931⟩,⟨⟨Z564,(R Z6408 u28 28),Z564,Z564⟩,⟨(R Z1865 u104 104),(R Z7771 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3317,(R Z5090 u86 86)⟩,⟨⟨Z941,(R (R Z6831 u28 28) u104 104),Z941,Z941⟩,(R (R Z2291 u106 106) u124 124),Z3689,(R Z5262 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5572 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1468 29),(R (R Z7407 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2550 113),(R (R Z4278 u84 84) u102 102)⟩,⟨⟨(R u65 Z434 65),Z6012,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1737 u42 42),(R (R Z7521 u28 28) u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u113 Z2921 113),(R (R Z4968 u87 87) u96 96)⟩,⟨⟨(R Z613 u80 80),Z6552,(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R u103 Z2024 103) u104 104),Z3422,(R (R Z5120 u42 42) u106 106)⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z6860 u104 104),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,(R u109 Z2323 109),Z3764,(R (R Z5341 u84 84) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5656 u42 42) u96 96) u106 106),Z139,Z139⟩,⟨(R u93 Z1495 93),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2591 49),(R (R (R Z4527 u42 42) u96 96) u106 106)⟩,⟨⟨Z497,Z6152,Z497,Z497⟩,⟨(R u103 Z1808 103),(R (R Z7611 u64 64) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u60 Z3009 60),(R Z5002 u96 96)⟩,⟨⟨(R Z719 u80 80),Z6648,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2197,Z3506,(R Z5159 u102 102)⟩,⟨⟨(R u29 Z1260 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u63 (R u45 Z2385 45) 63),Z3854,(R (R (R (R Z5424 u42 42) u86 86) u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5479 u86 86) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1359,(R (R Z7151 u64 64) u104 104),Z1359,Z1359⟩,(R (R Z2483 u80 80) u104 104),(R Z4058 u84 84)⟩,⟨⟨Z244,(R (R (R Z5733 u42 42) u96 96) u106 106),Z244,Z244⟩,⟨(R u29 Z1556 29),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2731,Z4909⟩,⟨⟨Z543,(R (R Z6334 u16 16) u80 80),Z543,Z543⟩,⟨Z1835,Z7738,Z1835,Z1835⟩,Z3196,(R Z5058 u86 86)⟩,⟨⟨Z894,(R (R Z6787 u16 16) u80 80),Z894,Z894⟩,(R u60 Z2248 60),Z3617,(R Z5225 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5535 u42 42) u87 87) u96 96) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1403,(R (R Z7302 u16 16) u80 80),Z1403,Z1403⟩,(R u113 Z2519 113),(R Z4200 u87 87)⟩,⟨⟨(R u72 Z331 72),(R (R Z5845 u42 42) u106 106),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u120 (R u88 Z2870 88) 120),(R Z4942 u84 84)⟩,⟨⟨Z574,Z6432,Z574,Z574⟩,⟨(R Z1869 u104 104),(R Z7798 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3321,(R Z5096 u86 86)⟩,⟨⟨Z960,Z6841,Z960,Z960⟩,(R u45 Z2298 45),Z3719,(R (R (R Z5278 u42 42) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5602 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1477 29),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2554 113),(R Z4306 u84 84)⟩,⟨⟨Z455,(R Z6028 u64 64),Z455,Z455⟩,⟨(R Z1762 u106 106),Z7537,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u60 Z2959 60),(R Z4974 u87 87)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6568 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R (R u103 Z2028 103) u104 104),Z3452,(R Z5129 u102 102)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6871,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,Z2329,Z3773,(R (R Z5367 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5663 u102 102),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2612 113),Z4568⟩,⟨⟨(R Z508 u106 106),Z6216,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1819,Z7620,Z1819,Z1819⟩,(R (R Z3048 u124 124) u127 127),(R Z5007 u96 96)⟩,⟨⟨(R Z747 u16 16),Z6680,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2211,Z3530,(R (R Z5173 u42 42) u106 106)⟩,⟨⟨(R u93 Z1286 93),(R Z6948 u28 28),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3866,(R (R (R Z5436 u42 42) u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5448 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1329 u28 28),(R (R Z6991 u28 28) u64 64),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u109 Z2421 109),Z3877⟩,⟨⟨(R u72 Z172 72),(R (R Z5688 u42 42) u106 106),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u29 Z1506 29),(R (R Z7448 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2617 113),(R (R Z4650 u42 42) u106 106)⟩,⟨⟨Z513,(R (R Z6310 u16 16) u80 80),Z513,Z513⟩,⟨Z1824,(R (R Z7696 u28 28) u64 64),Z1824,Z1824⟩,(R u60 Z3066 60),Z5019⟩,⟨⟨(R Z774 u80 80),Z6722,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2223,Z3564,(R (R Z5194 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5497 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1382 u28 28),(R (R Z7195 u16 16) u80 80),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2505 49),Z4099⟩,⟨⟨Z266,(R Z5756 u102 102),Z266,Z266⟩,⟨(R u29 Z1567 29),(R (R Z7471 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2755 u56 56),Z4916⟩,⟨⟨Z548,(R (R (R Z6345 u16 16) u64 64) u80 80),Z548,Z548⟩,⟨Z1847,Z7748,Z1847,Z1847⟩,Z3209,(R (R Z5073 u84 84) u86 86)⟩,⟨⟨Z907,Z6799,Z907,Z907⟩,(R u60 Z2261 60),Z3633,(R Z5233 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5546 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1411,(R (R (R Z7400 u16 16) u28 28) u80 80),Z1411,Z1411⟩,(R u49 Z2526 49),Z4232⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5980,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 (R u88 Z2879 88) 120),(R (R Z4957 u86 86) u102 102)⟩,⟨⟨Z600,(R Z6496 u28 28),Z600,Z600⟩,⟨Z1937,Z7849,Z1937,Z1937⟩,Z3339,(R (R Z5106 u87 87) u102 102)⟩,⟨⟨(R Z986 u84 84),Z6849,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 Z2315 109),Z3756,Z5298⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5620 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1487 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2576 49),(R (R (R Z4343 u42 42) u86 86) u106 106)⟩,⟨⟨Z471,Z6052,Z471,Z471⟩,⟨(R Z1788 u39 39),(R Z7556 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2995 u106 106) u124 124),Z4986⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6608 u104 104),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R (R Z2054 u8 8) u39 39) u56 56),Z3463,(R (R Z5139 u96 96) u102 102)⟩,⟨⟨Z1161,(R (R Z6932 u16 16) u80 80),Z1161,Z1161⟩,(R u45 Z2338 45),Z3800,(R (R (R (R Z5383 u42 42) u84 84) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5459 u86 86) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1347,(R (R Z7068 u16 16) u80 80),Z1347,Z1347⟩,(R (R Z2458 u16 16) u64 64),Z3881⟩,⟨⟨(R Z191 u84 84),(R Z5711 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u29 Z1510 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2644,(R (R Z4667 u42 42) u106 106)⟩,⟨⟨Z519,(R (R (R Z6318 u16 16) u80 80) u104 104),Z519,Z519⟩,⟨Z1828,(R (R (R Z7711 u28 28) u64 64) u104 104),Z1828,Z1828⟩,(R u109 (R u93 Z3141 93) 109),(R Z5027 u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2236,Z3575,(R Z5203 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5515 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1388,Z1388⟩,(R u113 Z2509 113),(R Z4146 u96 96)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5781,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z7475 u16 16) u80 80),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R (R Z2785 u86 86) u102 102),(R Z4926 u96 96)⟩,⟨⟨Z557,Z6384,Z557,Z557⟩,⟨Z1858,Z7763,Z1858,Z1858⟩,(R u63 (R Z3237 u61 61) 63),(R Z5082 u84 84)⟩,⟨⟨(R Z933 u84 84),Z6811,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2277,Z3644,(R Z5258 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5566 u42 42) u87 87) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z7404 u16 16) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u49 Z2530 49),(R (R Z4270 u84 84) u96 96)⟩,⟨⟨(R u1 Z408 1),(R Z6000 u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1733 u42 42),(R Z7500 u64 64),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2893,(R Z4964 u86 86)⟩,⟨⟨Z607,(R Z6540 u104 104),Z607,Z607⟩,(R u103 Z2016 103),Z3359,Z5115⟩,⟨⟨Z999,(R Z6856 u104 104),Z999,Z999⟩,(R u109 Z2320 109),Z3761,(R (R Z5322 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5645,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1491 93),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2588 49),(R (R Z4488 u42 42) u106 106)⟩,⟨⟨Z488,Z6084,Z488,Z488⟩,⟨(R u103 Z1797 103),(R Z7582 u28 28),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u63 (R u60 Z3004 60) 63),Z4996⟩,⟨⟨Z696,(R (R Z6628 u64 64) u104 104),Z696,Z696⟩,(R u109 Z2122 109),Z3489,(R Z5146 u96 96)⟩,⟨⟨(R Z1170 u24 24),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u109 Z2365 109),Z3823,(R (R (R Z5401 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5474 u42 42) u86 86) u102 102) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1355,(R (R Z7080 u16 16) u80 80),Z1355,Z1355⟩,Z2467,Z3886⟩,⟨⟨(R u65 Z227 65),(R (R Z5720 u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1553,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1553,Z1553⟩,(R (R Z2678 u84 84) u124 124),(R Z4906 u86 86)⟩,⟨⟨Z539,(R (R Z6328 u16 16) u80 80),Z539,Z539⟩,⟨Z1832,(R (R Z7732 u28 28) u64 64),Z1832,Z1832⟩,(R (R Z3181 u61 61) u64 64),Z5042⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2240,Z3614,(R Z5216 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5526 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1394,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1394,Z1394⟩,(R u113 Z2514 113),(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5802 u102 102),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7479 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R (R Z2810 u39 39) u56 56),Z4932⟩,⟨⟨Z565,Z6412,Z565,Z565⟩,⟨(R Z1866 u104 104),(R Z7773 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3318,(R (R Z5091 u86 86) u96 96)⟩,⟨⟨Z953,(R Z6833 u28 28),Z953,Z953⟩,(R (R Z2292 u106 106) u124 124),Z3690,(R Z5263 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5579 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1471 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2551 113),(R (R (R Z4288 u42 42) u84 84) u106 106)⟩,⟨⟨(R u65 Z440 65),Z6016,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z7530 u64 64),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u113 Z2933 113),(R (R Z4970 u87 87) u102 102)⟩,⟨⟨Z615,Z6556,Z615,Z615⟩,(R (R u103 Z2025 103) u104 104),Z3425,Z5121⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z6862 u64 64) u104 104),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,(R u109 Z2325 109),Z3765,(R (R (R Z5345 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5657 u96 96),Z141,Z141⟩,⟨(R u93 Z1497 93),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2603 113),(R (R (R Z4528 u42 42) u96 96) u106 106)⟩,⟨⟨Z499,(R Z6168 u64 64),Z499,Z499⟩,⟨(R u103 Z1809 103),Z7612,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u63 Z3018 63),(R (R Z5003 u96 96) u102 102)⟩,⟨⟨(R Z720 u80 80),(R Z6652 u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2198,Z3508,(R Z5160 u102 102)⟩,⟨⟨(R u29 Z1261 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2386 45),Z3860,(R (R Z5426 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5488 u42 42) u86 86) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z7170,Z1360,Z1360⟩,(R (R Z2485 u80 80) u104 104),(R Z4061 u86 86)⟩,⟨⟨Z247,(R (R (R Z5736 u42 42) u96 96) u106 106),Z247,Z247⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2734,(R Z4910 u96 96)⟩,⟨⟨Z544,(R (R Z6336 u16 16) u80 80),Z544,Z544⟩,⟨Z1836,(R Z7741 u104 104),Z1836,Z1836⟩,Z3205,(R Z5062 u96 96)⟩,⟨⟨Z898,(R (R Z6788 u16 16) u80 80),Z898,Z898⟩,Z2249,Z3618,(R (R Z5226 u87 87) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5536 u87 87) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1407,(R (R Z7305 u16 16) u80 80),Z1407,Z1407⟩,(R u113 Z2521 113),Z4216⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z5956,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7484 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2871 120),(R (R Z4952 u86 86) u87 87)⟩,⟨⟨Z580,Z6436,Z580,Z580⟩,⟨(R Z1870 u104 104),(R Z7803 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3323,(R Z5097 u86 86)⟩,⟨⟨Z962,Z6842,Z962,Z962⟩,(R u45 Z2305 45),Z3722,(R Z5283 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5603 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2555 113),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z459,Z6032,Z459,Z459⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7538 u64 64),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2979,(R Z4977 u87 87)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6572 u104 104),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u103 Z2029 103),Z3455,(R (R Z5131 u42 42) u106 106)⟩,⟨⟨Z1114,(R Z6873 u64 64),Z1114,Z1114⟩,(R u45 Z2331 45),Z3774,(R (R Z5368 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5673 u42 42) u102 102) u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1502 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2613 113),Z4584⟩,⟨⟨(R Z509 u106 106),(R (R Z6236 u16 16) u80 80),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1820,(R Z7622 u64 64),Z1820,Z1820⟩,(R (R Z3050 u124 124) u127 127),(R Z5010 u96 96)⟩,⟨⟨(R Z748 u16 16),Z6702,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2215,Z3531,(R (R Z5176 u42 42) u106 106)⟩,⟨⟨(R u93 Z1292 93),(R Z6982 u28 28),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2409 109),Z3868,(R Z5438 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5449 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1333 u28 28),(R Z7001 u104 104),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u109 (R u103 Z2423 103) 109),Z3878⟩,⟨⟨(R u72 Z178 72),Z5693,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u29 Z1507 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2626,(R (R Z4651 u42 42) u106 106)⟩,⟨⟨Z515,(R (R Z6312 u16 16) u80 80),Z515,Z515⟩,⟨Z1825,(R (R Z7697 u28 28) u104 104),Z1825,Z1825⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R (R Z5022 u42 42) u102 102) u106 106)⟩,⟨⟨Z830,Z6725,Z830,Z830⟩,Z2224,Z3566,(R Z5196 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5501 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1383 u28 28),(R (R Z7196 u16 16) u80 80),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2506 113),Z4100⟩,⟨⟨Z267,(R (R Z5768 u42 42) u106 106),Z267,Z267⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7472 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2757 u56 56),Z4919⟩,⟨⟨Z551,(R (R (R Z6348 u16 16) u64 64) u80 80),Z551,Z551⟩,⟨Z1848,Z7756,Z1848,Z1848⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5077 u84 84) u96 96)⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6803,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u60 Z2262 60),Z3635,Z5241⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5552 u42 42) u87 87) u102 102) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1412,(R (R Z7401 u16 16) u80 80),Z1412,Z1412⟩,(R u49 Z2527 49),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5988 u28 28),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7490 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u120 (R u88 Z2881 88) 120),(R (R (R Z4959 u42 42) u86 86) u106 106)⟩,⟨⟨Z601,(R (R Z6504 u28 28) u104 104),Z601,Z601⟩,Z1940,Z3351,(R (R (R Z5108 u42 42) u87 87) u106 106)⟩,⟨⟨(R Z988 u87 87),Z6850,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u109 Z2316 109),Z3758,Z5301⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5632 u42 42) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1488 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2578 49),(R Z4349 u86 86)⟩,⟨⟨Z476,(R Z6060 u28 28),Z476,Z476⟩,⟨Z1789,(R Z7560 u64 64),Z1789,Z1789⟩,(R (R Z2996 u106 106) u124 124),Z4989⟩,⟨⟨Z671,(R Z6612 u104 104),Z671,Z671⟩,(R (R (R Z2055 u8 8) u39 39) u56 56),Z3465,(R (R (R Z5141 u42 42) u96 96) u106 106)⟩,⟨⟨Z1164,(R (R Z6933 u16 16) u80 80),Z1164,Z1164⟩,(R u45 Z2339 45),Z3810,(R (R Z5385 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5462 u86 86) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1348,(R (R Z7069 u16 16) u80 80),Z1348,Z1348⟩,(R (R Z2459 u16 16) u64 64),Z3882⟩,⟨⟨(R u1 Z195 1),(R Z5712 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1532 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u60 Z2648 60),(R (R Z4668 u42 42) u106 106)⟩,⟨⟨Z524,(R (R (R Z6320 u16 16) u80 80) u104 104),Z524,Z524⟩,⟨Z1829,(R (R Z7717 u28 28) u64 64),Z1829,Z1829⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5036 u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6780 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2237,Z3589,(R (R Z5211 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5516 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1391,(R (R Z7240 u28 28) u104 104),Z1391,Z1391⟩,(R u113 Z2511 113),Z4152⟩,⟨⟨Z300,(R (R (R Z5796 u42 42) u102 102) u106 106),Z300,Z300⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z7476 u16 16) u80 80),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,Z2787,(R Z4928 u102 102)⟩,⟨⟨Z560,Z6388,Z560,Z560⟩,⟨Z1859,(R Z7769 u104 104),Z1859,Z1859⟩,(R u120 Z3304 120),(R Z5086 u84 84)⟩,⟨⟨(R Z934 u86 86),Z6815,(R Z934 u86 86),(R Z934 u86 86)⟩,Z2286,Z3647,(R (R Z5259 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5567 u42 42) u87 87) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R Z7405 u16 16) u80 80),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,(R u49 Z2531 49),(R Z4274 u84 84)⟩,⟨⟨(R u1 Z414 1),Z6004,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1735,(R Z7516 u28 28),Z1735,Z1735⟩,(R u49 Z2902 49),(R Z4966 u87 87)⟩,⟨⟨Z611,Z6544,Z611,Z611⟩,(R u103 Z2021 103),Z3385,(R Z5116 u96 96)⟩,⟨⟨Z1005,(R Z6857 u104 104),Z1005,Z1005⟩,(R u109 Z2321 109),Z3762,(R (R (R Z5329 u84 84) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5653 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z7436 u16 16) u28 28) u80 80) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2589 49),(R Z4516 u96 96)⟩,⟨⟨Z491,Z6120,Z491,Z491⟩,⟨(R u103 Z1798 103),(R (R Z7587 u28 28) u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u63 (R u60 Z3005 60) 63),Z4997⟩,⟨⟨Z715,Z6636,Z715,Z715⟩,(R Z2133 u106 106),Z3495,(R (R Z5150 u42 42) u106 106)⟩,⟨⟨Z1254,(R (R Z6939 u16 16) u80 80),Z1254,Z1254⟩,Z2382,Z3825,(R Z5403 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5475 u86 86) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1356,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1356,Z1356⟩,Z2473,(R Z3911 u84 84)⟩,⟨⟨(R u65 Z232 65),(R (R Z5723 u96 96) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1554 29),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2682 49),(R Z4907 u87 87)⟩,⟨⟨Z541,(R (R Z6330 u16 16) u80 80),Z541,Z541⟩,⟨Z1833,(R Z7733 u104 104),Z1833,Z1833⟩,(R (R Z3182 u61 61) u64 64),Z5045⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2241,Z3615,(R Z5217 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5532 u87 87) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1395,(R (R Z7300 u16 16) u80 80),Z1395,Z1395⟩,(R u113 Z2515 113),(R Z4190 u84 84)⟩,⟨⟨(R u72 Z328 72),(R (R Z5838 u42 42) u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R Z7480 u16 16) u80 80),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u120 (R u103 Z2816 103) 120),Z4935⟩,⟨⟨Z567,Z6424,Z567,Z567⟩,⟨(R Z1867 u104 104),Z7776,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3319,(R (R Z5093 u86 86) u102 102)⟩,⟨⟨Z954,(R Z6834 u28 28),Z954,Z954⟩,(R (R Z2294 u106 106) u124 124),Z3691,(R Z5266 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5593,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1473 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2552 113),(R Z4290 u84 84)⟩,⟨⟨(R u65 Z441 65),Z6020,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1760 u102 102) u106 106),Z7533,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2946,(R (R (R Z4972 u42 42) u87 87) u106 106)⟩,⟨⟨(R Z616 u80 80),Z6560,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R u103 Z2026 103) u104 104),Z3427,Z5125⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z6863,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,(R u109 Z2326 109),Z3767,(R Z5357 u84 84)⟩⟩,⟨⟨⟨Z150,(R Z5658 u96 96),Z150,Z150⟩,⟨(R u93 Z1498 93),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2604 113),(R (R Z4562 u42 42) u106 106)⟩,⟨⟨Z502,(R Z6189 u28 28),Z502,Z502⟩,⟨Z1815,Z7615,Z1815,Z1815⟩,(R (R Z3046 u124 124) u127 127),(R (R (R Z5005 u42 42) u96 96) u106 106)⟩,⟨⟨(R Z721 u80 80),Z6656,(R Z721 u80 80),(R Z721 u80 80)⟩,Z2199,Z3512,(R Z5163 u102 102)⟩,⟨⟨Z1278,(R (R Z6944 u16 16) u80 80),Z1278,Z1278⟩,(R u63 (R u45 Z2394 45) 63),Z3861,(R (R Z5429 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5489 u42 42) u86 86) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1375,(R (R Z7173 u16 16) u80 80),Z1375,Z1375⟩,(R (R Z2486 u80 80) u104 104),(R Z4077 u96 96)⟩,⟨⟨Z255,(R Z5741 u96 96),Z255,Z255⟩,⟨(R u29 Z1564 29),(R (R Z7468 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2743,Z4911⟩,⟨⟨Z545,(R (R Z6341 u16 16) u80 80),Z545,Z545⟩,⟨Z1837,(R Z7742 u104 104),Z1837,Z1837⟩,Z3206,(R (R Z5066 u42 42) u106 106)⟩,⟨⟨Z900,(R (R Z6791 u16 16) u80 80),Z900,Z900⟩,(R u60 Z2252 60),Z3619,(R (R (R Z5228 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5537 u87 87) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1408,(R (R Z7345 u28 28) u104 104),Z1408,Z1408⟩,Z2522,(R Z4220 u102 102)⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5960,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 (R u88 Z2873 88) 120),(R Z4953 u86 86)⟩,⟨⟨Z593,Z6440,Z593,Z593⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7805 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3325,(R Z5100 u86 86)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6845,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R (R u45 Z2312 45) u61 61),Z3733,(R (R Z5292 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5606 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1484 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2556 113),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z460,Z6036,Z460,Z460⟩,⟨Z1765,Z7546,Z1765,Z1765⟩,Z2990,(R Z4980 u96 96)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6576,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2041,Z3456,Z5132⟩,⟨⟨(R Z1116 u24 24),(R Z6882 u64 64),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u45 Z2332 45),Z3793,(R (R Z5373 u84 84) u102 102)⟩⟩,⟨⟨⟨Z165,(R Z5674 u102 102),Z165,Z165⟩,⟨(R u29 Z1503 29),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2614 113),(R (R (R Z4593 u42 42) u102 102) u106 106)⟩,⟨⟨(R Z510 u106 106),(R (R Z6298 u16 16) u80 80),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1821,Z7630,Z1821,Z1821⟩,(R u60 Z3054 60),(R Z5012 u102 102)⟩,⟨⟨(R Z771 u80 80),(R Z6708 u64 64),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2217,Z3536,Z5178⟩,⟨⟨Z1307,(R (R Z6984 u28 28) u104 104),Z1307,Z1307⟩,(R u109 (R u103 Z2410 103) 109),Z3873,(R Z5441 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5457 u42 42) u86 86) u96 96) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1337,(R Z7010 u104 104),Z1337,Z1337⟩,Z2435,Z3879⟩,⟨⟨(R u72 Z180 72),(R (R Z5708 u96 96) u102 102),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1508 29),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2628,(R (R Z4655 u42 42) u106 106)⟩,⟨⟨Z517,(R (R Z6314 u16 16) u80 80),Z517,Z517⟩,⟨Z1826,(R (R Z7706 u28 28) u104 104),Z1826,Z1826⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z5023 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2225,Z3572,(R (R (R Z5201 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5512 u87 87) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1384 u28 28),(R (R Z7197 u16 16) u80 80),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2507 113),(R Z4134 u87 87)⟩,⟨⟨(R u72 Z275 72),(R (R Z5769 u42 42) u106 106),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u120 Z2762 120),(R Z4922 u86 86)⟩,⟨⟨Z555,Z6352,Z555,Z555⟩,⟨Z1853,(R Z7758 u64 64),Z1853,Z1853⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5079 u84 84) u102 102)⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z6805 u64 64),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,Z2273,Z3639,Z5242⟩⟩,⟨⟨⟨Z87,(R (R Z5554 u87 87) u102 102),Z87,Z87⟩,⟨Z1442,(R (R Z7402 u16 16) u80 80),Z1442,Z1442⟩,(R u49 Z2528 49),(R (R Z4258 u84 84) u87 87)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5992,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 (R u88 Z2884 88) 120),(R Z4960 u86 86)⟩,⟨⟨Z605,(R Z6516 u28 28),Z605,Z605⟩,Z1943,Z3352,(R Z5110 u87 87)⟩,⟨⟨Z992,Z6851,Z992,Z992⟩,(R u109 Z2318 109),Z3759,(R (R (R Z5316 u84 84) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5633 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1489 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2579 49),(R (R Z4386 u87 87) u102 102)⟩,⟨⟨(R Z483 u42 42),Z6064,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1791 u39 39),(R Z7563 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R Z2998 u106 106) u124 124),(R Z4991 u96 96)⟩,⟨⟨(R Z694 u16 16),(R Z6620 u104 104),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z2056 u8 8) u56 56),Z3467,(R Z5142 u96 96)⟩,⟨⟨Z1167,(R (R (R Z6935 u16 16) u28 28) u80 80),Z1167,Z1167⟩,(R u109 Z2358 109),Z3813,(R (R (R Z5397 u42 42) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5466 u42 42) u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1349,(R (R Z7076 u16 16) u80 80),Z1349,Z1349⟩,(R (R Z2460 u16 16) u64 64),Z3883⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1533 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2651 u56 56),Z4904⟩,⟨⟨Z531,(R (R Z6322 u16 16) u80 80),Z531,Z531⟩,⟨Z1830,(R Z7718 u28 28),Z1830,Z1830⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z5037 u42 42) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2238,Z3591,(R (R Z5213 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5521 u87 87) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1392,(R Z7245 u28 28),Z1392,Z1392⟩,(R u113 Z2512 113),(R Z4154 u102 102)⟩,⟨⟨Z314,(R (R (R Z5797 u42 42) u102 102) u106 106),Z314,Z314⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z7477 u16 16) u80 80),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u63 Z2802 63),(R (R Z4930 u42 42) u106 106)⟩,⟨⟨Z562,Z6396,Z562,Z562⟩,⟨Z1860,(R Z7770 u104 104),Z1860,Z1860⟩,(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z5089 u86 86)⟩,⟨⟨Z936,(R Z6817 u64 64),Z936,Z936⟩,(R (R Z2289 u106 106) u124 124),Z3651,(R (R (R Z5261 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5570 u42 42) u87 87) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R Z7406 u16 16) u80 80),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,(R u49 Z2532 49),(R Z4275 u84 84)⟩,⟨⟨(R u1 Z420 1),Z6008,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1736 u42 42),(R Z7517 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2908 49),(R Z4967 u87 87)⟩,⟨⟨(R Z612 u80 80),Z6548,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u103 Z2022 103),Z3417,(R Z5118 u102 102)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z6858 u104 104),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,(R u109 Z2322 109),Z3763,(R (R Z5335 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5654 u96 96) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1494 93),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2590 49),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨Z496,Z6132,Z496,Z496⟩,⟨Z1800,Z7594,Z1800,Z1800⟩,(R u63 (R u60 Z3006 60) 63),Z5000⟩,⟨⟨(R Z718 u80 80),Z6644,(R Z718 u80 80),(R Z718 u80 80)⟩,Z2189,Z3498,(R (R (R Z5158 u42 42) u102 102) u106 106)⟩,⟨⟨(R u29 Z1255 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2383 45),Z3830,(R Z5410 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5476 u86 86) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1357,Z7134,Z1357,Z1357⟩,(R Z2482 u104 104),Z4056⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1555 29),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2708 113),Z4908⟩,⟨⟨Z542,(R (R Z6332 u16 16) u80 80),Z542,Z542⟩,⟨Z1834,Z7735,Z1834,Z1834⟩,Z3195,Z5049⟩,⟨⟨Z883,(R (R Z6786 u16 16) u80 80),Z883,Z883⟩,Z2242,Z3616,(R (R Z5224 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5533 u87 87) u96 96) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1396,(R (R Z7301 u16 16) u80 80),Z1396,Z1396⟩,(R u113 Z2518 113),(R Z4198 u87 87)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5841 u42 42) u106 106),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4941 u84 84) u96 96)⟩,⟨⟨Z569,Z6428,Z569,Z569⟩,⟨Z1868,(R Z7797 u104 104),Z1868,Z1868⟩,Z3320,(R (R (R Z5095 u42 42) u86 86) u106 106)⟩,⟨⟨Z959,(R Z6840 u104 104),Z959,Z959⟩,(R u45 Z2297 45),Z3696,(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1475 29),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2553 113),(R Z4294 u84 84)⟩,⟨⟨(R u65 Z447 65),Z6024,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1761 u102 102),Z7536,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u60 Z2947 60),(R Z4973 u87 87)⟩,⟨⟨(R Z617 u80 80),Z6564,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R u103 Z2027 103) u104 104),Z3451,(R Z5127 u96 96)⟩,⟨⟨(R u29 Z1044 29),Z6869,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2328 109),Z3771,(R (R (R (R Z5366 u42 42) u84 84) u96 96) u106 106)⟩⟩,⟨⟨⟨Z161,(R Z5661 u96 96),Z161,Z161⟩,⟨(R u93 Z1499 93),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2605 113),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R Z507 u106 106),(R Z6204 u104 104),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1818,(R Z7617 u64 64),Z1818,Z1818⟩,(R (R Z3047 u124 124) u127 127),(R Z5006 u96 96)⟩,⟨⟨Z722,Z6676,Z722,Z722⟩,Z2210,Z3528,(R (R Z5172 u42 42) u106 106)⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2395 45),Z3864,(R (R Z5432 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5492 u42 42) u86 86) u106 106),Z35,Z35⟩,⟨Z1376,(R (R (R Z7191 u16 16) u28 28) u80 80),Z1376,Z1376⟩,(R (R Z2487 u80 80) u104 104),(R (R Z4095 u42 42) u106 106)⟩,⟨⟨Z256,(R Z5745 u96 96),Z256,Z256⟩,⟨(R u29 Z1565 29),(R (R Z7469 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2753,(R Z4912 u102 102)⟩,⟨⟨Z546,(R (R Z6342 u16 16) u80 80),Z546,Z546⟩,⟨Z1838,(R Z7745 u104 104),Z1838,Z1838⟩,Z3207,Z5067⟩,⟨⟨Z901,(R (R (R Z6792 u16 16) u64 64) u80 80),Z901,Z901⟩,(R u60 Z2259 60),Z3620,(R Z5229 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5540 u87 87) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1409,(R Z7372 u104 104),Z1409,Z1409⟩,(R u49 Z2523 49),(R (R Z4227 u42 42) u106 106)⟩,⟨⟨(R u103 Z341 103),(R (R Z5970 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7486 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 (R u88 Z2875 88) 120),(R Z4954 u86 86)⟩,⟨⟨Z595,Z6444,Z595,Z595⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7807 u64 64) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3333,(R Z5103 u87 87)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z6847 u64 64),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u109 Z2313 109),Z3735,(R (R Z5293 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5610 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1485 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2557 113),(R (R Z4334 u86 86) u102 102)⟩,⟨⟨Z465,(R (R Z6042 u16 16) u80 80),Z465,Z465⟩,⟨(R Z1786 u39 39),(R Z7551 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2993 u106 106) u124 124),(R Z4982 u102 102)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6580,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z2051 u39 39) u56 56),Z3460,Z5133⟩,⟨⟨(R Z1117 u24 24),(R (R Z6886 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u45 Z2333 45),Z3794,(R (R (R Z5375 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5675 u102 102),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u29 Z1504 29),(R (R Z7446 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2615 113),(R (R (R Z4595 u42 42) u102 102) u106 106)⟩,⟨⟨(R Z511 u106 106),(R (R Z6300 u16 16) u80 80),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1822,(R (R Z7689 u28 28) u104 104),Z1822,Z1822⟩,(R u60 Z3055 60),(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R Z772 u80 80),(R (R Z6716 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2219,Z3559,Z5181⟩,⟨⟨Z1315,(R Z6986 u28 28),Z1315,Z1315⟩,(R u109 Z2412 109),Z3874,(R (R Z5443 u86 86) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17016 ok17016)
