import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s36855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 1130537660177088582) (lf 57349)) (node (lf 253979) (lf 95668451278894) (lf 1153012775078117412) (lf 253979)) (node (lf 8389107765) (lf 7895990175650529263644) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 900818889037381684) (lf 15101305037) (lf 15101305037))) (node (node (lf 13745036271623) (lf 3293509) (lf 8560036922513145774088) (lf 13745036271623)) (node (lf 819750800901554310) (lf 6346364587667236257808) (lf 9076897063737167347768) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 7822203200455068467230) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 7896161338824648720460) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 3359103) (lf 114358739402766) (lf 25840603766799)) (node (lf 16040452263) (lf 7822338300747308433424) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871693) (lf 12080021544) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 1130504670935449612) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190661) (lf 107212853608476) (lf 91270471270436) (lf 99516071190661)) (node (lf 101717107957927) (lf 7896017195049270280216) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 900814490990870572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896951) (lf 16375832692) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597579) (lf 3375389) (lf 1130534364192292972) (lf 1597579)) (node (lf 990895282651873428) (lf 13423370312) (lf 1153052357497307172) (lf 990895282651873428)) (node (lf 4228309023) (lf 109961632350236) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 8265105214304626065460) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187435657) (lf 3277145) (lf 8781541966586139164680) (lf 110511187435657)) (node (lf 10920940896786378424328) (lf 7379400270195359711248) (lf 9002947965552190685254) (lf 10920940896786378424328)) (node (lf 44535120453641) (lf 8264961087021922041886) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 15033303136) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 918841536031588368) (lf 8707908115977032499214) (lf 783713206178758790)) (node (lf 12282388627) (lf 6346382606463792283672) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 963880277192015912) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040935598) (lf 1130494775464869902) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832447000599) (lf 954849988058832926) (lf 107764488110136) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 918817894384107544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794711) (lf 9298113870836938735660) (lf 794711) (lf 794711)) (node (lf 7852597305) (lf 1130538757407031332) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 6789041405042750504968) (lf 11074084997)) (node (lf 303139) (lf 112161125695564) (lf 9076843010646034153510) (lf 303139)) (node (lf 2105533) (lf 954848890426392604) (lf 2105533) (lf 2105533)) (node (lf 1892581) (lf 138550679928886) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3228003) (lf 81373255860236) (lf 1155085)) (node (lf 11068532857727317475340) (lf 918813493921382416) (lf 1153052362060709992) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 116558836432926) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 698139315229851656) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114908697043081) (lf 900803493190197272) (lf 17181081620) (lf 114908697043081)) (node (lf 101716973740181) (lf 7822131139562495524888) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329734800) (lf 1008922871206674472) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880275) (lf 1130517865612050452) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488007) (lf 107214597963816) (lf 114362497499206) (lf 100615985488007)) (node (lf 11511025036863824265240) (lf 711654505716105244) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778333) (lf 7822320302841473335342) (lf 778333) (lf 778333)) (node (lf 139104664527037) (lf 882806692436803640) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 108860778528776) (lf 4764852231)) (node (lf 810742502000967812) (lf 963886874261880867) (lf 9002902921859335503928) (lf 810742502000967812)) (node (lf 117111747322053) (lf 1008893184392364062) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 13422690376) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 3539313) (lf 1153022669072302092) (lf 112709673787525)) (node (lf 130304812884109) (lf 7822203192758487072784) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 11543085096) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1044920334828765192) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 774708756574732316) (lf 17181098006) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 7527046284777389129752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 98967589650476) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706483601589) (lf 16845668388) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759285257) (lf 918828892922937388) (lf 17181769832) (lf 31337759285257)) (node (lf 1548443) (lf 10469310492) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 8265096203806836424750) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 936856485035114564) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 1130533262801600592) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 954862082686738484) (lf 9002839860469435924516) (lf 1269907)) (node (lf 1548469) (lf 7379508363183486566428) (lf 1548469) (lf 1548469)) (node (lf 16980353237) (lf 8265060178308352278580) (lf 16980353237) (lf 16980353237))) (node (node (lf 22541666230281) (lf 3227975) (lf 7674674271766769500168) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 7379382255796850196496) (lf 8707755023276515573828) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 9297942726354516951070) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9003074085041038983332) (lf 8265105227498765598796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 135249460641806) (lf 9961448974183116652550)) (node (lf 11745468561) (lf 116557896908816) (lf 11745468561) (lf 11745468561)) (node (lf 130306155323533) (lf 1135006070465789992) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1130517865075179532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 89620801191966) (lf 129753378816036) (lf 117108525670533)) (node (lf 105015777091735) (lf 100065759117336) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 7896125292435443646508) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805928259798) (lf 16846340214) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 872488965) (lf 3490077) (lf 1130537662861443182) (lf 872488965)) (node (lf 34636696838159) (lf 109958679560227) (lf 8560118003799113007142) (lf 34636696838159)) (node (lf 516127) (lf 7822338307344378200092) (lf 516127) (lf 516127)) (node (lf 1843297) (lf 1135006070466281524) (lf 1843297) (lf 1843297))) (node (node (lf 900803497552822404) (lf 3473755) (lf 8707800026287440527368) (lf 900803497552822404)) (node (lf 7181017131) (lf 702640714223419408) (lf 9003056051943247773766) (lf 7181017131)) (node (lf 5436416069) (lf 109961766567966) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 9298122900026426048596) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 954842291477438480) (lf 1153049057485979662) (lf 44531361898505)) (node (lf 31339638579237) (lf 7526974227183351070744) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418129) (lf 13690830888) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 1130512367651176462) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421443301523) (lf 86868935073822) (lf 129754720993336) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 10201464856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 712729) (lf 9298167914032467279916) (lf 712729) (lf 712729)) (node (lf 2072827) (lf 1130504672680280102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 8707529810309797806088) (lf 13221601413)) (node (lf 1351843) (lf 14227767363) (lf 1153051258119880742) (lf 1351843)) (node (lf 581699) (lf 1008892085954936860) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 9298113876334496874550) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3211625) (lf 101164465455116) (lf 42334217707533)) (node (lf 11611234469) (lf 1134986279256391696) (lf 1153052362329145452) (lf 11611234469)) (node (lf 128107132035269) (lf 138549069316126) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638249700) (lf 16845438984) (lf 15638249700) (lf 15638249700))) (node (node (lf 1204243) (lf 13087473688) (lf 1153035863748902932) (lf 1204243)) (node (lf 134702322573461) (lf 783709901133512728) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 117655261069352) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 1130534358286712852) (lf 2007157) (lf 2007157))) (node (node (lf 6715326495144419672198) (lf 1335336) (lf 135253218738246) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 7526983236581629083676) (lf 12416622745) (lf 12416622745)) (node (lf 12765570287955020955674) (lf 112161863598126) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513899808129212) (lf 1130517868027969592) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 130851011411976) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 116561319690324) (lf 9002947957855609290808) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 6641602572536254922782) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 9298113886230101524552) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3408249) (lf 9003056020057410568204) (lf 95118293049477)) (node (lf 61026049810447) (lf 7527082309176361648144) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 94565516541992) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 1130534357481406472) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004465157) (lf 878297595318222876) (lf 6789149499130388987926) (lf 29139004465157)) (node (lf 31339772796967) (lf 8264916047727113371672) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 9297969755648862617644) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 16845832248) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330428896601853558792) (lf 11543273516) (lf 17181802604) (lf 10330428896601853558792)) (node (lf 1564827) (lf 85769423487004) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 963865985285799982) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 1130533261996294212) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3490067) (lf 1130533264412213352) (lf 1335429)) (node (lf 10478164980977407000588) (lf 963870381587324982) (lf 8560181053094384680996) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 7896017197248293535772) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 117659824472116) (lf 16980353181) (lf 16980353181))) (node (node (lf 79791760605864921497911300) (lf 3391821) (lf 7305793433487435923464) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 7895891089861657165840) (lf 1153030369411907652) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 7822230222052832739358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 9298167931624653324364) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 702640711203520528) (lf 8560027918612425900046) (lf 96217938927759)) (node (lf 1466419) (lf 138548129792016) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 954863182198259752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929839) (lf 1130537656284774412) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822122132367603810436) (lf 878297595452440606) (lf 101166210285606) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 109961363914776) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 116559775957036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1112522164304265398) (lf 1130494776941264932) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 140754334679156) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 13690830883) (lf 1153022670817132582) (lf 86441664369572064459407374)) (node (lf 12819292335) (lf 9298077833243826683932) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 7896125297933001785398) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1006739467) (lf 3375457) (lf 9076842994153359736840) (lf 1006739467)) (node (lf 11745452171) (lf 7379409277394614468624) (lf 9003056057440805912656) (lf 11745452171)) (node (lf 4899512329) (lf 900806794409476126) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 1008923971792142422) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225023080250851336) (lf 89619862257680) (lf 101165002326036) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 8264843990133075312664) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192721) (lf 112157702848552) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662171728) (lf 1098963530759962638) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615985504407) (lf 1135014319085289502) (lf 17181376568) (lf 100615985504407)) (node (lf 3825655861) (lf 954846691403137048) (lf 3825655861) (lf 3825655861)) (node (lf 696393) (lf 7822230230848925761582) (lf 696393) (lf 696393)) (node (lf 1711436585663037532) (lf 1130531060959739942) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 6124994647185017716744) (lf 7231862348606289805445)) (node (lf 1351717) (lf 15033172035) (lf 7305793459875714990136) (lf 1351717)) (node (lf 1630403) (lf 783713199668396062) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1135007169977909302) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 129751768203276) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 7527046280379342618640) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 9298113863140357341214) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638233288) (lf 828747552714588168) (lf 15638233288) (lf 15638233288))) (node (node (lf 12013707411) (lf 963877532842246168) (lf 1153051256911921172) (lf 12013707411)) (node (lf 134702591025317) (lf 10200875032) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 6715398563727063498796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566549) (lf 16845553686) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551489900678) (lf 13087146024) (lf 130855843250256) (lf 7896026205551489900678)) (node (lf 499739) (lf 711654510547943452) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 918829989012013102) (lf 2056413) (lf 2056413)) (node (lf 210014640521278) (lf 1071957876786708536) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 6125057697579801018376) (lf 10134610055)) (node (lf 56628540153895) (lf 123156241973344) (lf 8781695115361749106744) (lf 56628540153895)) (node (lf 7822338331541218279556) (lf 7822194193255813709854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1008916275210747976) (lf 7852564517) (lf 7852564517))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6789077437138304417806) (lf 6346382602072256233604)) (node (lf 11142328850567594852390) (lf 9297969740255699828752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344237589254090412032012) (lf 11677319208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 1130538755527983112) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516071190675) (lf 918841536836894748) (lf 8560117995003019984918) (lf 99516071190675)) (node (lf 65424767508503) (lf 7527055291976643887128) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098995421161226388) (lf 8264961094718503436332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1103514964915290292) (lf 16845946950) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094446217) (lf 107213927350316) (lf 135256305746036) (lf 101715094446217)) (node (lf 2056371) (lf 7527046286976412385308) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 100067638165556) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 1107993270875504708) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1108013062084804712) (lf 1335431)) (node (lf 103914386137229) (lf 1135007172595253302) (lf 9076843009546522525732) (lf 103914386137229)) (node (lf 16980091053) (lf 100066027552796) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 7896161325630509187124) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432583) (lf 3244369) (lf 8781532959386884407304) (lf 84122371432583)) (node (lf 57728185999397) (lf 702640709391581200) (lf 8707908145663846449220) (lf 57728185999397)) (node (lf 57729259987013) (lf 9297969747952281223198) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 138552693194836) (lf 7986798663) (lf 7986798663))) (node (node (lf 711647915559436422) (lf 107212047712272) (lf 9002839848374808018958) (lf 711647915559436422)) (node (lf 7717969971) (lf 1008885488885170192) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 1135007169977434152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 140754333827084) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957885309060) (lf 918821190502998046) (lf 129753513033766) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 9298059816646293913624) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272597) (lf 138550008840236) (lf 6510272597) (lf 6510272597)) (node (lf 974953) (lf 1044925283906158628) (lf 974953) (lf 974953)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 5534662808028219293704) (lf 4630683653)) (node (lf 999886538786652302) (lf 954875276826345539) (lf 1153035864956862502) (lf 999886538786652302)) (node (lf 17248542905) (lf 10469900316) (lf 17248542905) (lf 17248542905)) (node (lf 1153045214564942032) (lf 116560447045686) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3514795) (lf 1153051256106614792) (lf 11476787339)) (node (lf 59926403964965) (lf 711647913478176784) (lf 8781713156148537688168) (lf 59926403964965)) (node (lf 57729796874249) (lf 7896125284738862252062) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161893) (lf 698134917183275016) (lf 7584161893) (lf 7584161893))) (node (node (lf 9731956873) (lf 1135014318145765392) (lf 129752305074196) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 6420178589958019465240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724066449) (lf 15033172008) (lf 114912724066449) (lf 114912724066449)) (node (lf 13651122103080490516530) (lf 1130494775867523092) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118209782161559) (lf 95668450738216) (lf 129755526299716) (lf 118209782161559)) (node (lf 31339638497305) (lf 9298122867041077215256) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510157849) (lf 7896026214343152943150) (lf 6510157849) (lf 6510157849)) (node (lf 14020088509751603462204) (lf 1130537658029604902) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 90169080578056) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 1597552) (lf 7674737348549831868472) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 918821190502776862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 918844282663174216) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3375473) (lf 8560117989505461846028) (lf 95118293049483)) (node (lf 12684992653) (lf 774698308261478416) (lf 12684992653) (lf 12684992653)) (node (lf 1044949476249747592) (lf 9298167906335885885470) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 891797947497889800) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 734173611149213724) (lf 114359276273686) (lf 14161436819)) (node (lf 134702322458773) (lf 1134990677302902808) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 783720900679024684) (lf 7852433429) (lf 7852433429)) (node (lf 68727329300565) (lf 1130531059885998102) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1677910037) (lf 878297596391964716) (lf 129757942218856) (lf 1677910037)) (node (lf 11584834534455200006170) (lf 810733698323644444) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 123156980039726) (lf 2056415) (lf 2056415)) (node (lf 17249042656) (lf 140749837656120) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 9076536749378697986056) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 138551552344176) (lf 8781713129760258621496) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9297933719155262193694) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 117661435084876) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 90169483231246) (lf 7527046286980976582788)) (node (lf 11745452175) (lf 7822320286348798918672) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323595) (lf 1135002771930857512) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 10403020812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 963856087935901724) (lf 8707908120375079010326) (lf 117110136283283)) (node (lf 65424633159703) (lf 8264925054926368129048) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151175) (lf 109962706092076) (lf 5839151175) (lf 5839151175)) (node (lf 974963) (lf 15838961772) (lf 974963) (lf 974963))) (node (node (lf 101165338640520) (lf 11678277678) (lf 7305658340891777351716) (lf 101165338640520)) (node (lf 9224227824150015983770) (lf 774704905331245084) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 7527172400960118521908) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1130531063107223622) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 1130538759688732742) (lf 548871)) (node (lf 221203) (lf 107214061568046) (lf 7305739405685070168100) (lf 221203)) (node (lf 4094009373) (lf 8264925057125391384604) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 9298059832039456702516) (lf 16980386013) (lf 16980386013))) (node (node (lf 22541129293831) (lf 3342661) (lf 8707610875103090622472) (lf 22541129293831)) (node (lf 1035927981531652258) (lf 6420151563962208682000) (lf 1153056756886061112) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 7895990176750040891422) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 8265096220299510841420) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750411) (lf 3383707) (lf 127552879132686) (lf 25840603750411)) (node (lf 16040452239) (lf 8265060158517142978576) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 954862082686615592) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598572) (lf 1130511268005314572) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235077) (lf 1134996726765027356) (lf 101166076067876) (lf 117108257235077)) (node (lf 101717107957911) (lf 8264952076524132401176) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 9298059827641410191404) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 16846323828) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597587) (lf 3391773) (lf 1130537662727225452) (lf 1597587)) (node (lf 990895282651873420) (lf 954873077803057219) (lf 1153056755543883812) (lf 990895282651873420)) (node (lf 516151) (lf 7822320292945868685340) (lf 516151) (lf 516151)) (node (lf 15101321375) (lf 963869283820683316) (lf 15101321375) (lf 15101321375))) (node (node (lf 684626317392527492) (lf 3359067) (lf 9076689871766028861448) (lf 684626317392527492)) (node (lf 1400875) (lf 85771570872336) (lf 1153035867104346182) (lf 1400875)) (node (lf 7047028807) (lf 819742001116659742) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 138553498501216) (lf 15638257863) (lf 15638257863))) (node (node (lf 1187857) (lf 10939924496) (lf 8781695092272004923406) (lf 1187857)) (node (lf 16308953267) (lf 6420169582758764707864) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 1008916274136809512) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040902830) (lf 828747553117241358) (lf 16040902830) (lf 16040902830))) (node (node (lf 47830836371475) (lf 963857187447529502) (lf 108863999754296) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 116558433779736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 8265105209906579554348) (lf 6510272537) (lf 6510272537)) (node (lf 958521) (lf 140748495478820) (lf 958521) (lf 958521)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 8559928836122088685576) (lf 13221568645)) (node (lf 319523) (lf 112163273179212) (lf 1153049059096592422) (lf 319523)) (node (lf 2105529) (lf 9298113862040845713436) (lf 2105529) (lf 2105529)) (node (lf 1925349) (lf 7896161326730020814902) (lf 1925349) (lf 1925349))) (node (node (lf 24740152582155) (lf 3309923) (lf 6789068428839538032652) (lf 24740152582155)) (node (lf 11068532865973856059404) (lf 9664004112) (lf 9076897090125446414440) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 117658348077086) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 1130484879457419272) (lf 7047028777) (lf 7047028777))) (node (node (lf 14026940557) (lf 918817891968114712) (lf 7305739396888977145876) (lf 14026940557)) (node (lf 134702591025331) (lf 7895918115857467949080) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329702032) (lf 116555749425192) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880243) (lf 1044920335634071572) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532423) (lf 109962102112296) (lf 127556637229126) (lf 118208171532423)) (node (lf 12416639157) (lf 6346391615862070296604) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 7896107279136445759534) (lf 761939) (lf 761939)) (node (lf 9445872513900345131228) (lf 1130511270958104632) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 114358336749576) (lf 2617434119)) (node (lf 1026919682631049378) (lf 963886874261880899) (lf 8560226100085774745656) (lf 1026919682631049378)) (node (lf 125907840344261) (lf 86868935114782) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 138551887888456) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293082253) (lf 3391859) (lf 8707800028486463782924) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 8264925050528321617936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 954857684640038952) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930667) (lf 1130531058946473992) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29139004497941) (lf 878296495806578716) (lf 6125057705276382412822) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 94568200896536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319253) (lf 7822230229749414133804) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 11141341222) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677893641) (lf 918841537910636588) (lf 130857722298476) (lf 1677893641)) (node (lf 2056381) (lf 954848888546983964) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 954858786031042606) (lf 2056395) (lf 2056395)) (node (lf 3227907) (lf 1130517868833275972) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 1130534362313244752) (lf 1106053)) (node (lf 1269899) (lf 963869282075697204) (lf 9076626836764408348708) (lf 1269899)) (node (lf 1548461) (lf 7527082315773431414812) (lf 1548461) (lf 1548461)) (node (lf 14832803997) (lf 918833287546896436) (lf 14832803997) (lf 14832803997))) (node (node (lf 40133852274697) (lf 3293511) (lf 8560117987306438590472) (lf 40133852274697)) (node (lf 31338833174565) (lf 7526956208386795044880) (lf 8781541999571487998020) (lf 31338833174565)) (node (lf 963880284776317062) (lf 7379508364282998194206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 963882477960216652) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3506559) (lf 17181032462) (lf 87420906365067)) (node (lf 1433745) (lf 117657408552976) (lf 1433745) (lf 1433745)) (node (lf 130306960629957) (lf 900819985864507432) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 1044920335097200652) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136348821) (lf 107212987236382) (lf 130852890460196) (lf 117110136348821)) (node (lf 135802505339063) (lf 7896026202248525037592) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 8265060173910305767468) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805928259766) (lf 2097307) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 1108016360619688046) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 109958679560259) (lf 8707691956389057855526) (lf 10551960965571011592206)) (node (lf 1564855) (lf 7896125283639350624284) (lf 1564855) (lf 1564855)) (node (lf 6510321745) (lf 109963377180726) (lf 6510321745) (lf 6510321745))) (node (node (lf 900803498022609030) (lf 3490139) (lf 1153035862943596552) (lf 900803498022609030)) (node (lf 11745468587) (lf 9297861653864642740240) (lf 9076843028238220197958) (lf 11745468587)) (node (lf 57729796874309) (lf 7822320294045380313118) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1008922872280514644) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 1153051256509267982) (lf 44531361882121)) (node (lf 33538930286629) (lf 85772107743256) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192777) (lf 954875276826345512) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 936833944174329870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615582834835) (lf 89620801781790) (lf 130854232637496) (lf 100615582834835)) (node (lf 1515577) (lf 138548666662936) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 1135001672419770412) (lf 6510256201) (lf 6510256201)) (node (lf 2056435) (lf 1130511269750145062) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 9002677715489687502856) (lf 11074183301)) (node (lf 1368227) (lf 14228676692) (lf 9076870032243798425638) (lf 1368227)) (node (lf 614467) (lf 9298167905236374257692) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 8265105215404137693238) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888517) (lf 3309929) (lf 108861046964236) (lf 24740957888517)) (node (lf 11611234445) (lf 6420241635954756255760) (lf 1153055660864077932) (lf 11611234445)) (node (lf 114912455598217) (lf 7896161313535881281566) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 738675560167014408) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 8707908119275567382548) (lf 1543675923)) (node (lf 103916265447589) (lf 810731499300388888) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 123152819290152) (lf 14295916691) (lf 14295916691)) (node (lf 8389566579) (lf 1130537656821645332) (lf 8389566579) (lf 8389566579))) (node (node (lf 7895918115861830975622) (lf 117660831105064) (lf 17181491270) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 86871887822876) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827037) (lf 7822338317239982850094) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 1044936279022436408) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 134149546344456) (lf 10134560903)) (node (lf 1368103) (lf 1135023662652096579) (lf 9076734934150581715000) (lf 1368103)) (node (lf 117111747289221) (lf 7379472335485979164702) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 8265105225299742343240) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3424633) (lf 9076842996352382992396) (lf 112710479093893)) (node (lf 34637770711055) (lf 98965710602256) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162573) (lf 1135001672419213352) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 1098963530357309448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 900805692213452828) (lf 8560036930209727168534) (lf 46732801187861)) (node (lf 34638441930791) (lf 774702706307989528) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 7527091331768779194412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980628) (lf 13154607172) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84122774184073) (lf 963864884028997667) (lf 134156391448686) (lf 84122774184073)) (node (lf 2056383) (lf 1134992876326158364) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1008901981559586862) (lf 6510321749) (lf 6510321749)) (node (lf 3416479) (lf 1130534361507938372) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1071984265065775208) (lf 1597573)) (node (lf 10478164998020038606868) (lf 963877534855512118) (lf 8707908128071660404772) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 8264952078723155656732) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 123157382692916) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 7674728314962298044424) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 8264825971336519286800) (lf 8560226106682844512324) (lf 57728185999399)) (node (lf 1646665) (lf 7896017198347805163550) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 117661971955796) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911371) (lf 734173610343907344) (lf 1153011674090078222) (lf 96217938911371)) (node (lf 3691421747) (lf 8265096187314162008080) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 963870381587218472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 1107970729880502284) (lf 7584211047) (lf 7584211047))) (node (node (lf 7822230220957885309074) (lf 810734798842003486) (lf 108862791794726) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 7822320290746845429784) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 117659287601196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913385) (lf 828752501791981604) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 5460866824533992112136) (lf 2483134469)) (node (lf 105014031999119) (lf 13690830915) (lf 7305793449980110340134) (lf 105014031999119)) (node (lf 12819292319) (lf 116558702215196) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 8265060179407863906358) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722763) (lf 3408225) (lf 1153049057083326472) (lf 9597722763)) (node (lf 15772016811) (lf 7526983229984559317008) (lf 9076843033735778336848) (lf 15772016811)) (node (lf 57729259970569) (lf 9298059819944828796958) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 9298167937122211463254) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080250834952) (lf 79172353941520) (lf 108861583835156) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 702645112269930520) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226405969936) (lf 1135019264605519912) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662138960) (lf 1130537656418992142) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118208171548823) (lf 94560953106467) (lf 108864805060676) (lf 118208171548823)) (node (lf 31339772715033) (lf 9298113859841822457880) (lf 31339772715033) (lf 31339772715033)) (node (lf 5704851481) (lf 7896017207143898185774) (lf 5704851481) (lf 5704851481)) (node (lf 1711436585663037500) (lf 1130533259983028262) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1105927) (lf 3375405) (lf 7674521149379438624776) (lf 1105927)) (node (lf 29140078370853) (lf 15033983072) (lf 7674728341350577111096) (lf 29140078370853)) (node (lf 1663171) (lf 810734797835272222) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 112163608428616) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 130851279847436) (lf 81000834017446539126980612)) (node (lf 12684992677) (lf 94567664025616) (lf 12684992677) (lf 12684992677)) (node (lf 936859236700815496) (lf 8265105202209998159902) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 1130504670667014152) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 91269531746326) (lf 14161191059)) (node (lf 134702591025301) (lf 954846689523728408) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 7527055302971760164908) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 1130493676490096662) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551422750854) (lf 138549404860456) (lf 134154378182736) (lf 7896026205551422750854)) (node (lf 516147) (lf 9297870667660967264284) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 9298077843139431333934) (lf 1810587) (lf 1810587)) (node (lf 210014103650366) (lf 1130534360702631992) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 6789140484234552836104) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 123158389456992) (lf 9003056044246666379320) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 7895981169550786134046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 9298167929425630068808) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 7305586271203111387150) (lf 7526974222789667537028)) (node (lf 11142328850567594852366) (lf 100065222246416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 954858784151683112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 140747891343368) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235091) (lf 10469531676) (lf 8560181045397803286550) (lf 117108257235091)) (node (lf 30239992635415) (lf 95667712540696) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 819749697698054188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 16846028880) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 828746454143238280) (lf 1135001675037114412) (lf 17181868148) (lf 828746454143238280)) (node (lf 1400987) (lf 94568469331996) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 7822239241346715402292) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1130538759554515012) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3227927) (lf 1130538761970434152) (lf 1597575)) (node (lf 121506572181645) (lf 918844280247222307) (lf 1153049058962374692) (lf 121506572181645)) (node (lf 16980091037) (lf 7896026204447548293148) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 8265096207105371308084) (lf 778327) (lf 778327))) (node (node (lf 110511187370119) (lf 3375445) (lf 1153029265873731592) (lf 110511187370119)) (node (lf 57727112224777) (lf 6346382602065745772560) (lf 9076843027138708570180) (lf 57727112224777)) (node (lf 40136939708425) (lf 100066161770526) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 123159664394326) (lf 7986798631) (lf 7986798631))) (node (node (lf 783705509597364358) (lf 878297594512916496) (lf 9076626824669780443150) (lf 783705509597364358)) (node (lf 12282405043) (lf 9298167898639304491024) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 918844280247222312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040935654) (lf 698139315632504846) (lf 16040935654) (lf 16040935654))) (node (node (lf 1237015) (lf 10940039198) (lf 130853024677926) (lf 1237015)) (node (lf 135802505322663) (lf 112160387203096) (lf 135802505322663) (lf 135802505322663)) (node (lf 712789) (lf 7896161321232462676012) (lf 712789) (lf 712789)) (node (lf 7986815033) (lf 1130533259848810532) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 78074452492296) (lf 4630814725)) (node (lf 999903581552459926) (lf 954875284275494988) (lf 8707908129171172032550) (lf 999903581552459926)) (node (lf 2105535) (lf 138548935098396) (lf 2105535) (lf 2105535)) (node (lf 140752589668560) (lf 117659958689846) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13624270987) (lf 3539297) (lf 1153052355618258952) (lf 13624270987)) (node (lf 59926403915789) (lf 9297870661063897497616) (lf 9003074085033454960744) (lf 59926403915789)) (node (lf 7047028745) (lf 8265060166213724373022) (lf 7047028745) (lf 7047028745)) (node (lf 7047258185) (lf 1130480481410842632) (lf 7047258185) (lf 7047258185))) (node (node (lf 114908697059465) (lf 702645109250031640) (lf 130851816718356) (lf 114908697059465)) (node (lf 93091568025196665124454420) (lf 7379409281792660979736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556881) (lf 917544) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 828747553519894548) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488019) (lf 107214061027368) (lf 130855037943876) (lf 100615985488019)) (node (lf 3825639465) (lf 1008889886931681304) (lf 3825639465) (lf 3825639465)) (node (lf 794649) (lf 8264961095818015064110) (lf 794649) (lf 794649)) (node (lf 141304224719085) (lf 1130538757541249062) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 91268592222216) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 16912769148) (lf 8560181064089500958776) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 10603528222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 9298077857433082495048) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3408241) (lf 8707691942095406694412) (lf 112710479093899)) (node (lf 15906349229) (lf 9297933711458680799248) (lf 15906349229) (lf 15906349229)) (node (lf 1044949476249731208) (lf 1134993975838375966) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 1130512367248523272) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 711654507528044572) (lf 127553416003606) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 6420241640352802766872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 9297942734051098345516) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 1130537656955863062) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 810742501865848876) (lf 130857453863016) (lf 31337759301641)) (node (lf 1564861) (lf 819740897712603164) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 11677859886) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 140754334187576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 1153011673687425032) (lf 13356032135)) (node (lf 100617059360903) (lf 5756068777307456864272) (lf 9003074058645175894072) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 6641611579735509680158) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 123158993305676) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3473789) (lf 91268994875406) (lf 1171471)) (node (lf 16040452267) (lf 8265042144118633463824) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 819754091852234792) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 16845471756) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321931657349) (lf 963856087936163868) (lf 9076843001849941131286) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 7379508360984463310872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 7822320301741961707564) (lf 7986667591) (lf 7986667591)) (node (lf 974935) (lf 16846258284) (lf 974935) (lf 974935))) (node (node (lf 101165338624136) (lf 11677491246) (lf 8560036937906308562980) (lf 101165338624136)) (node (lf 1548349) (lf 9297933718055750565916) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 109963242962996) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 1130533262130511942) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548875) (lf 3293453) (lf 1044949473161969744) (lf 548875)) (node (lf 1286299) (lf 878301994975412276) (lf 8560118002699601379364) (lf 1286299)) (node (lf 8389107757) (lf 783712104586002460) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 112162266251316) (lf 15101304989) (lf 15101304989))) (node (node (lf 40133315338247) (lf 3162439) (lf 9076545756577952743432) (lf 40133315338247)) (node (lf 1035923583015338118) (lf 6641512492847125954576) (lf 7674737355146901635140) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 8264925058224903012382) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 954875278705459276) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750407) (lf 3408255) (lf 130851414065166) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 918813496337596432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 963869282075574312) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1130512367516958732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 1134992876326379548) (lf 114360215797796) (lf 117110136316053)) (node (lf 135802102669491) (lf 810731503327019032) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 112161729380396) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 16509747227) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 140754334613612) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 963880277192015907) (lf 7305739406784581795878) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 900805694897848348) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1008905280094470196) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 1153030365385375752) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 7822122127965194256400) (lf 8707908146763358076998) (lf 3154485291)) (node (lf 4899528713) (lf 9297978755151535980574) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 16912449648) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 9664225296) (lf 9003056021156922195982) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 6715317487938654404632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 109958679560232) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 882790748645785614) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447049751) (lf 1008895937332641822) (lf 114361557975096) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 117657945423896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 712777) (lf 963864885774172204) (lf 712777) (lf 712777)) (node (lf 860217) (lf 140754334023716) (lf 860217) (lf 860217)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 1152999579059339272) (lf 10000375941)) (node (lf 352291) (lf 1135019267223158860) (lf 8781713119864653971494) (lf 352291)) (node (lf 140750240579768) (lf 8265105201110486532124) (lf 140750240579768) (lf 140750240579768)) (node (lf 1990885) (lf 8265096208204882935862) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3342691) (lf 8559955859918876213260) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 1008885487810969616) (lf 1153055660595642472) (lf 90673421238057828838834188)) (node (lf 114912455614601) (lf 123155906297886) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 698140414741495816) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026940553) (lf 10200834072) (lf 9002839851673342902292) (lf 14026940553)) (node (lf 99517816152213) (lf 8264852997332330070040) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1135023662652096552) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 1130531059751780372) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 112155286634531) (lf 129755660517446) (lf 118209782210711)) (node (lf 101717107974297) (lf 6420178592157042720796) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 900815590502498350) (lf 778315) (lf 778315)) (node (lf 9445872513900345131196) (lf 1130512370469748792) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 127552476479496) (lf 4764917767)) (node (lf 1026915284114751620) (lf 1008922871206674499) (lf 8707800052675719594040) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 1134993975837786142) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 7896161336625625464904) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 3539315) (lf 8707908114877520871436) (lf 112710479126669)) (node (lf 1433647) (lf 9297942718657935556624) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 963864884028997672) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 1130533257969762312) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 6789140491931134230550) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 7822194189957278826520) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 8264952087519248678956) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 16845684774) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825410069) (lf 11543085091) (lf 134156257230956) (lf 3825410069)) (node (lf 1564851) (lf 963856087935942684) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 9298113871936450363438) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 1044942876092203076) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1130537660848177232) (lf 1138821)) (node (lf 1286173) (lf 12214362166) (lf 1153022670682914852) (lf 1286173)) (node (lf 1548445) (lf 98966515908636) (lf 1548445) (lf 1548445)) (node (lf 16980353229) (lf 9298077846437966217268) (lf 16980353229) (lf 16980353229))) (node (node (lf 40134926082057) (lf 3342663) (lf 8707691939896383438856) (lf 40134926082057)) (node (lf 22542605918217) (lf 83572547584016) (lf 9002902928456405270596) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 7527082316872943042590) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 9298122895628379537484) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 3539327) (lf 6125057700878335901710) (lf 96216999387275)) (node (lf 1417361) (lf 123154966773776) (lf 1417361) (lf 1417361)) (node (lf 121509793800333) (lf 918834384642424872) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1130531059214909452) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 774708756708950046) (lf 135250937036836) (lf 117110136283269)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 918828889500385324) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928128694) (lf 2097403) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 1130538762373087342) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 1135017068199903304) (lf 9002839861568947552294) (lf 10551960982613777399830)) (node (lf 1564847) (lf 8265060165114212745244) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348688) (lf 7896107283534492270646) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900803498022609028) (lf 3539291) (lf 8707908112678497615880) (lf 900803498022609028)) (node (lf 11611234443) (lf 6346391609265000529936) (lf 9003074066341757288518) (lf 11611234443)) (node (lf 44535120437257) (lf 7896107270340352737310) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 9298167936022699835476) (lf 16577781959) (lf 16577781959))) (node (node (lf 1224988445433233416) (lf 963849490866397200) (lf 9003083042754686468110) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 7822122132363240767512) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 963882476215304232) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 1044920335231418382) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118207768879251) (lf 107212987826206) (lf 134152767569976) (lf 118207768879251)) (node (lf 31339772813353) (lf 7896161310237346398232) (lf 31339772813353) (lf 31339772813353)) (node (lf 794709) (lf 7379508373079091216430) (lf 794709) (lf 794709)) (node (lf 2056427) (lf 1130512369261789222) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3375401) (lf 82472499068936) (lf 13221666949)) (node (lf 1400995) (lf 14362001475) (lf 1153052357631524902) (lf 1400995)) (node (lf 680003) (lf 1134992876326748188) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 963870383332311094) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932933) (lf 3178861) (lf 114358605185036) (lf 42333143932933)) (node (lf 15906218155) (lf 6641602564839673528336) (lf 1153056760509939822) (lf 15906218155)) (node (lf 128106595131529) (lf 8265096195010743402526) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 747682759421771784) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 82814444134824463330082835) (lf 954870333587488792) (lf 9003056024455457079316) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 900803493189976088) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 1135030259721961512) (lf 16309215443) (lf 16309215443)) (node (lf 7852679253) (lf 1107970730417373204) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551489900690) (lf 123158389325864) (lf 127557308317776) (lf 7896026205551489900690)) (node (lf 516157) (lf 7822131141761518780444) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 7896125293534955274286) (lf 1810643) (lf 1810643)) (node (lf 210014640652382) (lf 1130531062167699512) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 135249057988616) (lf 11208302727)) (node (lf 30239724216359) (lf 117655261069379) (lf 1153035866164822072) (lf 30239724216359)) (node (lf 125907840311429) (lf 7527046288075924013086) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 963880278936961096) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3449251) (lf 1153049057351761932) (lf 112711552835717)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 900815587817930792) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 1130537656016338952) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840614172431630340) (lf 900827138327379996) (lf 7305739397988488773654) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 9297933715856727310360) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 7822239236948668891180) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980596) (lf 16845930564) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715094462613) (lf 94568939651116) (lf 135255903092846) (lf 101715094462613)) (node (lf 1466539) (lf 6420241642551826022428) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 9298167915131978907694) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 1098986071620747332) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1130534363923857512) (lf 1138823)) (node (lf 10478164998020038606860) (lf 100066497790006) (lf 8781695104366632828964) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 810733702350274588) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 12080513076) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869320014209030) (lf 3490125) (lf 8560172030501967134728) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 684626315713904656) (lf 9002947964452679057476) (lf 57727112241161)) (node (lf 44535120453701) (lf 8264952079822667284510) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 123159530176596) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 711647910458277904) (lf 8560036925811680657422) (lf 96217938911367)) (node (lf 7717953587) (lf 954842293356625936) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 1008906378532012072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856897071) (lf 1130538755796418572) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230218758660702340) (lf 819741998096760862) (lf 114360350015526) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 7896107267041817853976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 123156845821996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974965) (lf 882795697320525860) (lf 974965) (lf 974965)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 76974940848136) (lf 4630618117)) (node (lf 122606218043535) (lf 13691805772) (lf 8560181054193896308774) (lf 122606218043535)) (node (lf 12819226783) (lf 117658213859356) (lf 12819226783) (lf 12819226783)) (node (lf 123709958095056) (lf 918834387058524214) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476770955) (lf 3473761) (lf 8781713103371979554824) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 86871082516496) (lf 1153049061915164752) (lf 8633859947400709554314)) (node (lf 7047094345) (lf 112160789856286) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1135024762163953750) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 107212048302096) (lf 114359142055956) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 711652306692849688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078722576) (lf 14227767336) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792527921232) (lf 140747891392526) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 100615582834823) (lf 94568939094056) (lf 114362363281476) (lf 100615582834823)) (node (lf 3825655849) (lf 8265105198911463276568) (lf 3825655849) (lf 3825655849)) (node (lf 696345) (lf 8264952088618760306734) (lf 696345) (lf 696345)) (node (lf 1711436585662906428) (lf 1071947981182058534) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 8559964864919107715080) (lf 1006706695)) (node (lf 55528357437477) (lf 1335408) (lf 8560172056890246201400) (lf 55528357437477)) (node (lf 1728707) (lf 819741997224230942) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 7822338331533634011208) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720907) (lf 3244399) (lf 135249326424076) (lf 86321394720907)) (node (lf 11611185293) (lf 7822194185559232315408) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 963857189192777758) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 882790748243132424) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 83570400452632) (lf 101165136543766) (lf 12013723795)) (node (lf 103915996881045) (lf 963853888912687128) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 95669054717996) (lf 7852433477) (lf 7852433477)) (node (lf 7852564533) (lf 1130512368188047382) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 138551552344104) (lf 135253889826896) (lf 1253401)) (node (lf 516139) (lf 774704900767809564) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 116559910174766) (lf 1827027) (lf 1827027)) (node (lf 1720439936224313406) (lf 1130537659237564472) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8560027915313891016712) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 138549404860528) (lf 9076843020541638803512) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 8264916051025648255006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1135017065582559304) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 8559964868217642598414) (lf 7527046280383705464964)) (node (lf 11142328850567594819598) (lf 7527172381168909221904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939107644646129676) (lf 963865983540641832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 698136016963354636) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626131) (lf 13087506460) (lf 8560226081394077073430) (lf 99516339626131)) (node (lf 65424633258023) (lf 7822203197156533583896) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 9297978762848117375020) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135041811574325428) (lf 15570526312) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84122707067016) (lf 1135014320024813612) (lf 17181884534) (lf 84122707067016)) (node (lf 2056363) (lf 7895981168451274506268) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 7896026217641687826484) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 1130517868967493702) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 3277079) (lf 140753058881640) (lf 1204363)) (node (lf 846763051944411276) (lf 918844280247222339) (lf 9003074047650059616292) (lf 846763051944411276)) (node (lf 1564735) (lf 8264961085922410414108) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 954862084565925940) (lf 6376054815) (lf 6376054815))) (node (node (lf 84122371432581) (lf 3424599) (lf 7674737322161552801800) (lf 84122371432581)) (node (lf 57728185999369) (lf 6420169578360718196752) (lf 1153049061109858372) (lf 57728185999369)) (node (lf 5436416071) (lf 7822239229252087496734) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 14362214486) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908618) (lf 900799095143686160) (lf 9076689875064563744782) (lf 783713206245908618)) (node (lf 12148170899) (lf 1134986279256981520) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 13422362664) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 10403037198) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650343447) (lf 10603749406) (lf 135251071254566) (lf 30238650343447)) (node (lf 135801968320663) (lf 7896125281440327368728) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167513) (lf 8265096202707324796972) (lf 5839167513) (lf 5839167513)) (node (lf 974905) (lf 1071946881670430756) (lf 974905) (lf 974905)))) (node (node (node (lf 9463472261) (lf 3227941) (lf 6051171642093026263048) (lf 9463472261)) (node (lf 999903581552459918) (lf 963882476215304259) (lf 8781695105466144456742) (lf 999903581552459918)) (node (lf 1548473) (lf 7896161312436369653788) (lf 1548473) (lf 1548473)) (node (lf 140752589652176) (lf 123157516910646) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624500363) (lf 3162467) (lf 1153056753664835592) (lf 13624500363)) (node (lf 11068316684945203691532) (lf 774698303698042896) (lf 1153051262549065832) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 918821192918990878) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161865) (lf 698136016694919176) (lf 7584161865) (lf 7584161865))) (node (node (lf 14026940559) (lf 711652308504789016) (lf 134150351650836) (lf 14026940559)) (node (lf 93091568025198314593222676) (lf 7526983234382605828120) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085524113) (lf 16912449576) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662547) (lf 1130504671472320532) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 100059182333987) (lf 135253084520516) (lf 118208171532435)) (node (lf 3825639449) (lf 9298167903037351002136) (lf 3825639449) (lf 3825639449)) (node (lf 598041) (lf 7527172397661583638574) (lf 598041) (lf 598041)) (node (lf 141304224719037) (lf 140748629696550) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 101164197019656) (lf 1543626759)) (node (lf 99517413499013) (lf 16912449603) (lf 8707755016679445807160) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 954849988058611742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 117661166649416) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3457393) (lf 9002839847275296391180) (lf 112711552835723)) (node (lf 15906218125) (lf 7379481334988652527632) (lf 15906218125) (lf 15906218125)) (node (lf 1663051) (lf 900814488306286632) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 936833943771676680) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 878288799225069596) (lf 130851950936086) (lf 1220629)) (node (lf 9002857885867424759972) (lf 6641602569237720039448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 7379508371979579588652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576213) (lf 1107970730551590934) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910025) (lf 819749701120606252) (lf 134155988795496) (lf 1677910025)) (node (lf 1548467) (lf 900805692213231644) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 138550143057966) (lf 1728715) (lf 1728715)) (node (lf 3187075) (lf 891820488761327684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 6789149491433807593480) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 5829855753602429288464) (lf 1153051259327840312) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 7379481342685233922078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 13691125836) (lf 16443613413) (lf 16443613413))) (node (node (lf 17043571204107) (lf 3506557) (lf 101164599672846) (lf 17043571204107)) (node (lf 12819226791) (lf 9298059812248247402512) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 900818886352863272) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1130494775330652172) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339658901) (lf 89620667564060) (lf 1153052356557783062) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 7527082313574408159256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 7896107278036934131756) (lf 5839052823) (lf 5839052823)) (node (lf 974903) (lf 15973179502) (lf 974903) (lf 974903))) (node (node (lf 1269787) (lf 13087653934) (lf 8707610890496253411364) (lf 1269787)) (node (lf 4094074925) (lf 95667980976156) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 7822320306140008218676) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 1071965573368102982) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548883) (lf 3244303) (lf 1130531063778312272) (lf 548883)) (node (lf 1302683) (lf 12080144436) (lf 8707691955289546227748) (lf 1302683)) (node (lf 8389107741) (lf 9297942725255005323292) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 7822338320538517733428) (lf 14832804045) (lf 14832804045))) (node (node (lf 40134925950981) (lf 3211591) (lf 1153012773199069192) (lf 40134925950981)) (node (lf 1035927981061849222) (lf 6715299469142098378768) (lf 8560181070686570725444) (lf 1035927981061849222)) (node (lf 127007083520135) (lf 783713204097630238) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 9298113888429124780108) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961376916589078724614) (lf 3441023) (lf 134149948997646) (lf 9961376916589078724614)) (node (lf 1433773) (lf 9298077826646756917264) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 1008905279020367912) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930401964) (lf 936833944040112140) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 127554355527716) (lf 99516339626117)) (node (lf 105015777091751) (lf 7527091320773662916632) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164759) (lf 7822338316140471222316) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805189939383) (lf 16510050422) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3473693) (lf 1099009161364930670) (lf 1089541)) (node (lf 1302559) (lf 963880277192015939) (lf 7674674288259443916838) (lf 1302559)) (node (lf 516143) (lf 112160655638556) (lf 516143) (lf 516143)) (node (lf 123160269340830) (lf 9298167918430513791028) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 900799099506311300) (lf 3440987) (lf 8560226073697495678984) (lf 900799099506311300)) (node (lf 3020251147) (lf 8264843985735028801552) (lf 8781695123058330501190) (lf 3020251147)) (node (lf 57729259986953) (lf 7527172388865490616350) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 963886876006727764) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 13087408144) (lf 9076842997451894620174) (lf 44531361898509)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1135017065582231592) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 1130511268139532302) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546404981246148614) (lf 1008913529518686238) (lf 127555697705016) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 123155503644696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839069209) (lf 1008900882047959084) (lf 5839069209) (lf 5839069209)) (node (lf 1693418338862825528) (lf 828753601303609382) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 81372987424776) (lf 11074117765)) (node (lf 417827) (lf 1135019264605519939) (lf 9003074048749571244070) (lf 417827)) (node (lf 565315) (lf 963856089681149980) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 954863184077553718) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3178857) (lf 91268860657676) (lf 42333143965709)) (node (lf 11068532865973856010252) (lf 79172353720336) (lf 1153056760107286632) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 10604118046) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 10402988040) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 936828446616682632) (lf 10201096216) (lf 9076626827968315326484) (lf 936828446616682632)) (node (lf 134702322573477) (lf 711652311524687896) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 1008923970718318632) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 1130533258775068692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 112163272884264) (lf 130855172161606) (lf 118209782145159)) (node (lf 12416639129) (lf 6641539521041959993372) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 9298059828740921819182) (lf 778267) (lf 778267)) (node (lf 9445872513900345000124) (lf 936849887965347896) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 129751499767816) (lf 4765048839)) (node (lf 1026919682161262724) (lf 116555749425219) (lf 8781587028970692018232) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 6420241643651337650206) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 954873079682203720) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 3252619) (lf 8781695091172493295628) (lf 112711552868493)) (node (lf 61026049810471) (lf 7379508356586416799760) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1008900880973791272) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 1071941932593037320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801155093) (lf 783712101566103580) (lf 8560027923010472411158) (lf 46732801155093)) (node (lf 1499191) (lf 7895981166252251250712) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 810742498443296812) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 12349300792) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3825410057) (lf 11544059948) (lf 135255768875116) (lf 3825410057)) (node (lf 1564843) (lf 1008892084880736284) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 8265105211006091182126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 1130531062973005892) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1130538760359821392) (lf 1204357)) (node (lf 10478020865789331144716) (lf 954863182198366262) (lf 7305793448880598712356) (lf 10478020865789331144716)) (node (lf 2072765) (lf 7822230220953321111580) (lf 2072765) (lf 2072765)) (node (lf 14832738461) (lf 116560312827956) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760533807327459983364) (lf 3375437) (lf 1153022668803866632) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 7822104113566684741648) (lf 9076689904751377694788) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 98966650126366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1008918474234003532) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 684626312694005776) (lf 6789140487533087719438) (lf 87420906365063)) (node (lf 11678351504) (lf 9664593936) (lf 11678351504) (lf 11678351504)) (node (lf 130305886822541) (lf 12214255656) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211051) (lf 1130533258238197772) (lf 7584211051) (lf 7584211051))) (node (node (lf 6641530511650192507012) (lf 783715955963707422) (lf 17181212708) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 819738702581776408) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 9298077842039919706156) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805122822326) (lf 747687708499165220) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 1130538762775740532) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 1135017065582231619) (lf 9076626837863919976486) (lf 10551960982613777399822)) (node (lf 1564831) (lf 918820093407363100) (lf 1564831) (lf 1564831)) (node (lf 141302345490641) (lf 112162400469046) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1138699) (lf 3318163) (lf 8781695088973470040072) (lf 1138699)) (node (lf 15772000427) (lf 6420178585559972954128) (lf 8707908152260916215888) (lf 15772000427)) (node (lf 7047028805) (lf 8265042151815214858270) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1135023662652325972) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023080250851340) (lf 1008895936393117712) (lf 82473304375316) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 7895909108658213191704) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 1008918473160097832) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171752) (lf 1130531059349127182) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 87421443301511) (lf 1134993975838007326) (lf 135252279214136) (lf 87421443301511)) (node (lf 31339772813337) (lf 8265096191712208519192) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510256153) (lf 98967723868206) (lf 6510256153) (lf 6510256153)) (node (lf 2072701) (lf 1044926383417786406) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3408169) (lf 6051207670890045292552) (lf 13221798021)) (node (lf 1466531) (lf 14362894422) (lf 1153056755678101542) (lf 1466531)) (node (lf 1614019) (lf 774706000279437342) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1008906379606097974) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3195245) (lf 127552744914956) (lf 42334217805837)) (node (lf 95119232770189) (lf 7379472327789397770256) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 954849989938020382) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638249672) (lf 1130494775062216712) (lf 15638249672) (lf 15638249672))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 9076843000750429503508) (lf 10134659219)) (node (lf 101716973625493) (lf 918817891967893528) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 138546787516456) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 10403102742) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026202252887867526) (lf 10939662376) (lf 129756331606096) (lf 7896026202252887867526)) (node (lf 499755) (lf 8264852999531353325596) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 8265060175009817395246) (lf 1810635) (lf 1810635)) (node (lf 210014640652350) (lf 1130533261190987832) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 17180983304) (lf 13355786375)) (node (lf 30239321546759) (lf 1135024762163740739) (lf 8707908139066776682552) (lf 30239321546759)) (node (lf 8412670172896167502018) (lf 94568603549726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 9298122893429356281928) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3187075) (lf 82472901722126) (lf 112711552966797)) (node (lf 11142112669538808283150) (lf 8264952072126085890064) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947140) (lf 918829986595848232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1107970729612066824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 918820090991370268) (lf 7674674279463350894614) (lf 86321931657363)) (node (lf 65424767508519) (lf 6641611576436974796824) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 7896026213243641315372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513849524) (lf 13288824902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101715094462601) (lf 94565516730412) (lf 17181818990) (lf 101715094462601)) (node (lf 1466523) (lf 7379472334386467536924) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1135002771931398190) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 1130537660042870852) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1130537662458789992) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 107214598438966) (lf 9003056033251550101540) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 9297969746852769595420) (lf 12684992669) (lf 12684992669)) (node (lf 794719) (lf 138550545711156) (lf 794719) (lf 794719))) (node (node (lf 79791760605869320014209028) (lf 3178833) (lf 8707745983091911983112) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 5829873768000938803216) (lf 1153035866970128452) (lf 31338833158153)) (node (lf 4899528773) (lf 810734801861902366) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 14227996756) (lf 7449927719) (lf 7449927719))) (node (node (lf 6420178585566483398790) (lf 878288798419763216) (lf 8560117990604973473806) (lf 6420178585566483398790)) (node (lf 3691405331) (lf 9298113855443775946768) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 100063074762792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 140747891376140) (lf 7584210991) (lf 7584210991))) (node (node (lf 7822230220957683957892) (lf 900806791725080606) (lf 127554489745446) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 900803495874592792) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 11543642156) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986913337) (lf 1130512369127571492) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 8559919828922833928200) (lf 2483200005)) (node (lf 855771350710796430) (lf 954875276826345507) (lf 8560226090190170095654) (lf 855771350710796430)) (node (lf 1564857) (lf 123155772080156) (lf 1564857) (lf 1564857)) (node (lf 140752589668572) (lf 9298077847537477845046) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624254603) (lf 3490145) (lf 9003074032256896827400) (lf 13624254603)) (node (lf 1417261) (lf 7822131135164449013776) (lf 1153055658985029712) (lf 1417261)) (node (lf 5436416009) (lf 7822338308443889827870) (lf 5436416009) (lf 5436416009)) (node (lf 7584161895) (lf 1135030259722092640) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731956877) (lf 1134986279256612880) (lf 127553281785876) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 6346391613663047041048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 14362001448) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 16845537300) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879239) (lf 107213926793256) (lf 127556503011396) (lf 118207768879239)) (node (lf 3825655833) (lf 963853890657894424) (lf 3825655833) (lf 3825655833)) (node (lf 794697) (lf 100067235512366) (lf 794697) (lf 794697)) (node (lf 1711436585126035516) (lf 1130534359494672422) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1543577607) (lf 3457325) (lf 8707538817509052563464) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 917571) (lf 9076680890955053170744) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 900806791724859422) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 7896125307828606435400) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3285391) (lf 17181016076) (lf 112709673787531)) (node (lf 15906218149) (lf 8264916043329066860560) (lf 15906218149) (lf 15906218149)) (node (lf 1044945627757707400) (lf 1008893185466564638) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1130511267736879112) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 1134990677303123992) (lf 108861718052886) (lf 14161207443)) (node (lf 134702859460757) (lf 1008889885857480728) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704818709) (lf 7822203208151649861676) (lf 5704818709) (lf 5704818709)) (node (lf 7852433461) (lf 1044920335768289302) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 783720896249823267) (lf 17181573200) (lf 13745439023113)) (node (lf 417835) (lf 783712100156768284) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 117659421818926) (lf 1827019) (lf 1827019)) (node (lf 17249050849) (lf 1130538758749208632) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8707601867903835865096) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 138546787516483) (lf 1153049060304551992) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 774706004842872862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 116561923440716) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 9076473702282449567758) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 109960827043856) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 1008901980485435432) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 1130484879725854732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 1153035863883120662) (lf 117108525670547)) (node (lf 65424633258007) (lf 7895990173451506008088) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 7527172396562072010796) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 16846225512) (lf 2023543) (lf 2023543))) (node (node (lf 101165338640532) (lf 819750800632234030) (lf 6789149506826970382372) (lf 101165338640532)) (node (lf 2056347) (lf 8264916049926136627228) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 8264961099116549947444) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 1044943975603830854) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 140754334580840) (lf 1335435)) (node (lf 990878240020267148) (lf 13422362691) (lf 1153051257985663012) (lf 990878240020267148)) (node (lf 4228309039) (lf 7527172387765978988572) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 9298113875234985246772) (lf 778271) (lf 778271))) (node (node (lf 110511187370117) (lf 3211609) (lf 8560181037701221892104) (lf 110511187370117)) (node (lf 10920940896786378440740) (lf 6641530507245635469328) (lf 8560226107782356140102) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 7896026205547059920926) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 138552827412566) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908614) (lf 918813493921603600) (lf 1153035863346249742) (lf 783713206245908614)) (node (lf 16308936883) (lf 5829873772398985314328) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 954873077803057192) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 16845488142) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 13087522846) (lf 17181229094) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8265060162915189489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272585) (lf 954857686519414828) (lf 6510272585) (lf 6510272585)) (node (lf 958569) (lf 1130534359360454692) (lf 958569) (lf 958569)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 6124958618387998687240) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 1008918473160097859) (lf 9003056034351061729318) (lf 8191210140077751713934)) (node (lf 17248526521) (lf 8265096193911231774748) (lf 17248526521) (lf 17248526521)) (node (lf 106994141370981130044981282) (lf 12214730806) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 78074720927756) (lf 7453250302387237781643)) (node (lf 11068532865973856059428) (lf 900799095143464976) (lf 9076870068527682142312) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 9298077834343338311710) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161833) (lf 1130481580922486792) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731940489) (lf 783709901133471768) (lf 135249863294996) (lf 9731940489)) (node (lf 101716973740197) (lf 86871619387416) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912656949392) (lf 963886874261880872) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662515) (lf 1130512368053829652) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145171) (lf 100066497314856) (lf 17181474884) (lf 118209782145171)) (node (lf 3825541145) (lf 1134990677303492632) (lf 3825541145) (lf 3825541145)) (node (lf 12691792315561036808216) (lf 109962840309806) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224653501) (lf 140754334040102) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 107761266884616) (lf 2617368583)) (node (lf 125906229502117) (lf 16913031292) (lf 8781541992974418231352) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 963857187447570462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 123158724870216) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3482023) (lf 9076626823570268815372) (lf 86321394720901)) (node (lf 130303739076749) (lf 95667175669776) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 918828887084204072) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1130517864806744072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 89620666974236) (lf 135249997512726) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 7379472332187444281368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 7527082324569524437036) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 11007123492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410071) (lf 878301994438541356) (lf 135255500439656) (lf 3825410071)) (node (lf 1548459) (lf 918820090991149084) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 7896161322331974303790) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 1130512371275055172) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7674593206973476683784) (lf 1122313)) (node (lf 127005875298439) (lf 684626310882066448) (lf 9076870042139403075640) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 95668115193886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 138552156323916) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204103) (lf 3539325) (lf 108861181181966) (lf 17043571204103)) (node (lf 11745419407) (lf 112159850332176) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 918833285130780712) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 828747552983023628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 85769423708188) (lf 1153056754604359702) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 98966247473176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 8265042159511796252716) (lf 7986667543) (lf 7986667543)) (node (lf 7986667575) (lf 16846274670) (lf 7986667575) (lf 7986667575))) (node (node (lf 237595) (lf 1008901984982138926) (lf 9002758795676143108132) (lf 237595)) (node (lf 4094074909) (lf 7822203199355556839452) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 7896107282434980642868) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 1130534361642156102) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p36855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc43453d3855602e408b53d18ece1f1a07cc14f032103de07b800d01f14c062199300a79f181c2308512a79b0804210819d04594f2e3bd87cca793101437787b68477081c11d52e18bf21b9c97053c783fe156410947c98c1a1f220ccc7a90f8e1f2439d867d0cb9064e0c9800f033102b612480410d0a0d4413340ab815a002c05553b3809a11c29d7c54f0046005c2c985910d5a12328a9c01d002e189408c40fd81fa2cfa3f0c7f90fbf00243f087dea1df02dc27d80f4823f01e408f4f4f8c5a1f4c40fd2d711611246476881e823f11442c686ad0921021633c846e8103015c02c805b00aa014c04090ff22ae464c17f824b2782470c04286af23921e6c8d1838d050102169e091c304964ee414491a3073a1e6c8e440818246015c02c805500a611440408f4f21de454c17f86b1023e12449bc8625086608ea040c12b00b2015402980812202465417f86b127824ee4041d1cd0f4a4692040c08301020214091805900aa014c9d786b127724ecc9e493c1278e440a9d9c6b127720bfc9d993c78f4a43f29dcc24b278d4ece12586b105fe440c26193b327714f269bc86b108a2047c0e28490a78f0e3414353b3a7660a1a9e2c4c30d9d15962af85650bcd4f0e3528286a783092c3528284a77f19dc36453bd86460fe29ddc6070a2d4ee622884c30d46123a9dbc799245d4ed63d2879d24814ace18d83a0a4d74acc931879924d54ace3d2879d2565449e0a781cea2374ec489387a522354ece0dc8b4ca7631e743cc911690d7235c43553af80a64e7c8cb84512762124435693aea763014c9cf91970b1a4ebe3cc919ca75b113c124804f00494eae2828540a753151c2f353a7897e4e729d2c67f0a1611da9d1c687009e11ca440c8af11014e86478883aa73f130c9cec6a327214e6e0a883f8a733012c1ac8194817f082c05f539785fa0bdc1fc48a191ae22829cac0bb0231122e228848aa7231144246538788a24e4245dc3470d0a1cfc3b947f3906e18b43f988ba905b4e1c41653938daa1c6a9c8c6b109194e3e3578286a71b05540e4538b829e07229c4c5370c6920a63028828a70f240c4584189831205dc012538582e6060c01253838ca61db2110c60b04414e06303856ca6ff1144248537da6c218b29bdc4510d6212429afc20526bd4de612586b105114dde30085370a254dd62a385729007239c401535d840a4d729b9c87f102b235c40a48d191ce23429b8c73b0ed54dbe3008512a6db1ea43e4536b91e221ea9b4c6b1050d4d9e46888e710f94d9641188b2a6c723dc42a5361a5ba22ca9a8c20526a14d7e307935d881a088a9adc881115e20fa9acc60d0a314d5e43d88f1113d4b5630792d4a6ab218c4768824a6a318449a8535390f623c44645327840e082c08c46d18a6e1b4473087211b7e1c5c2219326a6a3106c111534f8ea610043da534d8d7e3472975d33f0e612f7643188ed11f12406480890310bd2e5e35086c691eb19043c546d191ea1f5c29b862f0c5218042218441060e1b3c3688bdd234e2e5c61092d125d6062c1df85b51a3d4bae7ba832704464b44975850902fa47643748b9897bb1e947b38b970d7e2f746938cdd04461ba428491a8972f3094968817d03162e5c2da8e66945b1e7c3d191a68da31b3c51693270da24d246fd87531cc51b4636786d10eda1cec9a5d34b234e1e748ef534b8f4a1e648d746d18d9e1904322865f0d061a1433e876f0da21e948d491830e4e34946c082531c011b462a984e5234e3dd47bb91b70f3a111c22c91df10f61e243f085770a8e227c2f385bf09f60efc1118bdc8d9f1b3c32086d0a64f46ac3d187a523d64c9c8ed4a2da6864d14368876d269237ec3a98a2ca69346b43d291dc945b28b46938d8304c64d1e1dd825323054d1632686530e354d0e32086430e354d063f888fca62b1a9c3c548f58a6e1f5c47a84071cc51fd648086bf0fea236439948f58a6e1f5c730851d060e347435f8e63262a35e43f5c8f50dd21fac46d8734a67f240448188d8a67b0c1c63548dda6261ba447d87310fdf1fbc46e531388064c4a99dc42326730ec498353378fa24cd696b88f2a6672414998d2dd263f0ffc98f532f87524cb61f68304a65703ac1115329849a093c1fc53278cee1b42992c4e10bcd4c8e3d484190dfe1f2a990c6bf0e654c7e2fe87530f6904be3f7880d025d208e47b8822847b045411e531d82ae08ea430c8f710c14c6e22984550bcd4b7e96f8734a6331ed40ae87490add4c5e37482c2a62b398c6bc93138bfa1ba43db531186364c3e155841107f14c360ff85fd04254c2e209817d25a14c26111821f08260652983c31306fd4c162fe87b4a60706140fd5301840e06c411d52ff8cee1b1a97ec68308e94bee41c92f991de2102391c71722091c86390864b0e45047608e8015023d22f638b877d0f9d1f763ee88bd0c7d4bde0da81f8a5eb1f4c17992f39212217646f885ca5e31c5c977c61f0fa54bb60c281f6a5d74b549688b5f02fa3572974c2f311b221664818858a5cf053c01252e5840e08f2971c5470add4b8639887b725bf236c96ec8f711e94b6e481882ca5b3242c41ac8b910694b5e4818900a5ab08140778829882e088a3f8c7f11051202e41188f710154b4e32986430836184496882210f9605f43b84221840a05fc11052d1840a0882967c4df0a21) (ReplayFast.packedGroup 6 0x1aa49c854b78cfe52da988c431262154561938194aa2701b4a4d484b90ea212aa63c293298d54462e6858eaa1f138428b438187020fe2a86c06902725422a85c6a70f114fce9f986c49e9f185c7a755098146003408d538f84960e749c7550784960e3c3578282850f092c143828507024e5a385c60f0e15526e125949aa8d7111c332946a914f1124453537b80f64deaa3ac1530bcd50f6a3a87888acf159ca1e445f888e117a13bc24304ed531e1218691298d52c636c94b0aa0b10541fc5483848652cc1769482851301dc125839d0511524e33e9492a6d3092c9b455038056078c04948a78afa11fa44ec5c9113a23b44535369871a4da2a4dc6af293554063578788a9ff1b5c2f354fd8f761c02a7dc87b012553e60a581d9034d53be0f894ee8b0716242c154f788a201e42c6848ea9eb181c2b754f38d461236228806f0919233e47888ce91ab239c46a54f1803a0482a77c03f015121b6481886d07b11b3635086cd0c8a1e2aa76c14b03b2155c01c816ca9d7192c36454e9a9a652caa73d4e3011d535e2be94d6a9cb19d404a54e38ffa21d4446847b889211eaa6bc44905221a74a6b836d290d538639d878aa9bf114435184c7091953761259368908b211408454db83d602a29e1c24b278515d601f80a28ae315c42e6857488eb113c23a54d98d3a019c22483b70b52521ca6bd47b08fd535623e94d38212201c44454d18c16087aa67c677294d53362ee94cb8bae163aa64c6a5099a528240bc0390aae052c22f81a710f223bc40b54c786da09daa5bc44f009252daa62c2f907f10d361a6834107f10b861708702a9871b4c37954c18296069aa5fc2ff278152f63278651004952ee172811aa8f751ec44554b9803a003c07854b78a1e11caa5ac50d09fe179a2c1c5830bcd52ce34a847ca9630be416680b9056952be02d8698a95b1cfc1fc54ab872a0e6c1fc48bf91e222fc31f47c18e021c143e093d4a95319d4a53c6a10d9152961258286a9471a8c25f94a18cf21b32a4fc87b011d527605981370235503604787fd10ea2234a0440978486016434d940c812b1b543824001812a000404b549b871e0a1aa4cc447005e117a893c1ed224d525e34f871ea92b51c438054938e761eec3b55491904620ba9fac2b307f121ee9fa887aa91f00bc2cb548d84861a6c1bc8276a9171cec3c454898d4a1b22a43c2430d3a09daa42c6a52771520e445947b04e91a6622486990af611faa40c301278151fe2bb878c85b30b6416583f8a8fb4dac443547b915e2122a3cc5d70a2151de353931528eb194c392543b85b20864a1d54738e0651c6329876a8b2f111c337855508bd16562ca85d50b2d4e1e03d9386a8df151c2c9546d8e761a0c32e546b8aae117a97ec44f25f91fee04983a7915e1fea1d2c3a507ca0e9aa34c76b063e1dbaa33c24328bd2116422880791ce201aa32c00f00160722a31c00b03955186121829104ea4fec049545f8d22018c13b448988a2122246bc847103b235c40e436580ea12321b0c36507ba0d82a2ec2010c2e10a43e892d90459516e2ff94598c4218d29b4c07b26d1515e0d986250b2551560bf860b0add514e29b8774a8a300f4051801501e907460f381e3226107360e880170399513ea279451230e0a5c8d3545185360a748c1544fa0ca417414c9058a89b47cc8c783332281512e124804704c151260a7818e8eeb17fc31a476f8eea19143b7470b803a036c98447078e16190c38354478a6e180428d54458bf203249e486ef0586510e47d885791be215aa20c2a505e550fe3438268a87b15842f3543b816603c2892c73b0ed90e2e39d86830ed90e161c5838507f14466218839ea1d3449488c50dd829e072a86cd0e921ba4362a1cc64124cf190c38e5119a22e1e7c88c51258f4a1e8c8925265a4c6499c3939264a84714c42948e7a965b16b459652b1819230b242ad42310a943a63d287a321d143763cf90dca4d349a495887a324c5095e12080330576095a934c7a50f3e49a2a1bc73b262950d60a78194a86702cc08d54318166045aa17c0b301e91e3e2ec83f88f1b1e34326878ea85b1bfc3ec48eb87b223ac479542391ee241298ec207263a179a0bbc17728450a263578288a8571c5c97054298a524b82a13c11b055a02cc171463d889e17fc30084768c7718f42e5863a921b2434439c3d910ee21caa12c37f120e219e4768866a847182c96854218f161e241ce8590a83f0e442c84223840a088aa0ec42d0e39506e3118634a83302cc07954178416081407954158682063aa09c24d055a0092a08c7951dd54fc602d93f0a81f1a7c38d540d86de09daa05c0190cb9502634e847ca80f0c04355871e88fb112423e52818f3e1e9494054058d521c6aa01c44900ce11faa00c31b07f14ffe0268190a7fb092c355865ca7f74be43fb53f987c2179a578d3f915e21d4457653f98ea61d5c58b53f7812220ee41d93f591e21fe29f9d2f9118d225e9f18896a7e3112423e8091110b221447787f6a7df005c00e8118a7db14c456153eb8ea23d2a9f4c74507f14f9e32e87ab0e82179a9f2c69f0d9123ae481886c8fdb1fb4475445d888e11729f1c8ef11094f862e985e50a254f7e1208256a7bb10043d953db8d3e1b1a434c7ab10d14f661a183f8a7af111c33284ab08b94f5616683f890d31cf42f348419082)) (q (ReplayFast.packedGroup 6 0x12446f48a39126228aaecc6792bb157de33d95f5869e099aaf7c32f2bdd57ce03c939cabe319cc22e55dd8d465772af7c67104b1536633994d8abd71a54af555ed89921b2aaf5c02902564fc236fc4df0dbd57a635186caabcf0c6c1d155e5827a0c3aaf1c4930d9d578634b82749a170e941b68d0aabbf1a8c25f92fea7f71a5c02c812905da02449fd8274abbb130c1b255db80ee56c21c3d5db050e19041338265067e0b249cb83f9070e0a02aedc2d306960982aecc4bf08e5575e3588284abab0b241fc55d380520494ae855cf8d2a016c014812b2b9e11f2ae8c0552966573e442808e8fff1f6c3ff80d2908321041e055cd80720cb412c55cb80c60db413b55c98d0a099aae3c31b08620e8aae2c5cb0b25570e3209390ab83190413255bf830a4b8aadec1ad02b556ee020806d2b6156e633d8264ab6f17fc2b695b58baa18d2ad9c55708bd56c6352867b26235294142826726220992ad7c68704cd56b602184cb014d56ae3438264ab530b5413255a780d607bc05155a580820982ad1c039088e052c00494ecab431fa44468480908b1a5c422559fa7420ec412c559d80da028aacdc06f098e029aaccc06f29bd565e02184cd014d56560be84130c1e4b42a8ac03b08be09642a99514ab271a4414a82748a37016414a95028a2b14542e7851aaadf00e4ab754bb8d3a019c97c94bb04e9547e0a7951f21b9535ea6b943c914f019445351658afa4592168c2d10db25612ac8c5bb0b422e92ac7c31b06b556363578284ab170acc32e47bd8f7a1dbaac4c56908ed561e32587008db71b6cac2c0b50569560e2dd85a1176d56062ea856caaff4d0c9f2557d8d3e230aabdc60f2aa955e643c9577a7c65022abac57d22c555ce1da8af2aae3460c221918ea7af139c9eb553ba7ae54ec299556f8aae116aab6c2dd28a155ae172830eaad3330c0ce8e3aaacf0f7c11155658706073aa63c063298d558e1a9856aaa4300f4a90556190e22082aafc5ff0ad955763008510aab705e40ad543d806a50f2aacc66f08bd1f8e3f18108aaa32cfcaa88b88aaaf175c31c5555881a4b42aa9c42f046d55462198236aa9f0c740ad554d8cf24f6aaa5c06d014d5526350948aaa8f1d4c90447e3900e1f8aaa2d47d08fd550e2b695418bba144aa9fc5d70c6954f603693c6aa77226443e5539906e1722a9bc0b10fbd54d690887a5240554ce2b492fcaa6301bc245552b80de4d22a7cc4e1017d4cbe218932ea9b313a422e54d7a6a6225aa41c8970cca00e4464936b08bd51b62d085bb172951ae347847c912f19943624535912e14d2a30d47b290d511633a86c6a87b13a49eb543b86ae15aaa10c67f08e5505606a8024a68b4d14a8553d188664f2e31192e4a78f0c043558284908b0bb442282788013205400453b78d62123a9a4c6a3091d1f0633e87c0902f076440b532b8be24f1a98bc6af28414c2602c9460a5a708149844a2d8d4e50f2481c69529051c6634a871891ef16f4a6c48f180ce535a477c405288923b63d293b691cf1eb496948e5880a4c5a471ca2d2691237e227952a918b01a4a7c48c38cea1b22460c137287522e6227946c916f0544a0a48af8f524f42456c61b2795084e0ff8212845f0804117425b8c1e4caa120c24104b509661208258842b07fc10a421783fe085a107c1ff041d08460ff821088b3111c22c445b888e116a118c201046108b6100822c845708041154279848609e2139c24304e511fe224847e84eb090c13a423d886a08f2240c449090121de257946a906f21dc41b482b90ee20aa407c877101d21be45c886e829b22e40a64895917222da43ac8b911291fa643a87e88ffb21d43fe47e7915e1f9a445c8af1115201645788049127237c449480d91be2032431c8ed10c521464768850915723dc455481191ee20423f2c8f70fc9224647b889090e3240c43848659206219244cc8e71131200647888008fb723bc3ed473991ca1ce2455c8e30e7118fe462863e9153230c31f48a5918218fa2e4c8ad0b91228e45485c890e3228c2e4486f91561722408c8a50b910f6643883d88fcb21bc1ec414d90220532004c7e500111f8e3f180088fb71f6c00447e78fce00223f4c7e9001151ce3dd867d28e554be3298702a9a30814a68552d8d521222a59c0612965521e0339486a95f1294a57436588a20d92a1fc249287d095e3368256a813019ca0447c98f521f229d9c44f27654e9622793a4810b113c04253b980ee4ee2414c2051051056e104815a8e8f1eac3a342b5849a0ad2142c24b05090a0e125828289c7114c271421d840a087210fc205043d0896102822484d3092413442678492099a131c24904c5099612482648503092c1404471889e11c223bc44f08ed1b7e3d686de8f8f1ea43e347c58f521f123e1c7a90f85123e228848e864b093c192455188aa1542130c24904c108e61038238847f081c11f4237840e08da3e5c7a90f954c16203930488e7113c239446f889e11ba9c7c077271d53de35694f6a90b01dca4254b1849a52c2a5fc073297d4de603d9378a747113c9d153238c1a4c8aa95c50708e554a61f683e70741549e012864f050954962a3858eaa4706a40125521827e028aa8fc10b004954761a483f8a9f304e4051545f80de4dfa46bc063048653e446b945ea8d700e4a35551b803a03c2a8cc06f2a2f) (q (ReplayFast.packedGroup 6 0x252bd2c05b08fd5e8e1ac8196aac7082410285d30bc20644ab1818eaf4319fcbce579f871e1e2abcec50508e55e6602d82972f315e6e148979983ce024aa5ec209041652f2bcbc2ed1b915e563be8276af275e4c12b4bef959e2fbc0638d76af2720fc1d380809f2b3e5402780431d953e5676a80411f29530602b81d7298122be3048415115d4c46358807b26215e461a88262af1f033c10a578d8cfe19f42b5578b8be259eabc4d351008a5d22bc3c1bd03860092bc2c61703fe17c440857838a8e15b2bc0c3592eb15dfe22784530a215df63af87650cb95dee0448132aef310cc31281c504755dde32686410ee15dd626d84d30d464dfabb9c5f12ec95dc621981b1046d5dbe31281b304715db631281b304755dae21981c1046d5da62f897652ecf4d9431642c78d0654cc23a80eb04490b0616383cf05815d9620180c504295d8e3a992caaec3106c3e356e98c225ba2ba4c6112e915d7ea34835aaebb41dc909829523f90cf65ee833caeb723e44319720aeb31a14134574d8c225d32babc17f29a15c7e209971eadaf1874b6b57558da214faba9c1b703f15d4696e9670ae9f1814985574d82fa5d22ba5c0e526a15d2620d92d0ae8f106c9a885090f915c0e3a984050dd21ecc47c88fb10c6215cb81574581ca087aba1c7530eae39a242fc86510bd5c5e3019716ae831abc141573f8bde4d3a477c2a511dd5cf62a7815aae7710b4187573984a60eec35f844324095cde01f80a6ae6b103c3eb9636ae67103c9b657318d7e349ab97c40907921112b96c07305015cae15286eb2e53033c16152c18d7e4b02b93c2a504da0bc2977c42925dd5c9638b96f8ae47060401252f1884a4bc2b90c3fd04a60eec19e571f82fa0872975c52525d55c763408264ae3717f437496f90f6d5aae0ae96aaae331f5c3e3936d2c3b19f4b0e8704ae2f1f5c9b657158bf21edab89c77d062624343e85711871a01dc9c5570f8e86589ab86c86d10a60afab85c07705015c263408262ae0f09b417756eba66a59ca10bd6eb2682085ab82c5ff2cb55c0e12982bf2e030f5c19b56ff8efa31f4b4187170f9d5bf60ae81faadf7103422256f9854a23cc47d885910ae1fbc17882bf051e1cbab7bc75327b95bd613196f38d0a1a043e556f181ca4d7ab77c30b18f95bb615282c2add71bbc2fc87b8add3106c9b653c98bf24f22b73c41b04415b963108638adc719f404a56e184f64462b5ec61b2d795b7e47f9670adbb0e7c1d081b91459224697587310b8a224446d56dba5ae5b6630b965eadaf10a4b5e53378c3a10a43bd93372ce15b5629d86010c695b4e38b87d2ada319fc23a56b98eb65ae2b67c8f325ae5b3630f965ead9721d427748298c0a20a4968804501b205bc01256c986265ae620096b8ad8f219c41856c58d0611cab61c6ab05055b0645f8886accf1df43e896670f4d592e20b964aad7f152c0ad56bd8ef61f42b25c6052c955aee3408266ad730ce443188f90f695ade35f8734ad6b4b7c3d856b3a6a2184416e936cad631fbc39956af8a8e1642b56c0e326a15aae3a4835ead5309b41be56a786261df4136837d10ce241cb2f56a5a19e18eab51c77b0efa38b2b50d53f0a2d5a7e0c2835ead3b1afc3d3569b8e2e4baab23c6452c8d5a6629f863aad2f0eec3ab86bf24e55a563a887531bf95a4e2fa934ead234b743a887b0ad1f0d4c3b7568d80f24e2a975d2eb0fa5224644884f2ad17188c98056898dd24c4cb43d443057d5a1642e82f0ad07109c2148c7cacb310d4b2c568188521f44b3fd2d9045d59f63568488acf7058c1095679920a4b749a756778dba138ab3ac0c1042d59ce2fa87510f6959c63a89304acdf062c968566d8efa4b32b35c6ef189959a699a87b4accf1fb4483566590de242ab31c6052aa959863c187d0acbf108c3be87d0acbb17542b5565b8c4218da449c89309e1596608893caacaf17fc31b56558d4a0a0a449c893104d594e356848c90eb21d447e56518d0a098ab27c4e30bcd593647d889309e5592e0718222ac930134a1056478ca61c02b22c04b04c158f60cd87770745433e0a1830d0a7614f4b228d3b2c7a433ab22c53d0d9d590e33d8262ac8318149ae50cfac8258ec6cb8e7d1872033c8675641881a103c3838d971cfa30e475280cf0dde4392b1fc26304c219040058284ac7b1b0c730563b8c0a088ab1cc079091558de21583c7088958d64068832870310c41c08304ac670164252869d0126221423f563183d64372b17c67b2c5b0104132562baa56131c0dc80a8aa57131ca955629807657bc9ad8596843701140cb82050436179a973c07125cd541634e827491371dc43b5831b2a091576438889b0ab9589e0a88324a9e301c4a7881d28103024c0408000ac2b14a4b0a562580ea545ab11c02f03ce53ec2cb55598ab65562b10d5770fed587e33d93e4ac3b194c3b8450d80921434239561b805612c4ad95619808e0992b0bc43b07f157ce26195f2ac2b55e422e55ff8d0e57fab09c83b04b157de02595f6aa2b19cca8a56118c4a4b92b07c73f06494c46343804f26215836025868506b2099ab05c04908e15826343804f08ed581e0178092ac0b054c2a856038ca6190c3b855e585fe5792b00c35104cd57fe0278474abfb0bb4ac955fb83ce000246fc6790992237aafcc04f2b6154ce026953291bf) (ReplayFast.packedGroup 6 0x3f663d4850509ee4fe49b64fc788524b6c96b8fc69f9710bcbb64fc78c3e3e4c11687770336164a7e0c5ed0a4a18b27ded70105793ebe2fd978e9f4f188c31b4fa384465e2407a4f95a5a2088c05981889f2710a43e84f8f880e17f441192dd04265aac9824f6f8bea059420382129ebb186cb3042c788de183c1634f578bee5d92285c5fb0a1520a620b88289e9b038cb8f4131845e58d40984009816200c40044f438c3a067c1164f3b836210cc1cf4f318bfa0852796c60f04453c9637f87c88a17031c10a42df808e0b7c13444fd89fa142c2f34f23805e19943478f2301261fe43fb936b27c6117c2cd97a49e471a3c01786650b6a16a4aa2845e82db1564199816c9e370544b074f1380b2564a785d36b27425452783c04d2b113bfe26694f29deb00ec339845e9ddf1a943654eeb80d6053c0f581ce9dcf229ca3d95ca9027082410588129dbb19f4a4a4ecd9df2049478e4ecba7e609d2762c4e91a513b067b584971edd27ae339803b13d5240e03389029d7b00ec33993de9d73082410589b913760092530c01b281527ae22e935b27bd268e26497a08ff7268c0f087fb107d268e33995cc92f325e45428165153d25e60b5816714f5204e124804700491f6e332845c8d3312f41f043e9a6fa1eda1f0c505274507f602397da82c33de4bea816103fa5f741f08ecb08863e8a1f0d4a907c21c34bee867505ae5e8c0058229008e0fcc1f488c30c961c149f086cf0a725e04be643e1aafa5f740fe86751f6a3ef4815829105ae3f44bc88795204d07f633a94892faa07f47628ecd0cea176c1f483ef0bc2529c2c983a91dde0de42bf8e3a83fb5f5476681fd07c23b2c02597a287c319d410485db0bc2081ca5381ed07c2558c00581cb2f8a163a1f0d7d50cea0f820fed7d51d9a19d40fe83e1a94e3bbca0897d50cea529c777869b0bb61784aef86cf2afa3b642c784931dce019c2bd8699111a3a7438b884b0efa09e2114c04f2f4507f62e985e10ada07f4bea86750d9219343b587bb1de507f6bea8675294e504477741619ef25f540b08fa70d020b5cbc881fd04523b843cf8eea84533dd414a8f6283fb3de47d3868105ae098c19381612f225e8c027804b0ae2002c02382512faa176c2f083e12f66526c2c987db102607f47968f1b1e623c9425d8229291d204e7ab87991eb907f60fe857f20323fc47a686652c3608a69b994ec83fb07f410282071026091412389eb12f2268c20182292e19204e5308f4d10263c4a530ca610f323d0a530c8130f323c2a409c0550162568c7f2879f1fd91f6e2ed85e10b26009c7ca8ec11d723b1475e8eef088e53b42ab814b016201742bf881314c21f6a768c0732fc928c616e850901ed0f8610485db0bc2081c03b938f071a4da42c781d282c35f540b083e11f5e5faa1f0ced12fda3b820b0d7d51daa094434097a305ae012c0238027009e098c0b095e51d8e28c402a8edd1f963c2c7f28f430962079c092808f0ffa220cab784e507c21c1a76ec05509760a7479d8eff1f82078c43b8125293d0f861f083ef06be1eec80e829d1fb1058676a800b278e009cbd981609dab3e4c7708ecd05263b420b0ced502c23f1c14e900482c30584518cf2d053a3c8a0b0cef50bca174c289820500aa3b747e58f0b1fca3d0c05884e9088e12b40f08a31184e023c0b087f89dbb3bd42f285d30a26081414e8eff028e3c1a76acef5004e3b747ca8eb91dce13a4770872b1daa54ea765cf8f1d963b341458ed09f7b3ed41468f9c9f473e8c1468fbca9d719d4a7597d69f4f5f547d34f999f325fc477057ef808a051a7d3d7f51d8d3e4ebf797f29f1f3e4c14b82911f1d3e4e7d3828d1f255fd67af829b1ee95fae7e5829b1f253ebe14e97ea9f335fd47d7828d1f315fd614a829b1f1d5fce7e582951f4d5fc6766828f1d955fbe14e82911f5d5fb614c829d1d955fae77082971f315fa60dc81f6afcf1a94a2257e58416081c17f8116afc707ac05157dfaafa0c12bedc68105be0992bead7df2faa5f747b157d5afaa3d9c14597daafc35f8414c82931f1d5f867c9828f1f4d5f7ebea8f671eea0a64bed57dd8d4a230abedcf5f2fb30104bd157d78cea1c12af4c6752bd15f562218f8aafa73d8c1478f74af470b5cb8e56018d0a58022b4c5692f455f4633d86ca95d3051429f4acd959a033c57452fba5f64f7a23ec49b08f95f3e02280f0af9b0c1418757cb828200f405357c98ce600ec9fbd3f727bd5f1e181811c80030a740ed8000af8b1a8c36457b385fe5ecabe1c28d01215ebe104820b2f5d5f066948be1019e3382bdfc077071a0a02bded60104ce5eee1a7856eaf73187c11757b780160482bdac661052a1b12bd9c20b040e01cc09055d78bfa101c3db4f2b80f6575a783caa315a6033c57f4ef59dea3c1c09281271db93c1e75c81291e0d3bd675e8ef502563caabd8c61f2d9a4b649e655eb894257aa004c00902d923c625288f0af3b07742be9632a92f5e742579496af3b3f742518fe4a92f125c7fb4acf8cfe010c265979c95831b54a4b4aa195ea2a840678ace957b2a6456080cf15795ebe1248041004905869b587df02c2116a9c1d3830e055eb634a93f0af0314e49934fe180965e0276aced5096612e47f04ed59dba12ac76a57a78cfe5e9aa6ac06129a95eae3549392af530134a2457a78a0a)))) (q (q (ReplayFast.packedGroup 6 0x28ac53c6c90822629ac54c77d2a09097e12f94a6b0f361e4c5483c308860a0c140972d0d4a01dc11b910b23c2620c35f97eab08f611c84358a9b0f20f0cc5498792b57110c7c58443233e3e34aea918f051e0a348f0906f0d9e133c26684c723ae46fc8e58673007656ac6f5826d1c9d62a6c3c84431a9660f467b5041a07a410414c9042b14f097c33b835ca0730c6c81c83a3046e622e3578073050940e6103831b082206c40e098452782513c16483f91d923da414e8f7686e30dc45bc8dbb01120ecc82e4371b1160dc4bf58101168a1c5c1d991aa86e340e4c038371221162961058f631efa045c1768f1cb14733dc6a598a1b0ce31829c6c123271a36ec6508b8d020202241df90fd20ba626e034989b01454e3609183b5313246441368b790112067482e915500d64e34c22589f82ba0d6ac4ec6a10f155b7e203930d10565b7ac4dc00d022d6266c2e8c84b12f01a4a19588db11a6256c458dbab11b048cc468b79190a02241d9819d22aa4174c49d46500d6028ac46d88d083e46441d98bbb30ae2d12c48c5510bcd623e1469182b11b09b4c45ce4f30ce3282c44d88705920fe476482911ec9621ec43829705224602c43d05b05164162c42d88505260a448325885a32e0a7482d588399ee352c68a8c61083e615ac40c4272d7961fe32286c8b0fb1f64b97587b8f42476ac2ec26d30b961e620898778fb21112c3ac34507f1542618e83f8a1eb08dc878c0692a1140e681c90f1053a43d2c22c41100d661140515873a462421c14b9200b0e30a648c0586f8fe23cc2c36c4112b3a611612e9844b0d73e3c4824ed19da23c72c34c77d23e9619e212985691c301ac0e7480f901e2382c0ac1012f021c5cc0a8832b02710441fc98130302504a9e9cf6721fa0fe403893d2b0cb615c75b5863801e073ac30c06d2b19617e03694a4b0bb0ed48c8585b885e10442225859802a03cac2bc7172f024b649775855811234e2c29c61b2a756146a3295a6accf182cb33584f8c3e4f32c26c5f909d61edac25c00b05016126188835aa6f35d049bc828100ee1652c23d07b051e42cac22c03f06b5610e18e835cae2f048cb8b58418eee3e4ac1fd71121f160f638b872123dd0b9e17387ceb07706cc0fb58398a523a22c1bc541234960c62089830b06b1d9cb3d583385460bbac18c2e30f760d82bffc1232ffd60be2e68590b05b01a403881f4b0571af439a582985620fe2c13c1b7304b12142ca58239f26608696c822cac7b3e4cb1e822cb03f17342ee8518b03b1edc9a08f30b0371eb415783f8af03187cbc05523835e548ac0cc069014d605e37482a5057d605642e82f4afd75fac6f5581388220fe41ad825d282504be0978832affb5ff46b8581183525afac07c1fb03ee01ac05354558a8e5152173c3d705ce0df2c06c425045d602e2fe84073006084abebc1152fad45de91c917706da49b2c02c3b330096026128835aac370404212961ab00f43f4b969190b00b09b48c85803a6824c12c00c857104d5ffe08e971121f95ff6aef8c1caf331d24bcc5431a862002ca1757fb88c25e0abfcd2e501665c32bfbc07705095fd63b5835ea6cf4d9c37957f382ea061c01256898c0e5a22bf8c08920cd5fb6bc3823aafd7040466b57e5a3de478439391e887e70fb41ef83f32b155f6e1f683df06b95f5e0898024af9b05c4012531d84764c740e757c78f4a4782be2c35d06be29ce025826494e329c4539865caf6b1ba46c557a5863a0092bd0c60708c257f42b5579b880a17f4aef93410f6d0d8e0fe8362af330614b3d579389be138415a578fa5a25e3c111558ba652562c1fc5791808e56e2bc7c04501e943ee11192d1008a50ba87cd0f922060a6c147903b2d5643eabc0c101045d5d86881879922115c5e08e9711221520f6468883cae2b0fe499482af0cb95c466ec810119895c3611d92e500e2046aaeac411067e5752b81c04908ed5c0600e81ceada7183c8eb850904455ace37391e8a8bf136ca2f84d0ad5701b4140569b87ae0bc2b44c4610a215a0605c82b493d746fc4f5918eacf711842b8566f867e0fe2b33c18b0449598619f82e29f2b182c7ca5631855e1b7ab0dc61d045d585621983f8ab53011cad4537388264dca96fc6e70a524b7caf855fd8bba1442af8c6e72e2957b635f91e0abbf17f4bb255cfa62617f49a09764ab9b1ba48f455b3884e5a6aad5c52f2c29568e2039688ab27108cb334fd98c1a3f62791c4991e4505b601b816c9ddf133c7774ee78d3a3b9aac4c6912f69559602c979aaac71294bcc555980665e4aa74c06129d1535e25594d68e17003438542c78d060b1aa9dc4272da511f602d847caa2b0eecb8155058c3e5a02a79c4192d6553661ff967a810300a4040451b8976146aa54c4a12b9d527e33c95eca9370164afe549580665362a47c0392b6551b60aa9564840716dca36414d8406053247bc3bf11ed51ee2018fae9f27187c7c94f5d88463d72798c4071e6150fe09e97c69463050c5185411807657c2a05c0672a094fe63429790a7e712c4a4753e1807255629dbc1ed2e214df60359630a6e7182cb3748c1808a2302940c42f279540ae3cc928084b7081412d423d840e08f2813c40d04410b7e34082de9e370d2478d4f078d063c1a80cc04f2b55401620797169fe31844bb04fed80f64eda7f2c04f287d) (q (ReplayFast.packedGroup 6 0x552abdcc4292f7164a635f83b52b25649ebb28c36b2232da42da8d9cb0a361447515905824603dc6c598dcb0a36444c4f985104be048c20483c90fb26414c8e9855974e615483759059b2a048c69c9905011241bcc6d985931b96496235818d2701647621a991cb247181c28c85dd0ae56486bb882ff1e75647e0218514b23b62bc08a806b046d646e0f598efb1ee01041ad5851b0a23a8ac3bd63d1041614620498510786627c2189876b0a364441e498ef26e661445c699198b6a3912c28d8ef26e664441e49851168a645e2da8cccb0a3644422199110792048c5d3819d320e6142c82d9051775645609180f71b164322c89c64d0d916446c4f990f881210b4c3b590d8e0e47a2c77c25f31dd62ee103843103623cec17f98bb272d421e1499086b2171bbc747590989061362c83d855174d6416ae78b30b2071fbc41958ef9b2a63bc61b58a58dd26292c80c54731ff11849c058fd8cfa1c0ac7dd84f25b21f42c7cc7ef0e5d5b1e3558d15076e2d5a1bdd6c706f559fe97784290c3e59fac7bc35b314e0992c7acb6918ea5ec46b858f38d021c0a9fac7ad27e963c62a3860708c215aac77d5cf1d4163b63258702b1d707040dd802486ef108c30f8f9306ee08b2c74c045008e0d82c73c77d18394ea630393a8a0b7419482d828f20b16396005811ab0b3031461b52b1b0b22de26c5d2b117ee031c6c558e3801a028aad5d5ab1fe16386006970cb1bf2cc40448be6b1bb110c86b588fb11e2ef2c6dd8ab007a005407858d996d2022467358d7a1ea635603598aab1a75af45da52b1818a4ac2c68c73b11ea1daac67c54f0bcd6336135839eb1974cd4c405619b14e58641ad5803884e600ac64d7b11c7958f630f84292c79631e4799672ac7b4b6c96b963cb14f0d6c342835eb14b101416187b9a8861ee2b0ac31b2c29628e2fc86e70f71627e091825f061d62661ae86812f891246202967283d320c424881e8b11f02246a6588d8bae1642b1ac6ef23d104b6b1a812cb11700fc0c85889921620d47a15833b0661eda0e4c07103910b9e20f92d710ca0b9c4365879854a0af2c36c06901456196312823eb0b7139ca0842f3884e1c5c1795859811233dac22c42f25c960fe3038510adbf0594b6f58338b821f4ac18c625038a08fac09c6ad0f15601e3f8890a8fc31f840495803b0ca3362bffd8032bbd4206c4583a2a0fb36a40628c4aa0e341f4838829921015fae63a80c5179d5ecec5a958d07455d062ef85d10ad95c46410842725b65e02b6ed88520ba464414a91a6ad872eec2da8eaaab570d4cba448918a52109c38b88909017202c09951038bee440aa3bd8ab007a61629e9c61126a20b743e5538d884204c2881c165042543e6147919084ff5df4012827f038262d2766c251313d3b1e05f85cf0f950a0e0da96e084bf0c1c12f8443050633dc12f83c31a2a0f245ab9879082222bc7928d411a5e17cca798d4b17ce059406382111042269e96b88bd883e22f2141c25f07860f24c3c8437088622bc4d38ec72d865cb4140948900ee0a0c11b8ecd05ae43e4bf586bf20731c5c8ed4ecd84be10dc1e18ec72e5a0a0403b823730f2110c4d3948908221f141a8983e9d8f097c21b83c32b55097e183825e85eb193c32a871a84bf0bd4c3c87a90822097c67b8b57084e352cc2b8c61040e10bc763831b2ef20fe46a382c906ba1d9c2ce8d409d8f33dc6a587171a2a1df41db91af28ee46aa6f5c42f0889097e17a98790f521044091825f040e10bc7638ecd1bd60c6c81c83f931124644164988f20b937ae3558deb20ba02245c68bbb1da309b438b98c723213b3687a984500d60fb4c5580a304ba00fcc184deb9bd636ea763d85b04bd1aae1da83bf17190a0e5bc85b51bc1097e17a98790f52104409186ab08760a0c18d825f30da6264a2782c905aa0fe4bd983719d9a3b1a12fc31b0822048c1d098b5308a097c7b393d320ba0b6409290c884bf621c12f98848507623413582832d865d04b9682812d561a9403b83708d57104422282f507ca10ac9c6972d31325c44bff87a522050bd609186ab085e5db47688cf71a96351cc4084270e2e1dec484885d0e4247b43c6831b2ee23cec07d826b05e93b46bb68ed12dba36ec7278e4b0f1a1c5c3bd872123d95b7618d90391e753b46bb683670f1a1df41da91ae934f10443b286fd0f891aaec0398a708766254c51831b30f21ea420881231da2269c6428cd72dba1c5c35f989923b63dd4355981b0e395b7618d98b52dba06d40d598a530253b4618d98790f5210440918429304609ac6ec81012f023b4441983f910ba60cac53d807082258dcc4a58998d4a629ac03c367300e32146308cd70e2e62641da98c7ad8646aac03c367310637ac080826d076a601a6f5c3671bd60ed4c62c77d0d7e46bcc3f91a6b187005414058238c3e10a418d83a1316a1ddc0cd9822b0ff1a84c3f878ab02b09b4c0a58bd818e0842c28d06f30a24582c3cd879085a62f2c60c4070a1562fe3bd9504a61b101c98658bdb0f210dcc3c842b085e6254c41843b076a46c2c5dc5d9047d6086214861f30424bbac5cd19f06de46c2c5bc77b1c9561e61839878b16b0c6c1cf58b398c22d5cbd88d14b03b101c2fe981cb0df0304c3758b1847601c497258af814662ac01f821cb15b23cc96b8f5ca86750cc11b58ab807a) (ReplayFast.packedGroup 6 0x369cc7388e984be34e4c2c8bf71b521d4c998931f11d223f4b4e87f10efa5ff4aef83c7236141f6cc18d3904be094c83e840f231e6616b2897090f8941f669c825304be463ccc097092b9a41f2cc1cd3904be31246d380c504a6660686b944b231d07a60f4822cb2ff0bfcbb859778dd265da061c2a701860b0ac01c0eb043d37b6bc497d68b8f600c6f642e788024b5c17385c72cbd65f6a70873b2b5d4f9e35693e6b2f71dbc8f95979854a0ff43f259778ea61ecacbac15d0671622621498892d7965ce31385e6b2e35d24bc48194b2175ed47488da90dd63adabdad90b0dce5ed2c85d90b1b4d3c9620c8f24b2df10641fc596d8ea647cacb5c6830ee165a634087009ecf0ffc7b3977cb2cf0374171596582023c72cb1c01f0032045ac6ed8dd07f10bbe1eb8311319a0bbacb0c01d002e046acafc46b00a10dfe1d7837eb2bb190c3b6595b8eae3ab2b3cc4072cf16566022818eb2af1d142a78324b2ab057419a595386260cda744ce89018e3112c34d86932a35db43c6594f8ca2195c38d594d803a003c079594b92020cd2173c31305cd652620095f0b28f5df49a09692b1ab0f5c18898d4b27f1dec8fa4f6782d63d9ac9ed8070a1564ee6ec87171d41649e01e80f2b23b06843c1591b86420e8a173c77d05cd362e2fe8d8ab22b129434e9308b223124c2a1590781f65412c7dc6e12e6522ae3bc88ab120a3e4a3a7c74f0eaa18fac18c6a30cb9600621998309f5f5bb4c008faeb1eb1cecbbb878ab1d3109c2118dbab1cf103c22258dd8a96152419258d5874262ee13582f08f07108c3c194251eb94e0e0af81690fd1420633e93829e775dc40d890811e7562ce33d8266b13f0bdca945885a63e3252c2cc3bb1ac9615698f93352d79614633b86c90c9a1db2c11c7290f6d5fae14b9110af9f63fc2ee93ce9b17362c98f55df8bfa577abbec3ff0bee05ac10956b98bfa05acb5c55dfa9b2577c5b45723807e063ab3cd8c1268257c2b0cc7532ffd56be320876ca7eb300c64293558bfa59e4b6650f982aa0c92869c04f2b5d20c64318830a18f19dc3b64f67a6aa0ce26c5c8fd0fe253624a9c00f002e028a420c4c50b2109fe00f801101e5097e7b383c30246097cc288841313e09fc7b348cfa1f2469a13fd749063618444e68fe1082a10c43d4820507f20ac47d1817527ea4ca4bc493512e9a61649cb98b504fe233c8c19191051a635482e427fb16a0c6c1d089532efa009413f86a100d66214c118c6090833d9c1e188410246097cc4f98510f5210547b3831b086258642228d8b0c1a27343b387bb218e08242f2851920324ffc1ad50c7863618344e687670f521054218961926524fd41fc939705f20e84c5a993d001e002cbe7878703964b942eb85170a3211942a14d8bb0a21054c4f8f670862048c12f87a906365864c2a48418246097cc4f98510f5210547b3831b08625864b1b98bb108218344e687bb1b16082c10485e51df21464bf5844f2032608c1ad824b04f65c8a6c5d85104be3d9c18d860d139a627c20a98bb08621ea49cb83a1316a64fc0dc991b2a9234e435f9885234d21067b3812304be627cc2887a9082a0c6c218961903aa0d9c17283271b16645477c83f9272e0bec17c98b5218e434c85f991b00be1a5c81a827905222102b0cd6c701e2082cb0c56c7808e01141ad56c381ee435a7b3d8512d86627c7b3843530b2110cc28989f1ece5b0c20a974d2d8e048cc8e9948b0b31054ad58444b0ab097c0918d8b31655b0e12f98552d866164c6e5855b0aa5b1cb61825f30b24322c2ad89f1ece10d4b61825f2eda0f246ca878d31d243248d780c531cd5b0eb6184430246097cc7a98db30a95b0ec7a96c72d8563d6c4f8f67086a5db41e4878d31d246bcc5bc77d316d63a6ca38e3cb1671504c9d90cc919f139420a87a90f5e0b9419383491fc21eec9cb83f9230646a48c882f905f619b487e91ab00be1b4c34b82751086233c9d086f104b21ca401d91a50a0e46827b3cf6731d262cc221825f30a24d4420a87c70c1a6412c59cf6731d20d0c12f9851313e649c9a8876708860d443a483ab082a1ea4c888f8b31ba463c9cb97eb018a467cc59861f183a0a3cac958e9b0a23d9c9a8992704be5b1cc7a90c92fd60314214861f183a2cc4c7398fa9ecf61447b398e9088656aac74c25f324e3d9c09198db320e110c8374f67b0a2627c216992704be048cb638f6731d2652c30889cd07da0c7c71e990720ba1df4c5580692b3a46bc98a8304b297649cb61c25f32953d9ec4f842d30a210543d499272d8e3d9c22287670f765b0c8d4994d2e920d241fc82fb23561ca439391a5234e1b3c2679948b29b097cc9396c73297048cc6d9949b20e4172c93c25f30a20f24c93974d1c7a61648649947876a34e2c93c12304be614420a974d079203dc30699470f9607f4c93594784be651cc28592786c20614c9359478ece649e6ca8e3d324e208496b96cd198965160e981f4ac3360a4b0c5863b272618c07a5943968a0224630594180160642c9fd82319ad273620a98990f95254e4a983bf139964f607c98f6af9f1054009977d06be012c1ae5619af9e5862c9dd4231d4164e600a800b01e9649ec938c37326f17dc74a5859b0b23652c9ac021002603c2c99c61f085208b2c98c4150ece64be30487cab25b1afcac9592b807a))) (q (ReplayFast.packedGroup 6 0x1c043d694feb3934c34a48d49104596476189991cad3f0c6c1e2969eb38f1a8c24459c58be22a8a36fc6f50dbd1d8e37d87630f952436152890d2a75443e1ff8212a083410488753d384c2098c00586412949106620c93d2b17b17ecc5e5835830a60d2791c05b1e45558e01695628e1708143854231884208c2c95c13f325560460b99810b38717fc7d359c18cee5222bc5c3ff2f155c6630197189f7b0ff47de571388465c4aa8fc0712a3d205e223881687d317bc1f459bf86ba54cc1ad59bd88060852a93c24b2a4d66ee2d68bccab7b05c4ade497792ee1d444c359b98d0611dacdbd341279166d603b90dcb01b0404c0659b39e0e5f6a247c079091d66c600a800b01e120b6416862ca4531ac432e450f8a1e48a2cd7d38f0b1d66b614d828d246d66aecd58d1f0b323482cd5c5ab0b3e34facd4c5dd0b9e15bacd3c3e507b60d72cd2c1530321668e30887cab34302e41fc431d801e0c740bc98f6accf104cb33599f8b6e667aaadc54b2ab5667e2dd8a88ac2b081cb0a599d83ce2d32ccdd7f325a156f62a795bcb33306e4c5a5997a74611bc9d9868306c13e8e308935101663e8aa38d37106b91c2633e94710e116656be2864d0ed5664e33b867b06b9664633c8474b31f58241ae598d8be217b42f58c28b3171df460d4ccb8b4216b46655891863a0fc418f9890a8d351a41b05989818e2f0acc3c0e10049556e18e955aab7b0c74ade5983a746660acc2c5ef0be217b461848cf919e460acc1c56d06b215aab8ac4112e291d863b0856eb30317bc2f885eb18855f3602297ccaebf208ca3d57039e0e0d72b37c67f08dd48a633f9702a40b1044baf503b807e5f340545035a07640d490290cca0e716ec8395205824a418a81ac127025240d28fbc06f217f0104053482d905a08b281dd101217e04ac81d5075819203145e450738b4216b45d6434b869659ba838d07523ee41cc147829b20e147de83a829d052641c2839d073052a47da83ad075240a0a2c14b9070a40b48a4146908aa0eb48148fd829120e965d62dd85b7169965b6341876ab2b706cc2c857a5a6525e941fc59438c9a19043b54b418b7616b45a04f2d81ca3cb25a9c5ad16a564fe316882d045d64f62f785ed0bd63a1ac82c5ad196d5fd6c5397f4ae030054b8058fb802e002c0cb42318c3a069411858f98cb2191c3b84855adda2154a9d4faf819e1bac7d7485f90be0ce2c74d1832c86469ac27d2ef0dd65b8ec7c8908ad373fc4b7196e886f7613c419885d0e2e09b4b4d837aae4f1c5cb9358e7854a0bc2c72ccf70faa3452b8dc71708065c6ac71c5d331f60582c6fc6eb019e0b021bdc429033a0dea933d3e50d3e499a7b3c7571ecd216ea9d93352be10dee1bd984e8fab1c5c30f82010626108ccbc82a5120a20bc42d87d5045a0de417858d9a66a1edac6bc74932e9634e1899978b19706d413d83a4b143512cb22821cb1370e549cb58958d0a1db270dce1b32b6389a70dc7531c351fee01787faa22f658c88b865cb07b01c40e541c9b07a0722c0ac3973029412e3ad816b2095623e03498e30231621600698e4b10700340058118b0d3254c47058578082028ac1ec01d002e045abf5c28b2309445e5308021022d4106820829d2fd5443e887911705364102c0ac15530071d0c19250e38a82438a6f6d74902de37b4bb856a984da0ed4b4d96a8afdb0a04b55807703e55c5e38b8cf6ad6307fc1008bcead4f1d2469c992d1c791dce33e8772abbf183c0bd9802a89b62b49894783834a1e0a9fac3ad084e5a9a87ac6252fd923a636791e08b8f1afc96f42e784be384c47482e729e623a418388e90816171c87a82e71e4a3a84c1e8dd90a5234e438b842730ae2f3c1ff850b0d7e5ac441352b1818e202c28550f5885e5c5c22245c791d20b9c75094f31e4a102c18385c721ea41bcca19867256143d669c81230156626ca3b910b21ae049c35f91d7099e47822e3cd3904be10bc6f583cb2ef2171c83798df256202241ff8427173e64f4c6945c7aef2048cc6b90f521ae0e44c9f8e8885cf23a4205825f289a0b9c81383072c6e4fd4b8b876f32da171a9facdeb236262541d6988285cf23a4183944d1d4223a4205825f2bbe0eac1e398e92e2e171cc4a981527ea619cc4282e711e55c5e1e3842f1f9661a4725878d327d577e69c84452c6e46c421783ad312951364748307289a3a8447497170b8e1004aef92d50d7e4b7cc1eccbb30ce373ab8bc8e90816048cc6c983d2561577ec508cf6a89b23a418397171a7223a4205825f024610bc22283cb2ef25134837988f31be0224958931f31962ed2a26c3cb21ea0e34ad3919f007e0104a26918f051e577ac6cc42f20de62bc03590f4b0b30a3c85358159a72300c60e9815179d5e062139780affb352c1298da6ad3b5944b84944b1fca3a46b22992291d3097c4748e129c371d4470d48e991d23a446ca55dfb0a24782748c40d04be3a44cc28d392663094c8c74e9184be4cc41299981018203249af8e8f2a2a3a42998cd4b1a9a1d4c37491f3210247a283ed73b088923a669c907d1b4e1afc474840f266235c43be95df320a47848fa87c90df6529aaefc25f1a7241f4c2c91b0a66341f46d388e9081e34e435f8bf704be10ac99883c731b22da40b1990523c241bc8a087c90df600fcbee94a7116e51241d45331a0fa) (q (ReplayFast.packedGroup 6 0x68747a54ea9b47e684a331c47d1d523f9c23c866309ae017c2e887a90bbe3f8c2b590172e861e8c2aa87951bfa3f3480d834f341d3aa633184790f5617642ef879f0f323f8c776902f052a4c5c7dc46639fc611f42e885df0ad6198c7f390171d523d163d18fcc9d531554337847900be17643d485df343a3d14a47887f102a68542c88f590afa53b43a98ea8b42b0104d0a46638bbe17442b5804100be1a3c331879f1fde690c4538f5b342a68fad21c05f110e4daca478f4b343a1e947ea5a1d828a57d2d0ac1452b4d3bae1b385771dd5684e23e8f76af3f1eac357979eb41f3f9c7a293e110f24f8cd0786af28123ec2d07c7ab0f121e2c2bb838f28063ec2b60cd271a3e1d6c67e55f580820d3c0f8940792a606527f1c6851fc540ee3d69406a043686c7724bad809657d22cbc6d10fb111f633d9a1b0d921a847f1847d20461e548f3447d8bbe174433d8fe30ad640ecd0d93e50d921a842cb868b29121124369847d1fde3eac7f98669048652bc39b96c088fb19ec36486a10d16522423e902f1f722eb4a5795f7111a3f5442580978522025a23ed3f310f24f8c23e4bad8bb211e42ef858f00fe40bc8188f4b0af6155c0f18bad088607ea2cbc05f1fd64084816802f0cd652bc443936b0b2e523c814960d1e915eee692871719d95e5638b8e60a07740ecae1c4cf0d9d40ee33d903b1dda1b2435087951de140ee33d8fe38f561ea4b0697410ed53d563d687a90e01017eaf1805e9dbf178c2e89a1b2f221462466c7a90fb105262f185d10a2607f4288405f9eee017c0a48f71094e3b220a4c05f00820524c5990d3119a683c7fc48cd80be052486980413166233424c8f76919b683c7f348a58de64e8a1e0c1450155052602f83c10292578c7fc4149829201ac02f8f5500da3eb41f583f1114a0eac149836d073e343a1e0c4a30781229602f84930ba2177cd079a152bfe02b4bdd43c1abc63dda0a4c0410926029c02f84930bc61744bec8145027e145c9d181490952125c7fa41499fbe12747f1405f8926178c2e8805f078205248fb88a52fb2051409f85172746684a452d1f734823f9c9d181450de7178c2e8822933d2145a1e0c4bb3482017c7f385d908a209242e887ad0bc60fdc34393e7203648a47d890d307821e5480b43c1864e58341a88f451f9a078c14883c08d771e6c3c98fc3312a3fba34cc6d30e4e1bca0a4da411dc61aecd208ee3029212d476f41498d32017c76b9a090bb2114412485d10f5a178c1fb868727ce3bc49148ecf09261a2cd208ee30292233497c86c300065e5234cc24900be3b5c34392291d9e090cd0486a91dd2176422885d10f5a178c1fb93e71de21a2c249804f34823b8c25a8edf0d32052477288d10da6229439b8eed2c021e6c7694149b4121aa477493a309ca406415b9a411dc61a647729a1d2985017e257805e8283212c13c405fb482124c2588ee300de570cd2084b11dc6124c037804123ee1144124922904ce3ec402f84a9200d017e12183270152075422383f50bc604ec0a08f2f1e1a02fc02f8025207605247a2855700116906124867b306168fe3d29a3d8f3e3f52d1dc4db272168e601793d6a4531eb43d58451245168de1ac82de873b1eac357839d0f2168d622887ad0bc60fdc2ec85d104921e647dd93e70d0a1e7c7dc58138f56604ad19d8951dd968c63cf8feeb45f1e7c8005a0d8f5a6832c4ac7ab0f526252a3fc7f727c651fca01589586a26252a30d461280560c63d687ab08a260c2d16c4e53457011c16a942f826e50bad14c7ad0bc60fdc2ec85d11fe63f7ca7dc45127cd5266a7d9498b44f1eac3d4876ab44b1e947b44569809e15a2d11da1b1ff56886014812b012121ae276845c8783025c423886b06de0f02d0dc7ad0f52686ad0fc7ad280968763d687a90e4e3b94d0dc2d731e5581e2599606b4331dec6dc4a138ef6284ad0bc5910f1968562518fc4b42712bc25a8fe2b423403c3cd8fc8b41f128c2578fdeb41b1aa43925a0b8c821e22d04c7ad0f56092422786870cb9681e334855509ce1162d02c7a12045680e34786911f5968063d287991fad198e33286631fdd67feaff85372c115e36207978cb39717fcce550bf80da42facfec68325c567ee0c8972f032d0fa629286e707d12c1e5838b1d0dde2c12583c6eb0dd22c1acfcc40d043967de33d82d704c567d639486d305761bcaaa0d5410ae567ce1a7944a9d971a447655181a0b60a6c14a9180afdf00fcbf74f4f8e2e3d3acf8c4050dd20fa2995c82325ba4cac98259ef8c4610bc11d59e5805e19ac22f4ee785163b9aa6dc06b007e536ac39d3a12bdd20ee41d95ee8b131624b3e507bb0e60a44145907aa523679495184a92521679623c849d33c967b61b392f9290d67ae03480a4af8700b4be159e985aa4062bc8c2d52f21679e26786caa8071a74a0159e5a52e125c95159e3a3064644146905c848300ec12059e1920a4b74aeb57fdaffa3892cefc5ff0ad5207e30c862d103e3e4aceec5dd0b9e15aacedcd9f0dde3a12cecc6212d5d675e2ea8632b3ab675483b908d0516420acead9d5052e0a448fe59d5a40e0a3491559d3807e552ace8c06d0509650600b9940b39f1024cd38444b39b1bac67559cb8ad6175431b47c5881e1f1287ac42f21e95e363eb87c6a5c717fc971566188220fb4b3054ffaf1a) (ReplayFast.packedGroup 6 0x1b4c39b82430fb91d3601a8fc50e9a1a843ce90028e9b00d47e2867b0ef21eb43d582490cba1d3433d80351fbe3b7cad489c709da3c123a6c2490f561eb433d865d002656e4011802114c200d47ef82911f5a3b7ca5f95a92a4e3ca4782830909da0494490438f812e69047bb4097806a025c1c78fdf343e3faa1c7c09708fa0e3c3a647db80d65f8a3a6c7ad1a561d34a028ee88e9b1314a8c8f7e871f025c01a838f1ffe00bc01a805f0f5a40ec7d69a030e9a3f143cd90030d4e1c7417281e726111d3601a9895345d0e3e04b838f312a687c3cf90288e1b0a5402c8eca871f025cd0f87a51fa5025e23e838f1a5633fc34687790e4e1c343a6936b1a621de4330803500be0924761829d0d8a231c46592f9074e1f6c7f78685245268a404b8faa8fb7198402f886b00be00bc3ed84e5053a079c43b95652c0e015444b8f1134563cca44bc2490d0a583444b4ec39f863f5443b960d1e7934c623e87791a560e3c67f870d0e9a4dac3d093f31f851d3634687270cc2017c12488c90d8a562414e8fa924521a14d1e470d8f4a3b4a1c7cd2b19fe1de4393866100be34c446488c726d64be4c4a838f0e1a3b5c776886b27c23aec3a68ec28e1b62549b587790cc2017c386949b1f563ee443593e11dfa3ce43a6c2d533e51c363bc870d26d63b1434686d30cc2017c77b8243052a016413b83670e993bde7d58f2110d601d4a4e8efc9d8b198402f83f507d60b941828f131f5621ac0178efd345a1f6a3a6d36b0ef2198402f8799312a604c7f9902f088e67943a688be9a6362543bc805f0f321e7c776902f2b125e7c7dc4d2b806a3dc267fc0350ae633fc3d28fc499ff00d40569a2e938b0104386805f07ea0fac85f98191f5a3ca418282ed1b7d0e3e2ec85df0d62537403d9369071e164c9bf4897a4523ce23bcc0350ef2688a3c0d40f1ffd1de6d2086bb3436404235dda1b0f3e3f8c8114573898a05148fb44d58d7668a223ec0351fea6904803847d006a3fd4d20900708a21eb42f183f70bb21744124868527ce6254d08447d8f3e403222dd36710d500d601a847d1ee500d63d68035281e00d47b6845b09ce13a423e81491d523c3c9a195a888b700d47b6847d0292116c754901120763ec4335805f26865024ad488871e1a4dac435445b88fa052473e8035207611f40a48ea90ae61cb47d990250526110c7e740359efe11f47b68149006a1de475490110e5639f423e81491eda11e401a805f0ef23aa4808872b1cc213542e884e91e1e011c16a8f41027e098498580f6806b1eb43d582490cf600d432e8a3509ce13a43d687a90e023c0201ac67b00be1eb43d587a90d4a1c043bc8fb32812221c9b595a91e1e00d4274845b08ba154c337876b20451de627387258e5239f2299c4eb024e14ca371c7251fd5198e030946a8ae73db423e81490892017c3d687ab0f520924331803919fe19ac3c0867b0ae6139c69989c7138a117432e88790d161a7c3508d310e521b8c81687790fb915ce3c0867b19fe198c0ae847d029215ccba09a268ae705742e887a90bbe15cc806855b1dee35143738d428f0333fc331803902ba11f40a4805f0ba21ea42ef87810d0a15cc762868f112e40342ad8d451a561b9ca414897a7ae4d4c44b4ec5a00e405c273855b1a551e0667f866b0cc600e423e81490892017c3d687ab0f520924762900709ce34cc4e389c508ba34c4371865d10f21ca434592f9202a1f749fe86a71f62406c3c094869d8b33fc23e81491d8a139c3968d309d8b1a3c67f866b0cc600e423e81490892017c3d687ab0f520924ad48ec51e121c9c276886b201634cc4e389c510f21b8c32e87dd0d4e1de48074ec58cd61a3c36288c926d64f5c4358f0899ff11f40a487ad0f5233fccb4900899ff3f8c331815d2e8211f40a4847900be3b1467f855b1a3e13447548f22912f1a3c396889699ff408c0fe8f108cc7198cb0685df0ba215ac67f4f4185aa04fca284cff8cc6583423e814908f2017c3d48cff201a3d1c7a48f091e8213547ac4f41ac1a40343d48f5b1e8240227adc67b1ea93d2623e81fd1e9240227accd1f0ea2349a7a4c47d029211e402f87a92b520b5433d84d51a4e346c3778cdc9e8f33fc331804b08fa05247a38f0905aa04fc130945102fa03da7a3ccff08fa05243318ea92012583480687a91e8313b477bcd330ea234aa1a7c3e30ba20d3c0f895f5032604fc111486b806a21aa754c7ad0f5265a267fc66319fe139c2748ef71d513c8e33d8f01ab523c3a77bc04b0cf656a4bd18f0e9d5313a4273960d1d523bdcb0681fd1f9e68148084ef79e023c443d08f0c9d53583423e847900be1ea45d6834f0d02408c26896c099ff11f40a48d2b08fa05244e3805f1a3611e43d687ab0bb2177c12484d10cf61974350858f0b3634b2331c47d02923d0467f97410cc634ac3d48d33312a4faa67fc4e709d23d1c0fe8ef68cc711f40a48f410cc61eac3d4876b08fa3d0423c805f0f5a1eac1f187a907e209247a5835f2d82099c0098041008e197476184d51dee57ac34f8f488cc70f8c2e887a907e2177c3408685314e3d1c7a5857309ce34ac699875b19fd11f67f19a133462177c2e8856b3426198c23e847900be3c8c7548f591a3e135c0209a1d0f3e1a3c3d48f4b10ee21e49f190310fb2229c29e95a71eb53d662aa85571dda))))) (q (q (q (ReplayFast.packedGroup 6 0x294c452820d0046004c510889908a2113c29e84d3014206442688781146e21ac4a6864f08a244d48e081e503b246948ac88c3290a473c8ca866b00ce1a742d49545291d22665258a21113222944958a3a949721ac3c0492b925659e453448a58ab62294529455b946e17f46988e71146a1e0422788b310464b742ad930d1e624c14aeb815d01821d243709923149539c63c08e711166208c96e8f3109da575a738ca370bfa34c631686130c3218542288455133e293c2dd8d309127031c4494d31b2b625223c0ca3719fe1e043d787d899ff33fc3c0844f0c5e18c47b68f6b263534ae0ae930c99ff113c8da4b4b8c9e19643c448998a6e226251bca210a3a2716227845109a2234632786470d912266300889891934d04aeb455b90464b74986855b2609229622784550bfe22942b688bf8e920574c0548a5889e1154cef489988a6113cbbf85130dc2225e060981c90d715542ab980a8f03113c8df47798c82192c382474d8d4a52823a5c16702c62f8a39bcd0317b205945a5409180aa04a425c80908e1b015c386472580b600b49fb47198cce1b12386c02d03b60a5c04946f381620494a7446f18ece5a7a371c4050dd217bc3db46d3881a3e5235dd68b32a11a66335886a8cd31b0c35e8c628cc319848ab857f239119862be857b22bd165e8ea879d234915ce2b696c50add146e28d91cd0946470228dc4b5093a470a26ac4952af2616a23ec7290da61c621afc4cd2a9905260a48d4b0d7a348a0a4c6bf0d8639c204bc03b08bd017e301978c806b025c02f80353412434c1af8fc906a240343cf879502910d7e3ce87a50293403c350900680bf00d4869835f06a2146c02f88cd0d9e135202fc03506be434c1a8960d3412017c26584c9097a052401a84c90a36233423e451b80be00d4869835f2c1a0d442b993a3097a13242659a0902921e947bb41499e7a3f347698fc534021abc7d4851b052a05222b9c5d90ba214ce368863689ab3f6c23ec7a5203d0d7e01a835f0d0e2eb42e885df0ade67fcaff84c91eee1ea43cf87d920610d7e01a835f2bfe13241b7da3f08f90d7e01a835f09920dbcd1e8fcc86df00d41af84c9347e0dba1f0cef10af63b6a1b7c7a3202d0d7e01a90d307c60fc41af818500be4e8c1b7847d07c268041e0805f09aa0a74cce44d5806a682435786a700be3b3c8108ee905261c9c69243e18f52165c7ed436f806a434c1f183f106be061480c83e107826824345805f34821a7c35086a506de3b4c7e28fcf1fa63f5c7d484490da652bc12188871faa19a439b88be86df0fc41f586a10d4a0e841b784d50a660c1cbdd436f8bb2177c2c78ecf1de23b6c1b7857b1c5914ce35286a105221e747dd447d9e8a405a1c7c7a51f9d0d3e3ce901a812f00d411480971ef505263fb99ed28fd025e0a4851d006a682445299e90de6025c266869f1d763ba42758724812f14742ec85d10c6a00d428e86f333d21ea43ec834f012d052603f851d006a682445286f32c120e3c23e872909aa1364354814889ab1a7c350902d0f3a3f4a23ec0350a3a1bcccf485d90ba218d404b445b975a53d21c7c0350d0e013c2e885df2f790d3e396901e82931cb43949014812f1ea43ec8f1909d639f201ac0970a3a00d403f8d2b3482052426d938682931de46959a41006a01fc04b851d0292017c124834f1fce3ec4017866b09ce090c02c845d10f2220c3fe838f01220a447e69895202e135480a845b0d2e11f226ac4510f5a1eac35493430cb9116e7978fb107ea0fac22d901488fb3f9c33584470a3a01d423e90150da61f7439b901b0d5a68ea23ec30334190e3e6959a41006a025c28e8149025204ac7979a2b1e190d3e3bc8035012e14740a4805f0f5a1cb4330834f1f560a54ac4870d118e0b9497c838f09d63c0cad49a2b0c823c9ca4d86e2871f34acd20803500fe025c28e814900be136c68d434f812e1de43968d2b006a017cd1c936b11925624d1a4035869e00d4d208edb2c5e0adc7ef867b012e14740a4805f0f5a092475495a91ff63c1433584e710d621f4468838f0e521e021c7c7ad0f56530c7ff869f148619721a7c0351ee20d3c35d834f012e14740a48ea920210d3e1c7847d1eee3db47bf809709ce1cb412487ab0f5a1144354865d0d0a0d3a23ec38f08a21eb43d582491dc63ba4354847d0cb90e3e04b805f0da61ca41c78ee31dae198434684e709aa3aeca6b943d10f221f446888990de214cc75f85731d9e1a4e17f8f2a8ae73b5c223824305261f74769874b346514ce394853289ab56a423ec6850f3e3bb222dc3052f2d0e3e1c7845b0d0a68c422d8685012e139c1c78729069f025c28e81490bbe17442b58e850aaa155c7a5834f347d116e1c7804104ca0b5401a824909aa010413282b70bb2114412485d10f5a178c1fb93e70cc2025c273869911a62204a1e87991e290e3e02080970e521b4c02f8fe70cd6139c1c782652b520adc22d8f0c871f1a1480b80971fce139c33584470da614740a4805f0ba2177c2b58555340e28dc43c838f0fba1a5c34987a31f62406ca898fcc871f15543d4874b1d0d025e01a847d012e0e3c3a68ff90ae63b8a3a6c67b34823b6c26793db028a27147ff438f812e1de401a805f071e3f7c7fc84470cd619ec3a695f7312a3cfc80093e110f21b24345869f0d421a947ff90031f5a) (ReplayFast.packedGroup 6 0x1c6e227864f0c8e0c1c364871b1376280c35f91de8e37193c323844f060e0bd432a86590e36445c49ad19d23da0bb4884471b843e294c32786470d921c6c7e589b10d7e24d24d8c2f50e2e4afa38dc9d11362245c38d919c9363113c18386550c9e191c32c9117124244224bac61712e9258e0ae82129293100c88147c98786579a3c8c4291e8504c604481308ab7611c146829b2485114e527918e889f113c228c21f14a616ec4a4444f889e3f2c009864704ca1f2410f8a530c9e006c32c845101f6554cbb894a50f22284c49a918d233a0a2c14691af2b4e41b2228c44f1f96004c32382650f92114410f8a530c9e196422987890ab6245c509918d233a24d4146828f20da679c8ef49358b42272a48bc3c703620e922adc64f003665fca5244539f96193c00d86590042046cbb8879114264422227c7c908a2147410f8a53126a245c2ad842d081e258c222864f0c8e1b24529851d0ab664d4229844f11c61eec9ac854093031df440f4963878e0f24221864f0cb21e2c009864704ca463c8fa877d138124d610f864f0c8e1b2432c840d126a3b4c3ec963712bb1e2c525455b9362290c30c855b12c524e632786550cb2191c88b8921221524d6813840d0f921144009802126a21844ba680f50a1263e43e5491b88062436213890c922f24d44c0895d122e109448d49359302257448d8f4f1269156e2f8855b2ece24e24aec95d0c2e18b445888b325ae208cbb989f12a7627624c0c5f1338a25764b4898130ce25723e4c4510a3a087c5298453089e051418581430f92110c4e28ecb13a226dc4dd86172b661b843759359138d27163e484430036008c00980210616549c22881450c8e099428e821f14a619543278703138a41c4cea86cb0a72278a3e4c01b0046004c010830b2a4e11440a2864704ca147452f821f14a6193c36489d513a226dc4dd89c50c2e56cc20786e10dd61f244e349d5804619648388f99078e0f2419289de938b27444db89d513761ba430b95b2919307bc2ca4451938a288446484509de342ac14692389ddb1f64b1b4a5f8f52087c2ec85d10fb2297a4efc437087a0c2c4ef40e781ce144a774c99f13fa04044934edfa66a4f22170c11105c129e6c6c92ee949747d48f0879323e5290e4c0855b14f1284e3be8a12940b100c7d749878d7e43b2255c4ab126a149c5214921949624d2255c525124111462558451089e46d48e084992399258e4b199f1130d277e32a802107f20c3415a49c1940a270412989de94b32964298892693eb0c6cc7b493992725dcc4fa4edbaebe22ca4d8c9b112b93b5e1e184449363156c4d8498ba5b6603248cc9bb13162464c3389d092a316ec2d089509da7191c32c876d26e61daa767c2a52b453b2e32786470036004c1858285061a1b2413290709d8b106c1124ec38c1e5d12760c49b20c93afe1da826d245d3aee3bd93331f253aa620483c92e5e0f9418698f69ce31894cad4d31814207ea67fc7a9040a184498d4a6986360f0c215839e924314c44904a5f9f1a3e2c98d4a4fa0de0a348cf4a35a37e155c8a04a17b10e678a4bac5270c5924ae2ed863691a34c9c1b8471b84da285a10fc8d1043d1156310858e843f24ac10f8a59149e113c22884d10a6e1954327871b146a249c3d4801314be1154102941712ea3be252fca350caa191cbf2870505ba53cc86b8975818e25d2527c451089e24ac29e84d0843f087c52f4a4b935a04045014a3ba4f61e9495d49e394be278c52186ef13e1278e37386e913c528de221863a925724ac510478386261e0a4bbc6210b2125362179610925733fc4a6892b149d2536534844f08a22534a4b8cff12ee128c7f38455147664424bbca4b12ee05142498a6919fe113c2288fdd1fbe28dc525494d929a25da67fc4a9095e125c53489770926114422788c9292e3fe494f8455028a150a534c9770026006c24980a7147629a25a5c6050c6d29a6228844f2521293e228844f149e4a1c25a9284949f128c24e9292947705144bb4a3788aa150a4bbc44f08a225dc49584a5097612c494349778c8e193c2498451146e125c4bb4a378c8e193c249844f08a2424425186c7212925de25786c7213d25c628482dd01e920b630c8421105925b63ec91d689db1d448f242e1886a4b9210fc55b043e18144ba421f89da1ebc2ad896d12ee195432786470c6a506c38d86211696087c4b891ed14b21ca438b91e713fa0c1c381421f8caa193c38d8451089e134c8e386550c8e114452c8975149e1ca433091c526fa087c17092d092ef11448e086350c422d2c8ea89718af6293a276c4ed12db28dc51044ed8a6e28d43d7855b146e13b429b86550c8e1c044b686e714b125b68f48f7b08a913b632a86470026113c01082051ed625b44bb853d0a6e03cc4b887011df213b47bc4977840a176c32386590eea25dc3b58f80946f11442278a3714d23b0451d4a6988a23dc424c892b1eed28ee51d845514971144495851a88ab114c22a862f0c62179a51dca3708a2125c8e54a3799fe1144227849d2365156e2ad8451089e24ac51b91b3094646da51bc55b092e156c4958451095e470a4a6c6470c9e679a255c451089e12ac8d9849f236d12ae24a84ab238524ae24988c98c9e191c36348a591924c3244cd9b728f5224e1e2999890d7224cc6047818bfa5b2caeb455b8ab6)) (q (ReplayFast.packedGroup 6 0x17c47a749138a62295208bc019003e045c125898f1356244c4d285312202465417691d09fb75e04097c101025d3f568f191d10e5a476a4bec9650e2e25f27e4c1ef0b253f0e38b98209f775b8c9774ec58e923b12495c5d312553ee60a2863a9f634b64c994a15b17247d24eeca1513b93ebe3ba85ff2cb93eb696e973e9d8b05749714a758c2e1f4a50cc0c5041d27ce3088ec493db10141f448eb854a23aa4f0ca1913e627b437389e0948b14f43ba4a41899615c250cca1914ea1bac5224a198dde1ba45204a1594321ba450a4fab885e103c9944fa98c025a824c6d18120b6465c1469186865b463c8d8832d1f51260e374898c92c3260c3748960926324c40808a009f530cbcc05427f8022007c0788f2504fd3e560cd99329f0314dc31d4f73b29e0c127b5c2050f52106c994499b933604044fc4f6185da27e27acc2051eb13d6e092906e9eb310ac206932892bf26d4062895e86ff0c4c1bf4f538ece56fa7a5caf71e9314b42958b0e960f14c46cb4ad98f3a1e5493d4ad1960e2b4456c86e715b53d1e2a08543099214627a2cba90a622a327a1cba90a4a2e6a7a0c531198d3cfe41098bc81e7005400580f2834b06941d8877f08424c1a79ec31b2dc13ce621a93ca8dbf0acc36f4f33886a044411b4f2f8cee4dc2794c6c920e13c9e20686052c764b44cf78f0b25013c8e2b797a90ad508f6311823c9e43188c9e5801304753c6641192dd26324c3278ac53d0c753c4e1c696aa9e2300b4146805925f609da3a1c6a10e861972497c2e7125d3c3604f809b00493c2e059804500253c2625895fa9e0b4b94781c3db04451a9e353936d0daa066204bc6730aae025a43dc67313be21ec04b4f0180ea122a77ec6d50d52197277bd1d5221204a48364009a61a00247984ee98c425492769c1ab036a1cda765c0490a1e11dc34187ca9c531b5c05b84e28027004c97346d380261b4a706c01321e9382e009999a9bdb004cb8a4d6980265e926b3c0132f99348e00997f299ff004cc754a5f8026548a52cc0131bd9294e00997d6949f004cac543f380260fca521c0131f29204e00988129053004c4144a2180265eba509c0132f0d280e00993848313004c0c448458026547a333c0132825066600981988cbb004c32e40258026009229ac4ad30b5146e3488059052e00b428d82770a6a0edc04945358cce567c3fc451b80b2199c14b802d108621249d083a704b20ef4049445b85ba50ba1a8d3910c96138a056c49f0a6a198a054c7d905cd014e2ee93a32bfe434c0548053260606141a894f480a71a1c05694a30152418422d93a309fe432c27b91c1025612dc5a68a8900a6051ca5f919288b7078c0f39133175a468a056c0a92746138427b84ff0bca013caff90d30d0e02b45d6818502f24eb442290610a36116ccce91a2908b4e8c27b84ff0bca00d498880752dba051c81a8ac2815b02a42eb95ff274613dc3ba84ff0bca177402790d3006a53d41a89303015a4c44b6e99751a4616f45ab40ada0c2146c22d81d1169902a600993a309c21774aff90d3009e1a1c12486cf015a02a4012955b2b7a07bcb1c84b9234502b6056806f09731e948e1445b806a4704865906123860a7409582950972468c8c9838700e6051c57b405384d64e8c27084f709fe177402795ff21a61a1c501805308b6528c8308291234657dcb0094f480a70924509805300d602b403780692382432c8ab91c321fe049c1b680b127b621148e34a13802602a4012955b2b7a58e436791c29407004c13584e10bba092435a829308b602b405480252ab656f40f796392345116eb6e960108b502b603791a3015a116a09dc13b303127f609493f093e3012cad849e3ab1a0e8c14049df805a015c04949d9806a3d821cec0350aee15ec2be8fa1073a3d4a4eac7ab0bb2177c98b9a0093a3053c0f5803f1e15272eb298590938f17642ef9813342d26ee4dd896934491db63d585d10f52177c3b6876f0d0615b24e2c76f071615b24e0c9c1138a357c3738d66938b1bbc3748e0a938338346b486eb1c5126ee3678f76936f079cc8a49b18cea1c0a4d6d49510f668824cfc4971dcd264602c97c292d3110c7c649519bae1c5c74e4939af2a36fa493c7ab0d421e22490c03f00d607ac0524919ae865a5470149178a8e15aa108c1650421085e20380cf042d1fee1f683df06b51f2605894e88e97094c16047378026035ccc347238026037ca0a465980265fbc01280d5031d12ae3a5873688a3143ccb587ca889f003ca31421f82225dc2011c62505c1008614b87fa803717442ec86388027004c186844e8027249c227821f14a6008c010801325aa12ac00d89170e4615048ea40218046113c10f8a5300364b54255854123ae1f6467f862512a1006e011844f0042006c08c8307043e294c52c92d50a823ba488040238046114232ac42b0f91193e1e192b28c8f185ca9d4023889e0c1c011864f00360a1448b86470d92246432a84432bda24e232ac64f0caa196432391170d924ec449089fd30ce267a48bc7771f96245c509471b8a620bd62138f4e80470bd4009c44f060e008c00d80130042549a17ac71b0e46113c18382f512d11c8e32786591f961e2217ac44f060e195432786470cb2445c4d6899105ea1c8a4d6c101133d2646a8289ac92d3087c5298a0312d2264429885f1103d) (q (ReplayFast.packedGroup 6 0x44fc015906d1dfe010c26693db239247b422480610d2a11f446f8eef028a43548ce80a7006202c4121806b22be19840a595a088fb442477f91c90cf213349ed91ed23aa1274a59888911aa11f486a81270f921d3449a447da3da52dcc9591e7126a11f2015c049227e00ac0f189c30a1b442433c850d11be13249ed94a321aa47b48e484a52ba51436884807f23aa3bdc25b850d1523015404787f727c65024ae8919d290247b24e1d13f03c600ac024910900aa01fc4e1915f00f201dc8e4919d094a2a4477b940c952319e446f84c927b64354ae991ec938744fc0f1802b009201fc0cd81f500fe014c8c6883d233a01f414686a3097e2d34a4f84b723a920f6884805500fe1a9403d949f2392198477b84a529cd014e005807f22125e4486a812500a601f42ca86610d4a2a44a4f814680a75e44bd184790d4612fcaec949f2bfe014c9dd4049a27e0124005806900ea01cc83691c9233a00ac4e1918d2b7262cc7fa84a5107a2214a0140499f123e1c024918d274e47247c8919d009e44fc800906d0056078c25297a32f2256e4c5991e721aa0adc16982c9107a1fe43fb880127c6500c3308abf23aa04aca5484eb23da034c18180af024208cc6b44abf89921b3a41ecf872aca46bc21b89be809344fc02494bf23390126800906d051a2afc8e484bf2c4a57748f691d5009204dc86a883d2bd2479a55fd00120da00dc4c891d5027a237c86a81e3094a0a3402c80932ab21fdc8f394bb001a268a4c8d00120da0a3402484a1024604dc4c897ad21aa1fe48f693a106062b0412b91e693874004836828d005a01c403a915f2f3a4722460d409239114369d391c880933fec8ef900120da0a3402c84b7009212fc8e4850d0aee500c446884b0ffa502cd1082e5293a4352286cffb23be4004836828d005a012425f91c92f3a457c25b850d227e053c02c8f871f12270c3fb9a21012643540ea8fef118243740e784332651270e7fd91df200241b402484bf239212dcabb450d9ff6477c800906d051a0164b10950280933fec8ef900120da0a3425b802d00b219e47c38f89157e270c09590d5009202cc286847508e6009427f854b0bce454c9a491c929761fdc7f78092a00301a409c95969dd7110c8fa49d18f4247c213bc69d00ce2744421888704ee3baca014fff8f4a46ba7fdc7a51ff347d422191ae9feb01c403a86609fdf078c0ee913f1e16457a7f5c537307d3f9e20d99a28f8719dc33a87c29fc70f1c3c64f03847208dc2e58f029fbf00bca4c4fab8962588a7d2c00f0016073a41ec4eb0cda095c41e99f49f4302840fc4f9f884e5c6a7cdc035262108462fb8210842f17ec10b49f1806a27c27cbc4a9340d0ebe1d7991c9f2300d4afc4917806a576a3a1c5ff2dc9093e12787428fb700fc3ed464f8856193a378c5ff122d198e20a86f0893f127c3314f558cea3d523b1c60d0ec5090633982409efb19dc892422b8c3e08aa1f9c3e707e538a601a95ba8a03140471446f98df258c27bac0351f213dae01a8f9a9ec700d47cb4f5f806a3e7a7acc0351f413d3e01a8fa49df362c498e437b883e0dea1e9c41f2d510bbe1e982ee9d730f4cc6a4e0b881e5c62538d70130c528062098e0a93ff0fbcc4849f7883e5c9a4e7c3fd32ed26fe01a95d493731014c0b4387806a0e1a1a5c03506950fce1fa83f2935716ec4d5474786461d1a4d5c5f117c226ac8138b50935717ac69a49a588365b4cb7449818a6234ea4bec5ef1a7925962a5856c92bf0c840d5911892b31ea4cb74931a3de0bb4885492f8cae1944a0e48d191a210ec32888d10c9224bc364840f0f52092c126824f04920fe422197e11ee924be20781170f52195c328824d049e24bc1fc830b0e3a273c4dc87171ef924be21d88d1881e1ea4126824f11a23e2c1fc48d191a2295408b830b0856244e32b86510e3a1924125865b04921e2c36489130efa488c927828f258d244e4fb87172581234652a81170616195c328871d0856196c40fc9b9137e1c5c3c5966c822f045c491441d8c325e0429887f284ff185cbb3411791a2045c7b5841d085a207c5008531081e10ec9a881230cae192413f94f32da61c1240fcfab022e3dac091842d32c624c432b8651085a1c744d58717087647ba20ec123087624ba08bc1170f520c1c0918011003e03c4207842d26521944324824b04923d7c77c895f0d925f4a08bcfab11a2195c32886490cb6045c4ff89a530ce29c208bcfab11a2048c32b8651103e1074215871d1226259408b89ab12b214747a749659f56207c21589130246658c498c1010876442a489c98f12ca28044fb85f10a62260240fcfab0246658c20787a90cae1944125824f26523ae438e89131e3a3df47b1893112fa263c2f8881f0eee3d6422183a09ec73d8c78e82ed1ef93ae63d4840f2652048c7d5996300220064c718eb932ca262213fd6e904fd24c649889aa9fbb0ffc2854f598efa1c5c4fb48d18fae234420d8f6b0f52195c328865b1eb23eac216878b0e3a048ccb18fde91a33f7409187a90022093400c824f1fc610ac207973507f2028c4684fe38cb619443c5994f0032007c0918fab0232092c1268fe3085a0c127f1d94f0032007c0918fab02321ea43eb840f1fbf092c7c5910b23ea47bc8cf932905da10dcc5c89f69f57081c3d48faa9fbb048c3eb827e9e9f) (ReplayFast.packedGroup 6 0xe4c012884525ca0ac42ea85cb0bae0fe405f82190cb250ec07c40538092475400091bd1f0e01fc01784ad00a6457c02b8065231a57dc4f8960d235e01cc8f881db1dee19bc04787f926d61174048c4e709d2479c0fe90d480cb014c8af804923aa3fe400091bd0ce612b401781db052e02b4386887b23e21fe42a9936b274214d44fe93de80a700ac2bb86a500ee014c9bf91c880a752148d786a52fee014c000804900fe11e42698064809300ac3528001237a0244836804909864724330805b290a5fdc8d780531f564efc8f840ad8e1a0a5c41d4049812241b400091bd005615dc7f691c909361a94a2291e704963e1c330948500ee5fdc8d789f10092014c0f3918d221255647c84091805615dc267952b29b61982015ceeb0055020600091bd33824fcc8f84065a3aa00048de84ad2fce0c0469291e70e5247b2015c02b0d9d01268d7805309421a9400091bd005e126c18097d123da1b2c8c694b30cee221cc3991f0805700ac83691af1f0e124c02491c9098601ec79589f100a64634a5f8001237a58a48f8867320da079c8ea91091dee015478497c91fbe1fe415b855326d614d44e140539f0e3e2414b918d009656e4c5982fd068a4c3a024c02b20da016c24991af000246f423d8887111a4dac3fe93f32ac647c4b06918c8057092c036803f27820b9401594db029e1f6c24984c7004a048c08691c9015e442403094d308f500ae03693c10d4a617c7c38e29231a457cae3802b0926133c26391d52392019400091bd08f6221c9b5985b2fba479a015c03f00da4f047c38e29231a00048de954b0612128423c84970b2a34846ff82531af90006000906d00a6477c01594c9233900ae015805323be000483684cd0092472413580670d3a536c8af866120020d7c23e8935078207c424091af111a0db40a0405380924724000906d00563bbc2498053231a0204444880701a24424030809100d607ac3ed9521024643540588107044e4df49c5857706ce02b48ce828f28c102b602491c90d1e3bbc24980d122120004836802b01221f6c091806b03d6548486a80b129aa0b947898ffe812300048368eef0996475402491c901a244242ca866102564674a9e809123da048c050872b174a16ec056412b809200048368eef0cc2457c040888d1096014c8c68493239200ac14794c728c21e7c8d7836723e207c41a983ca81230004836802b009a0244ace40d1800241b4015804d00d204e4051809183e23ffa040c00120da3bbc26591d5092601248e4868f0056229c24f915f221204e43ed405380561e7cb0691f0809300048368eff09823bbc8ef40018002477c029915f0092472403c93a6809300ac00091df01224634afb91af1f0e0134029915f122e467414880590486053c0f3824902ba3e147c48449094a012488480711e16004c86a80af017600a404087e1136e58cc3fc87f70aee15e440092f9290e0d9c1b5836903a6053411a85672bfe582426484e523aa04ac06880d308060a941ec40498122463400091df1f0e00ac026805322be245c8ce869d094a57dc8d78291120647b434f9791293e43548ea80290091014e015800123be02448c695f7235e079c03f8f87033607e412b91c911e246744f8807300a5095e015800123be02448c695f7235e12fca9980938f4647c2048c00123be0244a5191c8812300b400091df00fe1294048828d052e46748d794bf0d4a5214884949f22be3bdc0ee883d15210246252805b08f200b4048915f0cc20774a7180928123095c8ce802b0002477c252802d00fe521403b91af03ce02448f89533099252fc8848ef71521095e015800123be1294197802d0cf201347c38f892f3a1a748af838723aa237c26489a309ee435423a91e70ace19b412b82bb2ab220e4788872503aa4be41b38123024a502c88482e5046a07221c3c02d00020e1c8ef432f805a00ac00091df0cf20134aec8473239213248ea832f233a0a341c3d79d0d3a457c024910900e22642197c02b0002477c02695d923923c1c8f88091235e00b4a42915f03ba52fc41e850c812319c40169563065e0a5cb09400180561a341c6919d01224724777849300fe00ac231851b23aa15a48c68387175a01cc03b91af22123bdc8af849f110a00022b4c38d233a02448e4868f053600b4024910900e60e1a28dceef092600ac283850521aa479c2b4918d053655640ea81dd0a36457a2b4c5030a0e3bbc2318461071a467403f802b009a0e1c5d6801700ee07e49698190871b3bac1c6451b829e013423085070a064b4c07c438d9dde124c01591af0a3646342b4838d21aa0b547f089d08ad300ac3fb92f9298e1e848af91f1029e3c1c7f092d50ad10e3601484932ac9024603d8090870f00ac0268f87071a0a7414d91af070e46321c6c38d278e47b21c6c09123921a3c03f8eef09261ad4015804d1f0e13643d291af070e463434990d5071a457c0ee88a7110a277a1c6c24b005601340a793b7071a0a041728a530de64422349c02b0a0e1a36783874c81233bbc2498f87097a47549e391ed0d1a1cac7cd918d053600b438c88cb074e024434991089f233c2c86a4eef805654cc3a64b4d8a0e14fa55fc687175927f615b89c3a3ce51cc8fa402b805623567fd91de8467046c11999a08e9b1e7c8f844a1a70e4722024c4a113f900ae02491090cf2)))) (q (q (ReplayFast.packedGroup 6 0xca60088d66861300446914301802253ea17ec01119fd0bce0088a5e85d7004452c42778022294a12bc011148509360088a1284970044501418980220622124c011105108d600888b8833300440cc423380221972012c01100490866031948c83af52b43e341c9809e5802095c2531f7904662e5823a81a7109c97a40af8c0a5162056c77f0001025ebae809724760a34856409785360a3c841401988263cb2008c0190cae1944324824b04920c2c186871f14aa02b400889c911a2034406987030d9604644f087290a723bc48c24011815a295432b865100320c2c38f830d0c9204e44688703015e004404b89d2815f092c964912b1ec24922008c019061a234405686510496196c0088437085627743c58a14802300640a28011015a0c3446889e1027e192432b87030a2e178c057824b04924ca421e91b1231e0a2c8cf401180320c34324865711a21c0c09f814513c2145405680110c0e11d4266812a815f192432b87030ba6075a056c65700320c343248443088210ec46880ad0e06272410c8145027e02bc0eb9328815f192432b87030496178c0e480ae84331924328824b04923ca20ebc5e502c2072628b89e082db0a94179414d8f8e18343824141a0f648c4906828d211d04ae1258249231e4784147919e8233092c1249249243e0a3485c41178516490a083d27724620a3c90640d3849609249269221051a42ea068c55b308e480414a921a815b17442e99328812714c4cf840918efa0002047c77b0001007eb3496d68033295400c811714b5006608b8019081610342048441087a192432b8703049247a43748961065a276a00cc09301a24ca42ec80ad0032007cb86898f1312023c221809081a3196c3248657015a194410391170032024c49180d10886266c79a40d1840e2624047898e815b006408b86570c920c1c38180ad040e260c7bc40ad822e192432b83070e06024c1259329015a272405786e913cd02be7b58fb305163f3a056c1170c92195c18387030886024481280978dd226d200cc0970126089c00c801f0232092c1268f72812f089c04989230cae1944324865b222e27e40808f1d1e3e4ca2049c65b0ca210b4215892f0876244c40f40918ca219241258fbf1e9e0a3c364901e811f195c328824b04921c7438b808f26523f447da828b1f39023e7af8fd305163eda040d10b1eb6435a039d019009615c2032d4dd335d015e30687ca80ab0e641c983f88093017405887e2805f1eec76e402b86425cf2000c00111a900863298704800300048de802b233a008483695e3005e4634024913f00aa07c402b94ef01560f04037813f23aa472486a940928fa525202bc02b233a00bc8c6802120da012489f805503e2578c00091bd099e131c8ea91c92812221c26a936b23ce5044a4a84e521aa04fcab64055809244fc017918d2bc60084836802b233a00048de91af0516015426391c91dce09dc8af4055805e4634015919d235e0a2c024913f2bc6008483694db1a16457a024c02b233a00bc8c695e3004241b400091bd012e21e49f186cf098e2302017c02f227e57dc024402f804241b4017802120da56648e495e30056467400091bd2812221c9b580912add01268d7960d012500beae191d480433fe4015919d000246f40178021009221241d39564804300848c68001237a124c24d91c90d465f42024c02b233a00048de802f0092015444140498042463400091bd005e01248e4805722be01e49cf93f323aa47c4032866b23ce67dc1ac913f2ade5e4427490d480cb00048de845d291e139c274913f23ce68dc86a405780424634015919d0522016400091bd06da572c139869705ca47b456091e70d325e4486a40498056467400091bd005e012444680558ffa5592029c07104660722024c02b28124672010c02b233a0a4402c8001237a00bc3398049004244fc02987f90fee4dac9d093e31d7a0964af782b706520cac02a91d500ae57744604057a3e219dc15b8001237a50442728ef527c64be4015919d0ce6090c2238f852212015c04a91e70d320ae437290d5028664e49cf91c90d3a502ca0187dd05d61514439873880af46748f689352bc1015600091bd28221394015919d00b200bc4d6853521aa479c02294e508b647b49fd910880a700ac8ce8001237a012401795648093000425891bc805700048de802b227e01248368057231a52fc884805500a646bcaf1802080a7015c8c68053009241b4015913f290a0204ce0915f10fe47c40a5881502d9015e02b804920da52fcbc89109024a435202bc053009241b400091bd005644fc01c94bf2212015402b87f926d6020202bd5e3011d014e024906d005644fc0f081d7235e52148af4049800246f4015913f00723e1c714806d231a4f04172804921aa52fc88480b12b86475427481272a7a47b402980d30576479cbf38493098e1f248e4405389d219cc402880311a621f4cfa949523ce124cbf3404980da014ca5f804880a7133cbe54049a21201b48ea804900a6537c8e44053a2be017400091bd1f0e38a48c686730d4a617c1b3802b227e11e424a8661102d012601e8001237a3e1c714918d0ce61a94c2f806d005644fcb1591c9092a523c43c93e3296654f48f6402b8d4a092c0008f871f1200ac2bb804900a641b4036985f007e54ac9e084310cc2053c0f587db26fa) (q (ReplayFast.packedGroup 6 0x13ee3e484ef82fe13ec27785810e3214822c0c61b03fe113422585fd1022169448285808e3313ec3bd83d102fe1c64b9a87a08e3316942d489408a4313ec0bf85a5145d13be27d81ff33de066c29085fd0c4613ba36bc53b28351606b6b89968a431134225861b113a160227dc3d1149913c63eb8f2487a30f441c68621106e13ec278964b0ff913c61e886050c4218d427d84e502fe14fa1e8c52109f60f443ee84f10dae25ca278c62109df20dc52e43d189f613943f08621105220dc290873707a21b5c49b84f10b7a187c3fc43d189f61484310883709ca20a4223817f0fc21cdc226844b1222261441c87190b7a13bc1e8893b111e3f2c438861f0e3d1cde4998a7712fe111c225886a8a4313ec0bf85210e9a1f72290c4fb02fe14842918a1e8a4313ec0bf8521126513c6223844d089607fc06384f08deb0de446b450389be08ca27dc4fb0a05157698685fd2ac1140e310817f088e46fc31b97050c76140c23793b314721a0c8a0855923e513ee52b87d70c4213ec2ae86010a6618d429d85bd14ba249439b897303fe17f4ae7868d120a54ec4fd830713d1157627d87d7148e25bc37a817f143a16c42de8a391076207c30f84290de624140cd8f930eee205a27dc621071a13ec3bf899889f71814aaa815d0fae05fc100861f09f62874523855d0b7a20f227dc6210c0a13ec31a483d9472409c4a147f992ae3f2c4d747378e6e1fe241dc9991f96250a41cc6e10dce40144c247dd82fe433ca2d87dd14cd20de30187d70c6d20a62f486370deb1f5c37a89850bf6291a3bfc38d0a6610343bf44fb840208140bf89bb0c0218843eb96412aaa13ec0ae85e70a8e29742ae8a488a6718042998634903f4b74411930d1d8a4c1240bc62128dd2056125802508d615b2402c6f30afe3e4a401c9bb0bcd122e244848b0c82002c239480188e61bc23feca5d133a17e4226844b0402187c43788fd279227a23fcc61f13391fde2d285bd129d1f8e2c886ad06c91f860bf8a1e8fbb16c451540ad86ce02b23d0c78d00011e06021806f01491486290852912391dfe2de85b1127a08844d0474d8a42287a36bc44708961b5a38fc4470896265c4cc895b0a421b5a056c78d01591c66223844b0a521b9cb6595f08cdf118433787492f4267743708897279d05fe3f0873902fe1c7c49b87dd088e112c3a6851d0a6e1c6436b891e8e9b1f840bf871f0c461dd4494859b0b6a24b47e5890e8e3f1f84311853d0eea1c7c30d8a49149a16d439bcfcb128d1c7e3ee87e10e72188c392853d14ba101c3ba871f041a07fc226844b10e21dfc47987a08e3f17f42fb8a6a8e1b208cc60417f8e9a1c3439b871f02fe26bc31187248e3f1c343a6873702fe291c53b85290e3d1cde3ee81ff080e1f8431187e30e4a1cdc30d87f70f0228ca3fbca6d1f9616d44aa47e38fc2188c3ba872514721e0453347e182fe26723eec17f133a1f261c689728f03111c22585290dad1d360bf851d0a6e1c7c4ce87398fae180c7d3471f888e112c52e8a3314ae2674373838d0f0225ca2c0c44d08921dec2c047198a7a24ca278c8a309e105fe0bf870d8fae1ce2379c201089a112c386417f94ba187c0bf87190c0a1bcc2d48a4c8de71884a2c87250a3a14f4379471992e60804226844b0bfa21c44088821105e4c340ec993289eb181431a417f94ba08040bf86010a6e1c94a2c861309ea0834b31815d0e3e1d3438c855d888e113422585f50ea215723a6c94f0b36252a38fd2d50e4a175c29b937308c25a248408fae89eb0804226844b09e905fe3a6861f0f92172c3108201089a112c0bf84f592e617f4438881111e6241438f930482ff4d74b31964b018213d44a18a3d0b3605fa27ac447089a112c2fc8871111e23cc27a93c90dce27ba3e4c74d0a7a187c100844d089618d43ba85e90c0a21c4408877f11e624143d0840712fe0c2ca9d89668f431cdcaf88a668eff28e44b784070e6d1d3630f86f31466295c29489248de728cc1008447089a112c2fc8871111e13c406096410de51ce631d84470892472c25e91be8e6f113422585f510e2631a392c60127111c8e05081f48e3f1e547c9417f81ca05fc51c4719949205fc4b9470daa7208b2381c201089a112c2e48837105608bc09382148de71bcc37ac5fd0bf225ba379c201089a112c2e4882b14662494c6089728dcb1b9caeb46d78dce1e02369c40928011b2e6ed8101198d1a9e1bc8f108d3f19cc2588fde859f0b3c1a54363b2621d9c1b1469da4ee42cc1489242825f031c097980c8d3334b467286eb1a911a4e2ad93651fb91a36225844d102119be303980b260a057447e986f2a85197637a82328cb71ccc99f92ee8cb3180c3e54657870e559c05f465182de0e1a324c5052cdd15e630b862c8ad306c4bb881f30216043c125455b8bda25d22a2c41b1f4514d615880be8a37012cc59450d882e088a274c3e52659135609c9818895b24e48f744a1ad5a5d2c3bc96e8893f236446d92d725ba60ca24dc5312ed1125624a849b164e05ac5c9449b82c6059c611449598122dec0b28dfc890304d4c55447d8cfa1b5c119401180223c2a23dc0111e19116e0088ed287b3004477e43a780221a9a1ccc0111e410e360088f26870f0044391436b80221cda009c01100250d7e00886d286b30044706432f802260c2195c0111401) (ReplayFast.packedGroup 6 0x311438d8c009147508c39088a2914f05ec07499f8914725448e841e983d23a7a44ec7ab277901262978e5c8007000c0244009800600223a7c0030e9d221600193828fd3000c3f44839800622a231fc0030c7d1f9e00187e68fbf000c3ef41e9974a07a441c4879aa36072a41cc83916160c1c4374839961630d441c8879110704744a887211106330a43cc2070c4610bc94099ef2e1a003405c97010e4225447bf86d3289244ec0b18e108e1b5e04c33882f0e1a3a2a407cde92cf237321e7c717079b1b9c29492e10e620f3c1e692e883d321e441c880f1616330c4428e9d2c82036c96a966302ba1814214861f1b265ec471d8d3701120efca8a81e91c22066c195827b14d1221696a964101822c2c4428cd5190631cc20286e92dda215442b85c111f61eda44bc4c90ad5203e41c8b0b2c82030474e880f0a5239e2407ce790dce34dc04496b7101e04ca447c1dd22c1222604486bf20c9221608e872112a2220e882887d8202375a43dc4d10d5a517a43cc38d107121ce2fe94d890e31c844a891ee87470e8c725483990723a6a437cc3510773a74ae78d92907316ec5d2481b91664b749a78e1090335da46c948118a62149c74543e988020fa2403c6170c5a22cc411881105ea201a408ce232f16311a403cc012f1636ca402c2532ae11ffe759825f1c423ac46d195151a8d1ff622191828fbb0c1c5b3474da5ae3e4c3bb92db3266066c1d2827b2c7a0c8407544478786111a098c101084a04c2381c5311d391bce641871b19a91a363be8c9e8ca30c6cc90408d811a422a315c7512d6917ce18d8f3a8b935cb414080772aa5157632a99b50c9d114621a8f39047606a413b444d8dd22152225d2dd139d112602e810310464b7400184070bfa4c3410a95f1029600c43ff43778852080496d92d706ee21b2223c40906363e3c0bf43d184c2594403941a7b266069cbdc43a38f1a0242174cedb1f81069e001875300ba362c98f980b11fa052c0b487f1034e3cc4a9b881882ff20bc4828f9332661ddc0cd865482131194bba40758c0e0dac2359542800f183428b40058d0611ba001c07507a217c40ff8007000a000c226844b0c2e5e142238905105e22cc316844903aa11440bf855d25de201421497b932663e4c0cd87770b925b6450881a708560f1c33183a31036282c188880707fe21cc38182e902111726226844b07a201d4bc289050be211440bf86090892111c4158f53140e443cb6c815d141a0f1cbf4455d88a205fc304844900ea0f442f8844d0896111c4159785116624142ae8fcb1ea6264c2db96d9221e265c4ca815d2ff60f1c69889990ab624522aec83b07a105fe228844907a2185c03a85f1089a112cbc288b30c5a14740ff886f11fa111c415855d0b923f2c408840702fe3cc498287b7309a057406087490dc266a49dd85a11479172622883d10c2e01d42f8844d08965e14459862d03fe21bc47e8447105626bc2db840702fe3cc4982984d132e05743a4967b133115761e8861700ea17c4226844b2f0a07fc43788fd120a3e4c52e8795260911461e885ad149111264a385bb07a1111e03a83d10be207fc226844b0c2e17221fdc77d267105fe03a81ff089a112c2ae407582fe01d452843db885e18943ee894c847f1894126823e80eb25cc41c87fd10720fec1ed883914ba01d42f585f30c56114422384492e924d440b780eb090a46cc28391c088a316dc511407587b620e43288a5d08a20b1c22384492e924d44bc4816f0d1a5dbc059802500ea46ca346c6170e9a080434688b30af214b450f445187b620e43288a5d08361844223844926a25d3443886f30e9a39c42a6845123651bce30b820108521bcc346819b120a61042ca4871ae9205bcbc493510c2e121401280eb01665dbc3a682010d1a22cc4ba8a328ca30f6c52e88390ca11fe635087f7908a1b22328c5ad07f61ff42238449125216dc511974926a25d2c32884ef090a46ca163c41b0ff20b1c3fb89f290d7026c9a880eb81b603ac01248458cee19d47f3483d88c214e4cee851290730f6c41c85bb204e255a41cd6e7107120462d08a6e8ffb16ec3fe474d8b5a26821fdc5a110210f6e1fd883a84430884bab83dd07b6037c06a874c907716845264805889a112c1009665100913ee76180e50c1e577c0b784fa902316b45314805885220121fdc8390c2e17bc226844b10220884a2a83db07f61d24bb687b511e621c4100899c902316b441c86170bde11342258fcb1342080421486f310e220440cd88f3120a4d3c3e896cd14121ddc32a8a0e907316ec4a34829854a034a3fec5ad12951fe602695332da23f9a3fbc50f1fcd1f86312894d085e4d44ba487dd802208ea3e4c54f037a05d4aa74793835606d41c3474db0221cdc17982368be705fc3a68a650be628fa3bfc7371e051d362f585ed147113ee11183db0e6e08dc78281af09f60bca39bc10f0216009238fc43504ee08da38cc7930e69195e2c084330c1608dc97281bb0bae0e1c32b85208b03043cbb545218312534227dc5d70cad13be20d86111d9627cc0268f0708ee19fc7f343d182fe294208cc42f023255520bfc4ef07a205fc27d85b1144d13ee2cd84ef87a205fc27784fb144e298c81387f689f713bc27d817f0a421694511452182fe409c2d2899731122502277c4ef07a205fc4b585a512f5))) (q (ReplayFast.packedGroup 6 0x1ddca859907060921ae40889230c5a22d4406813300fe21ac50b944f04fa1fda435c5ad1a7d0e8e62f8c73268e324a163c7fd061d00863fe80490fae18442ad935d01824c2c0bb840f16161a6421680210c224c2c9ae80c10fae1a643c6978905be0e8c00088cb0a62110c3c6800111965d240b7861126ba03ac207930b204e08143d488b92eee3c6c9cb87310d7e285c0f5886b00de0b1c97f91c3119e465c8c391b7133e456a45ccfe70a1246943cb91d280435d2430882050f525e3c05a83f91e36589c7f3864500411ff6024855b2e9205bcbc4861126ba4c2c8138177040a1ea458580d9004a1ff421583c7060e06d420c82dd05b20b54bbb88e70e7e29843c48845074a01b4a2788b88ffb0124308935d0fae03040bb8b0b0e330c1c34cc9431181156e024861126ba103c58589410ab65ccc7f8867d20fa56ac1e5830f0e320b9c4968611040a1ea434c47199282156c024840f20fa56ac1e5830f0c225ccc7f8867d26ba08143d48b0b2b0614c44d286998a8a5e3c04a80b50701156e4a080492e922c2c3eb855b176a351c6d183bf04be59143fe8e208ab72c2c2ad85312b05156e0bb80490c2e2c2cba4861126ba03043eb8941127624dc48a855b01b61a64b22871917022d545b3893387761ff612987fc8e3310b4060871908861d3238cc809116204cc316808913551a662168611040a1ea4195831b07861b4c13d96e12a52066c3bb945c8ab72c2c0bb8941122a0124ba4861126ba03043eb893b126e10b40ae8205081e1ea4bc7855b016a22c445988b507f21b4c96b936310c220343f78311026624cc34c8bb717022d545ce86eb0e951a66bbd8d491a0a1a647c983bd07fa1c6419c493b8f1a0e8c30b80010d1a232c298893b0c5a26ac2dd8b8b0d7e1e743ca9592926f030449b88c10a6233545db8de91a92022449e49438f1a000434688d5119614c47ed4941809253cc02492d50c224d740bb8b0b0fae20441838937926e2302280c50132e524f6bc08101025924ee45888b525b64b5c406813312765b645c5493ba79a02246894937818224547ed85bb16ed24d6585887d023a447a499cb6701123392497c03f280d24562dd8b428a5b14c42968e6c91833ac46f3986719a522e66a48c5f30ce33d2408c8c110223ac2451d63d11610b7ebac82df1fcd165e8398e9a82ef228c0bb8597122a0c3a2cbc04902ee2c2c1c686112aaa1c0c451935d0a8a64e42a088b92aa61e3489385968e071c0c74d417792664dcc0249789114624bc207876304d218449ae80db2aaa06240bb830f04ee1c7cbb5806b00ee1e3400083cb142e1cc2499c0490c220e34aaa9789161624cc0ca907304bd24ce024861126ba55542178205081e1ea400b814f02a2554ca629432925f228c02487a90c2210bc9ae838d040a103c2a2978f2aa602d4538805507f21b4c1c194513142285c6a385bb16a9228e1c68b0b25aa150418388a31d3924b6ba3863a925314dc23084d2924b5b646fa49238bd617b4740455b8ab6247e2dd8b9c922f03a4012490f8e82055c2a848dd8be217b461546fd8dfa1bdc11948cb8efa393241dc31307623d9a398c77d1a25171e3758730842b0ffc10a40499d3e171c024883b16151ffe322952e8e1b1804317853710050fee03581d283d3010c0fd4049860e01244418b0a80931ffc38685c71616188c0f48e9d0e4a254402488dd1b2507a60f487ff0e1a188c39289bb33de066cb459281085e171c585840b122e247c487930511e621944658de91c9a388c21383fa923f5a2c31182070c025c3405d80b931ba179a465c90f260a23cc47d92d710ca1fbc4658db91b66235499d48cb8e2e232c45e93210a5e38b248bc6230e4a1804940842f0792245c98198e13031245e205842f040e5c3405d80b913fe0fe2465cd3f1a2659c499a88bc901f03dc3d9c8cb21ad1c362e38b0b122e203c3d985291b9a1c3465c49178ffe07a421792812d161aec48b8de91c9a1df4b968d49076a09b49278443245d245e2e38b0b080e2544a148e78901f37a43868cd48f67101c3d99867101d1ece641942b1971171e3ff81e90b8e30d4813974f2cc64b54487815d0f66388c7538da51a921004bad96728f67243c6c984050dd21ecc47c88631c225c8469b45c79616245c48f8c2b188e0c1c5fa8be5080a171a48fc7ff122e07a4ba783071c22364c74e95151a6d247638b865a922f1ffc48b8c350ffe07a4813974f0ede5d3c813890f1616047443e872112a244b248bc38d186904ae1dd812a921f1d4c3a88e189173103445c48d3a886239245cd30111a65dc2438c0eb26bd206e99a96928fff21c4585881b060e1ffa437c52f3055206e183881b10de2c2a40dc1e91616409c40d85310b5a3a9a40dc307122e07a445c9595121e17bc40d862c91730c1c45c491783d22c2c48a8703117120e607f814b0fcf1f9c41c49158c1e4d7caef955501b605bc179871e91731c1c2a091cf11723a2c3778da4922717bc3169361279124463be8d6e921f18646614903a32259548d348f1a1a6146243ec87d1985237e14e908691af300460d826d17c922a64548c4685a70b2416983f891ab1df4d0c48d38b9643ea468d7113181232e46580c9018e2fd2465cd89018a30aa3f9c6190fe65e02438c7d910e122e638388b9239d2306298983891731b9c3748d889153) (q (ReplayFast.packedGroup 6 0x8d408e90f10c4a62c4bbc8281143a1f6211ac5410876110c4a68a2b0e421f6437c8a271e560a2411a806d2b1a165211ad3230b2a1abca67823485133cac37f8985051203b4232981f29964d62513c541264628742678a271146002c03598b52b9128ae22187d926f2150437f8a1d09961314267989311460b54c0f988d26b128762a0860d26461bfc50b96dd05aa4f147a394cf299900a600386290a82233421d8a1d023a081c312970d01764ea40144a27899e615c45149578c1a4c8c37f84c30992533cc1394cd0b2a14640d68956933716b45a087f316e907965eb8cf92ce233ca014c5bb16a5001e31481e5023a18942178fcb21e25c34bfc823b2ef202ecb9684430052270c50b899b05ae001c3ec40299302418c8d290cd232a00a42bb81e72c661e748e0858d0001287e24186a10b2907960418a1d143e0792511c5cb28f1287e298894d0106110c365886b21fa0efc1dd8f451c2a260c4dbc5ad1d2d0796880894d088610ec8d286cb136e07948e88717077e0ed41dd8b731b6e36bc04d81b92bce5634c5a41e5aa7a07924dbd03520c60b544db4a1d929a268e4d589a2942b0fb40ad8666942717342e58590934726044d14a1189b2134c33c93e483cb0794b0f8a109337149c2988ba11336601471a4a11a32a5fac8d24a0fac1266ca47ac64511e92836c00984b047d020e31484430d9e150c4aa808294171e1c1d24a098ea6602a503c54d0f15280e2a389fb13f20292500c6ad29c127f615680be93f7010c01f856c93f301ac03796ae93e316ec59f49ef8f0a08ca3a3c54d0e8d27a6144859093cf4e1cb2983a48e8f1e143a349e1938a15ba4cfc1011bb9164e1fc899f3006164a4efc1fb1e0e135a4edc11d119f442c4ed91d69147233c451829330e1228e8c3828b232d045e02199b8820f041c08b82930532480234ec69d1146423c14a923093bb46144ee8299051648da4eed263051e489a08bc117243507968e691a5052646520e8c1d1208e079482e49db8a621b2a4dac9811369274e320958693a317844cf49c9a65620ba4e1d1a520c60a448ca49b7852e46124dac97d1347268c3f98cf0935f08249cd49ad82022cfa4d1cc5105ea318a4d0c06b315d03a62a380e8933f177ccab83f8933b4b6cc9942c7855a0b1a4cdc5310a4e37424ccc03508160b24b0b4997897612bc8494993880e264a4cac52505e9264e9958904932318247a9498f89a2010c26c49898b9a57f24c2c1c7037e20424c1c185320125fe31485411282475a4bdc5470b1e01e4a3749798b5a310a4bac5eb186525ce2938c2692df16b4619496b82ba64024b3c5311c2922fec7888bf320125862db8af692b716dc6544925924a18b24abc0ed10211f8e0d986250fc6515a4aacf490a623982259c46709ad129e0d681b70d32199ccb34499894e12cc24c8ec08967470c2599060894f46cc8db84a720bd253e10498ce9297010c02681f4928f01340cb481190220374012494392f22a94547816315d92506587852515fd24f6038938a92771864c9f49378202375237bc6f7126b580c7f3492d8176138a492c6190b5a3302491c1c7037e009248bc48509ad24562dd8a8a91e316b458448e78b9a571246fc5ad156d237632086a108ee135a460c5ad0b762a3a11ac23509ad2046408802491735aec47848a9b166434c26b48a391be1a72435c5310a4e39f2380d81b0e01206601a98749023199ca7c48078b9e02fa3fec03f13e51fd606c86988f9b16b46ea4699836e1a62399c0d9122d14362dd85ad174503a620b85cd0a9e143496880e903291c6627186530c961e2a381c3e73162199a379c625086a4b9411d81bd04ed0f4e3be83d28d3306b4012455b835a05bc0fb450f8cce0fe21d1c02508f65d4a16fc64717510b1e06c80bf0b9e1432108c77d284a5b620bbc30702ee18a42808b0b00923c944088541126905de183842f161618a428080491e4a204401088dd081e22a40bb82112e5e58dc16f857884232c2c01086290a02012479288dd11520e8c457862910222374163817704222edc2d78ea6842325d417a88b316ee377c41182108a0301243eb8e9b0a0200845858c351d3a14c430b88188a030c1c02487d700422c2c74d87d70a02143c2ad87030c2e17c41e3862d116222d496b87ef12a21c843e987cd2356109c3cd87331bd1156e6238c0117ca1c5c32385310fe914b61da8ed08a031f5c207850f08560e8c1e18500874714b41d185310b762eda280c52d0be20c6c2ad86170de61c0c280455b8f52585416699310b2d14b62dd8b2e8a1f1e3428785f10002232c38d88d48a1f1e34cc580008a03228c31643a38be2201c5db82f516ed0b7e45888b325ae208c7ee8924858f3a2440888dd1152031c0bbce8b05ea3732010c04900423fc430897330ab6409c985817716160b1c16f8323925a587216fc049004253ca163cff10c225ccc33e902726165ddcba4840f2c6e4d7428782e7058e5874ba382df085a111436481f109b614b44d242df81821a62163c40f2c6e18449ae80c10e3103ae0da96e131960c8c3c485512eee14047f340219616012420781770ab6409c308930b26ba1f5c3fe802108560f1c163978905be5d240b780c10c2208143d483a3117203ac01280b5016e22742a885e70c2621ac7108d47268e368a45cc1b52dc2632c13d83ed0646) (ReplayFast.packedGroup 6 0x17e41868307019a0f34b20838d018229f44488b38879b2eac18680cd060e211438b8a392cf20f3458f80fb250128e653d8a7d080e1b94cf7885b11e6186c96b8b0b117a07145434845950659e459140cd860e2eac37385f9061a0334b2080c1147214a4448884511f61fbcb5b8b48908b1b9c2fc99490f622dbc3a888449473187c37385f91506216c9788401120a2a1496e93730f621d44547493f8e2e2dca066c0cd1646619c53d40cdacf2187c37384070dca607442d88f311fa033449f92db0fe264ccbdc8559261900260a58008946b066c40b4a338eee3ae249ac6090ece27320c4c61126a25ab40c48581061603544a082d12b0a0cac49a4a2fa66a1b8a32bc97f12fa168c73c45218c2e2084411882b25ae22cc47f92ef304618b212bc4091dad06262c086570216095c290818907ba037c1c382fd2d7d28ae09b9350944f0f0cac7480f92fa008440743638636062c1b196668ff7676c75742c985921fea50fc2b1136928761eb833492ff28744be897f0b4600824bfca1d0b4625f4407cb0b0a0205dc407474b87fa0ee4129874b057e03041eb897e943b25f4506830b0b4614942f682f51bad28364be958294170c346cb49f38f1a023a4bec5bb04fe2e6a369cb052eca36320d3d31f11e64b6c0d344599f5a22ca209c253057d09fe2dd84130da627cc20985bb12fa001c546827f01921f8422c8baa93e7104c00387fd8b762d8a13fc5ed04fe1ff24f5c61705d1104e4be862505c2104a4bec9f10b7625f436985bb12fa001c2f686190c5a22d43f78ba916c61bacb5b8b5093d331dc3778cda93b72b448e749c39b321b9c6cb49b5886250024d1ca97019e2ab24bfd95513e525f6185841292ab1494663494f929e00924a0d7490f521034102842b0b8a26bccb84931861a001a492c6eb2cd524560cd99c89227109cc6948cf854a6292460c7210fb247ba209c4130b762e6a45cc10b06b111662f68458916f16ec590486b81926622422d37316e91dfe3bf84e2907b2dac9e48bbe90331b9c3758c7890231b9c3758d74900f05e40c680248f9327a42c744138f92104a3fecb2b28f62d8a3e4c5bb1e851e0606380c917e51dfe36e83f8882716ec2f6841316e51b4e29285271529084621182108d4f181c41e4363882a0d8a34dc9551e951996435894086ab0d5440c45c588561b4a056c577015912062308fea82ef001c0bb43b389821e02034c06909010dee1d9837a8957075425540d381f6034a2acc14b00050abe15682af09c5116648993c90dde1714b26441385ea2ea20c3c6250f92061c06f80d50e6e093411c41878c4a1f240c3877f049a1cdc22c41878826061c10e450f961e1c5c56f4459a5ca0f9c4038f0484d309a4025804713e5018601e87fc800f0c1c0034053ae5a1162003c0070816014c7e580612c6e4de408e872115be24c48cf406180a63f2c003811d1586156481399c50a1e0184221897c8ab3001c478450f8c521b3c7a58543239a1b0c57b405380a6001c4bf92d5338a16ec2878a948a3710ac76b450f95063d1417a4235808611da029c00700a6143c31487d90cca151c304823513f6567211ac6290fb21824221840b046a513c16b99310f96434cb069782846b18a43ec8007291219dc4229323338a0182051c1932279014e31487d90cca18242a380070a1e110c2ac851b21e227ec11a80a313f2175c029942d2d11014e4a089150bda014a28dc0070c525b7450b8a1d05ae270cc9889410a366402332c0071181129e4fc84a68ab31b3c05596dc8a1f16ec53f44a793f6028a22ec5ed13291166c0098c314190a2629582f483cb600c28740619282014e56f82f5161d00ae42286c6804f1a6c3534007860e268c0038a0b1e4a014c144811d004e4b5404f809b116e2044ade81ad00c226d40158173119e1dbcae188e28057153c03f990100566604492876f2d5622d440681330182079426295c30b22041c2e585d7117107968a4926d22ee4adc19885591be5018645b81f1119e442cc8095c30d9657b40f240278512047402989a31416001c2bb8953004e233c8d895c32f8d009e24984e5086e4b54467910b098a132cae191cb237e478403086650d1e11fc443936b08b211742a98a35004e67ea144c0531f9643c44a640539346124c0038a0b0816014c7e5811d051202040fc82d505ba03b425349b59f9626d245bc5311d4a30e42d68a1e85133f2c27282b7078e233c040937905aa141c4f540539346001c5058f2500a604744ed8289136a41bc04091b1052e0b548c742898a3a3c9421b92d51f1602047c680ed05b222dcc8099810511014e4d18493000e282c79284e5081618a421792d5129a289c8eb8445085e1894103840b056e5fe47c6823b2ef25cb402983cb2cc226fc9d589eb88a627aa513c5311e8a3a9461c96df143f22fc74b49a392aa18a42a189a287170e2cbc14a07940e1652505c86b0c5215044d1c00723ad266e50f86c8913b10ac44e495783de07b40288698800f0c1c003408384fa282a014c75719a1001e0148fcb0106001c31487d913463f2c08e854112ae4c8c221899b03f207dc262809b2c1a1654ac688a2933715040dc81b7035a4de4408809f143925f6c80818302e60e8c00a881083cb25f449288b325ba07943f98c5a930b092c0fd42898b76266a014c007010618a4221843b0052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d4217820703120dcc1dc894d0c4a008c029810b0e420d6414f80e1174e0a04531836323350a063d4828086c7646418fcdd904da34e214fc721063e298c14f418982ea087c21784150f52585418d83c303121604222830b126a295418f860d2f262e9c1b181bb2f650d8e1b585170a3205149ff81d0863f1c845d38a5f14c60efc8d54281b2624ea427c8a4c843f05d41408fcb085e0ee4bb881b126020f1c515813d027204dc0f985cb0bae15a410f86db1e76144c190894685030c2c1b1860d02ea1c8418f83b9129a043c207813907965bd41408a171a710c7ebbc831f170616a4710431f863e2e9a1b1c30b174e05d4217836306e60ea41dc8a630efa108c31287cf0476241c0cd886706fe20121b9c7e107710d8e5d3817503122014390831f877a298c8d5829f888647ba0bacd95063e0a7c0ba830b190a1c5c630874f07920c2c6428427054a5d345e784032d62105421586630fc6333441085f7134d0c7e185829f02ea0f241b1861f2e9a1d2c30684292d6230dc201831f139a1d2471e861f325233dc1b98d14863f0c4418f890d1b7633dc35f83b50efa469cc4e800086c70f2420a974d0856198c18d963714aa0d8c02b876502fe208c48181b9112630dca4489e30806002c04c8a3904ca513a481c903326e269e201831b04260574c7781fa920730fc2cd8c4486c70c6c1e4836302fe100c411947b1b9e3a0c38b85f73042084c0cd815d109b63bc0f943b98f1a62dc000429f82ea240c14f830b19090a7e64a8c610d7e094c1dd83b9078e3284136829f134e2132481c30b14ae103c481860d2de228cc1d584430f8e187cb534a33885228cc2018a611bee0dcc6da4a6187726392481c1751206110c528874a94af05d41e389029473080467b84290c3e0a9438b92f1121a608448483110336217451c4a3398260ee45f349039c260ee469c46db900a297c1dcc25307761afcc74436386c6297a0bacd9506160ee40ba8c850db62d123f1d2d710b221b451987ce8db71c5c63086db0e9f295c65046db86360f0c49a9916877305d45a28c850e2e32541de83b919761834b788bcf192a103c63096f504a61b6c39092208db7110c3a743b987fa1c5c15286eb140a2f3c9a880c105864d8c46d87e30e5d05d6185817531920ee2275c44312050ee621480cd171a2de4b788b3108060dce38b82a50c3e080445e9821121a24241b99684875313ac719417586160ea40ba83b906360f0c0bf8823186e252449a8e948773187c2148b79054a1c5cc1087d303362424534885d31750d8e6018c2d05a31c5c35f984e82eb0f0c18d87a9040a18441b185c52e924d444e686db02ea4e641688143027e56143b2864b0d92513cb8b8fd487530c2c2078a610c1a0ea43e396511c261c845318d3904a648821d4c3a9174e384c2218d39186e0ee43a74a638e2e3762530c3a90e9520167048db5140a304a1d4c30b2de22e9c13483a91b6a33dc1de880487530834978890526c621847098e7b075234e23a5c74b1cf5297e67b8be7140a34ba52ec5a90b2d296e3b398f0949b18343b3818d08d655023a7c16304a61d3c89848859fca5c2428c4147814214e40a347e38d7e318231fc2550c7d1d3eb2291828e97293461b44eb89d630721d4c6eb0e9630da134c41b0c225bcc13443378fc65dba142c2850751034e98097710c26034a18ac8850c7e1d3c18a833694b31c5c52bc3d3117929563dd989894a705c40c0802494a3184498596e72dd258747f84a4d9b2a28146ec44eb9ae228146dd42478d7e13aa122c245048e21b24d6c9ad16e529263a98401003d291e30187d70c71290e0ae967484634b641184a3f84ba009251ecedf2d7928e6c6682f0912314a444849b58e2e29e21e9c90910ba241c43383d2930f17fc2b7483d880e3c6236ac3df05625e3a143c3ff2e2503365d380cd050e2ea21e6c72122090a1e143830707990a1e5d48287079b1f5c41e42878f52180c20787d7200a1de402f867d0e0a1b5436c8287061603dc1e68a8b16c22ca406286c9130e2d3a1e6c7a90c06103c3eb90050ef2017c33e87050daa1b64143830b07990a1eb20883d040a10b41858445327243ec1438304912356cc2e08890879b0f34b6144eb8e5e13ac9904845a52612c4853483d8e4224fc8f7479b89b61a8c26944ed884e5c92066c4ed019a1f62276c0cd173e2ef45dd86e7321a0334173830d152503365d580cd0e0e13b45d08b610dd23de43cd883d15165e6c59486052c8210341c6978f1ef62cf405a844330ce46a45b88b4f2a2a0ed45be89b5170d20f65d086e9080a20f45949641071a030459e861f10aa0c2c5b8483d97420c2c5b88f9f169d1e6eae68b6089db03343838bab108a1e6c5b5883d0dde22644798b3325b64b5c1c68b4732665b5cb668f9303362edc5c78777102e19545d8876f09d91e6e5d580cd0e0e28f451c9641071a64e45b193c911f61fbc373879b14fa14a4b5b8b348f374f2447d885711e64b5c20280c10dce3e4c2219521058246a4833879b052e4b7c53f4a398dce28e251ec6e7147a59041c680c1061628fc20293c911f6215cb768b72947f1b9c2fc8b3716b6187c978885b120a100496e8b5d0f624dcc3a88b64947b2cac44c8b62947303dc86883cd879a03240638b20908b5accb1a8b6a879b29ec0678a80819b2e6c5d48bab0dce) (ReplayFast.packedGroup 6 0x240e00399811206256c212861913e229ec117882f1392208c58897731b5527c620e89931621276e27587fd00ba17a44c888b90b5a256e74b841d1611240e51789030fe517a6003930b2b2a5d342f488c18e0e18a433285410fe6276a3fec4eb118201744be96f10ffa17bc28685470c0e16ec59582df107a2412290c521042524469788e968ffb25f4b78830d12b625f4488850d12ce24142a387670be2208ca7a815d0426100c3fe495b8b762eaa488c5bb05bd0da61b48c3891830174039895b0c5204743ec88c11222442a4adc97d0c520474390850d14b61a6c2a191d122022446080850e89d7017403984eb13e11fae0c289108bd71fac37144eb89d617aa46fc18526061f6404e8ea889d71c841e4840912b6028427581f92c6e47bcb85871711bd13ae05081f9037213aa46fcca330ba318a275ccc71936316c35f83b504da13aa2f5c5eb156632f438d8aab0be22f222f5c617000e56542f5899113062a1454e8aa88bd717ac46f871b158316b46674aaba04e641254ecc6f153a1a6ccf88ab89553336c38d8aba93e301cc4f84a9d8c2e3d04bb48bca91a70a9446986e295371c5c66342c591e623ec4368857062260241624a958b5a16dc72a4a919e9a05da293c5270fe5272620389c895170a94b834a8782022c42542c5ef0be22f4a541c5ad18e117ae2f885eb17992a0632b8bb694ff195c5a14a7d813a009253dc6cb161d264e4c992f094ef1c5c7dd49b58dd210144da49d78b7616b459989911881259e4b78991122b16ec595482d998e14ac65447cd9e822ad202ec05d1b5d198e69880a102ba24540fc405d92ce198c0398c7f00ba20b43e64911b1de4c0a416c3c9030a34c42db8dbe8f9b0c3430c83c90bde1f3448884070b5a355c6f186e333e223f429587f11b82084c05096fc8f9b1ebc314817d33f2037c3ec8ea880bb278c03989670cc631fc30c83c9081217bc0ea805d0aa6409c3e68d5917da275c56584070a6218b445888b325b6208c7c7831b1aa210844168009045d1f363d787cd113216dc5338a771ba2260c6e24a7781262b7a3e6cc0501262a7202ec05d0b5a355a02ec5ad1bc6024c570400980ba0024109466392ce37742d085ad0f9a377c3318a4c8f9b26443e64a71878a06e43c383a50d621652537c6bf054117ce390878d19ea25446dc88d5076a49fa039c07314de36bc2178fcb079217cc5264a6f80e6259e2dd8b72922316b45ff40d38c9a56ba039c967061a01cc4888e151ac21c5c32382a51212034c42e8df113ee3402536c5bb16b9259e0398aeb00e60c3c0bb8911000e102c21786290c2e27cc1e3930103625dc4b1b8f3b0b96259c70a98850fb20fb4ad986e10f96572417185998b3207e2535c7450649299e2d0804894cb031c0628d5e93c716840bb491b8b420082488c0730b762dfa465c751181d1f4ec4299ea8b33625caa943d38c860ad21bad6df1d2d0da674b96df1d490bc629599f082e756e450b407387a6299421789e30b920c341e48409088a3f2c0b986290c2e1f64178877b0b3201cc71c84270fa2242442e8a6680e706143b3993106c201ccb8e42f18f1a109c30b872112a21f4c484885d11ae0bc493f924b1c7607fc1b4826d19ca246c6a442f183fe109c30b87d31212217448888cb08060a9448682f106ea38ea533ce971a6a27dc6c848d791ae2fd2532c3d3085e5cbc7e585a10a01298eb9786290fb1235e46b98e694c30f6c4be4a2f95522aac54d8a2f0c8d297e5548aab0dc62a6a1edc60f2aaa0f6c11143d38b762ea438b864716a20f4c5c497792b211a9e06086a694bb185c38b86eb25d5295e96a8d6294ab195c5b94a4d8f1a23540004a398b7616845974a338b762cb24cbc60d132d28ae4d3800093c710cc18d83c51e752736000877d0ef638ea4d3c77b1195265e3b399310a8e13f49ba49758a7219ba30ac6151749251e61a8599186505ce985971f01be03540b949038a6230e245cc5f112e920563038814908b116c082836a8f731034c5042bf8f720afa131c05304c60c34b78830b108a389c7128d65182636d47cf8d06910b512c442484584c63a84b78830b061a014c61b8d951d4637644228d38867b5a4c3ad816b067921161ff82a52626094c3749686900b0a5488647e38356646a281c72d234d13b628a93bb08d2140a131cd3904c60c346ca426380a60adc383990b0616098c3f18e271c1236d4712840509da4f223f1c053056e642c38382530fb2487a131c263287264ec3f147e7a43e110c90347e3ac865694b1f92b9216a0a549224765801e002c0e9474f8e9e1d9414c828b24751d96909829323f91d3e9379207051e48aa2fbc5f70e9e0a4c14e90828e9f48ec14890ac8e971d2c3a78297053242b23a7d08d053649ba3a5d20724260a7483b47378e6e265c4224737895212d425b90948db7419c0f191388bef49bc84682952455146689781dd208d145e85384a32139144e026847287530034bdb4053861a014a1b9c14f27fd0d8e45c894c8653278c1cf429f83aa2972140c07703f108e60ff828682e70bcc2e685cb047608e41f2810f0e6e0ca40ad4105864205ccb5f4103820a040c3f3405380a63a8210fc9f725e64bc20c4c14309a505d61e1831b33261b24a4486a10c9d0386201972a80a736540ba821f085e014c7e583c9061617cc1dc4053843e)) (q (ReplayFast.packedGroup 6 0x13ec2d084271f96254453a89051212217446b81ff0af10cde42680d70e4216847e589510f1a235496684430be50b862a3833681af0b8479980d7118317540d781a9102921ae4f98b0a909b16b47e585a11d251fae12998788f9b6214cb0819703ed17a6a9d890910ba05b46c845799b26244c71d4415830a34c212bc181013e07ea11fd3352ce1070e08098be82e30c9c0b8817c801323cc47e92db0fe208b496d8201045e09140044171861606f40b882570f5210540e18579132208fc45745798af223c2001d93300065ee22bcc1bd04ae5d3412b85790bd2259c2d68d910c325da4328c5311d2d17a630c85a10b5a251c6cd849b1d4d15e60b8807f0ca22a0ccdd80c52ee6209c40687cd0265070e18d83c50385095e2168a630379070e40398ee82e721ac83a8c6c82e306f41e48651037a18a40fc81fb02e206042bc82570fb21ea420a880702e606dc0e194a50c821a94539944e84af15e40de81fb030207e483791b10bd2095c14e87ea8af306f40fd9303109a1ea420a88070ca222d44d586a70af222c496b8f930efa22e62d68d10916b16b462e450da9ba1434a52480786360a0c4078a5282e7074c403807702e52136314990e8fd71fac8f0480f8416287a403d44f2dba01dc0e994a5001e57023fec3572a391e3e97282b10f1d19460de83c90ca206f41858fcb086a08fcb9741bd837a0c9c183817c8a4314c4588446b8bde101c29041bd837a1ff423585a10cae25f453f8b9d15022d9c5dc861913d91ff60de897d0ffa0c6c1e1893520e51ff6193817d0616191c407470b8c8e1e340488b8a821b1e6c26d86c90cee19d4bd040d78562043427080d7017d146ea6e985f0a1b1abc2ca41bd837a0c9c185817c837b143428d88af0b4201240de98f132020d5c1a9907c84af10c412b469ba7de60f228dc6290fb214342218935063608fc31487d90ece296c2a1869b0d9e49a21b5c60f0e160caa11fc6470a01070e0b996dc80d301a4c8f41bd8c52150c34d91d68223044421a9865038606f411f836b0a351fae03b93c28d4f4fb44c08ac68cc714ac5d446478aee27ca235c5a108d517a634e95b90281084e20185f10425171e18d8409272e29a22d5d2dd1046671452f8f31337a2b6a235c32702fa0c2c314846b12fa012428088af0b2d11ae2d5846b009116ae193817d0c52171c2f4894d0226045428685ab0d3625b22f4c32702fa18a44a68113022a150c28685abb20213ac2d545c7840e1894193817d129a044c08a850d0f52201c4cb45ab82f20092293ca070b21146e15894f889d7151cc924377935a2a320bec5a102f909fe13f8cd0858b102428d427f999e1b8c638417d82fa0c340bb417d80ba01cc13f8cc3084a080420484eb0a4e0f241bb845d1b4a3ad41528899188e05f4b8f80c105890ddeba6845d1b4a311c152840328f62084411837702fe3932293c4e512fe11745db44eb80e6017413f8cc309d60f2420485271d1636242e38e8d0bde234c2d580c12e3e30aa2e3cd8907921024ba685c71855149e1e484250c32147c2f480490a4e311c75a86630b6e39b2293c5271b2517a66c985270b5a16dc75398351cd9149e1e484090a4e171e20185f10c32080438b8647121a608448283110336208c4b1884c8a4f147c61a44eb80ba09fc275451fade20082275c91f09d6147c29345ab88060a942128201262623cc47d88fd10da215c3f8831113723b341094527809218a42cb82030a7219bc2dd8bb88a3f364c2758e9d08d617c43148647120a165c10188230ece1a9ccde44eb8a3e13ac024451f88d613aeb788c3488d714044579072883b149435f85ea81c3215c07042c5a792101437782c484ff0174235841d1262149c272827f079216ac2f4845d1872109420486290fb25cbcb1b83e509d61facbf6851f1a563a922d5c4e50a4e17b446045279262139413f89912e9a10941e4852708ba275c28f947b0b5a367a28fc6190bda208441192db116608b42bc819b0a3e07e405085ad1ccd149e2f6852708ba2c3a275c4eb0b56171c44c8d7330ba33a22e3ce5130ba353a2d5c4e50e0e31345fc8be91c7e1bbc1da91a889d7109430c85ed0a4a3f0449d88b3116a208c96e87ef09d651ec3728d7530ba33aa275c4e50e0e13ac5fd8bd50dce5ada275c9250b8e0bb48cc446b883a0174039846b09d61ff418685ab08ba336c44c8c768ffb139413f84eb13220c342f685ab0ffa265463b47fd940a2b02275c00709d616ae5e18bd10a5b109c52e44eb89d62ab45028ab889d717b4275871b18ed13ae5028cc688d71074272827f079201ccba68a912e3e17a4a1884e50e0e18a44aa8541239e440440c86cb15a110763fe83c909d60174314841d1172237c45c846b079217a46138e7d1cfe264c73b446b8c5214b42a381850fb24e042358ea88a5b0f242f484250a5a3a5c61c8ea50c3216ac3318e608a5b102431487d92c6e14b245cc30d132226dc4c883c90bd222e44b7871725e20bd4c1089050a56066c41181f703f205740508213080635e23f9c5ad0da716dc733452d879216b471c852d1a6917a6ade817d2e3e035406f83870d3202640f9441d8ffa13ac02e85e912061074cc28991331910760038aff0c3260343f9841d105e25cc41186d2920701cc02e84eb0ffa17a431489db1206260c3ec811d0d36150c88f810112c1) (q (ReplayFast.packedGroup 6 0x5c41308e7d1c5e0c2c3ea8dc884c3186470282e91c290436050853908c20432110c093204e05c460683d108ba2f82065c51d0cde1992004c0090b6e088408a861915ee126c7304009824604540b88261044217c42018009019633f469285691a4d032e69d85f10c3214ac065862c8013045411082610126154c0ea81710c5209bc00482530fb20f448c74009880617c430c8e031c021b8c214800884df098431486cf0fb21b0c8f042218126409c5f0809302e20f440b88093204e098413786cf044109be60a8c1717b23024295857884c3024c0b8840f0c125bd4130845d0b6e3472130c5b71bf5088681382710b6e309208ac0ad198e088408a80ad0c2e126c55a4221815a024c8138bca822b098413780a1015a024c0b88c97204e318c08a8253077608841e3918284df09840568cb102e2325c049902718c61b3c33483bb04420f1c8d342618126409c05681710c520a24050826f0fb20cd408a918f04a617cc5e0897506f90456130944b2c8a0452137c2890126409c0568171081e182413796f5062a11741becbc10c2e0ba462c4315978e27ac6464289815a18a436782890fb257b418a428982e202b404990270d9e0df420786092dea0c2c1388bc118ae31442f8828886fb2f1c64585f10a560bd44604335978e15c44ba8c98862b185c63282f118ad0b8623d92f700490a9e56c91e684e31afc13842879fca4fe4b84944b1d2109c61299739243509be05082e08443185c1fe8bd11352318c65181ff04a60c4cb6c877d050e108c1108905120e0a9c154875510c2219c19a837d04de09c418a42e18ec6118429c879b0d92136a049c0930b5a364204ec6931b0902661858d54812702642d680ad02e218a4170876f1982186427780931d5e1d4c04e409382e216b404c82e1015a0fa4660861909de024c20698a11a8a084420e44ef9c3e024c70e42e1813216b432882e088bb094c1dd957085c30fa42d6817104d20b84277845d14a113be4d2845d926634d220ec933231d0fa605685ad1982026474b8619093630ca04cc09911e1084670f82531a89062654d8c7e813b1f648f9409982e20274b78809903121dbc38387b9042216b47578e1d33b62132108c09d02e208443dc83ab2de202640c487070ede16b41f48443083a35143749762883b094ca8a87e70dd63a1a1f4ce071c3e10746814211813a5bc40b8809903121c1c3b780a103f208442d68eaf1c3a676c3a985a124f63a9c1d881b91c7d08462d68099014207e40cd809d081a0c2c0b881892de218a43ec861707d258dc3dc970b0422050445c4189ade229442218188875b1a943fb4189ae9205bc9a8838709de02840fc8079031102660b880ad013a5bc43f980990b5a17ac18585b70759026604e96f102e209a4ba4978926a229440b783870d9e0264221845c8bd716dc6fe445d81aa0c2c0fc87932e161a6483899aa87d305c44e08e0700ba1494ad943adb27a0eb421483e91b8e297472d43e98c320fa44da8dbc875b329c22e8c7c813b0b8439188b50b5a02741d686d311ae0f1c46f8eaf1c8e350c98f87530bd5237e17085ad013a3a64a8a8d3491af02847d08d3111aa06e40ae842114123922369c6d30b6e39a4a8a8d1e91a71b3c47143ad92f23104a8a8be2813b16b445a82e1013a0f1c30c83ad1c8e350c9fa830b1bc50eb61858dd50faa38e204ec96f116a0274050842911a90276207830b116a25bc2d686190e460b840b8842911aa027446b83ad11a60ba43068a9491af10acbf4815d032e084c190987691ab18640fd81f902ba066ca48821291a74de436796f5114616dc68f43ad9c8e350c12983ad23064f4cad296432db915a637486e308d626d42b4981c81970bd406548b58e460b8405685ad0b6e32ac05083fd11a63e840fa83ab078e057464e88b506265b64129994a91a7066c0dc821119391c8e46985a10b5a3a9c2d08723014216b446a83c71fc6024472148d583f20c2c0cd8fc31bbd234e0568cca8bd72f742f548c186160172426cd430ea6094c90e48458776094c35f92092c8649ca2f5c3fd04a617aa3d9ca1d05791e3e2a899728e4716b42db8e648be732641298c648bd70eb4ca945798d8217aa22cc4590c5915c65e38c69191a226464c45698062057c00188f2819722c496d99331166208c2f88403042666f4065814b00074b6c1008429048a000a06bc20b01ad13ee72c88991ce90cde0568c6e85c305c42d68e0e84435b6448099528367065c1049474822b119c2b8965100a10416c0f938081af181c2f384e1102902b6056884d0b42035c8138fcb01ee2c2c28087b281af1684056884d02e210bc7e580490a020c3c06b95530476045408985d504962054c7f81f5001e606206bc607081e1f1c3ae8deb2c6e10bc10381a903da035c192800d020a2304972410585f21db41fc40d7886a081c0d482f304ee583c3c740ad81ae213408780ad0b420c2c0828e311ade36e42138a5d1c990416bb8858103620f1c085810514fa15a2056c0d7109a043c11080ad0c2e06cc0ff830b00e60a1c6c982a51bad06ce211817105c22fd46158c0114ba311a087d76f021e042c12581b285c3008c7998c11033608420d9c1b30e460b82108c3b10626084206bc84d02e2035c30393012ee216040d885d7021621140828885004a092c04e995e81af0cdc42680d700e6) (ReplayFast.packedGroup 6 0x2c5a08ac7d729e6294204cc003204e01d404c81118b36378204cc003013202762cd8ccc8133000c04c98671d1d02662cd80031d5614a448e86bf1a8101d600180738b362c4a003c31b081658dc1e3958f03ee07ec4cc81b51441000e001807502e1000e039830b0c2e11640038003013201d4536849b0b762e1204cc00315d5008e1838d62800f02646068003822a000c2f8800704de01cc0bb85a30b725e2c0b18823301622cc3a480230c0e25d472e85470ade15ac02681110c2e18b4416846b1cc1008e08a81770006001cca3978b037a20ac47f8163013a01cc011830704fe11ac74b41bd8b46651c749417780060454ca385f1000e09bc13081770c0e25d40de8547107a22cc22e86170cc618b20dec26100e618540de859f176e0bc43ee41bd84c216845ca417780060454ca3800704c22e8a08ac007013a16ec2964007813a116410a80070b7616b42d085b702ee012408a83e9117e1d4cccf97ff16bd04561b58a8f2c322d92003c00714cd02760de8459038a02742d085bb0c2e05dc112409d813216840bb809d116e0ff42dd8a3914662c9418996d9076216dc4828115164d071622c85a102ee07142dd8617044b2a341128b6b1e8a5da2112c61709362d8a0e2c5a108b2103c3d480991466182404e87631472151c1128207038a18942f3946f09be1e1c4f74225813211642d08a39081e28cc04e876302ee22dc1e885bb013228cc5998271163d027604e8007165d000e2d08003042b026448a41bd861601ca04cc5bb0131057e62b80890669045643080cbb202635cc78409982be1074065845902463d1422c86170132057c20681150c1e06f431487d907b62db4112933116b1057e96a81148133026422c8ba88133085404c845902be1c2a10ac099022a11640de8b7f019614c422c81bd00e60c1c134841b050e1d8c10a8b63134a09c415e428788b206f403980cb079610b4091830704d2106c3d4974932e224bc4d7828705ee285a04cc459037a2dfc0398431022a106c30887a9013255549af978901b60bf438f823705f226ba04cc0cb02461684010853108b206f4039830704d2106c5b189a5057a02643b18270857b24cc59a409988b22504151935f0182032c29889a507fa01cc1438253057a110c04c885284e32d4413886cf31e264043a4899b02ba066cb90883132650a1e22c8b50842b11643854203872e023a08ac0cb0246001c48d40cb86fa11645464075860e01ce2dd80730229000e001826102ed01ce2dd82f500e601d459585f10e362ea203ac07302461482039c2f508b20b4c546861705be24144858823112a01cc2f8828680e7032c13780730c5a14745958215221e03040ae80752f9e0d8c10142d3819601cc17a84590e420c9c0c984530e2e44ec1698b2a88b3098429042f585ea048c065891b02bf3f2c0af42f586fa0bd422c8a8c85eb0df431487210a82199428791d0819716ec27780cb04c22cfa065c5bb01960456277826116e5032e27785250a7216ec2d085f104c2032c1378ba517520b7c5bf82f50a5624145c88823022914e613080cb0a7215a42d78e0e8ad35e2c41085af25ae244229cc2df16fe2e8cc03977c8a4b149427785bb050d14b61308baa8a4b0df4277452193c6000a277c5a102ee0c3a256c411078a203c0eb831b2b1e0a0c51f433795760cdc6444315933e0c5222ec26f04c22e8c4ba8b9088b34b5400144538b5a2ec2003c97d000e000a20ec00302e22dfa1f4c00317550f6e2f7845886fb5bc4137436b8b5a2eca19ecddd066f040466442958afe413c8b3829522c50cd61299058844b512cb228224862b2a1c57242e980d6072a169c16302d62e8a144c76512950a1e1308b2a84df0c2c1868261013a25f413785a1173909be130809d12fa295450685a10a5a2d9a130c30d000508863bd873084271c8425640d781ae20520ebc3c5100d069e1ff833c82eb10240ba4075801601d2097c529025d05f69b9836a82d3107c545415f881a29820acc03505a504ae20683da80bb01746da40cb864e05f2056c15914d502760ea8656813310c43a640938d5a237203ac00f00e900263d581d68007024c0049027000602640b88ad31ac202745f94099812600248138003015a36146cb852505ea0262056c5f10bda2fc2001c5b70006032c04980ad001205c42d08d6118de18642f88ad3160e35e431688b31046364c08ac96b221d04169aa81a68007000c0048d968007024c08680091af2032c2f881050c3214ac31688b3104622c4091800902e235841ff910f042a05a40af82f500050416004833681970024049902717e500260048261022a08842f886190cca5da431688b3104651ec57f40098256098408a82210126002430c810504265da40658ea484272c7445f8a66820b04ac004809308c2098408a82210be218648138171093609bc290862d1166208c2d582130182057408290812cf509be06599f08257098408a82210126002430c817104de168458780c52ee65da470a8e9d104e2094c78885710c61d2409586a684df088408a86190936024c207876304c200240b884290b422bac585990131e209bc0f58fe1133609c4561426f8442045430c849b04c205c4575809311aa0a1c56182711266670422942618126002408680a1022a088430c842911aa0f1c13082e928f638fcb6d882084c3)))) (q (q (ReplayFast.packedGroup 6 0x3e5a32bc6510f4a46aa328c03f03e22312323c4af10ee4d5c2df462d8afa470a13ec31b08560f0c3c383a104fa0c3a001c00332750c7e001831e80a7000c02940cd800603321dcc003077102a600180a88293000c0a4462980065ff2173c00305cd189600196b08c37000cbda46198006642a30bc0030d5518560018b688c0f000c58c45f38006312a2f8c0031cf517be0018b028b7f000c2df45ed800637da2f5c003162517a60018e828b77000c5d745b980063ab22dbc0031cd516be0018cae8b5b000c5e745ab800632ea2d1c00319ad16860018d648b3f000c704459980062bba2bcc003170515c60018e268ad3000c598453980062b5a298c0031ae114b60018da88a57000c63a452580063652290c0031b4d13be0018d9c8937000c5ab446b8006341a22ec00319cd11660018c6088a7000c68a445180063532226c00317ed112e0018c12883b000c553441b80062f9a20cc0031a5d105e0018d4a87d3000c56243db80063a821bec003186d0dae0018e9486c7000c549433b80062c6a19cc0031bb10cd60018c488647000c75542f58006393a178c003174d0bbe0018cd885d7000c73942df80062bea169c0031afd0b1e2018a18850f10a430f881f120a20bc7c9822d0eee28d213fc27f050e0a3c8b8857d24b50af614c829323fd0ae691f9217051649ca143d2250afa45a213fd165240509c608982fc84df223c8374135816604d4c9342698c421c92131c7ab0f5a08ca130c26117aa03245ef4261818a031c66f425fa9ea290c7d442498c021b5a073c60101cd08ae0018262805300a46488751193100a63a98028842b084481592730f3a4b0a108c7490f2a40ac3d19274834b141cb054177800634e2075c0031cbd01f618388a725aa01740108fcb01d61814a2c824900fa14fa088c1111a8a1d4c68141118ea21d5c684407d80ba00840db8017002a609c242809b0746047403e40eb834a000c075811100ba008481386f70ff205240bb98f5083105de00187870e3a0842075c111114e4b5402e8021204e03ac47a847702ee069600180a9161905deba493510ff205bc06c873308f6245a075c8a7082e0f1cb1b855b074603ac3ec4111914e01740108fcb022205bc0d28003042a409c3b78e1b00ba0084c138176842b000c02e802126a25d240b78733304e0524367993b0e42476a108d93b23b50696012811d058d05de00181490d9e47720b6c81b1f250446453841725a208743fa88e680fb541c03e40eb81b24d42039c00319890176039805d085a5cbcba6974f0fb101ce81380730b36383a04ec62308a101ce813805d00e603acb31815d071a027408884010ea6166c0bb83b12d9205b42e08ccf325a31720bbce3f1a2254541838d6c82db0c4c1d8885f034904460888cdb19a23194652861b0eae1afc1dd959282235b5c4838867034a166c724409da04e03ac3b7838d060e0f1c04e81770ea6166c6678c71108a3172075d0270fae401402f830706450276100966302de0574b2090272e6a0c1c1e3809d08021d4c2cd96d70852241443092dd27ba0714438828306220cec3f2833905720eec671409d81825b5c482936310c2166c6d08d4507fa08441dd87b280e708c400180730aee0ee2039c22b000601741e38307204e01cc07582eb013903aeba4816f26a20f1c308840d2c6e017446690270aee0814113811101d621c2088d02700ba10341839637044e4d44ba4816f0c2223342bb82050daa5e3c44e80b70f1d01ce0018d4d1b523adc70d876f10890176039805d2e9e36bc02e974f00e6409c0888215204e0e34ba784272d7a166c4848c911c3a217408083cf02da295c70342158b362bb2088c07300ba409cba781110b36387a088c11100b9070ec5687b480bb000c03981c300ba089457141c380e6070c10a87af085e61f400187af01522bba10ac00300e60854118c0031c25070e00184270386409c2cd8b13199a3914b5e81010461070e03981c304571ebc2068eec8387000c10a800315de070c64a4215842a0896001825e842b5d3458d41c5b3b61ba43738d86836b000c71e407380e60e340da41bd80063a8a0dac003036a01cc2bb80a907724d440d883c70b3106d60398171871a02660018b0c80eb000c0808dd880e701cc03a90270b36320203ac073204e05c404c8075204e10a42cd8d572d7a4cd44e74099813201d20b8c59b1bc5026696a90270802166c04c8dca80e701cc81381b502e2409c03a861b2a76166c482844b18e105c68138171036b166c6674171a5aa01d481384010c36216c2cd8cb680e701cc81381710b363a5a0b8c07502e2409c080861d0b3617a20b8d02708024b54c33859b1d0a02663a985f9003d01ce03a8073155e2ae48138ab70c36206ca9d407380e6409c2cd8ae080e701cc03a96410182409c30e809925aa10042cd8b15089a2b5204cc4010b362c5442d8b0080e7000c03a87af0152000c813807280eb409c03a8111036a01d4088902702ee01d4088902702e204041008427013201d408892d52dae241448389091216219c42e8835034a08ac0cd81bd1c7e36ac21583c705de65e20dec10102da3662088d7350c8d01d604c8003204e044400192d5204e027403a80030202109cb6b890910ba64eca208d94836b166c6f241778b36334208ac7171d49026604c8115204e166c74c41718b36) (q (ReplayFast.packedGroup 6 0x14f43ba8dd483e707fc373822c834f081cb0a85e705f21b74b4040df860e037c092c3071b2d037e06f81251b321d4c6b041258d7e46b4c2891a681bf0eec6b040c98ea61d446b140b3b0be0a04a524061838a368202bc72b22b9015602a80a902d5015619c816b00c205dc0d380550166015c06482e708821ea41dd80df046102ce02a83bb0ab101560d380c900ae0c1c0f982f10192015414e805701921b3c059809f142e417486482ff024a43f2059c2e70d9e10b406484410f5202cc02b830b04f60b8415882e70d9e1ea4216820b113a0fe4abf84e904ee02ec159860d05ea1b7c3dd86fb049e0e940dc86270bce1544b3d87db142d0bd67a3950e8567168cc1b427b85fe5f74a4482f704f619dc7638024816708244af989b0fc5015606482b306160c1c14e94b905ce1b3c185830701ee18343d48441019210b405982f501e2082c15884e100aa570c26685112fba5f7a02ac1f900aa55fc18242f5808a00f40fd40b380ae032417f80b308f6285a159c0c90616017401081b901061fdc14ec6bf234d069e0648057060e069c17a83b503e5069e183805701920b9c11281a70776168449983b50bd9069e8c181a704a663142f641a7b18a14c2030c33902d6032402b830700c2069c29241f3844a18a48c141a783aa069c30b82252306094c11841a788ba114c1db822507725ec423581a708b2058c06286f3226201148644061867205ac064830b060e01840bb8089041a07541df905d31b64324062852480c30ce40b5822503aa0b9c064805706160c1c0bb8061089624cc226406180c2285c1d6944e80c35d2403087db11461fe41d241a78836004c22c416b87e60ce20a6c0ad07f1042e1f887a90f5a3f3cc7e835c81bf075cac740c98616042a02bc30b060e10b401a8057088610f49fc82e70c0e0fa4064816101be5c24340971d0696002c17c82fb056605341c640df8a720fa480c82510f8a0cec06f83c906c616d42f5851526e6107206fc53907d254542cc40c98dc215d202bc307075e5c24a2596432c8a5694b28833105ce1104c5080c901be015c29083351c2a03140f9816b06465a74c97861880af5c24b2880df2b4a5914b21825100ae1ba430d844d0b425a7427781a70eb6412c0b5829d2299015eb84965101be590c02b852d0b421f2c304969709dd015eb84965101be5694b22964328961bac02b85710c3217ccb4e80c50b7205ac0f9d0c521860a74819405780ae1f2c2cf86090bd21d5c42240df882e117437586e90832015c22840c9860e0ebcad296432e1215a420b833105ce0c1c1d7944b2e121104b2295a501be07ccb2185692ca20c2c1e7845100ae032420c4569a0ce46a414e91d883e75c247bc95a52c8a590c01a845d0c2a17dc0f993d305ee01521e7c7af31425694b21970904a215a42fb83cf083515a6b848f7931425694b22803527a60bdc02a95cf03e615a2198c307075e5944b84830b066215d629c860702e21ba419d840f00ad0cc61d7830b0b320fa418396512b4a5914b219709006a17dc9e982f70aea49f48a88331259515d67bc844101be01540f983628a2b1ba4aeb88fb10ae1fbc16098df018217bc28a851d2d6d150610382f92a1209da064c52909ca1bac06490e287e70c2c04c40cf819e43921e7c0c50582215c47d931303790ebe185822e871b10b43ff828507e60c142e294a4870f285c9e0944e86bf14a4958435ba26241744a99722863f5b8c4564309850a517a17ec4810bae514a15ac08f00910a1632098ec8447088c6ac86ef1ba1088e37486e71aa508765f886e91861080e40c8c6d0dd232fa0e0c9e91979061e5fc8925185d05c656890050bde14e43758606825715d4c77407787e200d41ad406180c25672009c013071a01dc0c3822a80ef01dc0b840df8886037a03bc01302561f841c680770c321c1c09185410b46473a08cc44305cd01de03b838d060e0ce203bc013129a03ec3f0812b071a17c40de83cf07b5004e1c68013004201741788077036a004c010838d075e16741b593730461042e22180ef85ce0262071c59b0b7501de1c680e325aa149403b9553085e08ec077838d0006184c07d8829067103be03b9553085e08ec2e5935d01660464022827705f21992071c07700260e34217823b081a554c2e590fb26ba03bc04c4077881a10bc0098021040a01dcc2285d90b964d74aaa804505fa02d410183f881bf46a483381e1227101de0e0835f0026008402e81bb10e203341c6829e8027038c009810b2aa5004e00980d501be0c34b78838d05e6042cc2285cb2aaa053c0e7807700a60c2c39080030c321c1c922831f0369042e09b8013885e103410e82230b96611411d810b002605ec7d240e3871a10342c080e3043a088c2e5984502160c2411540e38b020c2c21780df070e038c06a82fd0cca0c8415a86530c961e241424665885e10341028665308a08ec0aa801307f21744aaa4665885e10342e585d9135e5552077c0ef0b46048c2a083070e42000c8e8466390ea65222d1d42307b515661128578845f089404c422d880e1b94452981d11e600c496d8245045a156411742ef85de16b42d186e50b55195e2678ae88ca31334021847489ab19448d58139007e195c8ed9001297e46ec8cd87db09aa566c8ae8493099e471c773857d23a2462ca0197a32c1a221c8f191eb26d6) (ReplayFast.packedGroup 6 0x1b8c09186052616033469386cf0bd21bb6055808920c91b8e09180130bf21b8c9e487b132921d4437683071af51bb69b9812f19151b8e29488fb0fde5adc68e46df8dbe15d49b996f71bf11b7e3d8934f0ea237e49b98e548d4f1a9c65398671b791a9e09185291122371c63e85f9025e37043a887b111f61fbcb5b8cec8d1b1a34015c7d700551a362d0964b00261a343738af5194e619c1838dbc8d1b004c57e8cb330ce1a9a015d6990056592c38391e90b43168437386e91aed15d62fa85f91ca912869cb932e80571284015934d23c11396097860b06161f5c18686cf0e4224e46c092c119b913563c88e5c825f15d436f860b09ca187c37184d5019a1a3431085471f8e208409745758dbe182c272857515fa17e437184d5019a1a343108547050e3f1c61088f3269e4dcc57346a7860e371a2bac5750dbe182c27286a71b06360438386e70dc613540668cdd01565fc2353c6a7060e3712353c6df0bfe182c27286e309aa033434686210a8e3f1c41088d911e61bb435399491cc51bb620584e5060e0f0ccc1958f1b8e062cc608c208d4f14a470186e72d6e33f22bac61f0c161b7c27286e309aa033434686210a8e3f1c410812f11e662242ff8553301a619c4178e750aea1a9c2fc934f1c2a102c61083c33306062cac7412f8fae22bc5a58c210bf653646ae8ae7060e36b40978e148d1b6224585868d060e39b4c338dc289ab10a48139735078e30842fd86ed00925af4482890b104620d4c99819b03ee05740c2910f09a91bb631085472fd20a1c7e3815d1e7e2bf2371c2e70a7e516a36fc2df0dbb0f6c36ad86700a9182e305882f120a1b52305c4e510464b74a3d8c212792182c36e96e7019a622402987d72e0a397236ec0eb09ca208ca3d8c2125ba4f2430586d78fae5a62305c2b70dae0bac3058205081a5904813978f019a02dc2d48e6f0c42151c40146d785d64d8c09193731c060ff436b964101821fac69346d79b8e0c2c57e46d5b266066c2148f932d7a1ddc07586d3902e3972355c0ab11111a9e7368e67103e39d2349cdf92efa395224ac15d2cc61252346d8891af919a62e699d68ccb2a7c3c08c0a8cbb2994566417382e6268c5594659a10a15fc82846478f0230a40628d868c73076406646298bae18da2dcc5b917dd189e2a082f92c2a3e9230dd5ff337d166607b87070b3243422f8c77d1c551726a2c82e68af311cccfe847089ab4c3470143cd8b6a2c22173d6a30f4109b6186809904da0c1c08e807580ea000c1e6426d85ce110c183826d03625dc4390800303f213540fb426d860e01540bb85c900061c848cd826d03690ee618d842b2f650b9e173830d0131032e0da8099044a15e41be83b91f960bc41d8883b062602641ed836b019622f402a40cb87fe241441188611fba16f42f880cb01d515e603981b5315202640808054857f1024513425584aa1d6437682be889317f44da8448846315e470a407580ea01ca112c2250461185e05e83f88c1b0f24115423b85ca01520ddc4332c2a08ec0dd87028c0f1dec34641a1833e068464d45f38eae310a2f7d657032517b63229a0a8bd7034ca45416d98c6350c0b68d4e8af31d4c3ab8eae8937098c527446b88d60ef41dd849a88d711ac1df85788bd31af4b9845bb8b7617a4ce68d328bd31ba43738cde8b7739f467486ef1a9d16e615b85991542031460f45a38b3e20022d0ce5b0dd6360a2cfc6f1009a4b8a2ccc7811541160657c8c231caa399cb3c8e688aeb2c3c73e8e7511de36022b8d5110c6d15a622190c88ab3155c32345398df6197220cc41b018e10620b5c053024605aa298c7d9058914b647992d730a507ce20383b703e5112638b92f1304259fc224890483e7187c0f94521a5e22f2228cd2650a3249e439692708a33499428c872b24dd146639492648a2f45bc0ee90888a2b1c5c6784511927e2ea2277c4ef20864454146911089df13bc81f828f207913be14d8804891b44a414d911288fb4614cd6985920fd113622684b7096a127484f444d8a2e12ec252929e88970eb473e40e78a76039a20ed06903ba457220bd15d03be46aa0a8cf0702a2556ccc743f38b9a56d21f4c57b0afa45ea1e7d22d051e0ae21dbc61f10b5076628c81e303b241320a4c14911d10ebe3418658875b1c5c6e442db85b61c021c6c5cf2aad0d8e2e7953e8677239ca2c43398c826652082cebb02090cd6ba78019019906562a3854f03290cc63eb874300be1d742a386210c065ccc3d485e709f211f43c38ee9090614fa191c621106d0bee215831b08121ea430187d72e66638c9ea830e85eb131424642b3850a51120b5c01302d60a741be81bd1f3e05da14ec30d0a490a06185872084930234075410f9cc6308472e98551bf50236046810f04f61c5c124427b8d7a4d32124d659021e1c8436791da827b161c38c85e6821f04f4186822d0a7a09ec009808d1f96516430080cd0b6a043a09ec30d045a09ec009808d021e166c74f8d93186a3e7c69b410f9a6a364474c8f9f1865023609e8249045a4a040879659088604e43678b731b7e33c435e83bf011904f612485ff2502188c09e86388493043c12480cd2cb216d46ea427ba502188c09e8a46845b188c522410facb2043c7e5859b1bad043eb2c822d1baa596408785a51bad08b6116824facb236fa116d6590c46))) (q (ReplayFast.packedGroup 6 0x36f41838d76865b04bc2d48e5685a70acc07587d7038609f412781490056308479282d3065a058cc448dfe865b00ac61082c70b5235f2169c0eb0fae3c9480286030f5205240158c210c42151c3a18fd909f215b49d4815d31c60b1c66e42b3838605240158c21056621cc73142b39bf609f6127827d02fe0acc048802b18420b4c5cc8b93088e59c4b678e2a85a7093c13e817f056605240158c212f6238ac223830d1cd225246c1427d8566093c0a480eb01220b4c3eb827d005630840668b9315123c947ab8b5e84fb16d40a4802b18422be413e8e5528f635ec1838e6730ce370213ec0eb00be1d7c80287d71e4a14e4bd898891c5609f473242d38566093c0158c211cc60b4c2238e2a85a700ac6108e63080e0244bd896cd2dd62e4a159c24f05660b4c16242eb806a011c16a80f1041602d42e242d38056308422380eb0fae0bac1698e5a85d703ac3eb814900563084a3d812f061a360a169c0eb0fae02445cc98890c1639ba159c24f029203ac048802b184238ac169815d261a0bac3eb82b285d715d407542d385ce093c71580eb012200ac61092e30ece0a1c159d7b11731093e658824f196600ac61082b318fa0c2c55895cf26790ace1598ab105a638ac52c8c5685a7093c659802b1842024459d814910e6322c204930d02ba0c6c1e182bf1f1e315c128884f077e022453742b3805630841278cb3061a315c7cf8c6a849f024459d814901d600ac61087d7049e322c4578cab129231ac109c3070425093e07587d701222cec0a4802b18420ffca6c81630bf6083c6538f2518d60314558817f8616084a0a4c0eb0292093c0bf8739191603ac127817f0e72024459d87d7115e16d4655417f829237ec41092d710463e4c0bf85f0842703ac3eb8212849f093c15982d31952070c0a4882125b6208c075802b18421e4414387011bfd0b4e12781c30292208c0158c2105665b7c65587011bf90ace12781c30292208c70187011965093e15980eb0386188c015824f28b614cc16982490b6a1602169c02b184239d4b6f8e66849f03ac41092d705be620412780eb05be166c01582d30bfe18042c042d381d6506c159c0eb0c4614cc108c53f0492433a0a4c0eb04220524159882125ae024439c82d305d65b5c5ca42eb842203ac0a482b301221ce4169882125b61352169cb3b0b5232b2159c091173216a47374211905623fc075802b184208443eb931f1cc508461938211012200ac0c980eb092a4502108d70501d5070e0488b9082bf246489e4149905623fc015931f1841043eca6995881230524087815f2e0a0c8c31d82111c56070c1e488d331a202420e1c15f02920c8c08797050385084621583c72c6e06e4bf483dd03f20e7c0a299d282bf0524087802b1842057c17383c72c6e5cd420591b10776349c1938753065a59448f941c38ede24648f9415f821e057c0a4810f1c020b9cb1b97350816380c6ae86e923d20acc84082850ffe1e24525415f858a0b9a0a4c149021f043c3eb80ea821f057c7e582df021e0bac73a86230492166c73497550ee9043e0af8fcb05be043c715802b1842101c2fe82d30c46108cb5e98550386241496e82111c025a5437287750da237e2108c3c9085e1aec367821085bf01241248e6c85a700ac6108fcb021e38ac1ed82d3289a16da0afc10f02be0b7c1758e5b0c021b442e442df82be1f640878e2b0056308417386210a66329cb668287120a5d4472a415f9cc6043c0af42d384da0b4a0afc02b1842101c71582e70fb2057c65896792be22ac4479830b25ae5bfa0afc02b18425b3427d8287120a5d44733410f821e03ac3eb968b05be057c28f8cb31b0639d4186830715fa619c6e3451f8a3e00ac6108c6b19620c34b3c8ab08a3f00ac610844709f628a40828e1489f710a4b3c81f285bf00ac6108a1b1cb6329c08284471bf1057e15b815f0b4200ac61088990b3228141858dc682bf00ac27d8c20821f03ac1e3802b184218043eb86d12d16516408781230616057c6e18a25195a39b42248e6e82bf5a0c3bd96bd000224142f68b97145a398c96e802b18424c1449c987b2355043e30086d128b25a2c3eb802b184214043bd80010bda2e5c731810f156232c4ae78c6b18ae1afc1838cb118fa28b481c410f805630842238429021d00ae015860f081a5bc416f868d02be0174b1b973500921b44a2c415f9722057c16f802b0c16622428f415f802616d4655801326e6322c01592d518d65bc455880ab2d3a057a346c02b05be0b9c305c6210a6516be3eb9747148d0b7e1ed801300565bc416f86d50b5d15d6b8282e680573984075868d0d4e182c2ba802b0dbe4f24ca48ae72c963572015c8f3002632a496b92db0aea1a9c015868d2dae64cc9788f9303361ddc36986e30e0e592c1838adc8aeb182c009868d0c0a4c2c0668575194e1b7c96e87008aeb182c9b985750c0a4c2c06686a700261a3437b964b15622be4b4887008def182c9b985750c0a4c2c06686a72c820304009868d0dee23ec96e88570e022ac463584052dda5bba380d7b102fe38aa37bd3c90f621d446bd460b8d4e004c015868d15fa32cc72d964b0e0e360c3058e690dc616d419a46e38ede24648f246a7ac820304009802b0d1a048c3538e530dc632cc09786f70ede24648f282dd0e0d1bde346802b0026590406086a71ca6) (q (ReplayFast.packedGroup 6 0x1f5c207805f0c06401441b8f810c760b9cbbb961d0baa1bf450a84370011041669e9355137a04120f2c3c91c2a340435f8023079215c40b68e0f04720a8451b8fe3098a14dc1e381ef138e16fc04d80a1013e0f240f896630c420c8c2d289770a4e10e421f854f13a2274c23d81e5016a0ebc4e090e48543008c05083c903de15c415084c507d2165470842a18c760cec2cd85008473570c51b416d8046026c050857103de07c42b98fe3005205b41f495972b8656da0b6c5ff0092140420782e70c7500a626284c12b6d008e1e481f10ae2598c0f799ef078e08e4191816d0ada17a401482a10a6632446f98e1f14b25b346d8890525ba4c4c01142a18a66303a014c6cf02da15b429c81f1226e15c411c816d0ada14e41d581ef078e67bc0f88323079217a4299807f0be200a43a983331c921df47c9890710a20a822f8c5710d9e08e40b6856d0a720c8c1e481f103de17a43b78443258917a62ff92e30a8e271440b456d82da07bc2b8823906460f240f8966333de0f1c1d585e90c4209ec2f8861f2b262f6c67d856d1a3117c65e08c530ada31922f4c74925c604422b6d31f0ea623e43f687a70eee1df4299946f1a2105b60f78571079208e40b686210ada15c411c85cd0547110cb2d416d9c2a0c8c31086cf33de5abc2ca876f04621ddc0b684d523b908e630585710bd23f8c1e481f103de0f1c2f886cf2a620fa430686130bb617643009663035a012428086fb081e017c31d82e70ee21cfc21b83f90a660a8c70c8e43047230f2306c8372daa01222f4c5710be217a2305c27b09aa147c6a445f188863ee22f4c5710dae173e28f80488b931e3433045c191ce596a2dfc20b041211ea2dec5ed294d16c62d891c3092e46da2dcc4af096a46d22dbc4a9239916ce8df84af23c116c625184af236516beb2d85a78b9a239cb2989768b4b188431d8637098a60ba2b9c5ff2f061884ad684c107e61642238c0430ae611c22d0c5a1093a125c94a45a1a51a12a495045738bfe15ca2ccc62107e6272c19d458b8b9e18a22c0c4d504f6318a2bac62d22b515c608c860d013115b6b298fc88927124c36244b1892616fa22fc49308bd11fe249847e805712c401545398d8200aa257c4af0055021e043802a8a47148c01545338b6200aa297c52f005512de25b802a8a5b169c015451f8b4a00aa252c4a50055128e251802a893b12740154497892e00aa25dc4bb005512d625a802a89ab1b0c01543e987d21352209c01300e50ee61e183b882a3053c0a841718dc205c21fec3fd0825145e2c3890e80ef0f8c03b45038cf21942046c08d02d50426005810889f7098c6f644f987e663fa19bc6790a250c5618a8336895312a401544e5880e23ac98941218242145a26dd1a50a0646a226cc5b3005506b628097330091035e2a3897b28de06b406b425f87e6097a26ad1730afe4aaa24cc77f0bcd125626b812f0a6e3c1a109cc5b020233c20bec6210ae1022e045802a81cb2ea4b2080cd042614248028537005605f496a80e500262cfc5b18a8d1756187c374965f267e21ba109cba92c8203340728605092a084c01584990a5e2a3224cc605092a0334109802b0c4216bca2d8ba925aa2d8c5d58ba30d7a1ba42fa862a892b05f41b3870a82fb2ea4b2080cd01b60394b31804501822e240be8bab200a1f5c4b8863a82fb004c59f861f019a4b545b184050dd221545b98b512a2a2dfc0c5817d07862e8c79e859b038e00820e0c2030381113631e945887ff16142c584fc80f71ac403d862126fd0ebe32e8664865b1e3410a41cb80d623849e881ca85cf4db431b8acf2b010b7e0fd81d101990b4e015858f172e1262163c02b0d8e122424c424f83ea18e2090c1e7049d005e00e801702410ace02987d71e2909f639b84db0055093e0ef9052849350841d78472842714dca2c42118bba153c4fe8024838700d49d195ff09ee4ea20bfc16302ca358a0afc76f095604448a241499dd265f42cf412f89b2113401540eb893200aa048c5bd005703ac097815f0056182c108945a805703ac09786230a6603ac0978739012203340158e751a4e17a436782490dda2bf2015c091019a03ac0978739029200ac61088731e6205fc2dc80490386084c57a83070dca14b456e4213829200ac61081c301220334c608d1b0d9e1aaa0e1c02b18422c3cc608e5882ff03ac097873900563084124965905ce385416f8939115a0c6c1e1840930d5057e0af8149005630840e18f6f02fe3954c60947b15f20c346bd417f825e03ac311853282bf057c075812f0e7267bc2178207029202440158c21173239a44a48d83060e39d469385e90d9e09241df91a701565efc4df898c82bf03ac0978739012200ac3b784950326057a097c213025e03ac0e1824f02fe62243058b0a82ff05fc159421381d60acc127821309ca394a109c0eb0566084c02f900504fa5872109c213056504be07582b30fae070c1278123058e04bc792832d0a7e1d0a097c02b1842052412780eb05664014370812f05a6100c06297652dda17044c5885285a7619c6c042c781d60acc3eb827d029202440158c21092a62f416382d30d2504be07582b30fae09f40a48091005630840978495058e0ffc169cf251af65df46ae412f8246070c13e824f0056308416983ff02c604bc6fc43ff829200ac61098bd058e) (ReplayFast.packedGroup 6 0x2f8498985fd11e626d496b985318bd03ee050801701f61ba4186808d001e0c2c35f8a77036903ee18680a12de2005c046800f02462fcc63789e50891028600780d50142066c07d8115304103ee06a8017011a3322050c0d51a7a035400b808d199203541868d9901f6005c00792f1121221744828427014207fc09c844308760354152821f0806639c3f2826b06220e7c72040a181aa0284b788c3a8143035469e80d5002e0234007830d01422fcc5e982d118610286007842701aa0c3438380fb0272000c221843b0882005c046830b2c76028409b813f021a080c978890910ba285c13598e71386363a086d9d50e96595435a926706ce29dc0fc810d2aa104e600b8717001d03ee00b800f0e2e0a048f740d58006401402f867d06161c843eb840f002e0234007830d01aa14f40a2853b0ef21c5c07d970502720334b9a82c70512508209cc41d03aa113c12482c681f703ec06a410da35641a40ed915c81f7000c186853b200a14f4324805f0cfa1de40a28323058d035600187d70c75028606a80032cc60814185830d0f7256a41e98354802f005c75280030fae5a9200bca0b002e39f400782a50dde4f2447d88570032000c20282c30182590461c4017800618048679459002e147c74e40178616005c69d80fb0006433c0a1830d1f0202840a3844306c607e422d80e103dd005e0018601219e050ca2c800f06160c3469d8017021a04e4050872506c6184c0708d97208206f441441398d9e1c8426a91230a3e2542086c6010012110c1e4838d1f02411444286cf0919005e001801708865a9200bc2010616005c1d481370272000c30090cf02865164b788217045a043469887251f52065c2ec85db29621712116c6cf1e0204ba10bd4f103f108060018601219e506a0a1d6f10006433c0a1820117521f5c74e8ea51872516c1ba42018b522ea20a1d6a50005003e185830d0006003c3eb8443028635646f78217040214cc6f142018616000c00787d7028637bc1868d59080a433ca2d8de9045a321c2148a3d1cfa5bc4100422d8286000c86785ff2835080660285fd28b637a43bd8c8704023e4c00f86e1120a1d24411825e842f085cb7882691bd2166c6f1822d05fa1b841004217a19e39f49e488f325ae08e46f187510b3637a431084f5180a085c0ae81651a62033211cc22d28b6321cb6b8de882870c2c001800f0fae3774046800306160c3411c814318a2319ca8a8c7b26e60cd4111c5b51981050e001800f088208e4b1d814306160c34b7882230c0a10a46aa8405047e0eb451e945912a108fe53c8fbb0bf21afc6774239861a0c2c6aa808d06161ba411c8c51178a1afc98988fb0fde06243974239861608e42fe8bfc84730c2c678830d04ea1ba43db88f325ae0c2ca8a96cd17fa36dc2238dae840337a46438c0533c25b5a067c43727b1003e001830b061a5a9431d8f151256050c0a2853b0d9e09ec10080cf0e0e1de43d4840f00be20dc33e86210e0a0b1c32986d928425924237800f05be22bc21b83f9064a58dc1c18638819f590480280ce84031ebc11187072579033e67c8c071ab6374c29c86eb019d06f638b8d3b000606f40ba8e3f06165954367877d30fe3afc2218f14837b0c3438b8d971a76000cb218e1504a60eec0de87d708863a94c289546837b3c5436741b598b631bc0c48c7f054a109c39788d911b64b5c42c93630f9e27dcc7383fd0eee326c135864f191d05de82e81dd22a905a6c4480488207113ccd8887881c34064aae81fd26dd014e302805d2cb60082019c409079241f200cc4032e51000e150800300a60c3402a83db02d600641ed841305de16ac2d6852b01c223ea00cc30d0a4a08e41868053000618640de817700aa0a941ed85f5080a1edc47d885711ca26e40198201084a23cc4368859048a0954b7c87110e2a06d40b483170632040a001c053037a0f6c11c830d02d6006402a80030dd214ac5f9823f25e1000e14e8055084e0064186827500aa08e42fa87b711e64b5c172816b04a2000cb7c4251a5e21162115c6532d01006600c822a84730dac02a822b00a6102411c8eed05ca08ac11c83c9030a34c4367830d08124dcc1ed816b0c4a014cbf682510fb20c4a128c45d08a2114c20d82e7083e0944c2484e486270f24754810700821a7211cc2a104710b9e22e84511d9e106a150c22b00a614c211cc23900a909d6203840517e508e61ed816b00e605dc178837b036907be50b9655289d041639082e500ce1a3c13a8849111611fc2bb93448047102cb1b40098ae2008c0f78105001105b62ca84c5067500262b881f1004600247f1816d0886079631d965709961754aaf416d81422c3c1e481ef33de05b43eb805f200a3e0431d961d099e0c1c08e86cb2ec105b63b784430c76133c52540098ae2008c00486bf02da02841e481ef33de07947f18a370a6e131426783e91616012402f90051c165ddc9c98307023a254443e912283cb15c401181ef020b110c2d2400983ca008c0f885712cc607bccf783c7075600245e08bdb0842187c3c1877d0fa22f94482832304d24b745f5994917bd00260f28023013602840f7857133de0f1c0f883ab001231541898423020a1f5c20783230c0618ec1738c5f0b363172082cc652d72615462e8573009100260f28571004616fc04d809f079207bc1e381f1020a))))) (q (q (q (ReplayFast.packedGroup 6 0x71c2c684d70fb6615cac7410b82ea026416287d70e0e2b447bc80f301fa0c6c1e18409034e04ac9cb803502161e94808412b863610ac1e18409316a193c44981c70b1a04ac26b41a78e42143c95c87a524f103f604c82c50fae0c6c20489bb0d9e069c3838ad101fa3de411293971e55069e36783070b623cac11240f386360f0c20480f305b6069a079c0f307860b1416f83c30812563c03b831b008263bc16489992c2a08242df82e92b3a29a20d3c175034e16c2079c31b0786102407982db05d503f63838ad101f90bae0d386cf01d65cdca6d806d14d10b6e9d199be834f3fb411240f38132062c16280f30fae0c6c21583c308120b6c0d385d30bfe18c41fc8a0f02ea09f4268806f055e0c3c3ed85c6855f0c1c3ed83b8834f026416281a702ea0c1c204818b078610ac18d87d701e60b6c58787210a1e0abc80986bf15850abe1628175060e0c6c21583c308120fe40ac82ad055e5f6c0508f0727960bac2f388690ac65812175c62f04fa21ec9be8654834f10240c583c308560c6c04c82c50fae03cc16d870715a23de41fc81a705d65f12177c26b09310bae2f682ea834f0c6c204842b07f20f0c7838175034e19042f686550742627cbfb41a78636102421583f9058a1f5c1e181a705d7627c18741a7a9164dc435786ad030a05e42b198b509ae13449be81cb0c5e069a16dc04907ee0fd401a835d05b61c1c568877b23ce55241c7901085b70b8c33e82da81e70c6c21583c3081203cc07b994d2d8e0bac0128667060e505c15f835d016e17140ba83b930363c1c2e885d913761f6c26b8f2b0c9e16342f6830085cf0814204842b0636171416c80b52f1d062e04c974f019a598c0c583cc84ab18842a3955f09961dd2081c10306f902962ff80a514063e9207ec0fd04aa128c94442d38a5e148c73e42d1afb61712163c2c72126129494242c78056125c84e42c38b0659f2160c63110050aae9bd898c843b144c2b38641043a00549c842a9b28201e40ec42a5a2ce4154146916a85430f1418d80bf0a6a0f9c1ef98ef03d65eca0ded63903790a7694584a521310a262f98c1680cb1884a6e806512ed06d60da84a523950a0671f88111c6e1ba46b5427584ea425c25790ac84eb00ac25d929884d7185c2f3425f85be4ecc13e425581fa4a62129c8f50b0e163416942518f1a00044c68220843b190c23484e2830f061c5f986eb04390926621816302cb387c0b28c16848f091c94b84b72135091e254802b2155076e0ed90648007000c2ff86010786665c3678016847f000c0dc83c50b4e07e200bc5b30c6216e400b422594d253dc32741a38b961734a0f858e8007000c117410382c6089207fc003013103f62578497254900de1788ba9020667bc59f803716c6030e061800f1519030ec33830716e500de1788103174a09240728b2b175200dc5d593130bfa23f43f8976506162a3201bcba905e2040c5d2824901861c3c38999ef167e10a40728b2b0806251402f900506161d243708a8d2d7a031448298bf047e208c9b180fd01fe068cbb2820f05820b0c2e1803707ae2d4445587e90c7d030e0728b2b080667bc59f8945019a1804977890510464d8c96e93131756017c3eb90050616103c3a486e1151a1dec0629765063e030c10782c10586170cb3f86b90d6e00dc1eb82a9115620e41234249b3de2cfc30e8ba916e624fc41499ef001e0dda123d17f074e45f2122d56b00a908fe5d28b3f1f625b5a081c2f1174a003c5d48a8d020608fc5b1824511e64b5c183988116e5091639c8bab0816039459585fd0c464a04066934f2ce22dfc5d19453060e26ec0469885037508fe39c8bab01ca2cac5d4931301ca2cac0628ba90e722eac47988fb25ae215c47283d52d79040e0078a8d01ca2cac0cd869b167e08fc5b18103018a03945959933105e208c7988bab0fae435a11fcba9060e1c8449f8377220902360e69701085e0234311970c847318047d3414984d24a0439c8623040e516c9d484e109ee0d64cee84eb01a60d940a4422d860e04741bb910a843f13dc2b342178aca65b2101c5ff07164b8a0afc19302bd07fe0ff857f0af643ca100d38f0a1907fe88e857d21ed07be25a903683d342cc257909a83b712bc82f41bd8d9e03aa0dad0b3094642920a3c76f0429051688d98d121d1050e47a8214827f650c10a4139800204de3ca879d2359017602e802081e30ac415580f08237128c24b929a822b16c402681e8821b1d0c334862109fa59ba07dc50529f9035631093a88143047408d807133dd006673e8e7f2a2a34a200bc5b7236d003e050801701aa003c00c8f9f0142005c00c86bf021a035437480fb011a003c0018137022a04e453b8bc88273005c05080fb00320354086951526e6381209bc4910ea217d447988cf25ae0304b208520822b29dc660410d8142005c06a800f00321014af888fb0fde1ba442b96ed0e2e091a06ac0fb061a361400c80170d7e0c34050808d001e1b9c53b8c6e8033035418680fb0b76028400b808d001e000c0868115080a0a94b7680c12c8204dc5e0801918b104de20289b5076e17f45ef411590a6215c96b88fb27924bc462c410d861a338207dc0a1002e0234007830d02465bc407d810d17e6313c4d98448821b03ec18680a12de209d40018017011a003c37484270e2e127c397827b04d2) (ReplayFast.packedGroup 6 0x394b20808305aa0b2c06c830725aa0304302966300220154091840d002608140749373065602a4a2c8621090a147431b81330876110c40492db01de04042ef87fd1f2a024c26788e282031884302820512ee163c4d08ec9027903be302964105ce071c2ef89768153048c02480a9149a157418d83c30bda51c2074c07501060c1cb2080c10022015409180ef01d201240548a4c81d301d400c964101060304302801128b21884074851d02663f1c40440ef80ea0064072964101060364b3180450c0a004402a821728b2188407489230c6e25dc22184c50125037e00c85a901c9020e03a812300aa0064072808303cd02a6080812d2c35020e03a80192cc6590402286050022048c2068013040a5164310826921de18dca1780f5327210ec22180b5010606542f383f92716153478d830f0a1a0c149a1931527ca0852049d04d03be05da041c12328a23b2200cc0752cc65904022860500aa048c20682050206014cba7902700ba51640b7843b0886188487780a904d20e8ca1780b5012603bc0dc816d099e132c26288410bbe06e43b787470e0e110c21d8123061e512c04186890936626c274801901fa16ec92392bb020a4ab200cc123061e1c1c22181110462037c3a789c10dd60062049c05d008a024c4e880db83d62102054c621088610ec1608003034a274405a8699004a07e403795c30b61004602a80a90246004407280530886036a049c76f21de0814bc787070a7e02d404940db80220394091807f00ba1814a2c805301de18bcb209663008a040c813974f00aa103410281f90d32036c05a87070ede011409190ef00fe14fc21d809393a2179c1f880350126163c2618483097a1a2413140118c0a598cb208123002608140ea808901160044117862104d218dc221843b027624f49c58015327207cc16c8307027a3c6c1098235800243f43cb9106812723d404982630f161d04177422f80221e3402a812305690046008860500aa0a8c10bc12303cf16a40244011827607ccb3196410022103421584450116075409181e721fa04a48d28537042e08962d48500842f5904b318045124602dc0ca41f383ce3da20cac6212c82598c0228605040a179c1738194827701fc0f3817681df04ec02e40758152015602a812301de5ba49a880750a1218ea03ac12300aa4d4403a86110f52103410285452f1e5a6c05a81f308565bec1c0830e83e70154091974926a201d4308840d2f1e02d43e387a9040a3c6cb9d83f880eb53cc02ac0750fae048c02a82e50026047203ac7d704761f5c009807481b74d7cabd825b01b6053ca1a8025036e017208cc67f0469045e2a7897680fb045c1e38003037210ac0fc8fa12fd2046404d809f07720ca4190830f00fa065a08bc7d9001e000c0dc80ef078e16940fc40fd81fa0af415c40038006045c0078542800707cc4dd811703721884318813b0012279cbf496af12ee00fc00185dd03664d740d286cf0b6107ce007811703e65c142a141f3822e06e40f9854300a6596c2e081f503f2068c11f878731f64e420f9c117037216bc2a1416b897600ac94e411782d6045c367812e836312dc24e84a92121045e0d8826d022d06c60dc859882d706e409d800913cd04ee0dc83c703f1000e0dc95bd0c420f144f385910bba177c00194592fd2060409d8a7133a229a209dc3c506360a0c25680252f9604ec1504149961e026657f84072be223cc43292d70dce17ec0b5850f0132054455a4099813267bc0a48b0b1eba2bcc0d881a78b5203320a4c09933de066c7e597790de60334579877d084616d41bf8b0915d605242a3818d08ce557a0b5ca79115a2ad4585977915e61df421187ce82a310a40f941498bfe506cbbc89bb029214fa08cd45b0c4206e41e399d928de07e435682f482171e046c280c5184d029603580a482075d3c03e40e3801e038c136824481c7040c007809901c602a4304810b2ef216a40d641038206045e00782448207003c1178099056e09b408b846b01de50b408182dd0ad1040e009800f0132040c117846b0832022408c835a822f033430a86ff0151038e00983db02d610cc11780e303620f1c11b805505ca1f32085d779006d038ebbc829f01c6165a07ec3cf241103ce0b8870723cd0236079808d01fa3c1c02684770cf201b40a140fd86c2045c16f408d81e601b420480fd02a23c1c0c299a7339e0d741f783f1011a144c19b8142811b02642b085ff161e042c31784bd0bce069c046858f027a005405d93cb2715023604681cd047a073a0d3c09933b221aa085c09928b221aa07ec09901e601b41b082df0abe11c412a886a81e70264b0493a301e60d141a382df130e132c1f940f380da4e8c80c83072c120264390850f01e65c2c07e970528b6132c25e9303019a26647e88ffd11ee3ed207ec40905b6406418380992c1201b458787210a1e03cc0468185260607942df899881e7105c97680cc80db102404c82c508560c6c3eb80f30c4201b409580352c1203f42ff85470e0e2b447bc82ee81fb0c6c21583c308120c1c07e810b316a06fc0e3899904164eb2095c31b07861024b8182be82173cac3e440fd8bba177c2f0854d07f2056410b97da80db02640798621058a1f5c18d83c3081203f4085830702ea04ac79587c909ae151c2a6806d055e5fd2095c42b07861024c5a864f1126)) (q (ReplayFast.packedGroup 6 0xe2c00491a2871b140c00784b90717010c03784c1014d0df63ef884304f10dde2ca86a10312149a189d0e10f4a43b2180c679060107c6041820b264904662a3834e80b708f4049808300ea08f40f3805b06ee043c13e81f103d60c4ca4988e280b7016c33e838b06fa002411e80830126079c08c92050e110466bec837c80b70df400481f7047a020c0f38119012601d41bf84d100b50e2e11e8083012601d41c5405b80b61e8c2d0438b847a024c0f3876f06fa00240fb80830232005c268837f8b1a08521bec1fb06f7110c0874377809a4e921bac10f05d6130c509436f8596280414d436ba54e129485743638312159202dc363093a016a1b1d253092e496209fd2fd0429045e356813e80e7045c0394103820601ca052c0a500e5095612a807280cb01940394017802e01ca086c10d00e50d6e2d28072805300a403941e583ca01ca029c05300e50d66cec807282db05b403943558b8201ca070c0e100e50d4e4bb8072869f557c03940d581aa01ca11cc23900e502860508072867713c40394203840601ca03dc07b00e50cde27c8072866b1254039426984d201ca072c0e500e5072e0e5807286674dbc0394331aaba01ca195c98700e50ca62c58072864b24ac039417d82fa01ca191c59f00e50c862bc8072815f02bc039431f8b4601ca18cc5ef00e50c5e39c807286270cec0394311866201ca186c32300e50c2e27a80728603113403942fd87e601ca17dc36300e50bd6b2b807285e30bec03942ebacb601ca143c28700e50b9eb6a8072813b027403940e781ce01ca16dc70d00e50b665a5807285a720dc03942cb902e01ca164c72500e50b062408072857b3ea403942af8e8601ca151cee900e50a867c08072853f3ce4039401b803601ca14dc6f100e50a5e97180728523598c0394283b3de01ca02fc05f00e50a06cff807284db672c039425ba50201ca122d9c300e508feba78072847b5164039423bae6a01ca11bd00500e508beb208072842f5c1403941f3ad1601ca0f3d45b00e5078ea29807283bf18f403941dda88e01ca0e0d41b00e506763ba8072832b4ddc03941898c4201ca0b9c5ff00e505be3118072825b1f5c03941238a6e01ca087c63b00e5041631b8072820318d403940ff8c6601ca07ac63100e503ae317807281d3181403940938c0601ca041c60100e5016e2549250808b1154039402d80e617442ec8637088601cc01685d907ee178c2ef85d10c6e0b0429e870d008a016c08180cd01061c84049850f077e3f4a041c30700b701cc02285d1005a17641fb85e30bbe18dc160853d0e1a1ea4383808315a23dac7e78299052e40442678ee4808b01cc2ec85d10c6e178c1fb85df058214f40168093158500b603985d907ee178c2ef85d10c6e0b0429e870d006a0fd43d587a9005a075407584cf09923d54261844303f207ec0a7805b02ea06e486380e90a02249c153819707c203d402280ff05c616ea02dc5d90bbe61fc2c7850107c203d407f82211eb2400c7f9859b00b61a7a07fc29705223d8c1ce8f7481eb3f142bd8fd681d701cc2ec85d10c6e0fdc2f185df05821c3407580f500fe110c4ef836e81eb01cc07585d90ba218dc1fb85e30bbe0b04386844301ea132c0808fcd0f5617641f587a907e2177c3d1879d202e406c98b80fe82030fac3d483f1347e68044ea80ff81fe0e7c0dc81eb00ee17aa07fc7a931a223d4ba08185224903d64ef9a3f1dc503be5878a9901322b22075c0730bb20fdc2f185df0ba218dc16084c5088607e408f9a01069e3f32074d0c7112d00b603985d907ee178c2ef85d10c6e0b0429e870d01d200b42628969019a01dc01f959d1ee23d9447b8f68805b01cc2f183f70bbe17642e886370e1a0334074807301de3cdc19385d907ee178c2ef85d10c6e0b0476489d903e607741a98f511f0600b414d828d1eee52147b2402d93b219c40168259107e22049f98f6d09921e7c7bb40e980e6178c1fb85df0bb2174431b870d019a0b0429e803507ea1ea407580e901de3cdc087819329fe0b8c0858efa81df078c76440e980e6178c1fb85df0bb2174431b870d019a0b0429e87ab0f52131426784cb01d23ddcba080ef01ea1dcc4b49a3e81eb01cc2ec83f70bc6177c2e8863705821c3429e803507ea51dc17140ef8f521c1c7bd89c1030e058c79b40e980e603342ec85d10c6e00d41fa83f707d61ea42ef810f03265c8c01f94ff003a053c08b82e307321404074817303823c3a075c0730bb20fdc2f185df0ba218dc160853d0e1a17442ef80eb0eda3cdc2b7894281d700d41fa83f70bb217443d485df021e064ca7f82e315a23dea074c19f1ea1038e8aa857d2345037e26b80ea81b34d6c22f40cb84fe0a64145916a815324a4039407593a6230a039c0ff0dba01cc09180e30026032a008c055024601d400c80e50126004429680488023024c03a80190022048c00980d901561b3c054812301560394008904d033a037c96a82d30a7e418a06fc1230156004476496632c820114302805501be1c1c07a9067016e065414040df81561b3c31086350a0e076a06cc123012601d4b3189212c82188430280110d9e18d45a681da81531604832409380ea006407286050022048c206801301060c1c04980a90c4218dc39081890886105c4d0906881530154091804901be01d2049c0750032) (q (ReplayFast.packedGroup 6 0x3c04a96967d0d1645e4890805b23ce0de40a580b106f908669c3923b01063de400784b7255e13dc12a91e7043258e40d6857f22f108667bc85770312179c2c2917906f20864423881d29821e548a5953325750a768dc8201000a09e47bc99c7273a002ccc880d509ee079a100c00504f23de48dc848b03120804190800d00164e441a8864108de159418f4279a0223fa433c832e843b001484b94a3215900167bc86b50976425c772800f096a42a43cf90b72a664124002808309ee09549c391e7210608742bb81890386179c04b85850dea415a002c683000a11cc006800b09160d441b142738b120954356967d04024e44005832084ab020c27b82c2843b06b4b1c857f20ad080610e93b283d307a485184a3216107a625284bb2555077e25a84b72161076e2a399a483af075c852849d2155075e25b84a5254506ce33089508333024c0cc416b82d607a2079c0f3092e0a720d8ca6921a505c63bd811b255500ae0ed84bb005646da0a1c7171a7504560d882c681e70a7401590a081b74c0cca14073802e11e40c48083059201ac2a389fb06b20a8c4dd80a680db0ae40c4800f05920b4c03e8009161e1c84287830f020603bc35f957324e1006608a84cb01b60ae40c482d30592002404d800f060e1c1c00c8b0f02e201cc11f806d01de1afc0a1926f0f3a03ca0a1c20111ea58b43a740738ede2bc451d4019822a132c06d801900ce01cc0c48009022a132c06d801905720b4c00b8479007205f2039c1150572027c34c82b100120c1c0f5818904aa10b416985bf088200b41fc80732c5a22ec0a1407380e663449a54073842a0d84c0a406780ce045200cc0090b7e027c00b847903725fa400c807306a6065c2ef85c6822b0ae404f801708f2062417e85910372077a033c4cb01b600242df809f0136005c23c818906b601cc1a981f701ea11ec2ee85df0562019c28685c5003206ca033c00903ee132c06d809f00ce006408a406782da132c06d81d680736344471402f83d601ac04f8699002e11e415c81df09963f2c0c482d30012003c0ea82db0b1e153401793430ed60852017c4790312163c2a694cd0522147416982c90aee00bc1728307056203dc05f80f7042a1dacaf2865f0d0a44dc139869500ce00e492a4067a76a019c23f888d1096502c1da827884e749c48739215247a0a2c130402f823a4de417682130d960cf410a802f04e61d3c373844b24e2196c1da8c9a85db047488d42db80d6075e0c482d331a2075a168c42d01ea0c149ca8441005a179a0ebc2b903ad077e0c4810105fa13440ef88f50b1d0ae600b84790312133c17e82b880d71b3c035801708f216c2053c1890d32161c0f8406b808611d497e85030006005c23c88f511920852031c1e7042e151c29f84f705b5016e91d912105da4ae200bc38d00d6018c00b805b014d09662c6934a80b71ad417d805b066200243d291a509b646a42738e7c814f005c1c680090f4a468200bc38d002e46dc035806305fa0624053959904b2163a053d599031201ac031810101260bf41c680db0012163c2c89251241e4e3c79781eb24664a341b0828b0221005e0c4806b00c60e3417e8017014e131c15cc58f0b2206e4c3f42598cf6529a053c0a709a2027c0c481010126174c2e880db0012003c12c983b03ee1a642c682b9042a1a14ae488bb2c5a10b498742b985f60474139c30f05aa27f212cc0a72c1a075e00488e2814f1344241809f0312040404985d30ba2016c05780db0012029c0dc97e900fa05b42188785022a0e5412c82d106ae075a12cc10f0ede1a24220849a822b10c44af8893032d029e02d811509a20624080809305f60cc417e80090aee075403282590b1a09cc05385550962227c9b5845f1f2e00ec9094273a55e498c4ee923722ea0db468b8d0d0dce3462053c2b9014e09cc3a791fb22ce139c1b68e2e857349bc93984e7286e146473e4273814e0a2c3a782b909ce50dc73e87292479029e0538d2884b3016c08a8189020215dc0ea88e703d644dc01cc5570072117c43f88a109610456339866b2425029e27391d8802f01ac031838d0312040400180a72b32005a053c2fd0312163c36685b080d70e34035806f0136000c1bb85b080c70024031803f03ee029c2c695992695029eae18009013e0452031c00f014e13142678063238607542bb8009071a07ac3d2925124b615648a14063801e029c26784c5001207dc031960d04b20e6492d42598f4a0962031c00f014e133c26280092a6a0e3400780a700c60e6c320835b098a165406d800904e61e94912828f0f3e4984a49925d29c24894348916d0cbe0d9ca33934325f2497c463838e87371314039847b06a6177c1ad8595001207dc0c482c9099e16fc06d851b30c20ac4a55839b0d121efc183870687370d5c3de438f8e4e124a139c00f014e131426791c280c71314039847b06a615342ef8595071a133c2df80db00120e3c1ce928724b645cc339803b00c648d428d986107360ac444d82598f464aa2031c28b00c60db412c95cb04e61a5c1728721254d096642193a104b257bc193877125510e761ad84c50b2a0e3406d80090f4a1e7c9309493046e4dc21c7c4c5099e0024a9a40db8312003c0b981e70a8e27e44fd834f01b6029a1c6c189001e0e340f389f92b590e361c6838e87331e7c930438f801e) (ReplayFast.packedGroup 6 0xc34134807501b600e43c582a68073285c2dd402f805e2c3c02c850f0cb500be390814b142e05c200cc0f70e0e16ec077826121ca1e9486d4003861a029c01c806b014e003c0018053081a040c07480732f1e08bc05a829103d600242ad823f040a033c0c480190876164a00cc30d0031000e053830d005e000c00cc07d0372019c00c402f814e0c340178039802e11e40c48173000e151ca92835903d62782017c0a7015e00bc00cc01900d900be0538009002e11e4039800f061a3f2c01c813501ee0b541839379028a0c5453d81b304261d4408386bf01fa00bcc6885948073029c057809f0136002400b8479001e0c347e580d7060e047410880390089035e053800f00320c3a057c06b014f029c1e480af21a60f1c186844305d6085c2e6806501ae263408840d7861a029c1e48443042e65ea057c0a7078e0c3406f80af03ea0dbcb4780d7088647ca0b8c44b1a76050c3738ddc81af029c06f83c7079202bc1b7830d01ae04420a4c2890ea6232a06bc0af03ea029c1e380df29ba0f244c68443086e591419283552e1e0562057c0a701be0f2418681ed0b1a04643b784431495029e067818903f607e40db80af000e102452980d7010609a40f882eb0b0a029c06f83e50c35035e06b800f015e001c0a481fb066a037cb0499a7014e673a06bc25903f102be06b81f903f6053c00780cf061a06243b78171045e02bc081817b21de086c28b821482e31dbc0a78197009a0dfc06f40d782e207e40db81fb029e033c0c4887104d205f40c180d682fb065c026802a829314fc12f40a783f607e40db8a53030210240dc80cf02fa052413480a7027d05f6105818901be09f42c2858d01ea085478d826a82e307e40dc81fb0292037c2c682151e3616140db80cf031205cc10b8985041605c421d8216829307e40dc81fb1e0e013410a8587029205cc0c28217302a10ec0fc86990416033c0c48171888209aa0a4c04d11ea11da067c5d1005a08f200fc01f154501063c68029000100c6087817d2be60d52014c77b12a1001e11f83270aa606140208149023610241e48415260601dc12b81e5013616fc01481712b5a290426780eb019e046413a81a7056e0c1c00386672fda1e341fd825b085e50641fc83470ef61c840de821d11da07bc8a390df24ae00c412441ef83de0a4c69d421da29e43ac94d9219006300c406c41ef8d7e14520ded2bf0f4a49fa0d3c3c9081227d41fd809d061d05c602083c904ae4c0c20481850292046c0b981c1047a05c44fa831d07f505c602083c9082a4c0c04d818505fa0d3cacb81730ade1da410e823d038200a42df81e50292046c18380070e425fb43c683fb0d6610ec0aa84fa8237093c00481f6808301040c281a7001207ba06bc0a701ad01060c2834f05fa06f4ae18185023206f4a98834f0baa00240078275301e010415f878d0236269c110853902e106f60c28119037a07d20a4c123066d007e0968149162217f4203851f059205bc55a8ebb266e007c57597991611068600785770ef6068457582c52e5e1e3421687210a1e4b320d0c1a10ef615dc11281f304762ad475d8b10844b2bcc3c683b1250506861d583c9078e2bac579859b0f062c241228ab482ef0684ab44021801e0082071c00f02ee024411284c501c60d6428091b0844b043c0f3822484eb0b4c0244255801e1402016c3e300590576367815c8493482c2bd920284871c84181829e84830d340c940d98ce60364120421d82e606143b0411b82364a3c25792aa83bf12dc0ef84b50afe4152093c47d024e13ba0f7c00f03f6010cc07412994460402093c127025207ba10cc2611579080609784d3009a0c020b4c00f01ed05260a48b108127024c11e41258a3a04940a8c12d021d049628e82190486054406680af04022c3c7528cc71872234444c81251bb50546121821902d208742948b11156a0544551421d82d2090c10c8b0f1d4a331c61c84070a16208496d821d0f22012210ecea502d230e41218cc7050e09220b4c243043a331c28e80e9047a05a210ec0e90486086428e852916222ad42fc821d047a0122121c243019a05bc28e8013033a092610c820106d1090e10c851d015e07cc7e5878d040228aa10ec18b14922baa10cce7d1cfe147410c816f002610bc0ce8c271cee5b7c066976d0b36012210ccaff1cfe147465a8219031208741858c26843b573c6c29867060e372210cccb51cfe012457f851d317e6224b6b8127019a241405788231e62309a100c5291622026455140af815e01720e4c19327fe1024c214179885e07320b2c165064e059c124415d84fa048c01540cf82e605e44b240b1821e102c00780b1278a057406741b3926e330206dd851277e0f2406d41a787924c0a0d1cb1702922a920aec18902fa0414c3f842b03461112067c049019e61fc4e640cfac6e069a058c6cf021e0c9426495c3278a102c016830724ce024c16987c300be08dc2ea81890d925524166864d02ba10dc067895901620d3cb139637070603340d9841c82bb111421589cc8297285c10991048163230c4e9977700bd025e183800f0239021e17f829e80b7057436d40599576052454b4005a0ce001425291c4800b001422b86cf04e90016100800504f208749c391b9053a48ec12180590432021c04b85f72bfe072455f99e9052e452c87284892c72)))) (q (q (ReplayFast.packedGroup 6 0x1be411986ad00ba062406a897b297901762828053810606b4001852d006d013602680530d0e56a415e4053a70e01044c6404d80824e1c114847d20e21b840b094b7096a12dc771804d00a63c04b3e812703be2c2a029c4b7008212d47718443021901361ff9638809719fc1ec4041801e0e2a019c4d3022900c63838e870c8e0714868402f854a15fc8589241051a4862011c00f0249006629480c7101662f2004c02509c214fa001c003004600640a88009005e00c409b85bd000100c601998510cee001c3b5402f8032054401180090006238c9a585eb2916001cca1401f824a007604181008033007c011800f001201fc28e8019025a0b4c11d8237081e0c5c30997d9088a10b483e96ab0676195c451821318b64e346874019803e000c011800f00ba00240258123099e006400e840b021603dc189401d8032008c02584cf00460024007907d060e58dc00180490e421e3402080308033012c09180230b7e00b4004843b088203ac07a802f009a0bbc1f6801908f626bc0aa81f6803303ac0168023009616fc21d8441024603d4017804d05de0fb4262809f001e000c024805d003a00640f581970b8a172200cc0eb005a008c02585bf0876110409180f5005e013417783ed0032096c2678003001207dc1fd85c5072e051a026c0230b7e00240078003009a11ec2a8805327d101360a9815703ed00be220843b0046012c2df802d001e01342a5802f08f60fe4029c2ad05620c3a026c00701ea008c02584c50996003c0018049069e15ac0f585eb0cc100be1f680070032096c22080230096133c09185bf001e000c016801f00ba00242ee854b015a11ec05f80f7060e0b540268563005e52ac10a404d804600240fb8397269500c63bd81bc805f158c451802e803303d407584410876008c02584cf0246027c2df809b005a000c007805d001201641fc804d023a50fc9f7830705fe0b4438387450aa2001c1e880310e9e0062026c00303e60a0c0d482f30176179c0568745000e1542025c003001e173a01cc08302de096c21782390bce0164220814c8063228c2dd401f801e007c0018b0b00ba0684551401f801e000c585805d003d00be10990e8804700c4011802f088605ac001802f001e008c221810f0a7e3f8c1e383c9006214148698237007254cc06981f5091e4ee40f480d1044100e6017844300063f8c0188a4a805f008c018800303f258e406f81fb2a66238a011c031005e04bc06f81230046110c22080eb01ea277c0fd81f9009a053c02588a9006200bc06f8023088607ec001800f00ba07e40a7804d025e048c22080eb01ea277c02581970ac210ec096802d065a0b84105856705de53fc05b80bd0726605415382e30071012e00180072c1211dc1ae812b0c8627fc49684e304b600540e94023806200bc097812301be008c00383c92e5e58244ef99a6804700c4001802303e60c5c122876f0f1a292a011c329006200bc097812301be000c007805d00960f1c011963713be07ec0fc80f71fca0f7c02681ab05c202fc08e82ff20e2086486c404b80061e341928031005e04bc091802d01be000c02581fb03ea10f421b8765149666e402982370eba43e41fc86d90f81014e06f90d31496034c9dc8250809700c419a8a4a805f000c007805d0062012c08782a1097a014c1e483c700d6046c03980672c4e3c6c326826d005d01ce0018fe280cf4dec033937f001663ec136960104a101b6329995c80cf10dc087802d064a192c033826d01a61f0411b406b886e10f41e383c9021e00b41928003006207b403c811f26fe193487c83f900b2096c0e98157069e019ebbb8a4a80b3003c05c82f90141014e025800326f600c40fd81f9029e01e408f937f00a6074c18b8245022d014e21583a107ba58da025c00326f6003c02e8031088607ec0fc814f00f2047c02580830246070413e810903a6118432781968097000c22181f900f24dfc325864d023e07ec0a78441087604b49bd8031009609f401680eb01ea014c0e9820704b624b42f38551000e092cb1399a080a700c432780d30429012e22181f9001e049408f8031097a49aa019c645322500c6018804b0476003c00182b48063000c00786cf006600c41504033801e000c435804b0d9e000c007805d00a6043c264805900ce02c401994eb046e036c136808131064fbc0358197305901ae001805d31064fbc0cb994480cf000c007805d00b205bc18b828304b610bc0d7827500ea52fcb978067060e0274b21805103da1dec8f381410b75019e007830f310a102cc59942680b3003c05880f680a7000c00780318062012e00185bc8063023c280402fb1f64dfa001c0030d9e003c0018269019e00bc1e4804b3166110c21e8437064a0dd401880b100a66054c14830e8097000c01783c9001a012cb21844300a709a4029810f06ea03dc26489568097000c0178269088602c2017c003057209a435a830d1f9607ec09280db00ea016435086a500ce05ec0259883054e00e4183802e80cf000c02c86a10d4a0c3413480750572036c03395b900720a9a033c00300b21a84186826900ea0ae406d81250d6a3f2c183809700cd0166186800304d201d415c80db024a07e40dc86b51f961b243228059060e025c3c58067854e08d418a8a7b0dce372448e8cb480b3000c364867b0c8a0ae40fc81b90166) (q (ReplayFast.packedGroup 6 0x12f4a248026805f00540b9806d0ac6593a012c02f064e00940b2876f0006064c3ab913c805f0c9c01281651d0e3abc6218d450033022400c40259b16009420083271852052462085290dce628c47d87ef2d6e2f8a012c75b02ce0c9c3b78003014500560078189002a019c0108033000605bc01293ef31061a6cc36818f03b100960078189002a1404087806b060e00842e581ad1462009400b867d0bae00bcbd3957d2f5602540ca85b0805f003c0358189002a0124207850100be10ac22285cb035a2c2c00b800302de176c2ec838107da0bdc36c87c109420104227802e80d7003c0c48015161605bc4414025801e019c02f842b0312172c00a81ad002e19f4024840f0a02176c2ec873b0ee211141bd8391070a0b34012830e80cf003c02f8189002a1404162405f83120054019816f19865ec471d4025801e03ac1628003060e0094020802b12a651440f2822f2e4500960758189004900be0078305002203c4040402584de00ca00ac189001316a4019400782e6001c0c4854703ce00b402f806700d600bc2f3800904d2009400a813d12f500960a7938b004a02ec12d4009801e151c0b981890bce053c037897b001101be0c488f504a6087c239402f80d6017c0338007040e24f4b46806f0d9e00ba037c00f02e6062415188f504d2505c03794a701bd01be007805d06e20232035c05f00ce079c0c482170a8e05cc08c82970ed201ac10582090bca00944bd807929c2192c35080fb005e0b0402e82de80d700b420481730bce13dc16f843906860bba033c00f000e51940c682070232119c031405f83ce00b42a38189081205cc1e1842b0636017c49184eb031a0b7a02fc20b04d5015e2a485610f121a8406f40538812096c02c9614809f079c01682cb06b21ab42a381892ab610240b9848504d212f4127829b031a53841a480250856082c177404d89920212023c00f12a60ba201ec00f02e6151c25340378312044c13b824d275d009e0ed8352800b1b3c8f080050006009a002c10f000a07541e0402784f62ea2002c00503ae091c0138037256a12dc8594037897612d48554027b38e062415780ff01060212002c6cf000a06d4013816b137609ca013cef309764072002c0910d9e05ac8b08037006606242ca946f050219240d28005270e009c3cc90b2804f12ec90d90ed248619b415d8026806f42f425d92c68067000c01b402f8066128c01740339dc212947fb402f89763b62014c54b069d005e02f80488017020c01e81230382000c023803d002e002c091803308ca00bc05482a1006e284402680330cf21b243259489294e0dec000841d025a0e94090813b134e00a4394830702ee26c482b404d806e07340ba943500970dec0e8404784d200f6367802f802e002c06f8083007a0624017830720320174a27403d802e002c06f812f0a0a048c0078052805f005c005812f0246000c0178ba90a2214e4390836a805f005c005812f0246024200ed5ff2a66072200bc0830006010400b800f12a600f4878823d0396554a00bc003003a00f4005802f002e003c4a982e90056010426884610e42043c28080370b3a33040cf857500ae456200bc00f000600744a982e9007a29ec017802b001601044c7959d21e21344187837b067601240ff801703621e32017c00b00060074020810f005e529c00789530a020ba4330402f800600bc02080830cea04a200ec1890006010400e403d80060104041823d007a000c0208083038100f60078003311e012c001802f008e003c0558041060e10b417d8195066200f4c6d86752faa55f4ace840d2df613a424d812d0509012e001800f12a60ba402380ab0082002c268898f2b3a0c1c80c80170a02041a023c00306f601060078123015500be266802b801e02aa00bc27f002e0a64149957523f1005e00b80cb051615f491a4017a42215f48b3400b8006002c0238461008200ac00b822f059206249bf82a9006d005e005802b005e011c02086b1002d011e005802b02460bec0ca402f8d4612fc46181dc802f005c4c6402b805e00ac00581230006011c03784c131560acc17382690612288a023c02f002e002c15082c900f6110c838402f80161a8c36484bf024619d4017402b8056002c09182dd005f288c164402b8082005c00584bf0106048c07680dd08c613fc155818932121214131894e802f005ccf480170016048c11482bc802f002c0258017009a19042418487008e048c017802b27f2017cc794047975a048c0ee83311312011c40984e104ce09940018025067e0b3c0ad838902f101360058083024600bc1198681025100be041802e8097048c04186a3097e19ec119802f89be4b3c0fe8332802f005c005402b85ae0b540ee40178006048c15082c904d20bec2ed803701c2005c13e81d121a60d144cc40178246038403784c101ce615a005c02f08f2003c00580170155002e00586cf005500be0018091006d002ea51800f00824e1c01786a92a5a545c025800b009a013c7cc8067268611d2033c18908d213b42a382632969013e34395ff2b5213b2026d517001654b40c48041270e013414081c31daa580455f8296809b019ca96402f80824e1c041804d0a0a013c033967d2c7206b401784bb0cb20a3c14a907880cf4e1c02090710106062402ec4430209013e02684f7006a0a04343804f04ca) (ReplayFast.packedGroup 6 0x754103801305060244000819328920254042800d005a00bc191806904aa023c08f805680030a0c0a7825b00e2004c0ea8001039e005401d80cf01f1005614181d5029e096c0388001039e0c6c1e18409001e04b4138830700d6021c0c683390f561e24327400188120244141825b085e004c103800f00160754bbc800706e60054c3f8001040200b422180590ffa04e2000c6a300024efc2218136802b09a426b827d0b1a161407a802d01da0d041a48214801f003c0ea801101cd003e00880db08120754ca0800f002a37ac162938a802b0754ca083c32716081c12d842f00360164120400f84de002e005809501220054265829b0b52003a005c0050016088a00ac1d5004600c401480bd002a00f4060803f0322035c02a8a6931a100f60ea8031002a008c01480c526e21a1415f98d0805300c401181d5002a00a2018c023006203142f5403180461e3439d800b03aa54040238a6880535ddc01840238016075401e80470052002c01e80230caa03143b74029807a00a40488173012a131404c866104a900a6048800b03aa0ba49be806d005100f6048803d0546131404a403d807a02440b6800b03aa034201ec091011200f43b78655037e0f0c20481d5002202ec039958e807b024402a8237012619f42628595008a06fc39e80730ee25f6415f40318ede580c207812d0331008e3d080050c0d002e0ea82830182008c19383170026002c004803d0061002e0ea825b2a1a231401183bd064e0c5c00980830086010404c83070ffe002c221808080470a0c12d831703aa008c01588c504d2010405c950d012e0c1c3ff800b1a01010e0ea8085005500ee029802d0129008e011831703aa0054018c5a90091009618b80130e0e270407490d08047096c009813503aa00ac462842f016a02ec021807b00fe008c18b80130b6a061c3fd8031004a0182011c3170e0e008c8dc918921a216d4051803a8047004c011407b801a096c18380a080db132c04a403d8232080c06382a2804301b4496401f882200d412e80e4802f238c9a581d1023e0cd2002c017003e00140088c38803f000c0378b2a800b00f401080050f5e005c0088bf30dd201ec46c8be1003e5ada03dd2d725b66224c998f930092066c3bb82ca807b005c00880238b6a30ca010c0170022008461c4005807a001400b805518722fcc010c0b3060e2ff2002c0170042008c00b8055025a08dc61c80050dc209ec075819b0e6a640cc994021802e000c010803d00aa30cc2da8b2a807b005c0114021810a005c00182b7019a008c02a812d02d203dcc4497b11e2e008406e8c188047004461d4017807a022c00b80c500f63664051840300062eacc4480490a8e02a469e88091042029c107896b0045022e062807b000602445d5407b807a000c00b808b013e365c44c807b1cf9027e00b8003011600f405580b71b0a01ee03d809081172d8c0558ba8807b005c106808b025a00f40b480f721ad022e00180170116027c056882b11fe59c42da8baa813f2d8cb6f8d9881173a5c6c880ab1d3100f6096803d000a066c045899d1041022e0018017326620cc40680bf17463a5c6c8808b01d6028c04f40bf89b202b45b1403d825a0a8200bc0bf007a000c066861f2f620c1c390812d23de005c71f87171b6d005e01e844b0006033401180170196050a00bcddb19e2005c06c81631b5d02fe01e8003019a0c1c06180bf1d49030e05f8e7d01a6376a01ec03d0676000c0618ba91d4a6224b6f80e104a9030e19d80c3060e02fa061c003018502fe05980be807b0c1c113800301e23c9401e80bf9bba6224b6f8dd7050e375201ec227000603c430f80bf016620d4485803d2dbe5b5c74e80e1850e3a5a01ec0b31e4a3a92012c40301c100662c280fb049900260128008802f00640044015802a00f2007c00f002d00c6018800880bb005402e40fb802a07c202ac055001103de08580088143003c05040f1801e08b2077c015038503b600a82ee81d714bc004408b81160022074c00f075d039e00a831881cb00540dd40e186be002206ec00f0621036e00a82f481b3003c17840d7801e567206ac00f0fa5034e468800881a3003cc4940cf801e6212024c00f0091032e0988008818f003c1d940c5802a0b4a060c00f0fb502fec068008817b003c4a940bb801e615a05cc00f30d102deb3c8008816b0054c5840b3b0ce0022058c0151df102be00780152e1902b67ab80088157573c00440a9802a3f1a053d77b00110296007942681470314004409f8266002204ec0150bcd026e007830e81330054082401f801e005428e801e812f005412d840900b2585416489ba80230044004c015001e002457f80970bf22c3c04c86e7000603342d48b0b0b6a04945848aa302e606742a38205045e062c01685e701822bac26e866309e5025e0078097025a2c4204bc009000603342da8015001e0b6416982f50012068a04ac0150339023600a82c88113071cc124009801e02240048b0a8113003c0018a8d04d20242031c015001e0294031815c810b00540f1408183aa057a03ec6a3022d01ee091866e80d305cc791401d80060072020c04100d100ee01d80d880f3000c28840738006622a010c021186901be00180e4803700b400d406b886a189a033c4350a81017e1ac82a3029e51247be97230965009e14b829b08ce))) (q (ReplayFast.packedGroup 4 0x4418383cb137e0292008c00b00020744006800f0b9a076421780b503aa0044016820704b601641fc946d00ca03141488007001205a4012834b0136019c028804d131a5f042dd805b2181004600580010095001e12d8207018a002c00081d903a205cc04a8099005a10fc00380110656008404e401182e610bc00681d50bba151c0584007805a05cc21780b5040e003400581d5000e3e9405897012cee35a2006c00d02e6003e000800b00ba0742006c00f001a10ac05a97790506096c18b820703aa0044009840b060e0054221946d003601641fc401580160e1c00a4013801a0c5c007876f0002002c0098017077a385470b801f20d6078489e401f80020a440a480ab0191005e3b78001052246b40a48231226205fc0558164802b1dbc00082910956044489e4013885602d4bbc828304b6081c0ea8443087a51b400d94c501350046006842b016a0a0cbbc825b040e075401a8011087a51b41fc815905f2026a008c00100160742007c00d2ef20a0c12d8317040e00040ea840907860afc18d80770b8a01ac00f822b2fe90036002822280030244002800f00020034111800b000e013a007c011001a003c096800b03aa064c0f380130122009c02f8443278a005c0714013800a00041df83bd18a5003600785a904a90006007812d0016) (q (ReplayFast.packedGroup 3 0xcc003800b040e0c5c14197790472018c221802b0d9e003406f807d06c900360008007001600cc00180cd01060704006803700b226ec2178207047211041fc84432ef20a0c031831700de13dc077801d08da51a401c400d8002002c00180cd000e090c11c84430066081cbbc828300c626ec21780af019e01e406a80fb003203cc28b9991027d002e00080050013000c59f40078002000c04680cc80030014000800f02e6088a000c0010106003a000c0c500020a4400380090016102420581690049002e00380c5001600040e8800d0886004476e964713a601d44ae4011885e02d412d8207001600040e8800d03aa) (ReplayFast.packedGroup 0 0xa0004001825b0011000e0008003019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36855 : (runProg 6 (evenMask 217) (s36855,get4 s36855 0) p36855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h60 h63 h64 h80 h84 h88 h96 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,Z6592,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4406 u120 120),(R Z7500 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5109,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),(R Z5613 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z146,Z3639,Z6812,Z146⟩,⟨(R Z983 u84 84),Z4736,Z7730,(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),Z5228,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),Z5796,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z3880,(R (R Z7074 u16 16) u80 80),Z308⟩,⟨(R u88 Z1181 88),Z4869,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1960,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1960,Z1960⟩,⟨(R Z2781 u120 120),Z6060,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z499,(R Z4176 u120 120),(R (R Z7398 u16 16) u80 80),Z499⟩,⟨Z1388,Z4985,Z1388,Z1388⟩,⟨Z2215,(R Z5469 u120 120),Z2215,Z2215⟩,⟨(R u63 Z3012 63),(R (R Z6338 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z6676,(R u65 Z30 65)⟩,⟨(R Z720 u80 80),(R (R Z4560 u39 39) u103 103),(R Z7563 u64 64),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),Z5638,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z185,Z3729,Z6852,Z185⟩,⟨(R Z1015 u24 24),Z4758,Z7773,(R Z1015 u24 24)⟩,⟨Z1825,Z5253,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4016,Z7158,(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),Z4906,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,(R Z5376 u84 84),Z2042,Z2042⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6120,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4227,(R (R Z7434 u16 16) u80 80),Z522⟩,⟨Z1408,(R Z5025 u120 120),Z1408,Z1408⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5492,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u60 Z3067 60),Z6396,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,Z6737,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4606 u120 120),Z7621,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5174 u120 120),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2506 113),(R (R Z5685 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3769,(R (R Z6902 u16 16) u80 80),Z247⟩,⟨(R Z1118 u24 24),(R Z4790 u84 84),(R Z7839 u64 64),(R Z1118 u24 24)⟩,⟨Z1848,(R (R Z5285 u39 39) u103 103),Z1848,Z1848⟩,⟨Z2647,Z5962,Z2647,Z2647⟩⟩,⟨⟨Z392,Z4083,(R (R (R Z7201 u16 16) u64 64) u80 80),Z392⟩,⟨Z1336,Z4930,Z1336,Z1336⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5398 u84 84),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z6204,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z555,(R Z4268 u84 84),(R (R Z7453 u16 16) u80 80),Z555⟩,⟨(R Z1434 u32 32),(R Z5057 u84 84),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2297 45),Z5544,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3202,Z6494,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R (R Z6784 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4649,Z7702,(R Z930 u84 84)⟩,⟨Z1749,(R Z5203 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2523 49),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,Z3832,(R Z6991 u64 64),Z286⟩,⟨Z1141,Z4819,Z1141,Z1141⟩,⟨(R u109 Z1906 109),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6006,Z2734,Z2734⟩⟩,⟨⟨Z466,Z4130,(R (R (R Z7306 u16 16) u64 64) u80 80),Z466⟩,⟨Z1357,Z4957,Z1357,Z1357⟩,⟨Z2171,(R (R Z5435 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2982,(R (R Z6296 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z579,Z4334,(R (R (R Z7478 u16 16) u64 64) u80 80),Z579⟩,⟨(R u93 Z1487 93),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z5567,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,Z6538,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,Z6612,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4443,Z7519,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5117,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2361 109),Z5620,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z158,Z3645,Z6831,Z158⟩,⟨Z988,Z4741,Z7736,Z988⟩,⟨(R Z1812 u103 103),Z5233,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2574,Z5802,Z2574,Z2574⟩⟩,⟨⟨(R Z323 u39 39),Z3884,(R (R Z7080 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u88 Z1230 88),(R (R Z4876 u39 39) u103 103),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1966,(R Z5350 u84 84),Z1966,Z1966⟩,⟨Z2785,Z6072,Z2785,Z2785⟩⟩,⟨⟨Z503,(R Z4190 u84 84),(R (R Z7406 u16 16) u80 80),Z503⟩,⟨Z1392,(R (R Z4994 u39 39) u103 103),Z1392,Z1392⟩,⟨Z2232,Z5475,Z2232,Z2232⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6344 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,Z6692,(R u1 Z36 1)⟩,⟨Z741,(R Z4573 u120 120),Z7582,Z741⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5158,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2435,(R Z5648 u120 120),Z2435,Z2435⟩⟩,⟨⟨(R Z191 u84 84),Z3738,Z6858,(R Z191 u84 84)⟩,⟨(R u29 Z1051 29),(R Z4764 u120 120),Z7784,(R u29 Z1051 29)⟩,⟨(R u44 Z1829 44),(R (R Z5269 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),Z5841,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z4023,(R Z7162 u64 64),Z360⟩,⟨Z1309,Z4912,Z1309,Z1309⟩,⟨Z2046,(R (R (R Z5382 u39 39) u84 84) u103 103),Z2046,Z2046⟩,⟨Z2843,Z6136,Z2843,Z2843⟩⟩,⟨⟨Z539,(R Z4237 u120 120),(R (R Z7439 u16 16) u80 80),Z539⟩,⟨Z1412,(R (R (R Z5032 u39 39) u103 103) u120 120),Z1412,Z1412⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5501,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6408,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z6759,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4623 u39 39) u103 103),(R Z7626 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5183 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z5691,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3794,(R (R Z6935 u16 16) u80 80),Z263⟩,⟨(R u88 Z1122 88),(R Z4797 u84 84),(R Z7845 u64 64),(R u88 Z1122 88)⟩,⟨Z1856,(R (R Z5290 u39 39) u103 103),Z1856,Z1856⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5972 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z406,(R (R Z4092 u39 39) u103 103),(R Z7271 u64 64),Z406⟩,⟨Z1343,(R Z4938 u84 84),Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R (R Z5404 u84 84) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6220,Z2946,Z2946⟩⟩,⟨⟨Z559,(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R Z7459 u16 16) u80 80),Z559⟩,⟨(R u96 Z1451 96),Z5064,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5551 u39 39) u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3208,Z6504,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R (R Z6789 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z934,(R Z4660 u120 120),Z7709,Z934⟩,⟨Z1755,Z5209,Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z5772,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3859,Z7024,Z290⟩,⟨Z1164,Z4829,Z1164,Z1164⟩,⟨Z1937,(R (R Z5323 u84 84) u120 120),Z1937,Z1937⟩,⟨Z2749,Z6016,Z2749,Z2749⟩⟩,⟨⟨Z476,Z4136,Z7321,Z476⟩,⟨Z1362,Z4961,Z1362,Z1362⟩,⟨Z2182,Z5441,Z2182,Z2182⟩,⟨Z2992,(R (R Z6308 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4339 u39 39) u103 103),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z586 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5084 u84 84) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z5573 u120 120),Z2329,Z2329⟩,⟨Z3327,Z6552,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3408,Z6656,(R u65 Z22 65)⟩,⟨(R Z693 u16 16),Z4491,Z7533,(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z5121,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z164,Z3672,Z6839,Z164⟩,⟨Z997,Z4745,(R Z7740 u64 64),Z997⟩,⟨(R Z1817 u103 103),Z5240,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z5809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z3979,Z7089,Z334⟩,⟨Z1254,(R (R Z4881 u39 39) u103 103),Z1254,Z1254⟩,⟨Z1971,(R Z5356 u84 84),Z1971,Z1971⟩,⟨Z2791,Z6092,Z2791,Z2791⟩⟩,⟨⟨Z507,Z4200,(R (R Z7412 u16 16) u80 80),Z507⟩,⟨Z1396,(R (R Z5013 u39 39) u103 103),Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R (R Z5481 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3051 u127 127),Z6352,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z6708 u64 64),(R u1 Z40 1)⟩,⟨Z750,(R (R Z4589 u39 39) u103 103),(R Z7587 u64 64),Z750⟩,⟨(R u93 Z1590 93),Z5163,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,Z5674,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z6872,(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z4774,Z7805,(R u93 Z1082 93)⟩,⟨(R u44 Z1833 44),(R Z5273 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),(R Z5853 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4034 u120 120),(R (R Z7191 u16 16) u80 80),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,Z4916,Z1323,Z1323⟩,⟨Z2050,(R (R Z5386 u84 84) u120 120),Z2050,Z2050⟩,⟨(R (R Z2864 u24 24) u64 64),Z6158,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z544,Z4248,(R (R (R Z7443 u16 16) u64 64) u80 80),Z544⟩,⟨(R u60 Z1417 60),(R Z5038 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5514,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6428,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3510,Z6766,Z87⟩,⟨Z883,(R (R Z4631 u39 39) u103 103),Z7688,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5194 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5703 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z269,Z3813,(R (R Z6941 u16 16) u80 80),Z269⟩,⟨Z1131,Z4804,Z1131,Z1131⟩,⟨(R Z1865 u108 108),Z5296,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z5986,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R Z7286 u64 64),(R u65 Z440 65)⟩,⟨Z1348,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1348,Z1348⟩,⟨Z2133,Z5419,Z2133,Z2133⟩,⟨(R u60 Z2958 60),(R (R Z6236 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z563,(R (R Z4300 u84 84) u120 120),(R (R Z7464 u16 16) u80 80),Z563⟩,⟨(R u29 Z1471 29),(R Z5069 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),(R Z5555 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6518,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z6793,(R u65 Z125 65)⟩,⟨Z945,(R Z4694 u120 120),Z7719,Z945⟩,⟨Z1760,Z5215,Z1760,Z1760⟩,⟨(R u49 Z2531 49),(R Z5779 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z294,Z3868,Z7057,Z294⟩,⟨(R Z1170 u24 24),Z4836,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1946,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1946,Z1946⟩,⟨Z2755,Z6024,Z2755,Z2755⟩⟩,⟨⟨Z488,Z4156,Z7347,Z488⟩,⟨Z1370,Z4970,Z1370,Z1370⟩,⟨(R Z2186 u108 108),Z5449,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2996 u124 124),(R (R Z6316 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z605,(R Z4356 u120 120),(R (R Z7486 u16 16) u80 80),Z605⟩,⟨(R u93 Z1495 93),Z5093,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R (R Z5590 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z6562,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,Z6666,(R u65 Z26 65)⟩,⟨Z714,Z4506,Z7555,Z714⟩,⟨(R u93 Z1535 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z5632,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z172,Z3691,Z6844,Z172⟩,⟨Z1004,(R Z4752 u84 84),Z7754,Z1004⟩,⟨Z1821,Z5245,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z5821 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3988 u84 84),Z7125,(R Z348 u103 103)⟩,⟨(R u29 Z1267 29),(R Z4894 u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,(R Z5361 u84 84),Z1975,Z1975⟩,⟨(R Z2810 u39 39),(R Z6100 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z511,Z4219,(R (R Z7418 u16 16) u80 80),Z511⟩,⟨Z1403,Z5019,Z1403,Z1403⟩,⟨(R u44 Z2243 44),(R (R Z5486 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6378,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z6732,(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z4595,(R Z7611 u64 64),(R Z772 u80 80)⟩,⟨(R u96 Z1639 96),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2485 u80 80),(R (R Z5680 u39 39) u103 103),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R Z6877 u64 64),(R u65 Z232 65)⟩,⟨Z1102,(R Z4780 u120 120),Z7833,Z1102⟩,⟨Z1837,Z5279,Z1837,Z1837⟩,⟨(R u60 Z2639 60),Z5954,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u88 Z385 88),Z4044,(R (R Z7197 u16 16) u80 80),(R u88 Z385 88)⟩,⟨Z1330,Z4923,Z1330,Z1330⟩,⟨Z2069,(R (R (R Z5392 u39 39) u84 84) u103 103),Z2069,Z2069⟩,⟨(R Z2916 u61 61),Z6184,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z548,(R Z4258 u84 84),(R (R Z7448 u16 16) u80 80),Z548⟩,⟨Z1427,Z5045,Z1427,Z1427⟩,⟨(R u44 Z2260 44),Z5526,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R Z3183 u61 61),Z6440,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R (R Z6779 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z907,(R (R (R Z4636 u39 39) u103 103) u120 120),Z7697,Z907⟩,⟨Z1733,(R Z5199 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2518 113),(R Z5757 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3826,Z6986,Z281⟩,⟨(R u88 Z1135 88),(R Z4809 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1869 u108 108),Z5305,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),Z5994,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4122,(R (R Z7299 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1353,(R Z4950 u84 84),Z1353,Z1353⟩,⟨(R u44 Z2152 44),(R Z5427 u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2963,Z6272,Z2963,Z2963⟩⟩,⟨⟨(R u44 Z569 44),Z4316,(R (R Z7474 u16 16) u80 80),(R u44 Z569 44)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5075 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6530 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z6804,(R u65 Z129 65)⟩,⟨Z962,(R Z4716 u120 120),Z7723,Z962⟩,⟨Z1765,Z5220,Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z299,Z3876,(R (R Z7068 u16 16) u80 80),Z299⟩,⟨(R u88 Z1177 88),Z4861,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1953,(R Z5338 u84 84),Z1953,Z1953⟩,⟨Z2770,(R (R Z6042 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z495,Z4165,Z7383,Z495⟩,⟨Z1380,Z4974,Z1380,Z1380⟩,⟨(R u44 Z2191 44),(R (R Z5465 u39 39) u103 103),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6330 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4390 u39 39) u103 103),Z7492,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),(R Z5098 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z5608,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z6596,(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4408 u120 120),Z7513,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1508 29),Z5110,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z5615,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z147,Z3641,Z6813,Z147⟩,⟨(R Z984 u84 84),Z4737,(R Z7732 u64 64),(R Z984 u84 84)⟩,⟨Z1799,Z5229,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z5797,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z314,Z3881,(R (R Z7076 u16 16) u80 80),Z314⟩,⟨(R u88 Z1184 88),Z4871,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1961,(R Z5345 u84 84),Z1961,Z1961⟩,⟨(R Z2782 u120 120),Z6064,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z500,Z4182,(R (R Z7400 u16 16) u80 80),Z500⟩,⟨Z1389,Z4986,Z1389,Z1389⟩,⟨Z2229,Z5471,Z2229,Z2229⟩,⟨(R u63 Z3018 63),(R (R Z6340 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,Z6680,(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4563,(R Z7566 u64 64),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5150,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2412 109),(R Z5639 u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3733,Z6854,(R Z188 u84 84)⟩,⟨Z1042,(R (R Z4760 u39 39) u103 103),(R Z7775 u64 64),Z1042⟩,⟨(R u44 Z1826 44),(R Z5254 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z353,(R (R Z4018 u39 39) u103 103),Z7159,Z353⟩,⟨(R u93 Z1293 93),Z4907,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,(R Z5377 u84 84),Z2043,Z2043⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6126,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z525,Z4229,(R (R Z7435 u16 16) u80 80),Z525⟩,⟨Z1409,(R (R Z5029 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2249 44),Z5494,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z6398 u64 64),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z6742,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4608 u120 120),(R Z7622 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5176,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2507 113),Z5687,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z250,Z3773,Z6906,Z250⟩,⟨(R Z1119 u24 24),(R (R (R Z4791 u39 39) u84 84) u103 103),Z7840,(R Z1119 u24 24)⟩,⟨Z1850,(R (R Z5286 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u60 Z2648 60),Z5964,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 Z395 88),Z4087,Z7239,(R u88 Z395 88)⟩,⟨Z1337,Z4931,Z1337,Z1337⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5399 u84 84) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),Z6210,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z556,(R Z4274 u84 84),(R (R Z7455 u16 16) u80 80),Z556⟩,⟨(R u96 Z1440 96),Z5058,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2298 45),Z5545,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3205,Z6496,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R (R Z6785 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4651,Z7706,(R Z931 u84 84)⟩,⟨Z1750,(R (R Z5204 u84 84) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2524 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z287,Z3835,Z7011,Z287⟩,⟨Z1146,Z4821,Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z5320 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2736,Z6008,Z2736,Z2736⟩⟩,⟨⟨Z471,Z4132,Z7307,Z471⟩,⟨Z1358,(R (R Z4958 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2172,Z5436,Z2172,Z2172⟩,⟨Z2989,(R (R Z6298 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u44 Z580 44),Z4336,(R (R Z7479 u16 16) u80 80),(R u44 Z580 44)⟩,⟨(R u93 Z1488 93),(R Z5081 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R Z5568 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3321,Z6540,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,Z6616,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4447,Z7520,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5118,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2362 109),(R Z5621 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z159,Z3649,Z6833,Z159⟩,⟨Z991,Z4742,Z7737,Z991⟩,⟨(R Z1813 u103 103),Z5237,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,(R Z5803 u120 120),Z2575,Z2575⟩⟩,⟨⟨Z328,Z3885,(R (R (R Z7081 u16 16) u64 64) u80 80),Z328⟩,⟨(R u96 (R u88 Z1235 88) 96),(R (R Z4877 u39 39) u103 103),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨Z1967,(R Z5353 u84 84),Z1967,Z1967⟩,⟨(R Z2786 u120 120),Z6078,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z504,(R Z4192 u84 84),(R (R Z7407 u16 16) u80 80),Z504⟩,⟨Z1393,Z4996,Z1393,Z1393⟩,⟨Z2233,Z5476,Z2233,Z2233⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,Z6694,(R u1 Z37 1)⟩,⟨(R Z746 u16 16),(R Z4575 u120 120),Z7583,(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5159,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u44 Z2446 44),(R (R Z5664 u39 39) u103 103),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,(R Z6862 u64 64),(R Z192 u84 84)⟩,⟨(R u93 Z1070 93),Z4766,Z7785,(R u93 Z1070 93)⟩,⟨Z1830,Z5270,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z5843 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,Z4024,(R Z7166 u64 64),Z366⟩,⟨Z1318,(R (R Z4913 u39 39) u103 103),Z1318,Z1318⟩,⟨Z2047,(R Z5383 u84 84),Z2047,Z2047⟩,⟨Z2846,Z6138,Z2846,Z2846⟩⟩,⟨⟨Z541,(R Z4238 u120 120),(R (R Z7440 u16 16) u80 80),Z541⟩,⟨Z1413,(R (R Z5034 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u44 Z2253 44),(R Z5504 u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6412,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z6761,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4624 u39 39) u103 103),Z7628,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5185,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z5693,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z264,Z3799,(R (R Z6937 u16 16) u80 80),Z264⟩,⟨(R u88 Z1124 88),Z4799,(R Z7847 u64 64),(R u88 Z1124 88)⟩,⟨Z1857,Z5292,Z1857,Z1857⟩,⟨(R (R Z2677 u84 84) u120 120),Z5974,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,Z7278,(R u1 Z408 1)⟩,⟨Z1344,(R Z4939 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2116 109),(R (R Z5408 u84 84) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2947 60),Z6224,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z560,(R Z4292 u84 84),(R (R (R Z7460 u16 16) u64 64) u80 80),Z560⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5065 u39 39) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z5552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z6510,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R (R Z6790 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z936,Z4667,Z7710,Z936⟩,⟨Z1756,Z5212,Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z5774,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3860,Z7025,Z291⟩,⟨Z1165,(R (R Z4830 u39 39) u103 103),Z1165,Z1165⟩,⟨Z1940,(R Z5325 u84 84),Z1940,Z1940⟩,⟨Z2750,Z6018,Z2750,Z2750⟩⟩,⟨⟨Z478,Z4151,Z7326,Z478⟩,⟨Z1365,(R Z4962 u120 120),Z1365,Z1365⟩,⟨(R Z2183 u108 108),Z5445,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2993 u124 124),(R (R Z6310 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z593,Z4345,(R (R Z7483 u16 16) u80 80),Z593⟩,⟨(R u93 Z1492 93),(R Z5086 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R Z5577 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3331,Z6556,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z6658,(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4492,Z7552,(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5122,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,(R (R Z5627 u39 39) u103 103),Z2382,Z2382⟩⟩,⟨⟨Z165,Z3675,Z6840,Z165⟩,⟨Z998,Z4746,Z7742,Z998⟩,⟨Z1818,Z5241,Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z340,Z3982,(R Z7094 u64 64),Z340⟩,⟨(R u29 Z1255 29),Z4884,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z5357 u84 84),Z1972,Z1972⟩,⟨(R u63 Z2792 63),Z6094,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z508,Z4203,(R (R Z7414 u16 16) u80 80),Z508⟩,⟨Z1400,Z5014,Z1400,Z1400⟩,⟨(R Z2238 u108 108),(R (R Z5482 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3054 60),Z6358,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,Z6714,(R u1 Z41 1)⟩,⟨Z767,(R (R Z4591 u39 39) u103 103),Z7588,Z767⟩,⟨(R u93 Z1591 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u108 108),Z5675,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R Z6873 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z4775,Z7806,(R u93 Z1083 93)⟩,⟨Z1834,Z5275,Z1834,Z1834⟩,⟨Z2626,Z5855,Z2626,Z2626⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4035 u120 120),(R (R Z7193 u16 16) u80 80),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R Z4917 u120 120),Z1327,Z1327⟩,⟨(R Z2053 u39 39),(R Z5388 u84 84),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6160,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z545,(R Z4253 u84 84),(R (R Z7444 u16 16) u80 80),Z545⟩,⟨Z1421,Z5040,Z1421,Z1421⟩,⟨(R u44 Z2257 44),Z5515,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6432,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3527,Z6771,Z88⟩,⟨Z894,(R (R Z4632 u39 39) u103 103),Z7689,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3816,(R (R Z6942 u16 16) u80 80),Z270⟩,⟨(R u88 Z1132 88),(R (R Z4805 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1866 u108 108),Z5298,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2682 49),Z5988,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4104,(R (R Z7294 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1349,(R Z4945 u84 84),Z1349,Z1349⟩,⟨Z2136,Z5422,Z2136,Z2136⟩,⟨(R u60 Z2959 60),Z6240,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z564,(R Z4306 u84 84),(R (R Z7465 u16 16) u80 80),Z564⟩,⟨(R u29 Z1473 29),Z5071,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5557,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6520,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z6795,(R u65 Z126 65)⟩,⟨Z957,(R Z4696 u120 120),Z7720,Z957⟩,⟨Z1761,Z5216,Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z5781,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z295,Z3873,Z7059,Z295⟩,⟨(R Z1172 u24 24),(R (R Z4841 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,(R Z5333 u84 84),Z1948,Z1948⟩,⟨Z2757,(R Z6026 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z489,(R (R Z4159 u39 39) u103 103),Z7364,Z489⟩,⟨Z1374,(R (R Z4971 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2187,(R Z5450 u120 120),Z2187,Z2187⟩,⟨Z2997,(R (R Z6320 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z612 u80 80),Z4362,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z5591,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z6564,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3425,Z6668,(R u65 Z27 65)⟩,⟨Z715,Z4553,(R Z7556 u64 64),Z715⟩,⟨(R u93 Z1536 93),Z5132,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5633,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z176,Z3707,(R Z6847 u64 64),Z176⟩,⟨Z1005,Z4753,Z7757,Z1005⟩,⟨Z1822,(R (R Z5250 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3996,Z7126,(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),Z4896,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,(R Z5373 u84 84),Z1976,Z1976⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6102,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z512,(R (R Z4222 u39 39) u103 103),(R (R Z7419 u16 16) u80 80),Z512⟩,⟨Z1404,(R (R Z5021 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5488,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 Z3061 60),Z6384,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R (R Z6733 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4596,Z7618,(R Z773 u80 80)⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z5170 u39 39) u103 103),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z5681 u39 39) u103 103),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z6880 u64 64),(R u65 Z233 65)⟩,⟨Z1114,Z4782,Z7834,Z1114⟩,⟨(R u44 Z1838 44),Z5280,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u60 Z2642 60),Z5956,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z386,Z4051,(R (R Z7198 u16 16) u80 80),Z386⟩,⟨Z1332,Z4927,Z1332,Z1332⟩,⟨Z2071,(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),Z2071,Z2071⟩,⟨(R u113 Z2921 113),Z6190,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z550,(R Z4260 u84 84),(R (R Z7449 u16 16) u80 80),Z550⟩,⟨(R u60 Z1428 60),(R Z5047 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z5527,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3195,Z6444,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,(R (R Z6780 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z908,(R (R Z4642 u39 39) u103 103),Z7699,Z908⟩,⟨Z1734,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z5759,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3827,Z6987,Z282⟩,⟨(R u88 Z1136 88),Z4811,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1870 u108 108),(R Z5308 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),Z5996,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z4123,(R (R Z7301 u16 16) u80 80),Z455⟩,⟨Z1354,Z4952,Z1354,Z1354⟩,⟨Z2156,Z5429,Z2156,Z2156⟩,⟨Z2965,Z6284,Z2965,Z2965⟩⟩,⟨⟨Z573,Z4318,(R (R Z7475 u16 16) u80 80),Z573⟩,⟨(R u93 Z1484 93),(R Z5076 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z5562 u39 39) u103 103) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R Z6532 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z6805 u64 64),(R u65 Z130 65)⟩,⟨Z979,Z4733,Z7724,Z979⟩,⟨(R Z1787 u39 39),Z5222,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3877,(R (R Z7069 u16 16) u80 80),Z300⟩,⟨(R u88 Z1178 88),Z4863,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1954,(R Z5340 u84 84),Z1954,Z1954⟩,⟨Z2777,(R (R Z6044 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z496,Z4167,Z7386,Z496⟩,⟨Z1381,Z4981,Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z5466,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6332 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4391 u39 39) u103 103),Z7495,(R (R Z617 u80 80) u108 108)⟩,⟨Z1500,Z5100,Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R (R Z5609 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,Z6584,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3378,Z6606,(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4424,Z7516,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5111 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z148,Z3642,Z6816,Z148⟩,⟨(R Z985 u84 84),Z4738,Z7733,(R Z985 u84 84)⟩,⟨Z1800,Z5230,Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z5798 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z317,Z3882,(R (R Z7078 u16 16) u80 80),Z317⟩,⟨Z1200,(R Z4872 u120 120),Z1200,Z1200⟩,⟨Z1962,(R Z5346 u84 84),Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z6068,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z501,Z4183,(R (R Z7403 u16 16) u80 80),Z501⟩,⟨Z1390,(R Z4987 u120 120),Z1390,Z1390⟩,⟨Z2230,(R (R Z5473 u39 39) u103 103),Z2230,Z2230⟩,⟨Z3041,(R (R Z6341 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R Z6688 u64 64),(R u65 Z34 65)⟩,⟨Z722,Z4565,Z7579,Z722⟩,⟨(R u29 Z1567 29),(R Z5153 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R Z5643 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z189,Z3735,(R Z6855 u64 64),Z189⟩,⟨(R u29 Z1044 29),Z4761,Z7782,(R u29 Z1044 29)⟩,⟨(R u44 Z1827 44),Z5256,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),(R (R (R Z5833 u39 39) u103 103) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,(R (R Z4019 u39 39) u103 103),Z7160,Z354⟩,⟨Z1304,Z4909,Z1304,Z1304⟩,⟨Z2044,(R (R Z5378 u84 84) u120 120),Z2044,Z2044⟩,⟨(R (R Z2839 u103 103) u127 127),Z6130,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z531,Z4234,(R (R Z7436 u16 16) u80 80),Z531⟩,⟨Z1410,(R (R Z5030 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5495 u120 120),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6400 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R Z6747 u64 64),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4614,Z7623,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5178,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2508 113),Z5688,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,Z3774,Z6911,Z261⟩,⟨Z1120,(R Z4794 u84 84),(R Z7841 u64 64),Z1120⟩,⟨Z1851,(R (R Z5287 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2651,Z5966,Z2651,Z2651⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4089 u39 39) u103 103),Z7245,(R u88 Z398 88)⟩,⟨Z1341,Z4932,Z1341,Z1341⟩,⟨(R u45 Z2084 45),(R Z5401 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z6212,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,(R Z4277 u84 84),(R (R Z7456 u16 16) u80 80),Z557⟩,⟨Z1442,Z5059,Z1442,Z1442⟩,⟨(R u45 Z2303 45),(R Z5547 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3206,Z6500,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R (R Z6787 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),Z4655,Z7707,(R Z932 u84 84)⟩,⟨Z1751,(R Z5206 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z5768,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z288,Z3841,Z7022,Z288⟩,⟨Z1148,Z4824,Z1148,Z1148⟩,⟨Z1924,(R Z5321 u84 84),Z1924,Z1924⟩,⟨Z2744,Z6012,Z2744,Z2744⟩⟩,⟨⟨Z472,Z4134,Z7309,Z472⟩,⟨Z1359,Z4959,Z1359,Z1359⟩,⟨Z2179,Z5438,Z2179,Z2179⟩,⟨Z2990,(R (R Z6300 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4337 u39 39) u103 103),(R (R Z7480 u16 16) u80 80),(R u44 Z581 44)⟩,⟨(R u93 Z1489 93),(R Z5082 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z5570,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,Z6546,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z6620,(R u65 Z20 65)⟩,⟨Z671,(R (R Z4483 u39 39) u103 103),(R Z7521 u64 64),Z671⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5119 u39 39) u103 103),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2363 109),Z5623,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z161,Z3651,Z6834,Z161⟩,⟨Z992,(R (R Z4743 u39 39) u103 103),Z7738,Z992⟩,⟨(R Z1814 u103 103),Z5238,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),Z5805,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z3886,Z7082,Z329⟩,⟨(R u96 (R u88 Z1241 88) 96),(R (R Z4878 u39 39) u103 103),(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨Z1968,(R Z5354 u84 84),Z1968,Z1968⟩,⟨Z2787,Z6080,Z2787,Z2787⟩⟩,⟨⟨Z505,Z4194,(R (R Z7409 u16 16) u80 80),Z505⟩,⟨Z1394,Z4997,Z1394,Z1394⟩,⟨Z2235,(R Z5477 u120 120),Z2235,Z2235⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z6696,(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z4582,Z7585,(R Z747 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5160,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5666,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3741,Z6869,(R Z193 u84 84)⟩,⟨(R u93 Z1076 93),Z4769,Z7788,(R u93 Z1076 93)⟩,⟨Z1831,Z5271,Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z5845,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4027,Z7167,(R (R Z374 u16 16) u24 24)⟩,⟨Z1321,Z4914,Z1321,Z1321⟩,⟨Z2048,(R Z5384 u84 84),Z2048,Z2048⟩,⟨Z2852,Z6146,Z2852,Z2852⟩⟩,⟨⟨Z542,(R Z4240 u120 120),(R (R Z7441 u16 16) u80 80),Z542⟩,⟨Z1415,Z5036,Z1415,Z1415⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5511,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6416,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3508,(R (R Z6764 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4627 u39 39) u103 103),(R Z7629 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5188 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5694 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z265,Z3810,(R (R Z6938 u16 16) u80 80),Z265⟩,⟨(R u88 Z1125 88),Z4800,(R Z7851 u64 64),(R u88 Z1125 88)⟩,⟨Z1860,Z5293,Z1860,Z1860⟩,⟨(R (R Z2678 u84 84) u124 124),Z5978,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z429,Z4096,Z7280,Z429⟩,⟨Z1345,(R Z4942 u84 84),Z1345,Z1345⟩,⟨(R u109 Z2121 109),(R Z5410 u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2949 60),Z6226,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z561,(R Z4296 u84 84),(R (R Z7462 u16 16) u80 80),Z561⟩,⟨(R u29 Z1468 29),Z5066,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5553,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6512,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R Z6791 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z941,(R Z4679 u120 120),(R Z7711 u64 64),Z941⟩,⟨Z1757,Z5213,Z1757,Z1757⟩,⟨(R u49 Z2529 49),(R Z5775 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3861,(R Z7026 u64 64),Z292⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨Z1943,(R Z5330 u84 84),Z1943,Z1943⟩,⟨Z2752,Z6020,Z2752,Z2752⟩⟩,⟨⟨Z483,Z4152,Z7344,Z483⟩,⟨Z1368,Z4964,Z1368,Z1368⟩,⟨(R Z2184 u108 108),Z5447,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2994 u124 124),(R (R Z6312 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z594,(R Z4354 u120 120),(R (R Z7484 u16 16) u80 80),Z594⟩,⟨(R u93 Z1493 93),Z5088,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5579,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,Z6558,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6660,(R u65 Z24 65)⟩,⟨(R Z695 u16 16),(R Z4498 u120 120),Z7553,(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5123 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z166,Z3677,Z6842,Z166⟩,⟨Z999,(R Z4747 u120 120),Z7745,Z999⟩,⟨Z1819,Z5242,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,Z3983,Z7101,Z343⟩,⟨(R u29 Z1261 29),(R Z4885 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,(R Z5358 u84 84),Z1973,Z1973⟩,⟨Z2794,Z6096,Z2794,Z2794⟩⟩,⟨⟨Z509,Z4207,(R (R Z7415 u16 16) u80 80),Z509⟩,⟨Z1401,Z5015,Z1401,Z1401⟩,⟨(R Z2239 u108 108),(R (R Z5483 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6362,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R Z6716 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z768,(R (R Z4592 u39 39) u103 103),Z7599,Z768⟩,⟨(R u93 Z1593 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z5676 u120 120),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z6874,(R u65 Z226 65)⟩,⟨Z1091,(R (R Z4776 u39 39) u103 103),(R Z7807 u64 64),Z1091⟩,⟨(R u44 Z1835 44),(R (R Z5277 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,(R Z5858 u120 120),Z2628,Z2628⟩⟩,⟨⟨Z380,(R Z4036 u120 120),(R (R Z7194 u16 16) u80 80),Z380⟩,⟨Z1328,(R Z4921 u84 84),Z1328,Z1328⟩,⟨(R Z2055 u39 39),(R (R (R Z5390 u39 39) u84 84) u103 103),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6166 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z546,(R Z4254 u84 84),(R (R Z7445 u16 16) u80 80),Z546⟩,⟨(R u60 Z1422 60),Z5042,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5516,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6434,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,Z6773,(R u1 Z89 1)⟩,⟨Z896,(R (R (R Z4634 u39 39) u103 103) u120 120),Z7691,Z896⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5196 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z5754,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z275,Z3821,(R (R Z6944 u16 16) u80 80),Z275⟩,⟨(R u88 Z1133 88),Z4806,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1867,(R Z5299 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z5990,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4107 u120 120),(R (R Z7296 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1350,(R Z4946 u84 84),Z1350,Z1350⟩,⟨(R u44 Z2150 44),(R (R Z5423 u39 39) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z2961 60),Z6260,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z565,(R Z4308 u84 84),(R (R Z7466 u16 16) u80 80),Z565⟩,⟨(R u29 Z1474 29),(R Z5073 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6524,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z6800,(R u65 Z127 65)⟩,⟨Z959,(R Z4714 u120 120),Z7721,Z959⟩,⟨Z1762,Z5217,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R Z5784 u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z3874,Z7062,Z296⟩,⟨(R Z1173 u24 24),Z4859,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1949,(R Z5334 u84 84),Z1949,Z1949⟩,⟨Z2768,Z6030,Z2768,Z2768⟩⟩,⟨⟨Z491,(R (R Z4160 u39 39) u103 103),Z7371,Z491⟩,⟨Z1375,Z4972,Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z5452,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2998 u124 124),(R (R Z6326 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4364,(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5096,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z5592,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3341,Z6572,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3427,(R Z6670 u64 64),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4555,Z7558,(R Z718 u80 80)⟩,⟨Z1553,Z5133,Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R Z5634 u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z178,Z3719,Z6848,Z178⟩,⟨Z1009,Z4754,(R Z7758 u64 64),Z1009⟩,⟨(R u44 Z1823 44),Z5251,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4011,Z7143,(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),(R Z4899 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,(R (R (R Z5374 u39 39) u84 84) u103 103),Z2030,Z2030⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6110 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z518,(R (R Z4223 u39 39) u103 103),(R (R Z7421 u16 16) u80 80),Z518⟩,⟨Z1406,Z5023,Z1406,Z1406⟩,⟨(R u44 Z2246 44),Z5489,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6386,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,Z6734,(R u65 Z62 65)⟩,⟨(R Z774 u80 80),Z4599,Z7619,(R Z774 u80 80)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5172,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z5682 u39 39) u103 103),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z6883 u64 64),(R u65 Z239 65)⟩,⟨(R Z1116 u24 24),(R Z4784 u84 84),(R Z7836 u64 64),(R Z1116 u24 24)⟩,⟨Z1845,(R Z5281 u120 120),Z1845,Z1845⟩,⟨(R u60 Z2645 60),Z5958,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u88 Z389 88),Z4055,(R (R Z7199 u16 16) u80 80),(R u88 Z389 88)⟩,⟨Z1333,Z4928,Z1333,Z1333⟩,⟨Z2074,(R (R (R Z5395 u39 39) u84 84) u103 103),Z2074,Z2074⟩,⟨(R u113 Z2927 113),Z6192,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,(R Z4265 u84 84),(R (R Z7451 u16 16) u80 80),Z551⟩,⟨(R u60 Z1429 60),Z5049,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z5542,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3197,(R Z6446 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R (R Z6782 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z926,(R (R Z4643 u39 39) u103 103),Z7700,Z926⟩,⟨Z1735,(R Z5201 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2521 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3829,Z6989,Z283⟩,⟨(R u88 Z1137 88),Z4816,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1871,(R Z5317 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z5998,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z4124,(R (R Z7303 u16 16) u80 80),Z459⟩,⟨Z1355,Z4953,Z1355,Z1355⟩,⟨Z2161,Z5433,Z2161,Z2161⟩,⟨Z2978,Z6286,Z2978,Z2978⟩⟩,⟨⟨(R u44 Z574 44),Z4322,(R (R Z7476 u16 16) u80 80),(R u44 Z574 44)⟩,⟨(R u93 Z1485 93),(R Z5078 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R (R Z5564 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3318,Z6534,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z6807,Z139⟩,⟨Z980,Z4734,(R Z7726 u64 64),Z980⟩,⟨(R Z1788 u39 39),Z5225,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z302,Z3878,(R (R Z7071 u16 16) u80 80),Z302⟩,⟨(R u88 Z1179 88),Z4866,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1956,(R Z5342 u84 84),Z1956,Z1956⟩,⟨Z2778,Z6052,Z2778,Z2778⟩⟩,⟨⟨Z497,(R Z4174 u120 120),(R Z7394 u64 64),Z497⟩,⟨Z1382,Z4982,Z1382,Z1382⟩,⟨(R u44 Z2198 44),Z5467,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6334 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z618,(R (R Z4392 u39 39) u103 103),Z7496,Z618⟩,⟨(R u29 Z1505 29),(R (R Z5107 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z5610,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,Z6586,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3385,Z6608,(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4439 u39 39) u103 103),Z7517,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z5113,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z5618,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z157,Z3644,(R Z6817 u64 64),Z157⟩,⟨(R Z986 u84 84),Z4739,Z7735,(R Z986 u84 84)⟩,⟨Z1801,(R Z5231 u120 120),Z1801,Z1801⟩,⟨(R u113 Z2558 113),Z5800,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3883,(R (R Z7079 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z4874,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z1963,(R Z5347 u84 84),Z1963,Z1963⟩,⟨(R Z2784 u120 120),Z6070,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z502,Z4184,(R (R Z7405 u16 16) u80 80),Z502⟩,⟨Z1391,Z4993,Z1391,Z1391⟩,⟨Z2231,Z5474,Z2231,Z2231⟩,⟨Z3045,(R (R Z6342 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3455,Z6690,Z35⟩,⟨Z724,Z4567,Z7580,Z724⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5157 u39 39) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5645,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,Z6857,(R Z190 u84 84)⟩,⟨(R u29 Z1050 29),Z4763,Z7783,(R u29 Z1050 29)⟩,⟨Z1828,Z5268,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z5839 u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,(R (R Z4020 u39 39) u103 103),Z7161,Z357⟩,⟨Z1307,Z4911,Z1307,Z1307⟩,⟨Z2045,(R Z5380 u84 84),Z2045,Z2045⟩,⟨Z2841,Z6132,Z2841,Z2841⟩⟩,⟨⟨Z536,Z4236,(R (R Z7438 u16 16) u80 80),Z536⟩,⟨Z1411,(R (R Z5031 u39 39) u103 103),Z1411,Z1411⟩,⟨(R u44 Z2251 44),(R Z5499 u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6406,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,(R (R Z6749 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4615,Z7624,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5179 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5689 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3793,(R (R Z6933 u16 16) u80 80),Z262⟩,⟨(R Z1121 u24 24),(R (R Z4795 u84 84) u120 120),(R Z7842 u64 64),(R Z1121 u24 24)⟩,⟨Z1854,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1854,Z1854⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z5970 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4091 u39 39) u103 103),Z7246,(R Z401 u80 80)⟩,⟨Z1342,(R Z4933 u120 120),Z1342,Z1342⟩,⟨(R u109 Z2110 109),(R Z5403 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z6216,Z2942,Z2942⟩⟩,⟨⟨Z558,(R Z4280 u84 84),(R (R Z7457 u16 16) u80 80),Z558⟩,⟨(R u96 Z1445 96),Z5060,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2305 45),Z5549,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3207,Z6502,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R (R Z6788 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),(R Z4659 u120 120),Z7708,(R Z933 u84 84)⟩,⟨Z1753,Z5208,Z1753,Z1753⟩,⟨(R u49 Z2526 49),(R Z5770 u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,Z3854,Z7023,Z289⟩,⟨Z1161,Z4828,Z1161,Z1161⟩,⟨Z1936,(R Z5322 u84 84),Z1936,Z1936⟩,⟨Z2748,Z6014,Z2748,Z2748⟩⟩,⟨⟨Z475,Z4135,Z7314,Z475⟩,⟨Z1360,Z4960,Z1360,Z1360⟩,⟨Z2180,(R Z5439 u120 120),Z2180,Z2180⟩,⟨Z2991,(R (R Z6306 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4338 u39 39) u103 103),(R (R Z7481 u16 16) u80 80),(R u44 Z585 44)⟩,⟨(R u93 Z1490 93),(R Z5083 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z5572,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z6548,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z6624,(R u65 Z21 65)⟩,⟨(R Z692 u16 16),Z4487,Z7522,(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5120,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2364 109),(R (R Z5625 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z163,Z3671,(R Z6838 u64 64),Z163⟩,⟨Z993,Z4744,Z7739,Z993⟩,⟨Z1815,(R (R Z5239 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z5807 u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z3975,Z7084,Z331⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R (R Z4879 u39 39) u103 103) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z1969,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1969,Z1969⟩,⟨(R u63 Z2789 63),Z6084,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z506,Z4198,(R (R (R Z7410 u16 16) u64 64) u80 80),Z506⟩,⟨Z1395,(R Z4998 u120 120),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z5479,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6350,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z6704,(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4583,Z7586,(R Z748 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5161 u120 120),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2469,(R (R Z5672 u39 39) u103 103),Z2469,Z2469⟩⟩,⟨⟨Z194,Z3756,Z6870,Z194⟩,⟨(R u93 Z1077 93),Z4770,Z7803,(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),Z5272,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R Z5848 u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4030,(R (R Z7173 u16 16) u80 80),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,Z4915,Z1322,Z1322⟩,⟨Z2049,(R Z5385 u84 84),Z2049,Z2049⟩,⟨(R (R Z2862 u24 24) u64 64),Z6148,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z543,Z4247,(R (R Z7442 u16 16) u80 80),Z543⟩,⟨Z1416,Z5037,Z1416,Z1416⟩,⟨(R u44 Z2255 44),(R (R Z5513 u39 39) u103 103),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3158,Z6426,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3509,Z6765,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4628 u39 39) u103 103),(R Z7632 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5193 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5698 u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3811,(R (R Z6940 u16 16) u80 80),Z267⟩,⟨Z1127,Z4803,Z1127,Z1127⟩,⟨Z1863,(R Z5294 u120 120),Z1863,Z1863⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z5980,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4099,Z7281,(R u65 Z434 65)⟩,⟨Z1347,(R Z4943 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R Z5413 u84 84) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2950 60),(R (R Z6234 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z562,(R (R Z4298 u84 84) u120 120),(R (R Z7463 u16 16) u80 80),Z562⟩,⟨(R u29 Z1470 29),Z5068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z5554,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6516,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z944,Z4687,Z7718,Z944⟩,⟨Z1759,(R (R Z5214 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2530 49),Z5777,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3866,(R (R Z7053 u16 16) u80 80),Z293⟩,⟨(R Z1169 u24 24),Z4833,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1945,(R Z5331 u84 84),Z1945,Z1945⟩,⟨Z2754,Z6022,Z2754,Z2754⟩⟩,⟨⟨Z486,Z4155,Z7345,Z486⟩,⟨Z1369,Z4966,Z1369,Z1369⟩,⟨(R Z2185 u108 108),Z5448,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2995 u124 124),(R (R Z6314 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z599,(R Z4355 u120 120),(R (R (R Z7485 u16 16) u64 64) u80 80),Z599⟩,⟨(R u93 Z1494 93),Z5092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z5582 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3335,Z6560,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,Z6664,(R u65 Z25 65)⟩,⟨Z696,(R Z4500 u120 120),Z7554,Z696⟩,⟨(R u93 Z1534 93),Z5125,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5630 u39 39) u103 103),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z167,Z3689,Z6843,Z167⟩,⟨Z1003,Z4751,(R Z7747 u64 64),Z1003⟩,⟨(R u44 Z1820 44),(R Z5243 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2588 49),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z347,Z3984,Z7122,Z347⟩,⟨(R u29 Z1266 29),Z4887,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,(R (R Z5359 u84 84) u120 120),Z1974,Z1974⟩,⟨(R u63 Z2796 63),(R Z6098 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z510,Z4215,(R (R Z7417 u16 16) u80 80),Z510⟩,⟨Z1402,(R Z5017 u120 120),Z1402,Z1402⟩,⟨(R Z2240 u108 108),(R (R (R Z5484 u39 39) u103 103) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3056 60),Z6368,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z6725,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),Z4593,Z7606,(R Z771 u80 80)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R Z5167 u39 39) u103 103),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5678,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z6875,(R u65 Z227 65)⟩,⟨Z1095,Z4777,(R Z7816 u64 64),Z1095⟩,⟨(R u44 Z1836 44),Z5278,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2633 60),(R Z5864 u120 120),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u88 Z382 88),Z4043,(R (R Z7196 u16 16) u80 80),(R u88 Z382 88)⟩,⟨Z1329,Z4922,Z1329,Z1329⟩,⟨Z2067,(R (R (R Z5391 u39 39) u84 84) u103 103),Z2067,Z2067⟩,⟨(R u49 Z2895 49),(R (R Z6176 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z547,(R Z4256 u84 84),(R (R Z7447 u16 16) u80 80),Z547⟩,⟨(R u60 Z1423 60),(R Z5043 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z5524 u39 39) u103 103),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6436,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,Z6774,(R u1 Z90 1)⟩,⟨Z906,(R (R (R Z4635 u39 39) u103 103) u120 120),Z7695,Z906⟩,⟨Z1712,(R Z5198 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z5755,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3823,(R (R (R Z6945 u16 16) u64 64) u80 80),Z277⟩,⟨(R u88 Z1134 88),Z4808,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1868 u108 108),(R Z5303 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),Z5992,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4115,(R (R Z7298 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1352,(R Z4947 u84 84),Z1352,Z1352⟩,⟨(R u44 Z2151 44),Z5424,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 Z2962 60),Z6270,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,Z4313,(R (R (R Z7467 u16 16) u64 64) u80 80),Z567⟩,⟨(R u29 Z1477 29),(R Z5074 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u96 Z3306 96),Z6528,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z6801,(R u65 Z128 65)⟩,⟨Z960,(R Z4715 u120 120),(R Z7722 u64 64),Z960⟩,⟨Z1763,(R Z5218 u120 120),Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z297,Z3875,Z7066,Z297⟩,⟨(R u88 Z1175 88),(R (R Z4860 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1951,(R Z5335 u84 84),Z1951,Z1951⟩,⟨Z2769,Z6036,Z2769,Z2769⟩⟩,⟨⟨Z492,Z4164,(R Z7376 u64 64),Z492⟩,⟨Z1376,Z4973,Z1376,Z1376⟩,⟨Z2189,Z5464,Z2189,Z2189⟩,⟨Z2999,(R (R Z6328 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4374,Z7490,(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z5097,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z5593,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,Z6578,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R Z6672 u64 64),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),(R (R Z4559 u39 39) u103 103),(R Z7560 u64 64),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),Z5148,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5636,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z182,Z3726,Z6850,Z182⟩,⟨(R Z1011 u24 24),Z4755,Z7770,(R Z1011 u24 24)⟩,⟨Z1824,Z5252,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4015,(R Z7151 u64 64),(R Z351 u103 103)⟩,⟨(R u93 Z1287 93),Z4904,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R Z5375 u84 84),Z2041,Z2041⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6112 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z519,(R (R Z4224 u39 39) u103 103),(R (R (R Z7422 u16 16) u64 64) u80 80),Z519⟩,⟨Z1407,Z5024,Z1407,Z1407⟩,⟨(R u44 Z2247 44),(R Z5490 u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6388,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,Z6735,(R u65 Z63 65)⟩,⟨Z776,Z4603,Z7620,Z776⟩,⟨(R u96 Z1645 96),Z5173,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2505 49),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3767,(R (R Z6886 u16 16) u80 80),Z244⟩,⟨(R Z1117 u24 24),(R Z4789 u84 84),Z7838,(R Z1117 u24 24)⟩,⟨Z1847,Z5283,Z1847,Z1847⟩,⟨(R u60 Z2646 60),Z5960,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u88 Z391 88),Z4065,(R (R Z7200 u16 16) u80 80),(R u88 Z391 88)⟩,⟨Z1335,(R (R Z4929 u39 39) u103 103),Z1335,Z1335⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5397 u84 84),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6200,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z554,(R Z4266 u84 84),(R (R (R Z7452 u16 16) u64 64) u80 80),Z554⟩,⟨(R u60 Z1433 60),(R Z5052 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u44 Z2264 44),(R (R Z5543 u39 39) u103 103),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3199,(R Z6448 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R (R Z6783 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z927,(R (R Z4644 u39 39) u103 103),Z7701,Z927⟩,⟨Z1736,(R Z5202 u84 84),Z1736,Z1736⟩,⟨Z2522,(R (R Z5763 u39 39) u103 103),Z2522,Z2522⟩⟩,⟨⟨Z284,Z3830,Z6990,Z284⟩,⟨Z1140,(R (R Z4818 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R Z5318 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6000,Z2731,Z2731⟩⟩,⟨⟨Z465,(R Z4126 u84 84),(R (R Z7305 u16 16) u80 80),Z465⟩,⟨Z1356,Z4956,Z1356,Z1356⟩,⟨Z2170,Z5434,Z2170,Z2170⟩,⟨Z2979,(R (R Z6294 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u44 Z575 44),Z4324,(R (R Z7477 u16 16) u80 80),(R u44 Z575 44)⟩,⟨(R u93 Z1486 93),(R Z5079 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z5566,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,Z6536,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z6810,Z141⟩,⟨Z982,(R Z4735 u84 84),Z7728,Z982⟩,⟨Z1789,(R (R Z5227 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R (R Z5794 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z305,Z3879,(R (R Z7073 u16 16) u80 80),Z305⟩,⟨(R u88 Z1180 88),(R (R Z4868 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1957,(R Z5343 u84 84),Z1957,Z1957⟩,⟨Z2780,Z6058,Z2780,Z2780⟩⟩,⟨⟨Z498,(R Z4175 u120 120),(R Z7397 u64 64),Z498⟩,⟨Z1383,(R (R Z4983 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u44 Z2199 44),Z5468,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 Z3009 60),(R (R Z6336 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,Z7498,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5108,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z5611,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3372,Z6588,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36855 ok36855)
