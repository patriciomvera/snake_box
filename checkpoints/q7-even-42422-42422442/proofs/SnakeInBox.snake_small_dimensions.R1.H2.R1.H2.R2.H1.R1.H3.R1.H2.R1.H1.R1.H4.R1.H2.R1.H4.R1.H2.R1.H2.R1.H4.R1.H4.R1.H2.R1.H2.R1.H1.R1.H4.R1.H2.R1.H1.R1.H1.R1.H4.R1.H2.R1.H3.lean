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
private def s40026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8560027923010472411158) (lf 57349)) (node (lf 8412526040113556504708) (lf 7084252369413516525592) (lf 8707908146763358076998) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1130494775062216712) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 135253890130038) (lf 7449944167) (lf 7449944167))) (node (node (lf 13355901063) (lf 3252619) (lf 1044931877552914464) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 123155772080156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15906513093) (lf 85221681070094) (lf 15906513093) (lf 15906513093)) (node (lf 131407344877742) (lf 140746615422984) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465171) (lf 1134996726765027356) (lf 1044925280483213348) (lf 29139004465171)) (node (lf 64325255864357) (lf 116560447045686) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951382) (lf 107756703186971) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896681) (lf 1153011673955860492) (lf 16577896681) (lf 16577896681))) (node (node (lf 1677910025) (lf 1144021519413788718) (lf 9002902917461288992816) (lf 1677910025)) (node (lf 1466523) (lf 8265096203806836424750) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 882802294390292528) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 1071971070053826574) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1107967979624529942) (lf 1597575)) (node (lf 11208532105) (lf 139648178307096) (lf 1108015264664830060) (lf 11208532105)) (node (lf 6912794631) (lf 1130534357481406472) (lf 6912794631) (lf 6912794631)) (node (lf 16040911015) (lf 1108015261108060268) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3408255) (lf 114362363183136) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 9297978754052024352796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1504262754990112838) (lf 1130485979774369812) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16443662547) (lf 1153018270757289992) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 13087801408) (lf 140751448342564) (lf 86321931657349)) (node (lf 1098977826827436180) (lf 123159530176596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549285556453179416) (lf 134150821412896) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2056427) (lf 1153030365653811212) (lf 2056427) (lf 2056427))) (node (node (lf 10268885128) (lf 900827140072210486) (lf 114362363183160) (lf 10268885128)) (node (lf 8389107741) (lf 9298059832039456702516) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942032) (lf 1107982275759226928) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408145) (lf 1044916484389994516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3293529) (lf 8707908120375079010326) (lf 4630683653)) (node (lf 3154485291) (lf 7084360455804573614104) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 747682759690207244) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 864780748853870616) (lf 130855843250208) (lf 11611119757)) (node (lf 35737416622125) (lf 9298167905236374257692) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704818709) (lf 1130534358286712852) (lf 5704818709) (lf 5704818709)) (node (lf 16980549845) (lf 1062963870396416008) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 16913031292) (lf 8707745999584586399782) (lf 1237015)) (node (lf 105015642742935) (lf 7896017206044386557996) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 138002669273124) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902398014) (lf 792711602964267022) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 990895282651873420) (lf 1135014321366990912) (lf 140753058463800) (lf 990895282651873420)) (node (lf 8523341879) (lf 9371909859828724056118) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 17181925432) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 1044916484390191124) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 140748494503968) (lf 2617319431)) (node (lf 59926672416781) (lf 9371846792941266337816) (lf 59926672416781) (lf 59926672416781)) (node (lf 936859236700815496) (lf 1098963530625744908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484325) (lf 675614714654539784) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288604687) (lf 13087506460) (lf 140753998102560) (lf 3288604687)) (node (lf 3691421747) (lf 109962840309806) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1062934734277804054) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 1153003977374351372) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145159) (lf 963864889196724268) (lf 114361020907568) (lf 118209782145159)) (node (lf 516157) (lf 9371909854331165917228) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 891803996086911014) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002337) (lf 8781442890692871716878) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 140751448604740) (lf 1368227)) (node (lf 11806208974138999439392) (lf 9298122900026426048596) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7315693605) (lf 1044943975603830854) (lf 7315693605) (lf 7315693605)) (node (lf 3440941) (lf 1153051256911921172) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 7231871356900223533078) (lf 286727)) (node (lf 10847144907794593103878) (lf 9297861658262689251352) (lf 1153049061244076102) (lf 10847144907794593103878)) (node (lf 11953868501719538221060) (lf 137997836550152) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986864231) (lf 1062977065811017832) (lf 7986864231) (lf 7986864231))) (node (node (lf 4899020807) (lf 3449251) (lf 1107982273275625504) (lf 4899020807)) (node (lf 8707709974640019669132) (lf 7379472334386467536924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513037) (lf 891797947900542990) (lf 15906513037) (lf 15906513037)) (node (lf 7449976937) (lf 8707601867903835865096) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465157) (lf 11544059948) (lf 8560172045895129923620) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 139650191573046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 108862053597216) (lf 6510272597) (lf 6510272597)) (node (lf 140753999134952) (lf 936845488911941644) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31337759285257) (lf 900818886352863267) (lf 1062963873080770608) (lf 31337759285257)) (node (lf 2056347) (lf 9371954891426951331886) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 114361021718576) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 1153049057485979662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3293511) (lf 8707745990788493377558) (lf 1335443)) (node (lf 15637733513) (lf 7379472332187444281368) (lf 9003074085033454960744) (lf 15637733513)) (node (lf 127008023044231) (lf 1130538755527983112) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 1130537662861443182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 116561319460899) (lf 1098986069003108384) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 7896071240443822080028) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206729) (lf 792714901499109396) (lf 15101206729) (lf 15101206729)) (node (lf 68727329415253) (lf 7305793433487435923464) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108257235077) (lf 14228414548) (lf 1153051257985663012) (lf 117108257235077)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (node (lf 761939) (lf 17180131355) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 8781695091172493295628) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269907) (lf 1135007172595253302) (lf 1107993268392067128) (lf 1269907)) (node (lf 16980123837) (lf 8265105214304626065460) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 140754334122032) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 140747420729364) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 9076897045045469675542) (lf 11074084997)) (node (lf 11611234443) (lf 9371756720948718764056) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 85221546852364) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 8559928836122088685576) (lf 16040943787) (lf 16040943787))) (node (node (lf 385039) (lf 900827138058944536) (lf 1071984262045827104) (lf 385039)) (node (lf 4362477615) (lf 98967589650476) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 140754333892628) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443416757) (lf 8781713103371979554824) (lf 16443416757) (lf 16443416757))) (node (node (lf 47832446984199) (lf 783720904101576748) (lf 8560181054193896308774) (lf 47832446984199)) (node (lf 1107989974220161174) (lf 8264961094718503436332) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 1130533259848810532) (lf 2056415) (lf 2056415)) (node (lf 141304358953183) (lf 114358739009550) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 53328528777241) (lf 954873085252239432) (lf 140753461166136) (lf 53328528777241)) (node (lf 17114341567) (lf 9371846814931498893376) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 1044942876092203076) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 9076680871163843870740) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 891803990382395424) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 9298122867041077215256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249731208) (lf 140754333827084) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598572) (lf 1153003977105915912) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288604681) (lf 810737553593761820) (lf 8560036937906308562980) (lf 3288604681)) (node (lf 16308936883) (lf 138550143057966) (lf 16308936883) (lf 16308936883)) (node (lf 7986667543) (lf 1130538756467507222) (lf 7986667543) (lf 7986667543)) (node (lf 16577880247) (lf 76969572302860) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 1135001675037114412) (lf 140749299974192) (lf 7896026202252887867526)) (node (lf 516123) (lf 8264952088618760306734) (lf 516123) (lf 516123)) (node (lf 1843421) (lf 1130531060959739942) (lf 1843421) (lf 1843421)) (node (lf 141304358772929) (lf 1071934784022183950) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10773132750418740527108) (lf 1135024766928781398) (lf 9003074065242245660740) (lf 10773132750418740527108)) (node (lf 1153027620231151792) (lf 138004682096667) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 1071965573368102982) (lf 15906709733) (lf 15906709733)) (node (lf 3408175) (lf 792716001010778134) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 7305703369191469744150) (lf 1106053)) (node (lf 15503581351) (lf 98966247473176) (lf 1153051260267364422) (lf 15503581351)) (node (lf 14295834821) (lf 1130512367248523272) (lf 14295834821) (lf 14295834821)) (node (lf 7986798631) (lf 1130538761970434152) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370119) (lf 3391869) (lf 13959102496) (lf 110511187370119)) (node (lf 26941189316623) (lf 8264925057125391384604) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298791108) (lf 1130531059349127182) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 202317522370664) (lf 8707610875103090622472) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 83418980840614172431630340) (lf 13087653934) (lf 8707755005684329529380) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 123158187999296) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272537) (lf 127550328406043) (lf 6510272537) (lf 6510272537)) (node (lf 17181868264) (lf 891789696731381772) (lf 17181868264) (lf 17181868264))) (node (node (lf 2214797321) (lf 954870335466537012) (lf 8781713125362212110384) (lf 2214797321)) (node (lf 4362575917) (lf 7379562419573154644020) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1062946276330831899) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1153052356020912142) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3457359) (lf 8560181045397803286550) (lf 872488965)) (node (lf 15637815433) (lf 9371720692151699734552) (lf 9076870070726705397868) (lf 15637815433)) (node (lf 8486466154191170060422) (lf 140754333794312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760200) (lf 140753864188020) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3020005381) (lf 10201096216) (lf 1044943972181000224) (lf 3020005381)) (node (lf 131403384938639) (lf 7822320292945868685340) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1130511268542185492) (lf 14430150867) (lf 14430150867)) (node (lf 13724936101522781667380) (lf 9002893888271801679880) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117110136348821) (lf 14362001475) (lf 8707655927592038826022) (lf 117110136348821)) (node (lf 65424767508519) (lf 139654889193596) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 1130494776941264932) (lf 778315) (lf 778315)) (node (lf 9445872513900345131228) (lf 1153052355886694412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85835946946058649289785356) (lf 954868685058244672) (lf 1062958370958917688) (lf 85835946946058649289785356)) (node (lf 12684992669) (lf 7822284278442500816950) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 16846028856) (lf 843843) (lf 843843)) (node (lf 3277079) (lf 1153011674492731412) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 882795691481792544) (lf 13221601413)) (node (lf 15771984011) (lf 9371765728147973521432) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 1130512367516958732) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 1152999579059339272) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11678113930) (lf 963853888912908312) (lf 1071986461069115424) (lf 11678113930)) (node (lf 401453) (lf 116559775957036) (lf 401453) (lf 401453)) (node (lf 121510330671253) (lf 792718756635082774) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 1153052355618258952) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84023517546404981246148614) (lf 819749701120606252) (lf 1071971071664439334) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 7896071249239915102252) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1130538757407031332) (lf 1728667) (lf 1728667)) (node (lf 140204310388959) (lf 1098956382188863502) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4362346521) (lf 1135017070347386952) (lf 8707755023276515573828) (lf 4362346521)) (node (lf 1144019871287656622) (lf 9371900858127027437632) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8929278100447367282850) (lf 1071964473856475204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8707754996888236507156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1071947978161569824) (lf 9597689991)) (node (lf 130303739125901) (lf 94568469331996) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 85221680873486) (lf 15772246155) (lf 15772246155)) (node (lf 1040495) (lf 882780298318970888) (lf 1040495) (lf 1040495))) (node (node (lf 1204243) (lf 878307490923020316) (lf 7305703376888051138596) (lf 1204243)) (node (lf 8929043885775664726162) (lf 109963242962996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 137999715434528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1044912086343483404) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 819750800632234030) (lf 8781532981377116962864) (lf 18143619768341)) (node (lf 1548459) (lf 8264961095818015064110) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1130534359494672422) (lf 16980353237) (lf 16980353237)) (node (lf 17248821441) (lf 8560172033800502018062) (lf 17248821441) (lf 17248821441))) (node (node (lf 12148121765) (lf 1144037461594194016) (lf 1153052359644790852) (lf 12148121765)) (node (lf 140750441906352) (lf 1130481580922486792) (lf 140750441906352) (lf 140750441906352)) (node (lf 16443613413) (lf 140750776918086) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 1044917583901622294) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 882787994900561942) (lf 1597573)) (node (lf 100617059360903) (lf 116558433779736) (lf 1153056757825585222) (lf 100617059360903)) (node (lf 14295801989) (lf 1130531058946473992) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 1130534364192292972) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490004101) (lf 3506557) (lf 134148203675680) (lf 13490004101)) (node (lf 61026049777679) (lf 9297969746852769595420) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970471896088716) (lf 1130534357884059662) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 202317388120112) (lf 8560081958509419560968) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 117108257235091) (lf 12214362166) (lf 1062963872275464228) (lf 117108257235091)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704851481) (lf 129749620097051) (lf 5704851481) (lf 5704851481)) (node (lf 1007731) (lf 8707745985290935238668) (lf 1007731) (lf 1007731))) (node (node (lf 84122774184073) (lf 1135014320561684532) (lf 1153052358302613552) (lf 84122774184073)) (node (lf 4094074909) (lf 9298023803242437673012) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 1130534360165761072) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 792714901499150356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3473751) (lf 1153030366324899862) (lf 1409392645)) (node (lf 127554490237064) (lf 7822203197156533583896) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259987013) (lf 85221546655756) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 7305541231908302716936) (lf 15638241481) (lf 15638241481))) (node (node (lf 10537246859) (lf 783715955561054232) (lf 1107994367903711264) (lf 10537246859)) (node (lf 8781505959783715651726) (lf 8265096193911231774748) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1130531059751780372) (lf 14430134419) (lf 14430134419)) (node (lf 16443662549) (lf 8707754990291166740488) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230220957885309074) (lf 15033172035) (lf 140748628885542) (lf 7822230220957885309074)) (node (lf 93696104730989123407855654) (lf 8264925065921484406828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 1130511269615927332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 675618011578810382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 127557308317752) (lf 103914386137229)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 130852286480440) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 7305703368091958116372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 1062939679260966944) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 1062934733606715404) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845590572) (lf 8707529810309797806088) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2214715405) (lf 1143997876692082712) (lf 1108016358136594464) (lf 2214715405)) (node (lf 12953460911) (lf 139649520484396) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364884) (lf 1130512368188047382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 936826797213990924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834823) (lf 900814494413422636) (lf 9076861025044543668262) (lf 100615582834823)) (node (lf 1405158271937331252) (lf 9371846803936382615596) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 792724804284579878) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 1153011674090078222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 963886874261880899) (lf 1153030369411907652) (lf 303139)) (node (lf 11806208975238779568176) (lf 9371954901322555981888) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 140750642700356) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 140751448211476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 96760781733920) (lf 10134610055)) (node (lf 103915728511117) (lf 105563585773596) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906463941) (lf 747682759824424974) (lf 15906463941) (lf 15906463941)) (node (lf 140203773485231) (lf 1062924286098145288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 954870333855924252) (lf 8781442902787499622436) (lf 14161191059)) (node (lf 64325255864371) (lf 138550545711156) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804653068439) (lf 138000520839200) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310323383) (lf 1107962482066194444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 18143619768329) (lf 954858789453594670) (lf 936857585955946544) (lf 18143619768329)) (node (lf 1564843) (lf 7822320302841473335342) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 140748629696550) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 8781541969884674048014) (lf 3195139) (lf 3195139))) (node (node (lf 15369412773) (lf 85772107743256) (lf 1071971073811923014) (lf 15369412773)) (node (lf 614467) (lf 85221278220296) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 138004548681836) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 6493992586751244533782) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3440955) (lf 9076536757075279380502) (lf 155653)) (node (lf 1368103) (lf 7379400274593406222360) (lf 8781695123058330501190) (lf 1368103)) (node (lf 1728707) (lf 792718755695558664) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 138005219770486) (lf 7986815079) (lf 7986815079))) (node (node (lf 13356032135) (lf 3277175) (lf 1062946276330831904) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 138548935098396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027366541) (lf 137998239203342) (lf 14027366541) (lf 14027366541)) (node (lf 139654017663150) (lf 6493992579054663139336) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004497941) (lf 1135014318951071772) (lf 140748494667812) (lf 29139004497941)) (node (lf 64325255864341) (lf 117659958689846) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108003719927611542) (lf 107762541953056) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001705) (lf 8560036924712169029644) (lf 17249001705) (lf 17249001705))) (node (node (lf 3825410071) (lf 819754099167117364) (lf 9076689893756261417008) (lf 3825410071)) (node (lf 2056371) (lf 9298113871936450363438) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 1130511270421233712) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 1107999867072856078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3162439) (lf 140747555143702) (lf 1204363)) (node (lf 15637733541) (lf 6641602569237720039448) (lf 140753327751276) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 1098963530357309448) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1108015258960576620) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3441023) (lf 1044942872669356064) (lf 9597722763)) (node (lf 97318524510375) (lf 9371765730346996776988) (lf 97318524510375) (lf 97318524510375)) (node (lf 1504262753647902734) (lf 137998641659924) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577880275) (lf 114358336552968) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339658901) (lf 13423108168) (lf 8781695104366632828964) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 138552693194836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145536024) (lf 138005084799008) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2072701) (lf 1062963870664851468) (lf 2072701) (lf 2072701))) (node (node (lf 10268868744) (lf 954863187500105782) (lf 1044942872669356088) (lf 10268868744)) (node (lf 12953559221) (lf 9371846808334429126708) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668560) (lf 1130538758212337712) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457297) (lf 1062930883167911956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 9076843001849941131286) (lf 4630814725)) (node (lf 7181017131) (lf 7379508360984463310872) (lf 7181017131) (lf 7181017131)) (node (lf 7047028805) (lf 1130494775330652172) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 639585916024897544) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 864774695835664408) (lf 135253889826848) (lf 774704907278172292)) (node (lf 3288719405) (lf 9371954881531346681884) (lf 3288719405) (lf 3288719405)) (node (lf 7852433429) (lf 1098963531162615828) (lf 7852433429) (lf 7852433429)) (node (lf 16980549813) (lf 140751448113160) (lf 16980549813) (lf 16980549813))) (node (node (lf 47830433718291) (lf 17046986878) (lf 9076680881059448520742) (lf 47830433718291)) (node (lf 135801968320663) (lf 8264952087519248678956) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 78069083930638) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8117414155484147122316) (lf 1144019869408149568) (lf 1071986461069115448) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 9371954895824997842998) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 891820488761327684) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 140747420925972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 792724797103849504) (lf 4764803079)) (node (lf 59926403915789) (lf 9298113859841822457880) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1130537656284774412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 7305586267904576503816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214699017) (lf 774708756574732316) (lf 6494001601647080685604) (lf 2214699017)) (node (lf 7717969971) (lf 116559910174766) (lf 7717969971) (lf 7717969971)) (node (lf 6376054807) (lf 1130533258909286422) (lf 6376054807) (lf 6376054807)) (node (lf 13798732086115580952630) (lf 738667307118886924) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 819738705199775878) (lf 963877534184423468) (lf 1062946276330897456) (lf 819738705199775878)) (node (lf 499755) (lf 9371954890327439704108) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 1130512369261789222) (lf 6241820701) (lf 6241820701)) (node (lf 141304359002305) (lf 9002803819577788989454) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1400995) (lf 1144030864524427348) (lf 8707908145663846449220) (lf 1400995)) (node (lf 141300197744817) (lf 9371909876321398472788) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564549) (lf 1130531063107223622) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 1153055654958497812) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 7305658333195195957270) (lf 548871)) (node (lf 10847144912192639614982) (lf 9371648634557661675544) (lf 8781713137456840015942) (lf 10847144912192639614982)) (node (lf 11953940559313576148996) (lf 882790748243132424) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 1130533264412213352) (lf 7449927751) (lf 7449927751))) (node (node (lf 4899151881) (lf 3187075) (lf 140749299908640) (lf 4899151881)) (node (lf 8707709976289488437388) (lf 7822194192156302082076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906611397) (lf 891790799799894030) (lf 15906611397) (lf 15906611397)) (node (lf 7449976881) (lf 9002749773083725561864) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 13087637548) (lf 1153029267752779812) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 109964048269376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167561) (lf 138001997414432) (lf 5839167561) (lf 5839167561)) (node (lf 17181884660) (lf 8560081960708442816524) (lf 17181884660) (lf 17181884660))) (node (node (lf 1677893641) (lf 900818892459933748) (lf 1071971072335527984) (lf 1677893641)) (node (lf 9224227824150015983770) (lf 7379517383576880857140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 138002669371440) (lf 17114603743) (lf 17114603743)) (node (lf 3514795) (lf 9076861011850404134926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3342663) (lf 9076680872263355498518) (lf 1597587)) (node (lf 11879620745) (lf 7822194189957278826520) (lf 9076861061328427384936) (lf 11879620745)) (node (lf 1035945575462789314) (lf 140746615382024) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 734172511369134104) (lf 1107993268392067104) (lf 1155085)) (node (lf 105015240155279) (lf 8265006121918684200988) (lf 105015240155279) (lf 105015240155279)) (node (lf 15034097864) (lf 792718756500865044) (lf 15034097864) (lf 15034097864)) (node (lf 68727329415221) (lf 936856483759947784) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136316053) (lf 14227767363) (lf 1153055656032239652) (lf 117110136316053)) (node (lf 34638441930791) (lf 139652339056726) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 17181138976) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 1153049057351761932) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269899) (lf 1144014371850010678) (lf 140750642249784) (lf 1269899)) (node (lf 12685058221) (lf 9371909858729212428340) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 138001863180344) (lf 827459) (lf 827459)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 747687700647411744) (lf 13221568645)) (node (lf 15772000427) (lf 7084369463003828371480) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 882790748511567884) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 8707502788712033533960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 954852741401444376) (lf 1099005860212703264) (lf 95667109314694)) (node (lf 401455) (lf 100067101294636) (lf 401455) (lf 401455)) (node (lf 117112149942421) (lf 137998775877654) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 9003074032256896827400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632912558071889926) (lf 878297596391964716) (lf 8707755006783841157158) (lf 10256632912558071889926)) (node (lf 1107986125593821334) (lf 9297978762848117375020) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 1071946881670430756) (lf 1826971) (lf 1826971)) (node (lf 141304358953151) (lf 1044913185855111182) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4362346525) (lf 963880282359513160) (lf 140753863868472) (lf 4362346525)) (node (lf 12819292335) (lf 7896161332227578953792) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1130531062973005892) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 1153029266679037972) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 114360349671456) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 9371909843336049639448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 876619) (lf 698139315632504846) (lf 876619) (lf 876619)) (node (lf 1957999) (lf 738665108095631368) (lf 1957999) (lf 1957999))) (node (node (lf 1225005489071439884) (lf 819744752848519196) (lf 1153012775078117412) (lf 1225005489071439884)) (node (lf 12282388627) (lf 139649654702126) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 140747891458070) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 882782497342226444) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870386017198214) (lf 1135014320024813612) (lf 7305793455477668479024) (lf 963870386017198214)) (node (lf 94905178124558540946620442) (lf 7084369475098456277038) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 17249050849) (lf 140747018272782) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348927599370608674) (lf 1144031961552699459) (lf 9076861041537218084932) (lf 10773348927599370608674)) (node (lf 140750441922748) (lf 698134917183275016) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443580645) (lf 1130534361642156102) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 82467130441750) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 936845489583030294) (lf 1138821)) (node (lf 12282290311) (lf 100065759117336) (lf 1153052359779008582) (lf 12282290311)) (node (lf 15369576645) (lf 114359612276744) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 140753058881640) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004103) (lf 3416479) (lf 127550328602656) (lf 13490004103)) (node (lf 61026184060967) (lf 7379508363183486566428) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280788394124) (lf 1062934733740933134) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1657385143260479536) (lf 1153012773199069192) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 83418980840616371656237060) (lf 12080930868) (lf 9076689887159191650340) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 138551351017536) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839069209) (lf 127553751547936) (lf 5839069209) (lf 5839069209)) (node (lf 2056315) (lf 140746884055052) (lf 2056315) (lf 2056315))) (node (node (lf 3825475609) (lf 1008905283517022260) (lf 9003074054247129382960) (lf 3825475609)) (node (lf 4362575901) (lf 7822284277342989189172) (lf 4362575901) (lf 4362575901)) (node (lf 6510321697) (lf 1062946279485440048) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 675621310113693716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 8707754997987748134934) (lf 1409359877)) (node (lf 96768164659336) (lf 6715398552731947221016) (lf 1153052362329145452) (lf 96768164659336)) (node (lf 1035945575395639430) (lf 698136016963354636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257865) (lf 140754334679156) (lf 15638257865) (lf 15638257865))) (node (node (lf 3020136461) (lf 13087473688) (lf 1062958370958917664) (lf 3020136461)) (node (lf 7010555477762724118670) (lf 9298059818845317169180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309199059) (lf 1130512368053829652) (lf 16309199059) (lf 16309199059)) (node (lf 13724904574675183108148) (lf 1153029265873731592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283269) (lf 14362894422) (lf 9076590809066900946982) (lf 117110136283269)) (node (lf 65424767508503) (lf 6641611587432091074604) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 792723704772952100) (lf 778267) (lf 778267)) (node (lf 9445872513900345131196) (lf 1153055654421626892) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280084) (lf 954868679756505152) (lf 1071965570347876408) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 7896071254737473241142) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 138004279394360) (lf 942147) (lf 942147)) (node (lf 3293463) (lf 7231871355800711905300) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 891802890870751264) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 7379562404179991855128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 114359612309516) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501029) (lf 5534689829625983565832) (lf 8389501029) (lf 8389501029))) (node (node (lf 11678113926) (lf 1134996726496591896) (lf 1099008059235991584) (lf 11678113926)) (node (lf 532529) (lf 117659287601196) (lf 532529) (lf 532529)) (node (lf 134704470204565) (lf 1130500273559961622) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1153055654153191432) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238889312262) (lf 864785697394393132) (lf 140751448358950) (lf 10256777044238889312262)) (node (lf 31339772813337) (lf 8265006130714777223212) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 140748494503963) (lf 2056395) (lf 2056395)) (node (lf 140204310388927) (lf 1107963581577822222) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6509830169) (lf 1144024267454660680) (lf 8781541999571487998020) (lf 6509830169)) (node (lf 1581121) (lf 8265105220901695832128) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8781541973183208931348) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 1098969576328445984) (lf 10134560903)) (node (lf 103915728511141) (lf 95667980976156) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415749) (lf 137998239006734) (lf 14027415749) (lf 14027415749)) (node (lf 8523735087) (lf 891787497707929608) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 900809546141335580) (lf 936845490522554404) (lf 1543675923)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 91269867290656) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 1062926485121400844) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 864786796906020910) (lf 9002893910262034235440) (lf 13745439023113)) (node (lf 1548443) (lf 7379562416274619760686) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1130537658029604902) (lf 14832803997) (lf 14832803997)) (node (lf 1157564759124213952) (lf 8781532962685419290638) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11611185285) (lf 1144037463741677664) (lf 1153055658179723332) (lf 11611185285)) (node (lf 1597507) (lf 698139315229851656) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 140754334302278) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 1071939182068498454) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 891795194289520662) (lf 1138823)) (node (lf 127005875364007) (lf 117657945423896) (lf 1062977069367787624) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 1062934733338279944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1099008061853302892) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490135177) (lf 3539325) (lf 135247849521184) (lf 13490135177)) (node (lf 91277957943850287122169894) (lf 7822239228152575868956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472298741900) (lf 1130538755930636302) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7986913395) (lf 8707655911099364409352) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 12885426211) (lf 1071971071530221604) (lf 99516339626131)) (node (lf 846776247694688404) (lf 138551887888456) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510157849) (lf 129752774836256) (lf 6510157849) (lf 6510157849)) (node (lf 2072827) (lf 8781532961585907662860) (lf 2072827) (lf 2072827))) (node (node (lf 84122707067016) (lf 1144013272338382900) (lf 1153055656837546032) (lf 84122707067016)) (node (lf 8389107765) (lf 7822320306140008218676) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 1098975073886666779) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 81367618813972) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 1071971070590697494) (lf 2483134469)) (node (lf 127555161342088) (lf 7895990173451506008088) (lf 127555161342088) (lf 127555161342088)) (node (lf 40136939708425) (lf 137998104789004) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908965) (lf 936825697433911304) (lf 1908965) (lf 1908965))) (node (node (lf 11610988683) (lf 878297595049787416) (lf 140750776483872) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 9298113862040845713436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8929188018558074372242) (lf 1062934734143586324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662517) (lf 9002902895471056437256) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7305793449980110340134) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 7084360466799689891884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1153003977508569102) (lf 2089087) (lf 2089087))) (node (node (lf 846763051944411276) (lf 1008911880586788928) (lf 129756331606072) (lf 846763051944411276)) (node (lf 4362592303) (lf 9298059833138968330294) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 138004682096696) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 936845489448812564) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3260771) (lf 1071946878649925664) (lf 1105927)) (node (lf 59926403964965) (lf 9298023787849274884120) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 1130533258238197772) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 1153002877594271752) (lf 16980484331) (lf 16980484331))) (node (node (lf 3288457229) (lf 1144021517937393688) (lf 140753461166112) (lf 3288457229)) (node (lf 12953460909) (lf 98967723868206) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 114359612391446) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798732086116386390102) (lf 8707502790911056789516) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118207768879239) (lf 900827139401121836) (lf 1153051258119880742) (lf 118207768879239)) (node (lf 1405154423445291032) (lf 8265096202707324796972) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321749) (lf 1130500274633703462) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 936839991487938574) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 319523) (lf 963886881576763476) (lf 1044949475913433156) (lf 319523)) (node (lf 11806208975238779568160) (lf 9372081002112122585152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 140754334285892) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 8707908119275567382548) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 882802288551657504) (lf 11208351879)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 13624713357) (lf 1130494775464869902) (lf 13624713357) (lf 13624713357)) (node (lf 140203773452463) (lf 1071931485487104008) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 9076590807967389319204) (lf 14161207443)) (node (lf 64324987412517) (lf 139650057355316) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 3758358555) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 140746883858444) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338296188951) (lf 1008901984982138926) (lf 8560181059691454447664) (lf 31338296188951)) (node (lf 1564827) (lf 7896107279136445759534) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 140754334040102) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1153030365788028942) (lf 3219847) (lf 3219847))) (node (node (lf 15369281669) (lf 6346382606463792283672) (lf 1098992671576195142) (lf 15369281669)) (node (lf 680003) (lf 738675560167014408) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 130855843618926) (lf 15369543845) (lf 15369543845)) (node (lf 3277113) (lf 7231862349700968775702) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 1153011674626949142) (lf 548869)) (node (lf 10846928735012479320070) (lf 7895909108658213191704) (lf 9003056051943247773766) (lf 10846928735012479320070)) (node (lf 1613893) (lf 1130500272620437512) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 17181573275) (lf 7047274567) (lf 7047274567))) (node (node (lf 1122313) (lf 3309943) (lf 1071953475719790624) (lf 1122313)) (node (lf 8707655931444491223180) (lf 139648446742556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611409) (lf 882790748645785614) (lf 15906611409) (lf 15906611409)) (node (lf 139654017630382) (lf 738665109437841416) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46731190542357) (lf 1144003926019784732) (lf 7305793448880598712356) (lf 46731190542357)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 138001863180320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985321) (lf 1153012773467504652) (lf 17248985321) (lf 17248985321))) (node (node (lf 31338296188949) (lf 864790095440904244) (lf 1153030368069730352) (lf 31338296188949)) (node (lf 1400987) (lf 9371909855430677545006) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 891809493645049904) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 140751448162318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3211591) (lf 7305793441184017317910) (lf 1335435)) (node (lf 11879637129) (lf 6715389545532692463640) (lf 140753461969006) (lf 11879637129)) (node (lf 127008023060679) (lf 1130537656016338952) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1130538762238869612) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3473791) (lf 1062957271447273504) (lf 11476770955)) (node (lf 131403519221931) (lf 7379562406379015110684) (lf 131403519221931) (lf 131403519221931)) (node (lf 1504262754990112782) (lf 1130493676355878932) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 9224480056519836713138) (lf 1062924286098341896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525703317) (lf 13422362691) (lf 1153049058962374692) (lf 117108525703317)) (node (lf 1098981675319459988) (lf 139652204838996) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549291054011318296) (lf 135250333057056) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 14020088513050675347548) (lf 1071971069919608844) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 237595) (lf 1008906383028650038) (lf 1062957271447273528) (lf 237595)) (node (lf 12953559213) (lf 7896161325630509187124) (lf 12953559213) (lf 12953559213)) (node (lf 140752589652176) (lf 140749299908635) (lf 140752589652176) (lf 140752589652176)) (node (lf 3490065) (lf 1098959680723746836) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 1153049058022850582) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 7822230218754297856024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899512329) (lf 792718755963994124) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 7231763262812585050120) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 878307490654584856) (lf 17181573152) (lf 1171471)) (node (lf 3288719405) (lf 9372080982320913285148) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 1130537656821645332) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 8707908112678497615880) (lf 16443547861) (lf 16443547861))) (node (node (lf 47832447000599) (lf 17046683715) (lf 1153029267886997542) (lf 47832447000599)) (node (lf 855784546461073558) (lf 9297969755648862617644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827027) (lf 1130531060825522212) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 882783596853854222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214830105) (lf 1144019866924638272) (lf 1108015258624950328) (lf 2214830105)) (node (lf 12953575607) (lf 7822320312737077985344) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130512371275055172) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 91263223513120) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 9371900836136794882072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044945627757707400) (lf 1130538755796418572) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676909) (lf 936831194992132104) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288440841) (lf 878296495806578716) (lf 7231871364596804927524) (lf 3288440841)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 7986667591) (lf 1130534358420930582) (lf 7986667591) (lf 7986667591)) (node (lf 17114783987) (lf 747674506507845644) (lf 17114783987) (lf 17114783987))) (node (node (lf 963853893275631750) (lf 1008900885470511148) (lf 1098975073886732336) (lf 963853893275631750)) (node (lf 516147) (lf 9372080991117006307372) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 114360350629926) (lf 8389369885) (lf 8389369885)) (node (lf 17249067233) (lf 1153018271159943182) (lf 17249067233) (lf 17249067233))) (node (node (lf 1466531) (lf 1144030862041055299) (lf 9076843027138708570180) (lf 1466531)) (node (lf 141300197728433) (lf 9371954913417183887446) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564517) (lf 1062958374113345606) (lf 7852564517) (lf 7852564517)) (node (lf 3506477) (lf 1153056754470141972) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 1153012774138593302) (lf 548883)) (node (lf 12282355879) (lf 94568200896536) (lf 9003074066341757288518) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 1130511267736879112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1130534363923857512) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205143286557491204) (lf 3219847) (lf 107756703383584) (lf 9740205143286557491204)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 14832672909) (lf 114359612325902) (lf 14832672909) (lf 14832672909)) (node (lf 7449944113) (lf 1153011673687425032) (lf 7449944113) (lf 7449944113))) (node (node (lf 83418980732527781374738436) (lf 11678277678) (lf 936857585150640164) (lf 83418980732527781374738436)) (node (lf 93091568025196665124454420) (lf 116561118134336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167513) (lf 13959913504) (lf 5839167513) (lf 5839167513)) (node (lf 16510779624) (lf 8707655913298387664908) (lf 16510779624) (lf 16510779624))) (node (node (lf 3825410069) (lf 900827139937992756) (lf 1107999869354557488) (lf 3825410069)) (node (lf 1548349) (lf 7896026217641687826484) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1044931880975925296) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 1153051256509267982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 1153029266813255702) (lf 7158066364012550996100)) (node (lf 15637815461) (lf 8264916047727113371672) (lf 1153055660595642472) (lf 15637815461)) (node (lf 963880284776317062) (lf 140747891343368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274569) (lf 140754334629998) (lf 7047274569) (lf 7047274569))) (node (node (lf 1946263563) (lf 878287699444989976) (lf 140750642249760) (lf 1946263563)) (node (lf 131404458762415) (lf 9298023790048298139676) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1130500273425743892) (lf 1728595) (lf 1728595)) (node (lf 68727329300533) (lf 8560172030501967134728) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516339626117) (lf 14228676692) (lf 792724797640802342) (lf 99516339626117)) (node (lf 34638441930775) (lf 138553498501216) (lf 34638441930775) (lf 34638441930775)) (node (lf 1007709) (lf 17180876832) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 9076861010750892507148) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 1144021519950659638) (lf 114362497417272) (lf 1286173)) (node (lf 12685058205) (lf 9298167918430513791028) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 138001997414456) (lf 827427) (lf 827427)) (node (lf 3293461) (lf 7231862348601457147924) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 792723697592205344) (lf 10000375941)) (node (lf 11745452171) (lf 7896026202248525037592) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1130511268005314572) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 8781289765007005958152) (lf 1941613) (lf 1941613))) (node (node (lf 9597698182) (lf 954846689523949592) (lf 1108013059601661984) (lf 9597698182)) (node (lf 4362477613) (lf 105564659515436) (lf 4362477613) (lf 4362477613)) (node (lf 134704470319253) (lf 1130493676490096662) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 9076861008551869251592) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777027746147745798) (lf 810742501865848876) (lf 8781541983078813581350) (lf 10256777027746147745798)) (node (lf 1107989974220062870) (lf 7379562415175108132908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 1130534359360454692) (lf 1728715) (lf 1728715)) (node (lf 141304358887647) (lf 1062927584633028622) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6509830173) (lf 963880284506996808) (lf 936857587298123844) (lf 6509830173)) (node (lf 17114325175) (lf 8265096213702441074752) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 1062957274601717828) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 936857584076898324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 1044926379994693664) (lf 4764917767)) (node (lf 90673421238059478307602444) (lf 9371954879332323426328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1925323) (lf 698140415144149006) (lf 1925323) (lf 1925323)) (node (lf 909419) (lf 792708304429383688) (lf 909419) (lf 909419))) (node (node (lf 1225005489071439880) (lf 864780749122306076) (lf 792723698129174564) (lf 1225005489071439880)) (node (lf 16308953267) (lf 100067638165556) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 140754333909014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 891789696731185164) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870385950048390) (lf 1144008874291871788) (lf 936856486444302384) (lf 963870385950048390)) (node (lf 1564861) (lf 7379517380278345973806) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 1130533259983028262) (lf 15101304989) (lf 15101304989)) (node (lf 17249050817) (lf 7305793436785970806798) (lf 17249050817) (lf 17249050817))) (node (node (lf 10773348923200854310916) (lf 1144031966183538774) (lf 1153051260133146692) (lf 10773348923200854310916)) (node (lf 1153027620231151792) (lf 1130480481410842632) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 891795194289324054) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 9076590800270807924758) (lf 1204357)) (node (lf 15503646887) (lf 105563317338136) (lf 9076897071433748742214) (lf 15503646887)) (node (lf 13490495621) (lf 138002669043720) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 140754334580840) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268778629) (lf 3441021) (lf 129749620293664) (lf 10268778629)) (node (lf 61026184060943) (lf 7896017197248293535772) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062963874826322060) (lf 1071934784021946382) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 202317522370608) (lf 7305703361494888349704) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 86321931657363) (lf 12080144436) (lf 1153030367264423972) (lf 86321931657363)) (node (lf 134702859460773) (lf 139650862661696) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510256201) (lf 127551604064288) (lf 6510256201) (lf 6510256201)) (node (lf 1024123) (lf 7305793435686459179020) (lf 1024123) (lf 1024123))) (node (node (lf 3825410057) (lf 1008913530995081268) (lf 9076861030542101807152) (lf 3825410057)) (node (lf 8389140541) (lf 7896071253637961613364) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348640) (lf 1130533260654116912) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260681) (lf 1153003977911222292) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 8781541974282720559126) (lf 2483101701)) (node (lf 127555161342116) (lf 7084333434206809341976) (lf 9076897092324469669996) (lf 127555161342116)) (node (lf 1646665) (lf 698139315498287116) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 140754334695542) (lf 1908967) (lf 1908967))) (node (node (lf 9887652997285959254020) (lf 774708756306296856) (lf 1071965570347876384) (lf 9887652997285959254020)) (node (lf 8781505959783715651750) (lf 9371846795140289593372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 114359612375060) (lf 14295916691) (lf 14295916691)) (node (lf 13724936101521842143284) (lf 936857583271591944) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 6641530511650192507012) (lf 15033172003) (lf 1153018272770555942) (lf 6641530511650192507012)) (node (lf 65424633258023) (lf 7822203208151649861676) (lf 65424633258023) (lf 65424633258023)) (node (lf 680011) (lf 1130500274499485732) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 7305577264003856629774) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280076) (lf 954870336271843392) (lf 1107994367903711288) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 8265006136212335362102) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 129752774836280) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326231) (lf 9002758786880050085908) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 114360215437344) (lf 13221666949)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1044920335097200652) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 666607513789169672) (lf 8389500973) (lf 8389500973))) (node (node (lf 95667109314694) (lf 1135014318682636312) (lf 1108015258624950304) (lf 95667109314694)) (node (lf 11879702701) (lf 123156845821996) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 137998776074262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260759) (lf 1153056753664835592) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100615582834835) (lf 864785690951942188) (lf 8707908129171172032550) (lf 100615582834835)) (node (lf 35737953558553) (lf 9298023798844391161900) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 140748495478820) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106334) (lf 140747018076174) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53330676293657) (lf 1144024264971190339) (lf 9002902928456405270596) (lf 53330676293657)) (node (lf 35737953509409) (lf 9371909865326282195008) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315726437) (lf 1130537660042870852) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 9002902902068126203924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208302727) (lf 3539315) (lf 1107976775717404704) (lf 11208302727)) (node (lf 97318390243469) (lf 98966515908636) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513099) (lf 738675560569667598) (lf 15906513099) (lf 15906513099)) (node (lf 909359) (lf 114358336356360) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 8560081973902582349860) (lf 10134659219)) (node (lf 31339638579237) (lf 117659824472116) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653068487) (lf 137999849668640) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 1071933684510359564) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301653) (lf 878307492130979886) (lf 9076680886557006659632) (lf 31337759301653)) (node (lf 2056381) (lf 7896071250339426730030) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 1130538757541249062) (lf 2072797) (lf 2072797)) (node (lf 3162371) (lf 1153029266276384782) (lf 3162371) (lf 3162371))) (node (node (lf 15369347237) (lf 1144052854756982908) (lf 1044949476047650886) (lf 15369347237)) (node (lf 565315) (lf 1130484879457419272) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 138004280246376) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 1107967979624333334) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 114359276077078) (lf 1204359)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 1071984268622545000) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1130533257969762312) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1130537662727225452) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 3359103) (lf 17180327968) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 7896026204447548293148) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7449862215) (lf 140747891392526) (lf 7449862215) (lf 7449862215)) (node (lf 111830139851395719213236274) (lf 8781442887394336833544) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117108525670547) (lf 12886237248) (lf 1098992669294493732) (lf 117108525670547)) (node (lf 1098981675319574692) (lf 139651399532616) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549291054145634376) (lf 138004547862560) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2089211) (lf 8560181039900245147660) (lf 2089211) (lf 2089211))) (node (node (lf 10268885140) (lf 864791194952532022) (lf 1153056756349190192) (lf 10268885140)) (node (lf 4094009373) (lf 7896107282434980642868) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 1098975076504469552) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260685) (lf 882786895388737556) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 1107999867609726998) (lf 4630618117)) (node (lf 127555161325704) (lf 8264925054926368129048) (lf 127555161325704) (lf 127555161325704)) (node (lf 7047028807) (lf 738675560435449868) (lf 7047028807) (lf 7047028807)) (node (lf 1908937) (lf 8707493781512778776584) (lf 1908937) (lf 1908937))) (node (node (lf 10537246853) (lf 810737553325326360) (lf 127557308317728) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 9371900838335818137628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 1130533258775068692) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1153030365385375752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957683957892) (lf 16912769148) (lf 936856485773213734) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 7379508371979579588652) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 738668406630514702) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990878240020267148) (lf 1008913531800387648) (lf 130855843250232) (lf 990878240020267148)) (node (lf 8523358271) (lf 9371846809433940754486) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 138005084799032) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 882786895388934164) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1098968476816801824) (lf 1006706695)) (node (lf 26941055082509) (lf 9371810764144247308312) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 1071941932861472780) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 675614713043927048) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214715401) (lf 10940022812) (lf 1108019656671526944) (lf 2214715401)) (node (lf 105564995961004) (lf 100067235512366) (lf 105564995961004) (lf 105564995961004)) (node (lf 9003002017000365523092) (lf 138002669158422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390070) (lf 8781289767206029213708) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118209782161559) (lf 954857689941966892) (lf 1153055656166457382) (lf 118209782161559)) (node (lf 1405158271937331224) (lf 9371900847131911159852) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8389402717) (lf 137999849816102) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 1153012773601722382) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 1008922877850550356) (lf 1098992671441977412) (lf 352291)) (node (lf 11806208975238779502624) (lf 9298122893429356281928) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7852630117) (lf 114362498113606) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 9076843000750429503508) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3162487) (lf 891809487940616224) (lf 13355835527)) (node (lf 103915460010125) (lf 116558702215196) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906463885) (lf 792718756098211854) (lf 15906463885) (lf 15906463885)) (node (lf 139654017663206) (lf 1098953083653980168) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 1153018272636338212) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 105565330604086) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 10402332704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372058511608756486326) (lf 936838891842076684) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2214797335) (lf 1008913530592428078) (lf 8707755012281399296048) (lf 2214797335)) (node (lf 2056383) (lf 9371846805035894243374) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 96767425577008) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 1044949472289554446) (lf 3285391) (lf 3285391))) (node (node (lf 99517413499013) (lf 6641530511643681980440) (lf 1107999870830952518) (lf 99517413499013)) (node (lf 1614019) (lf 1130493675550572552) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 138004682899566) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309881) (lf 7305649325995941199894) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 6494001593950499291158) (lf 155655)) (node (lf 10847144912193109418018) (lf 8264843990133075312664) (lf 9076843028238220197958) (lf 10847144912193109418018)) (node (lf 11953940565910847266882) (lf 85221278416904) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274535) (lf 17181925584) (lf 7047274535) (lf 7047274535))) (node (node (lf 1677795335) (lf 3342711) (lf 1098975073886666784) (lf 1677795335)) (node (lf 8707709976289488486540) (lf 6641602571436743295004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832771213) (lf 1130511268139532302) (lf 14832771213) (lf 14832771213)) (node (lf 1144045712696983726) (lf 936838891573641224) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801155093) (lf 1144021518205829148) (lf 936856485638996004) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 138550679928886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 108856349032475) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999134952) (lf 7305703363693911605260) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 2214797333) (lf 878307492533633076) (lf 1044949474571255856) (lf 2214797333)) (node (lf 2056363) (lf 9298167915131978907694) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 1130512369932877872) (lf 1040479) (lf 1040479)) (node (lf 3449251) (lf 8781695092272004923406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3260743) (lf 8560172038198548529174) (lf 1597579)) (node (lf 15637815463) (lf 7084324427007554584600) (lf 140753864622196) (lf 15637815463)) (node (lf 118210990497927) (lf 1107970729612066824) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 140754334613612) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3539327) (lf 1071964470836232224) (lf 13624270987)) (node (lf 97318524477583) (lf 7822284264148849655836) (lf 97318524477583) (lf 97318524477583)) (node (lf 1504262754990080014) (lf 1130494775867523092) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 2007157) (lf 140746615619592) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 13423370312) (lf 9076861023945032040484) (lf 99516071190661)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 138005219033120) (lf 778333) (lf 778333)) (node (lf 14020088513050675347516) (lf 8707908114877520871436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286299) (lf 1008913531129298998) (lf 1071964470836232248) (lf 1286299)) (node (lf 12953559197) (lf 9371900851529957670964) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 140749300785200) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 1107966880112705556) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 9076861016248450646038) (lf 10000343173)) (node (lf 11745468587) (lf 9297969744653746339864) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1130500272888872972) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 7305550239107557474312) (lf 16040943819) (lf 16040943819))) (node (node (lf 122887) (lf 900809545872900120) (lf 1062977062656868384) (lf 122887)) (node (lf 4362477615) (lf 95669054717996) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726246480931749908) (lf 1130538756333289492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 1153049057083326472) (lf 16443547829) (lf 16443547829))) (node (node (lf 47832446984211) (lf 17047249022) (lf 936857585284857894) (lf 47832446984211)) (node (lf 1107989974220161190) (lf 7084369473998944649260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 1062939682415673380) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 891790796242812942) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 35736342732825) (lf 1144021520621748288) (lf 140753326932024) (lf 35736342732825)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 114362363895876) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 8560172037099036901396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 882796790993436704) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 8265105198911463276568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747592) (lf 140747891376140) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484269) (lf 8707538817509052563464) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604685) (lf 783715955829489692) (lf 936839992964333604) (lf 3288604685)) (node (lf 12148170899) (lf 123156980039726) (lf 12148170899) (lf 12148170899)) (node (lf 5839052823) (lf 1130537656955863062) (lf 5839052823) (lf 5839052823)) (node (lf 16577880279) (lf 792710503452639244) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870386017198226) (lf 1008913530458210348) (lf 1107982273275691056) (lf 963870386017198226)) (node (lf 516139) (lf 7822230230848925761582) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 138002669289510) (lf 15101305045) (lf 15101305045)) (node (lf 17249067201) (lf 114358739206158) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 1144030866671910996) (lf 1153049061109858372) (lf 1351717)) (node (lf 106115624304816) (lf 9372081019704308629600) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 1130533262130511942) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 747680004065984534) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 792716001547780118) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 95667712540696) (lf 9076861042636729712710) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 891797947497889800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 1130537662458789992) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268778631) (lf 3375485) (lf 108856349229088) (lf 10268778631)) (node (lf 26941189349415) (lf 7822203199355556839452) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906414733) (lf 138002669092878) (lf 15906414733) (lf 15906414733)) (node (lf 7315726385) (lf 7305658325498614562824) (lf 7315726385) (lf 7315726385))) (node (node (lf 83418980840616371656237074) (lf 11677491246) (lf 8560181053094384680996) (lf 83418980840616371656237074)) (node (lf 99517816152213) (lf 117660629778496) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510272585) (lf 16846028832) (lf 6510272585) (lf 6510272585)) (node (lf 17181884648) (lf 1153018271025725452) (lf 17181884648) (lf 17181884648))) (node (node (lf 31338296188937) (lf 954862087988478004) (lf 140751448440880) (lf 31338296188937)) (node (lf 4362575925) (lf 9371765743541136310324) (lf 4362575925) (lf 4362575925)) (node (lf 139653010940118) (lf 1130531061630828592) (lf 139653010940118) (lf 139653010940118)) (node (lf 3383707) (lf 9076870019049658892302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3408207) (lf 936857584211116054) (lf 1089541)) (node (lf 15637717129) (lf 9297933715856727310360) (lf 1153056760107286632) (lf 15637717129)) (node (lf 1035937878814244998) (lf 140746616168456) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258185) (lf 1130538762775740532) (lf 7047258185) (lf 7047258185))) (node (node (lf 3020005387) (lf 10939990040) (lf 114362497417248) (lf 3020005387)) (node (lf 131403519221903) (lf 9371810766343270563868) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 137998641856532) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 8707745983091911983112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670533) (lf 14362632278) (lf 7231916401692590342182) (lf 117108525670533)) (node (lf 31339772698647) (lf 139653010145376) (lf 31339772698647) (lf 31339772698647)) (node (lf 761883) (lf 17181925408) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 1153051256375050252) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143888187405) (lf 900825489529700416) (lf 1044943972181000248) (lf 18143888187405)) (node (lf 16980091061) (lf 9372080995515052818484) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 13959913528) (lf 942183) (lf 942183)) (node (lf 3162391) (lf 936838892378947604) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 90163711868960) (lf 11074117765)) (node (lf 15772016811) (lf 9297978751853001097240) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389501035) (lf 9002650693891923230728) (lf 8389501035) (lf 8389501035))) (node (node (lf 95667109314694) (lf 954870333587488792) (lf 140753058463776) (lf 95667109314694)) (node (lf 4362477613) (lf 109962706092076) (lf 4362477613) (lf 4362477613)) (node (lf 134705007206597) (lf 1130494776001740822) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 1153051256106614792) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238889312274) (lf 878300894926897196) (lf 1153030367398641702) (lf 10256777044238889312274)) (node (lf 9076653868811560468630) (lf 7822284272944942678060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1130537657895387172) (lf 2056403) (lf 2056403)) (node (lf 141304358887615) (lf 1071934784021987342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53330676293661) (lf 1135017068199903304) (lf 8560181070686570725444) (lf 53330676293661)) (node (lf 17114325167) (lf 9298113881832055013440) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1130533261996294212) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 8560181044298291658772) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 1062940778772611104) (lf 4765048839)) (node (lf 97318390292645) (lf 9372080980121890029592) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 1130485979371716622) (lf 1663115) (lf 1663115)) (node (lf 909415) (lf 74770549047304) (lf 909415) (lf 909415))) (node (node (lf 1225005489071423496) (lf 864776894858919964) (lf 7231916400593078714404) (lf 1225005489071423496)) (node (lf 16308920467) (lf 105565196386356) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 90170355646496) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 114358604791820) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 1144021519279570988) (lf 8560172052492199690288) (lf 1253401)) (node (lf 1548467) (lf 7896026214343152943150) (lf 1548467) (lf 1548467)) (node (lf 1810645) (lf 1071947981182058534) (lf 1810645) (lf 1810645)) (node (lf 141304224555201) (lf 936856484162600974) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10773348927598900822020) (lf 1135030262339436640) (lf 9076870048736472842308) (lf 10773348927598900822020)) (node (lf 140750441922736) (lf 698136016694919176) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 114359275880470) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1153018271696814102) (lf 1335429)) (node (lf 15503515783) (lf 109961363914776) (lf 1153055658313941062) (lf 15503515783)) (node (lf 15369674949) (lf 1044920334828765192) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 1071986464089030764) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 3473789) (lf 130849266139168) (lf 110511187370117)) (node (lf 25841409253391) (lf 8264952078723155656732) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298791052) (lf 1071941932995690510) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 202317522337840) (lf 936845488643506184) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 99516071190675) (lf 12215148598) (lf 1044949473765949476) (lf 99516071190675)) (node (lf 134702859460757) (lf 117661166649416) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510256153) (lf 138004279394336) (lf 6510256153) (lf 6510256153)) (node (lf 1040507) (lf 8560172032700990390284) (lf 1040507) (lf 1040507))) (node (node (lf 84626873552489231146975240) (lf 1135006073083625524) (lf 1153051258790969392) (lf 84626873552489231146975240)) (node (lf 4094074925) (lf 8265006135112823734324) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 1071953478740197424) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 747678904554356756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 9002902903167637831702) (lf 4630585349)) (node (lf 1044931881714614408) (lf 7379481339386699038744) (lf 1153056760375722092) (lf 1044931881714614408)) (node (lf 4899528773) (lf 1130484879725854732) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 630578716770140168) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049483) (lf 878296495538143256) (lf 1098987168514752544) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 7896161312436369653788) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309215443) (lf 138002669142036) (lf 16309215443) (lf 16309215443)) (node (lf 16980549875) (lf 8560181037701221892104) (lf 16980549875) (lf 16980549875))) (node (node (lf 7822122132367603810436) (lf 15033720928) (lf 882796790993584166) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 7895990184446622285868) (lf 65424633159703) (lf 65424633159703)) (node (lf 614427) (lf 137999715598372) (lf 614427) (lf 614427)) (node (lf 9445872513899808129212) (lf 8781316789903305113614) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663780156267462668) (lf 963875879145463872) (lf 140750776483896) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 138004547862584) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 792714902036152340) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 1044925280483049504) (lf 13221798021)) (node (lf 26941055131661) (lf 7896071238244798824472) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 1130531059214909452) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792429613) (lf 666607515399782408) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1006739465) (lf 1144003925751349272) (lf 140753326932000) (lf 1006739465)) (node (lf 106114751783085) (lf 138550008840236) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 1130511268676403222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975162455) (lf 639588115048153100) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118207768879251) (lf 878307491996762156) (lf 1153049059096592422) (lf 118207768879251)) (node (lf 35737953542169) (lf 9371810775139363586092) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 140754334023716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106302) (lf 936838891976294414) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6510092321) (lf 1144024269602144328) (lf 9076689904751377694788) (lf 6510092321)) (node (lf 96716463925156082222497824) (lf 9298167925027583557696) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 1130538759554515012) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1153030366190682132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 140748628738080) (lf 13355786375)) (node (lf 130304007577765) (lf 100066027552796) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415693) (lf 1130493675953225742) (lf 14027415693) (lf 14027415693)) (node (lf 8523735087) (lf 1044909887320227848) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 954852741669879836) (lf 8707655926492527198244) (lf 12013707411)) (node (lf 31339638579221) (lf 123157382692916) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976533143) (lf 96767425511456) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310421687) (lf 1098955282677235724) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1677910037) (lf 900827139535339566) (lf 1153029268558086192) (lf 1677910037)) (node (lf 1564851) (lf 8265006131814288850990) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 140748628738075) (lf 1810589) (lf 1810589)) (node (lf 3187075) (lf 8560181040999756775438) (lf 3187075) (lf 3187075))) (node (node (lf 12148056197) (lf 1144052856904466556) (lf 1062963874557165638) (lf 12148056197)) (node (lf 581699) (lf 1130485978969063432) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 129756331991148) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 140747554947094) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1071939182068695062) (lf 1335431)) (node (lf 11879637157) (lf 138548666662936) (lf 140753059315816) (lf 11879637157)) (node (lf 5839069255) (lf 1071941932593037320) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 1108015258624950299) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3383707) (lf 891820483057057824) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 8264961085922410414108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449665551) (lf 140754333843470) (lf 7449665551) (lf 7449665551)) (node (lf 16577896691) (lf 9002803816279254106120) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 12885450816) (lf 1107999868549251108) (lf 117110136283283)) (node (lf 1098981675319574676) (lf 117661971955796) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549291054145634328) (lf 138004682096672) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056435) (lf 8781541968785162420236) (lf 2056435) (lf 2056435))) (node (node (lf 84122707067016) (lf 900819991971561526) (lf 891820483057057848) (lf 84122707067016)) (node (lf 8389107757) (lf 8265042163909842763828) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 1130537658700693552) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375377) (lf 114359141662740) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 140751448227862) (lf 2483200005)) (node (lf 1400875) (lf 6715425574329711493144) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 1130493675819008012) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 8781280757807751200776) (lf 1925227) (lf 1925227))) (node (node (lf 11610988677) (lf 819744752580083736) (lf 129756331606048) (lf 11610988677)) (node (lf 1450033) (lf 9371909845535072895004) (lf 1450033) (lf 1450033)) (node (lf 7852433477) (lf 1071941933398343700) (lf 7852433477) (lf 7852433477)) (node (lf 16980549861) (lf 1044949471886901256) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822230220957885309060) (lf 16912449603) (lf 8560172046994641551398) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 7822230229749414133804) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 114360216412196) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902529086) (lf 747675606019473422) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 990895282651873428) (lf 1135012670153392192) (lf 17181573176) (lf 990895282651873428)) (node (lf 4228309039) (lf 8265096208204882935862) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 138005219033144) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 114359141859348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1107975676205760544) (lf 1543577607)) (node (lf 59926672416805) (lf 7822320290746845429784) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747652) (lf 1130534357749841932) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726061) (lf 6124994647185017716744) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288457225) (lf 10469531676) (lf 140753863868448) (lf 3288457225)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1130531059885998102) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386258998) (lf 666609712812425228) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782145171) (lf 954870334929666092) (lf 891809487940681776) (lf 118209782145171)) (node (lf 1405158271937314840) (lf 8265105209906579554348) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321693) (lf 1130511269750145062) (lf 6510321693) (lf 6510321693)) (node (lf 17249067261) (lf 936845489046159374) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351843) (lf 1135023665269669972) (lf 1107999870696734788) (lf 1351843)) (node (lf 11806208975238511067168) (lf 9371909869724328706120) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315693637) (lf 138002669551686) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 9076861015148939018260) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3211639) (lf 114361020842016) (lf 11208417415)) (node (lf 130303739076749) (lf 117658213859356) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832771269) (lf 1130500273023090702) (lf 14832771269) (lf 14832771269)) (node (lf 1144045712696983726) (lf 1107960283042938888) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 114360215601188) (lf 1220629)) (node (lf 31339638464533) (lf 109963377180726) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917328870719638) (lf 16844783648) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001717) (lf 8707601870102859120652) (lf 17249001717) (lf 17249001717))) (node (node (lf 31337759301641) (lf 1135002774548742190) (lf 8781541988576371720240) (lf 31337759301641)) (node (lf 1466539) (lf 7896161322331974303790) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 138000520904752) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 1062963870799069198) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 6715317487938654404632) (lf 140751448621126) (lf 125906229502117)) (node (lf 1630403) (lf 747682759421771784) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 134154378502260) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 936838892513165334) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p40026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eda005c00b00024b223bec3ff09f6188c2194087879e1d72004c06100c6017407180e500123d1c83e906900b6021a044c5db03d9002607280e300be018402e805b00123ce47f38fe9010f0a9c069400981ca038c030805d00b60024043907f1e921df4069408780120394071808900c2017402d80870efa3cfc838861f25fe4c1422590669e7f016c313822725ba034c1a18f4b1ea6180c982844b25863d123bec77d1e7e0abc838477d85520a9c7a740879e82418c84282b101a5002697c80e501c6021c044806100ba002400092d920fe3d2483582a7044e42f410f8601212241542ed863110c2218c3bd877d0f8e1fec0f6835d04aa0f4c16e52d981c6018402e805b26564b649a392fd044e034c7a55347a62641b297ec2a7044e3d2a96cc0e30112018402e805b25fa4b640698f3ea5b3016c31380d325b14bf699580e501c60224030805d25fa0a9c313805b25b34c1422592d91e894cae07280e300c2016c8318627260a112c995907a8f5b0f343ab477f8efe1eb2267c4c9099e155a9a2c4bd08351dde3fb87fb0eee1df443e886326871b842d48630a61b002c000930ca68315bc24b533f8d921c3299ec2e5068d4cee02a813aa6730e541ee5337a62e1fe299ac88b10bd4cce3be883f0a411ea600380010f520d6a998c0f502d14cbe1c892468ebb1c743ae532d90d61fea97cc0e501c6017c030805d00b60c9c97c932d1e723f9c7f482a725b94be619380e501c60224030806300ba016c0048001215e3d1c83e9069054e078410e85ff0c42186c10f90b52162414c2ed92d90c624be4430877b0f8e07b4131848121654cb6071806100ba016c9968f3f01a64cb403080e300b641ac02e8f3f262641b4072906301120abc83892fda5fe4bf4240868920dd4bfe02d931320da0ffc99784330c464bfa997c05b262641b427d92ffa5fe41d2996c32701ca038c02e805b25ba4cb483f82a71e914cb602d832725ba189c07280e300c2017499692fd08964c12996c32700b64b74071808900ba4cac15482a7044e3d3c96c8f4aa657189c1ff80e501c6022402d93130866420427d92ff21114ca61fe81df00ae00b2993c4b10aad1ea608887a90ff14c9625e8520a64711349885321a63618c23d4c88d0f514c7e3bf887aa63b13c42ab4c979932325c2ab531ba62e218298cc84b103d4c5e44687c6a62b1384290531388a24c4630c9304a61f03d43e7c053063204ea3c1c7830f9d02a60d580a8a61b176431892c108194b2629092c908194c2e435883ea613029c066530787fe10b2982c3ff085d4c0e31382b4a5f70ffc97d526383e600b2418d26310614c06321867ca5ff180c96152fd9e8a41ec1539066a5f7189c21752f9a13e4b7483352f783c2087297ac0f502c54bce344917ea5e312a42ce523f8ada48fa977c3b1037d4bb6097811d00594bae08c8129005906fe2b981bea5d315bc26b52e78c464b961ff8432a5c720dc2ca52e1874a0b6c1f352df87fe189c21952cf834e4b3a96ec1e10c4e087296dc3a507d522063b287670ebe2f5a3cdc8810f354b6630092c2a59b069c966482d913e20b23d5c86b0f5521a64408868a5af1c6c39b52d5911a206a969c7bb109d1e263c48830a5a3224c3ef4837a4aa213a3c3c787106d4af60d392bca59f15dc966c3a703814b2e40f884b0f994b2640d888d107949062bb9240a58f1fc444487bca57b15e495e52c58c7a1c3a3abc71d0ead4b0e00580010bb2102c31892c19036223443052bf8356033295ec3b503814aee3218668a5730b641f3489d913a1a5295bc7f11112225295ac61d0cf94ace12382b4a563091c33281f505054abe2e085c70cf94ab62db85b90cf94aae3e08898a55302ac3269294a54f19c494e92a58d2e227644e889f10d904ce099841909bd4a8e93d86552543225c34a88718f1221c293dc39d24f54a7e927888ea53b1c5c2c386710e794a6e1d283e6a53302f40e0529783c607941c55295848e0a1a923c7170ce2491a949c7d111162062948c46f0aad4a3e38d83b30cce1ce2935c71524d54a3603c80cca4db0ee4936528b8f1e0f6a944c80d0f77224c3dd47a58f1e0f623c5c78b0f491f6e1d5824705aa07c49438489050509163bb87db04894a1e0f883ab05014a1640687ef91261fba941c4010806155a92bd2570d314a0616983dca4ff03fc35384d8a4fb1954135527b8aca1954395527985ca49de12383ab071522460d2856503651e3e92a880c8f0b1c541cf86550d2a21b4437878f0f0a20b4448872b249b149c926527594f6285c5789273875a048c1f05271875607c4144526f838206f41d6813aa4db0b8419d526b8aca1ca2934c12b0345499e2fb841aa4cb1f14342c88b0fa11a0e34185bf0d090346068801b01a5205645383d90f1b1e3440a47ed8f1a1fb242bc77710ae16d292fd25f0e85498e43988a4a4c3023c0ac81a0a4bf22943f5c8730fd51f9e44f87e6a4bb03d4016525b8962136292cc6950e56495e437925591262242929c071019949463cf924f913e2272926c52b0949492e1d183e6a4930eac1415247877a161c3a1924587ba490e44e889f101549060d380c1247f0ec40e047c18f161f023d0c1a5016606d407587bb11261e8291ec57f0b2906fe0d38125037d0f860d381be87bf0f841b083dea47706942af8393039e06ca91cc09b0345) (ReplayFast.packedGroup 6 0x175431854058c3a1bf42e38686a8074d9c42f42ab8322415213cc0331f5e03d401b910707fa4fbc0178d411a7e03a406e90f31eae028c01681e503c609e41c582ab278109e613c81b9231150061498208a7ff0fd42f19373897e1032282c3ff089e4dca281c5030a8a14129fec08325f54fee2588500a7f31a7c2fb85d0a7ef130420653f582f64152933c3fd24cd4fce02f8151000602329f8c33727c54fbe01a80311df905361fb8423029a4f5441353ed8c1e13ac21153eba78e018c9f4c86527cf02349f2c84b0f2d0d36311807708610d2e1a5837706994d660ec9358a7c7076c9ee53e1851a1a0a9efc01102c94e060ed8209270202329eec60700d6082a9edc3ff08554f660ed80f302ea0cbc105815127af1f549eac86b0f614f4e03e842e864b1bb4377816686430c941b78320a7a3159c9e7c5890b394f36092857309b1404e2549012a7970e541c78391168905ae0ca818b1f35059e0b5801d02cd1eb637787aca793217c445887d0db94ece9d98f9b03063e4a9d9c18d02ee3faa92cc0f50269404e2b3859c9f03008c05c926e991f225c3f1c8730fc5070604980990136116422d93b303820dbc1b6837106e6404c11292590b460f949cc83b5075a4e642b6859d0b12162c2a282bf05ba3e0415e9395191d3e0695792ad1f0210443684f81a55e1c3430e86fd1efe3c2426c8f8103a22c3c2868b0ca78f181431853c5a2421bfc88e53c38dfe4482809c1c10136404c92cd259274d4efe2fd8200a75f0d0c11a53a184c62cfa92fc4cb0aad49661d385a4a37719c43c2c2d10f09462605180c2a02711642d1877103820dcc9d9844f08b61164049809901364e648dc83b5075a104c8c482012025462620993990ada462476c81bd019a134c011926ea3134e642b6859d0b164e54208848f0da217042e3867d2311404e11a8373273215b42ce858923764e54386848f20260d0c0b551bba73215b476c8c8f819a008c208926e8383113c22d84590126026c64781c10b461dc49d7859d27424e642c4939507c23c2424790128383116464785a32766024c04c809b057e08949db9399034e15b40e083e10b3a162c2c48f0905ba1dac05c91b9091e0ff4016841101ee046c7bf8f8103a22bf45898aef159a19541a991ba9f0328445108a0d1432287c1cb8f80a37322bc0e8891ca2a305f480e503b86024d527c0c7170ac2195433892589eff0f2c1a24f0981ea0592647d3b3089e116c22c80930132026c784822b044a16949df8435191d3df63e880c90411323e9d382d9191e0f8c9d383c506fa123c24683f107c24bd47be81d315aa2cb432a8193238d3df68a9903f237e0cbc5094c8fa78212341f081a707fa123c05c91b91efa064c6478f7f1f021a2424f91f49f03127c8fb4f7fa2a247e490e911b1bfa181c03785db252e18c4016885f01e203d4445903b0f5e139c19781509efb3df438e86829efb4a5c92f4c8f9efe3df46478689252e3e0492fd3c3005946f614f871724bd46e66d891b923764a5c344802d237a4f0e07b838b0c92094a9dfc5a52317069c8c54fbf8326061c7df47dfa77e1f7a8c5c577038107b60ec803b04c607b2784c09b23163c229dac0f502753c269d392cf0b493b667848ed901ce3d7a8c5c45b08b2024c04d918b274e0f1c1e493c1091e1a0c8c45013a76a03848b091792026064c2738a1aa76b3d7c7bf868f1ef946269da918901c21a2c7bf53c18146032a8c5c09b07ce4e9a8c4d18923161a248c353bf912622829d9c09b27664ef692085a4a77707849dcc62504394ece9d98459276f1dc42d153b5a31603847c053b381364ec69209398a75f15b49cc53a985b60fba2d2d2c92751168e2d2853b0b454eb6453880786d6205c403433b86764eae45187f591121fd29d4ca1d038a2a029d3d3a5274e075c50a53a7943a4e960e981d116214e8e2618a44a7434e649cfc1a703814e763a7939b878e19fa9ccd39903a2072c4fc5399942a071453c4f0981c20364784529ba5924a6a9cbc4b30d4921de4468876a72b028c06653938e8e19f29c8c1e3049200b29c7c33104154e361e383e6a717007c2e8538987ee01bc21153878f9621e64358878a70b0b941c5538383c218842e853818d0a1e423e3c7c726ff22343c9537d8d0a217a9bdc82311161e429bcc02301994dde6de82ff198920d64448834a6eb1c5492c53738096106a9b8c5d10e3e1a8c2ab536f80aa106a9b6c3bb07b14dae1ca8726a6d30fd420553679116208a9b2c5430aaa124a9b1c1d903d91c9e38a8726a6c301cc04e535f81c603a4784535d85661a02392c7150e494d6e38f86a10aad4d6617f85db007e07ba9abc5d9088618c29aac1db00d60cbc104935386b64d463e8888b0fed4d3e77780db1e914d3607a8136a69715bc2088492a6931c742c686fb0eb14ce61dd9338a68f0e542ae857d03ae4cae2ca83dd25ff214442988128e6f1c741e4858b0ed21d6430e83a90ad61cdc321813ea5f3162c97c52fd8e3615c43608738a5f31c743b492d987921d6a964c1d3039a27e294dd29b140e072c52c529b838a074455543f18aea1cda09fc71b0e6a1cdc34f85f10ba104e609c8015027d0fbe1f8836d07dd1dee011801d01991de6007877b0ef11df6040877c9fcf1c7437287590a8a1a927a3c5950e863cfe927884c9e730b5c94d47b79112)) (q (ReplayFast.packedGroup 6 0x4fbc155862b043a020c11c421da5be0aac87f93ef1d0e3ffca47911f293e188ca1e90f32912509430086072236439c154821d0df61a0aa44c2ab1d0e3ffc0ca885f10ca222c42587d10f2e3df4046948921cd527e155862b293b078411c53ef9d0e065415592df09c244341fb860500c6108c9f488291046441c425888b10ca1e44a03808d2232123c9f75497a5120f5a26fc3f709bd4fa601b93e926ad1ea66a08d3f097a1ea418184cf223952569ad855701f612ea96fc2ab0c564b7c11c548f89d2523aa44d3ef287a43cc743905501ba3d5c9a2c2a727814b7e9a2808325bd497e07c855689a3134492f54258556522431853459d0e43fc0ca82ab0c5644342338063292e3ffc9a2911f284a439ca4a8279811a415413c80dd00f23d5a9a2c063055618140ca941909ca20a441189cd1096222c4328791107618c49ab808d0a42174c883802f26895096886943d284a43caa4bce87221a06542739496a91f0ccc0bf94911012523aa48c6032921526e0ed8299041110361fa840ca933076c1054f7d83b6181c7be5497855618141fb8e8700c6108c411888b0f220234001814ca92b076c15586050f321e5c404884b10ce1f5c104828d280e446433a911b0c3a50baa12d425277301fc0f083432771509615382a92849524e30381db04161f64404949190ce221c9a1548f8f321ed49f9548d8c4e51faa45c03303160232a1ed43d1d0d52262eb93c4a803076ca0054878d1a446aa42c607283d520e2eb93c6a90301e40b4547f85561a3c34691192242446c9c9c643272551f696093c6a8f71b8c046547981e605dc0a8544189ea5102a3bc7d90b6a202442e54758c3251ce21a9304a8e301f49ca546f87fe020427d8430a7b301ac9ec54178ade136288bd35106b913be30c842b87fe13ba155d417222e1864155843507fe10ac277c077085d10aea3790e721fe505c1ff82ab086a445c743806128e200440408fff065e10ac88f861109d21114a2893d9220e44747d785ed09a6106a215d471003e00447439117282e18641ff82ab086a350469f8445220e17b420d856f085613bc27a86e70aae11b42e8442ba82e0ffc88b82ab086a10aaa28c0610c225142a38d417055610d49889116a8df445ca0b861907fe0aac21a8083085d51b642587fca8d706241819454a82f505c886543587aa0d72a0bc2ab222e10fc74390ff0452439c0378613282e447c2728331271e1f6440488872869505ea0b9116a8d3178c26286b2a8ab0cc49a9938ea887008c06a47ff913e1ffc1b542ab8556515403b8e8700fa510a215c6190855519e31d85d0a8ab5154155541f83b6507aa32c0c1026d51861d6838aa8ab44341fb805b21fe5184039807528aa3ffaa30d0ff221a016c743946121ce51747ff80792885518e1938166a8bb139ca2e54619d0e01eca21545f8b8e1a02a2ec3f70c264dfca2dc32f28455166023809ca8af18f404e5455a1ce184c19794230fb2202441584df89ce108a155c2ab1d0e445c26f945387fe186422a842ea8a34e3c34d936f8dc24dbc3ec541b8dea0d2a26fc2ab1d0e506c88b44db89b614f426f541ba8364432a23c06f288d506e87f822921ce506c309806f09ca0cc4a0c882910962214a1ac6e10d3650d2a25c3a5050150fe37a8502a8430ff420d540d832641529bfd40d08454c562b981bc8f5f16e434045dd8a9a151c27e45ad91161eba155d117055643fc82a85dd26fe18641ff93150b5a169c07490f3287e089c873808d0f2e212c3eb938f0416447ca1687010862447422685e3220d50262d685a71efb0cbc10545dd855644342ee8efd27de50822eed0ff221a018c98a85dd1ffe415407482791ef9177698f911f0e0244742ee85e328124462a10c0e51efb3df4879531f8b5616a42d384eb27da0ccc414931f0dc13df698a85a71efa5082a23d419281a4e3a7bec063011a1e444458f7d1eae511c051944aa62b4c5487f543f80c2508611390e6a71f076c9c75315a87e18ec31e8635044e439c0ed806128a244341ff9421086250b49bf808d0f261e643cb888d1012212c40d88430fae082c308911f0e024c5488e542d86620cbca16911ea8a350fca21944b044e439c30980610146511ca0b911f288a41547ff8279031e0232a27c81b0982223441e8524a89b03cc0a8544b9dfa038c82a537f8c320ffc01b937ea893170c2e2802ca88f076c3cb884b0fae5074104544587ee0cdc9f69423281b503441454439eae037482a447b891a11ec2ab544189de155aa1fd0f3287b03a482a447988f2155aa1dc67d28731b942e8543780c650629b9c4e108654dbe404888690b3223442c85b4a63f212c442481fa63e207a43ec88b10f94c5630c9315089a441c1fa803726e54c561ff843126de4c52a1ad11d0e0a44829b7c4bd26dd50ce0ed8061271f18449c7543187ea00dc206542f8c861a02a16c4fb1ffd4dbe25f84c3220e4dbc7d7542b849e0e2a9bfd107089a10ba371d37f10351b7e37185af0dbd50a601b93fea84f076c30883370415509688d849f1ead508e0ed8613041550860c79054a83f0a44104541d851a0352a0dd417223d50661fb860f09ca108aa0bc7032241505602a819ea8270abc0684f7d83b63df2a08c8650c61503e9a993e28297076c0bd832f02964f5c105540d90961f5aa05c547092150262479106a80f) (q (ReplayFast.packedGroup 6 0x1e9e40b87a6900b214c402480990a621423c0c8090f011e6640487989083212c4204829909620a23d1c8730f451fc644487f09007224c401477591261dd229cc89f0a711fce44f87f2908f21ac441400f9116003a34ec8750d3916d642e85b4908b216c2da4539908a14e2402c8490a71200e423853886d7200c1b54801900a0daa3bac80106d5003e3ba800e8f031e04007488d834e4c52421c06f28450d361ff834c907f10fca1b483d87fe4f4a40dc1df277d1f6638f939683db17840f643f18e360fc23e8c3c71e711ed638e92d88f63069c91f40fd835203f2352c71f0d49094e0f182528eab1c743aa47598e3a1d623adc71d0eb506ee0d381ba837b069c0de41c3834e070a100c1df0401192e390864a8e6b1c6c39a47338e361cca398c71b0e6110c61ff843085e3079417844bb880612ea39cc71b0e711ea61d0926a8f2f188ca374777879a4d22292c08325b913de2ba928e88370ff421e942304161f642e988090836210c25e85248917181c3d9442f86fe0de41a342ab841a0342069c4b109f9002e005910d091601bc87387b10f2e0aac0348f5700e643cc069442d85e64962005d11b00161e5c3d8807325f643fc3d8800b0f2e01cc15590e70c0e1ed43e890e700160ffc3cb87b100e610b4a1682ab0eee1ec43cb81991f5e002c1ff8073085a055c21785b70b8a13dc0258505005a11bc3d447d1a1ce002c1ff87970f6201cc216942d055610bc2db84e10efa447c303938f29261f643e884431012222c8838843110e1fdc28286e10dbe0d7425e869b0e760f4c28f911d2242164421947b5813a012c02391071f5e1ece22192c08eef441c22187b488671b043b9400b8f2e1ec400590e721fe1ecc0cc80f5008e189c7ff82ab089e441c2ec843507fe01cc3be8433223e138430186310eee218c1ad886b05e620fc992813a8f671e5c00590e70c4e0aac2279107086a0ffc3d880731f5e1304a12881b111a20f49b9400b8556181c7ff8797089e441c2ec84350f621ed43be911f0f66011c07a93c52686138400584bd02760bcc87f877706b54f1615593798bb2082a9a1c7970f6201cc78447b38556181c3cb844f220e10d43d9420b8c0e076c77e820a9fff0aac3cb844f220e10d43d88073064e026c3be911f0c064b0497a8fae86270c4c1c547b58556181c3d8879703321ece9608fae8f633ffc87f93f50f2e1ec403a8fff0f6601b48868627260a0aac87f87970f623ffc3d980651eae01b4886862707fe01d421a844f220e17643da91210866138400584bd098212fc7d7911d008e4d0c37f911f0c061ddc1ad82f326f204ea3dac2ab1ffe1ecc036910d0f2e113c88385d921fe10d41998149223e002c25f93c48f671e5c3d8807509161ed4313947285170f540a9835d28da1eca142c28506e20a2a879c2a70562521c87953dd80ee4b929ebc06b03b651e49eb93dc84f3110c13c51198c464c12433c3ff09c210b23d8cfff21ce01ac24582ab21fe1ed4197843527c61f5443587b10306054c1ff91190f2d1ed67ff848b07fe1e5c15590ff03061ed487381db0c0e0cbc9ee87d91012210c43393570c62441c2e9844f0a0a12f4290911989c213a41a6911e8f6b44643da8797266a122a3dac7b52687026c3cb47b5855643fc7ff81830f2e50f430184e906661ddca48835b10120bcc3da947902a23ebc0788047027612f4290883f108221ac4258863110a4d0aa1ed11f091652348795373a6e61482a12c04104f1503609a802301854fde03b937f8c3e4c1299ac07725f5208e3028823266a4f1a93cc3cb24f1122e245911ba81a43fa82ac6210cf93a1e179813a8ff720243ec448b8ff60aac886860507ee1e5c21e848b033243fc7ff84e7084620a442587d71d0e3df48734e878f2e1fec2459055221a06647ff84e7055610f430283f708464484414884b10ca43fc88c8e8721e5446611287969d0f0aac21e83d529063a1c88e86ff223d34fe29e84fc8917446c155910d087a18141fb90ff09163ffc273937f1ef9122e88682ab087a446c3cb87fb008e181469f807301ea208c445885f26ae520ca039107223a446424784d3091649bc9a6482383b60fdc3e888230416108c9f7c327263f13840b4511ba1ce44343fd90ff22363ffc155860507ee10f427384231052212c43293c7263e509488f511b8f2e443407a93ef1052212c432911b044a43ca88dc2ab087a18149ab93c72906501c34691070ba6447488c911b07fa134c321933b0d764e0a9f7c79700ea0aac21e860507ee108ca0c84e1223e0d0c0b453e988de125a205c03d081520ee2c680868ff7443441d87fb21cd4f0e1e9835e8ff7415415590ff087a511c88f8faf27864474a4183030986218c43587fb107e0d7c0eb8524907720ec88652df8c86174241dcfaf1076447c3128797044a51fc87952c180824d5c960827890770aac21e879709ca5064411888b1076148425e84c30982447488385f707fa012c20d905503821e5a7a3c5811e8d3e069c78efda6fa18c2743c605066613ac3bb835c9a8315dc7c047979d0e0aac224821c84f30fd42ec93f6843b50f48798e87043a016c030805d21ce3d5c153800927823bf210ed0ff27de3a1c0ca82ab25be087427884fb09ee447c30193e9220e3504432884b0f2e09e26a0c2ab1a8234fca03911908f3122c23c421da1fe) (ReplayFast.packedGroup 6 0x1e0c0f7939704524564037861310864fbc21154a1801e52848ca5453a8a64882a58c07325aa4c5ca5791eb08b652b404e81ef033200fc7ef54af8086103425e84c11fbe066409d54ad80e6116c04e93978332471417f8fdea703449c0398605087a176c9c091c50c62218496a931726b23f7c0cc80f5013a3a1c9cb91eaa703003c8ca802f0096011c02291eb1fbe3cb4260825d2701208e145920f00ca08bc915882304424562411c049087a01cc03794ad1fbe066407a809d10464e5c2ec91eaa95b181400791950f6652ae8f594a1a1aa488424180e71e594e5e22c9220a703110ca41428b80ca4e04039800f232a0a2c0a6922aa66b0bfc9ac9333a66e0d7a145c07326210196032920f051613849c0927c851701949078077208e52847c593331e5a011499a9159270202740b7800f232a471486a832f05154cd6032920f2702019499a920e80cb411ca508f8b00ca4ccc79684e729564564114922b0442181421e91270846176c9cb54ab80ca003c8ca8613295620ac3fd941ea957139c21194a9886e4884a53c48323d5529622e9220a9471a348ca54a1a666521c796414d8d1a0532a41c5e726c64b2c2065333801e465407390d4a63705f486a410d874a0f9c1bc8286801f003c086414b89be139c9998826801f003c0a58fdf046208ac91591c5224e181c9ac931b2905527e3039493a6b2176c990545389063cb2007c435001e3e2c033814b1fbe08c4915843d0c0e483c03b822b238a449c9ac87c50d0a082414c814da6fe48c20a5c047001e3e2c0a5904700e6066407a814d241e01a404e843504620894115922b22b2449c2ed8822829b01cc0a6531da62e07ba0a6d3810139052e86a94930296483c27381410a0648840be843d0c0a137c0a6882500064b5458b845923d63df62ec9368829748840078f8b00ca011c2298231044a08ac9159159238a449c7be832f0296176c3e9800304164c5c22181ef23d60c049479234903b01dca29400f846248ac40e91eb088620748f5822b224e08c491594871e5a00ec2ed91c5001e011c7ef93590f9a389698c9368903b08ac89382312456176c40e91c5044a45640388e25086a026c227920f290601bc105885f065e51fc823802310453896025822b224e08c491594871e5a00ec2ed91c5044a4564038809d1c4a3f7c9478199246a411c180806b03de49947be4e25a38a08c49158071044a4564025809d02de08ac893881d1c4a388417f93590f964c5c996886106b6520c197843d208e488490784ab260e11fc2398589263952563d587ca801f003ca49c23124552076303810d844a4562007c00f290e3cb401e949502de03c4a498fdf102e130440e87ab021a06bc86a5493a92a4714112949322b15256038809d046208949159159001e181c011948310be51fc907938188a64882007d221290e3cb4112822b224e00ec2ed9159238a01c4a4a84530136483c0379381001e208c82354958bb6181c04e94931fbe4c849ac54938332411c0359491865e4de2a47c123291b0eb4a44c57707c14e062ec9380a90f01c49ca5485855e033aa41c22b224e176c3185349855e4f02743c043081a07bc25e8e8689370184a454495892a14fc24d41478d0a51fc42180232691003e309806f03b60fdc342936728fe210c211809f028e003a204c041081151fe309806f0d0a507410454798562188497b500389ce400a26fc06d09bd09c635b85d084a709c43228252a8df0f141f4546d9006213aa35c2e506351f6617687d8a8bb093c2e8545b89d21b82a28c64904a70294129544f8e06168a7fed1131ff9511636484d4a87b1854a1754378a8a135aa16c4d5027510262608408a583506427292c0a84b4abc37e54238ad61cc2a04c06b1ef94fe629c87b8a7eb0f1c1f553eda89e205a9f5c61f25c94f8e19b84e927ad03de07b834ea7a7159c26b4a4d83060ccc2748a4ca78b176431853bf864e082a9cbd3672703217c9e35373a5aa21849ab5349864e05a29a1c11f01f94c962eb8630a62b178c20652fb962e051457f52dd828a108a96cc3a707c1400e2729002a583209c9858522a56315dc0de52a389ae1534249511389ce13a48895299859e491a947c4d324cd49f603b9306a4f701dc88340a988de02a269dcd3b1a7a155a937c32f0662400a936c06729090bde303820884af095c17b8774a4d71dc41f7523f8eca168a890c56d0379447e2a284d8a23b1fec104511b8e0a0fba886c6270861441e30c8430883701bc20d428b80ca0a2a87fd28329290536036814c8297181c0a550f380c24e02873c44127d53ffe0d3926e9f5f1c5495147a1873a1e82205c3f508153e063038f809eaf0184a2a4f3980de517244fc39f24f9224e21e948291170cc4a28488980c251aa441c061283d21d6035940890e70ff49fc486b80de511242ec3f727d9216e037945a8113076404447378e6e4be2099c56f026506ce0d281b290a715dc94c472d8e2a1cb20f5c1d903d507a60ec81e883df07640f741b5834a06d20dbc1a5036d06c60d281b0880f0fd4203440987ea1022207c3f5081d21461a8926c840b076c102442387ee108a104c1db0411081e0ed82068e7f1c5c39f47458e2e1d123a0c7170e811cf638b873c90970b5495848498e2a49ea394c7150e511cae38a872a8e871c5c3a14817888650923e1c8170f85)))) (q (q (ReplayFast.packedGroup 6 0x45643fec61304111dde31e8142855705340078ecd297a02320a6d23102863e2c0078ecd00c6483ca7484512441050e7c59231001e3b340a1806100c6456490782b1055614920a1c827241e48ac918861f1f1601f4a39800f1d9a050c7ef8777232a053413c91ea8eef4c6c8938827241e48ac918861f1f1601f4a39800f1d9a050c7ef803329e64f9443294e9043e456430386310bb253248f54143904e483c918861f1f1601f4a39800f1d9a050c79680310eee4f94a5b4777a45643548f585d9001e3b34413920f02863cb401892310c3e3e2c03e94732636449c43287fd0c62181c8ac82b1043e14948ca91c5064e5354a5e835b0f2a0bcc98587770e19435641390d5241d050e91592311f1601f49a49195028605348f54143a636449c02981df07fe3e2c03e80a3005a03d482392312456187ca39800f1d9a00dc2ec81430f261e549f292d526162194a699429246953560078ecd29ee039479654d3a636449c18c922b2462187c7c5807d28e618c43039159056214943bb91c4a1ab48c47c594c929d1209e98d91272456003c766841d21aa00bc01b8033006247ac7ef8f2d0bf6209ca6a942128f3120c2334827a45618140078ecd088243540188f2d104e0a347c580a310ca033c03c94e5208d209e7c5800f1d9a43540188f2d014600dc8f583fd00663f7c017922b0882181498d912703be48c4a3c8423104e20ac9ea87fb0f320bdc8ac807b286a00b48e2832701ea411c0bf93f2a8f33e2c0078ecd21aa00c479680a32636449c01b91eb07fa00cc7ef802f03be534c01680f528f1534e7c5807928f3139c823543580f651e286ad31b224e003c766922b088253cca698795265a3e2c91890d529de456403d9479043e0c9ca1a9194a9df48ac0078ecd088253cc3c894ef0d0a216c8e254ef9f1648ac302800f1d9a1104a79879126ce108c27090470d0a53bc8ac8843064e0bdca7cc28d288701e4a21816ca9df4c6c893821f29a3465400794d11d9952ee9e08f2ca63748ac7c580c5246219ac0078ecd1c3e388c0f3803529f6483c0318441297601ec8ac8237057e53bc98d808ca9df176c01a87930f224c5c342808903de0bdc1cb824129dd4c6e7c580792636411aa5dd4f929763cb2a7cc00f03ce3e2ca7c9230a9f7079c7c59231001e01f4a5d8f2d29f3028c9a494f5046d53de7c580a300fa48c40078ecd29e601848ac94f585620352a79c00f296e3b320a1c00f1d9a017c0a154f1832a0026004808ca977003ca5d8ecca9df181c03082f729320b841df94ed853e1fac40054eb8b161d62a74c07d26fd51ee01b81950dc751ec9ff42798066522c3718278a62b131498a54e7806e439aa72c82909bd538e3038630a7c34f8410454e18c0e4d5aa6fc4e127b553763ff87dd04d5517e2e0945ea9b31ffca6c54db888e4f12a6cc80b07b952562fd9494a9af1f1c0f74e878bce3a1a91bc793262e531491b5435a86a47120a6c14d2993112c91054bf882212aaa53c5db29593e2ea538f8aa96700dc04654b181f212ea3bbd231001e3b3497286810d0613842e385b90eee065429084bd0ebe1b42918c00f1d9a48c4a64549580ae50823bcc79102f34d9c26f414382f20232057c3f703b2017c018886110be219498b936727ca0224211808d028602bc3bc5231a97e48ac0078ecd089248c2a38d49503dd50469f29410a46348c490794a728e23e2aa53c00f29663b32a51c173011948c691894b1001e3b3491094a721aa535c051800f1d9a018c91894bf245618040c884df011a411c3c88079019e51fc8ac82a72945535e910800f1d9a018c415879929ae064404654d7801e3b34a53c037294d535626988932469534ea5e91c4a97f003c76694bf232a534607490d4a51f015494754cf89c24b92a00c60d280153360419322a98b0c04a6254cb81024c42a5fc00f1d9a52fca64d4bb1e59531e2f39368a9731864a5c54c58bca07baa5bd4b7011948de91b87052469530e236864aa98307bc99bd33706b55256a4a8110a97f4714a5e9231044e4564306800f1d9a01841169127238a530410494a1051a0a6482394bf1f1553060078ecd006a1f5c9f2808d086a52a4907800f1d9a186441e94b31f1552fe03c93c0a97b003c0ca8ecca977038c86a54b988a220f2a5bc195238952d6007843f1d9952ce06e90d482f305e486a54b1893e3e2aa57c071014651faa56c03b04ba4d8aa55c04105fe07baa50c06b065e5262145c04308720a2c0f75453a63a21829f7c2e507960d229cbc53b0a014a561d59294a70304ac92d533382ae03f2411c3c72495169ea0f937d26ad0a2e98b8861278d07a62a2859c80cb010c2f394a505fe20843c181ee801f003c8ca828b241e208c8938065005e012c023804523d63f7c796843709820974a4140658516483c007919500ca10dca55406580ca0a2c9078823270248ac8938073001e465499985a70ba6179c2f291eb246a116ca56928f013a08a4a108fdf02de456425e803f21aa01bc9cb81e90f8a1f2c34287ab283e044c7c581af28fe028c796539784ba514a999d3812456449c99994a1272e47ac07a80431fbe5294410878303de0bfc8e25333a70248ac893800f232a0bcc9f7816f03323f7c8e290d5007e0f5499981eea94b130420653ef80e6529404e539780e652c43e98825294247ac02194af1042) (q (ReplayFast.packedGroup 6 0x70a136c54d0a8e1402134c26d06c609a2ac8c39d016606d2ac7c581162956360e68a78ab17073447655898ae61dac3609587876a1cd2a9ac5792a69559e2bc9566ab0b048c19045c78be219a42e386d0ab0717e4100556b8af255aaac0c20f046555fe109823285771bb42c68758856f0aec1bc82b6aafb049444641bb875a06eaabdc4af0a7155e6106834aaa9f1becaa75577824a135aabac655059e549aab9c15b034155c62c587652adf0f3c3ad556d8ada49caab5c1232acd55a62b5858b0ec21682ab3c3b507c155961da92bd09120fc2ab1c677053d55869218740aa9715acaa5555f8eda0faaaaec3c72571556e3b483a929a955661e383a72aaf1dc41f552d787524b5aaaac7710b3d554e1d183eaaa9f05741a441bb824606ea3f6c29f0fda1292a5ec0ff2979552e3b792d6aa8b0904a6e40f981f2550635184baaa7f0b14a5a55398ffe1f7413355378dde1d62a89c3a71c452bfe2b390468e6f544c56795371616551439b953907ce0f1c1e495408e6f552c58e95371616544c567873716360e9c53d8849111e1f9c927836d06de553c57f953f068e1b4c94e553f84060834570947304820b14a9f5551841a0ad2aa7d54b163a54dc5859513159e1cdc58d83a714f62124447924f2a9b0f04a72554baa6e2c2caa2876707dd55261b8836d06de083415a8747068d551e1d383eaaa8b0afca9b8b0b05b22b84aa29541aa822c72aa2d53716160f24a898acf0e6e2c6c32a839f2a8a0fac1d38a7b109202cc44b87e32a755516a9b876716155506a898acf15c21cdc58d8655073e19cca3994b50a4e4dd293ac7e7053d1cdea898acf0e6e0e7453d839715e215e4a9b8b0b2a8249d458c554187521dbc9105275aa262b3c39b839d14f60e5c2bc81d324e91cdea9b8b0b0eda1cdaa9cc2bf058a0f9c1e38ae0aa5b17e42fa87388e6f54dc58583a90aea1cd471186c315fe2bc417094d5163a0f0439b93f515c11cdea898acf04821cdc58c953716160ea41f8864d0e2e16043398743114254b43ba80ab034a54e239bd53716160ea41f885750e6a1934a898acf124e248c39b8b1d2a8a2b84a3982410cee388c82386c315fe2c5c57885850db247acaa081a5114229ec96892cf015654eaaa2cb0b2a870ea49fa554195c251cc33b8744aa7f19cc14d553d87520f243b183eaaa770904162826aaa734af453d552da5a254dc5859513159e0fbc1f582bf078e54b41355537aa262b3c0e581d714f62c642b69533163a0b34a93856d0c9a195458d876b2a6b0ed496b55338b161d942cf5531876a06faa97c5f90e1954b61208ae0aa57162c2cf55298ed64882a93c3bd2a4b19c42c3889caa471caca8f888eaa43202ca8fd24f29c9547610c8f7eaa370ef43a055198b161d94a8bc5690b3d544ea89924114f5544e0e59512a9cb161ca725513a48229eca8981cd1631544e585926b2a262c7458582d715c219cc3b880d10d0654560648f90aa272c2c1d283c92a262c643b483eaaa2749040e68a7aaa230e6c3578728aa1f0e94a6983eeaa1b1db41f7550b83e20c6aa84c2e5063d541e2a38496aa0b1e3c39455038be65082a80c7a50e5153fe1ec94fd8f1e1caa9d5d3ab0e8153ee09584d8816f15b405b54f78b161d842cf40b78f620f8402680b7022a00b292ec39b24ba1ca2a79c58b0b3953be25a80fca9cb19c43a154d587920faa92bc08f03411c9692b8724a9a74af42bc827b25ad53460f8831ca38b0e9416b91c4a99312c427f54bd8d4e0c7aa5dc56b208d52de095831ea96b19cc44e43ed87921d9c1f6489d913a1d0aa12c61d284952a61e283e6a3d71c5c36c82e123d551ce1e18ae0a6f7188c9ed531b8c9a0a1a95bc6770e8549ee08181b2a4bb4adc185524b8e8620c425252378962135291ac3e706f20a0a918c13107c148863618734a41f1b0439a51eba75a1d128e2c3c707d946561e382b8a2b31b643a051278ee23f7a823c5890b3d402e08581b69fbf159c2cf47ed8fda20ca7c5c62308553cb61e2924a9d9b08341594e8f8ada4b32731c56d273d397e04093069c470f141f54e1f9c3e388c037806d1cbd388e70f8e8f00d6398a70fc05f00c2018c805482780c210fc309808d26f6108a3bbc5e7295911560cc8f088557115493d414da98a0c0499b41438086531496593fe801f48c47c581430eee53a4907800f0c26456411394d0801f05347c5800f1d9a449c82382ab232a039479680a303ce48c4119807b29e90aae9188f8b0eee53a49078143044e0aac8ac91c50f221a1442d414d9fbe449c91092311f161ddca74920f029a050c062866b1c3e388c03c82ab0f261e4498b868526c607bc4138397232a089c9a49159238a3cb4421820905ea096419594ec904f48c47c5877729d2483c15587910d0a209c03c800f1d9a0394a5d4fdfa46e3f7c89387770bce17948f5928f24690aae92e92210556471291bd1c524ba449c910814d0286003c7668189246e023292ed2311f161ddca7494b5241d449e89392311f161ddca74920f0286088c8ac8613238a48840a6800f1d9a10fc0ca94f31e7243cc3c89047051a1a149b3884308460c9c915c4e1288548869188f8b0eee53a49078143001e3b340178035006e00cc018912723d63f7c79691c503be088c1fe80a32952456479c904721ab01e492e4827829a3e2c918828d0562) (ReplayFast.packedGroup 6 0x3a40728c38a94f037c0728c32a5bf307c34680589b431cdc5fc4d9d8c3a4e4a613c7590cf91dde02c81a903561ddc6ce8beb18164ca45fd94a70d1a4c5c60f8861035606a49948bfb0bb64f1c6078c2718253676ae080589893015492c4c2788964dfa3bbc0590eee08da59ac06308451dde3bb879327ca4b544328b3526ad1dde6138777006e3124004819119f9365e0d481a700a604da613cc070eef17640d481a7184e18c43d9886110ca4b5498b93e51b2e2fac5f9803d0eee10349ff8bfb097a308c0298c5d863204f2613c5ff0c02180c6ce879318ba365c6134d9da5aa2cd26cbc037032a0024ad94c5d983e317401b94f0966b180c30085ff0bb22cd460f8c27984e4e4c6164b35806e4da24b0c6432705016611b8c4500b236346be8961180600c4224819500121e4c9f292d5262e219459a83fd07fe36046c28d598c0a4d5a59acb351b0217649ff94e126ae33446ce8d590bfe18046d085f10d3e078496f8d96966b06a40d59329166a34cc01685db03c218c43038d5892c301644b08c3d83be078411a496192c235f4ae38cf692c301646c68237187a2582ae3c193035206ac04d88b3013200b2ae2c3fd07fe1192ae1c8b5016622aa61ec443187a3602668c6030c612cd602b80551a664d6465540599b1231140d581a900b2334401683fd1b0200f41ff8d85086e2cd469985e726d220843cc95c3180656fc6be55c388ba2582adfc06326c92cd61ff8d8507fa360401e8437044608bc6ac8d7d180601bc59a9365832a0232668cc4503be34cc01d8059046e4d946c4843503be34cc22b84511b0236142f38cd110324da29b2c1e11ab2077c6998373070a0a042e585e90352069c1bd854307024d9433484812b7e1cd438086c10d8635f41a38da1027a0cc465582ff130556fe6c081df1a660dcc2a183810aa21c146ce84d51afa0c7425f8301131d4d960f08d5903be34cc1b983850502172c2f4837b0a860e04334936528421b046ce87350e0635f41a3831d1b4256ee1808331130533460f08d5900de184c0d4868526ce137c2118cd109c256de0b68327108551260d481ab28912cd622287930f224b549b39429107e36743808da0951f1b94adf86a480b356dc6c0802f00b2300c02480471a6632ac2f384c1081e20843c194ab1af9016602c8615046e17a400b80190c861744adb8d81005e31142228d892626361459a8063088a1e4c3c892d526ce50a4a0c8d9d0d3e368202cd5b71b022a3c6018445005e311402c80531a66179c59a87931c4b4b549b44b358012064467b4059ab6e2a3c6018c45070a0dec02c8223056a3892547d5b71b0231141c283730a8615440248047050232ac26b84c10452365c1c281a706f6356415a95b918fa0a6459a80b3151d38960d580d71c4956de61e8236a83b13944134c3d890236224b0c73719ed08de11b89611b263114add8d810096300ca0e8435087e112461e541d8096300c02a8cab0316015c699802f18c356dc0f64c3d9b1a4c446c2496192c2316406d8c35a57e324a59fc7371a35220e0d58613110650724b0c2370aaa150c4b0804b09312586ae0823706e60e1414389610356036c0668bee92c32fac0258049008e25843478c55167e1c146334b3f986a30f462583730a860e042a88c610646137459f55c181ca56caadbc7cd27ca0022a7acc8929ea3582adac43f1bb9330e357810b198551360d594f4967f13141828b3e9883017c0b9944c846f310411b4961ab8256d462c4237ab6e08dc1b98385050e15540d4837b0a8606ac24c83fd005a078415a95b92b7a252cae0896118b1570612e82611a8d56f6ade8295052235baadec5550a96150c2a88c790526325aadcc1ab01a956de11b8373070a0a1c2aa81a906f6150c0d58d93188a365c699826309320ff401681e1056a35644a582991c4b035463e423786e60e1414385550352150c0d582371b2631146208d3304c6389424c4c418aaa06a42a181ab265212624b0cc41186630f4148825f129508de11b95b9035206ac4b0825f04c230f40ef802d257e17242e1935d870a0dec9ae496186e60e1414381a90356242c4b04e2587fa2586484802c846f0dcc1c282872b7206a42a5837b035631646b58e25005a077c2e285cb1a8e0974add8dcd2b7a379411b8959083e56dc4b087d3262e529ca568e090bca386c33e86ed2b7f1c143ac423783be15542a1849708ae116411b55bda60a113c2268236ab7715542a18405093156de0d5861300de56ea712d5b91ad631640d583fd07fe37346f2803d0c2601bc7128d4704ba179c9b195bd0f8938967128e09045e56daadec6852b77507ca0e4e259ad60ffc6f283fd1b9a00f421c85d91c4a01bc30981ab0fae49b4a0ec209283a324aadcc5550352150c0d581e1005a0ff424c55b781ca306a4a5c1a90356252c4a4802cab6b097c61e55b38356037c0668c32ab1b075cac655b1841e084497255af88060ffc27f47f58fea203aad6c7210c8e155aad5c1e303c20acaad4c55f24f5569e95e804d2acd56962c08717034a157c40155a38632560a366c3fd0802124235ec6bd0d9a1742acec241019256725eac57d0b022f52ad0c46908c21864972559f8abe0734ac848398f1220e2acec2c3078619dc8de559b8afe56662af81cd2b2f564496985948f4f1e9c42a55958bee4a3ca109593817a))) (q (ReplayFast.packedGroup 6 0x7bc66884bd05e6388409c877d034109e66fb88f308a238240578dcd086a09e44acc05b00ba30d2441c8830092306c0278c7918b1220e0578dcd11e610d46fb89591c1211742288c1b1bca00dc0318db5045a088c0ca808d1b2635ac3c88c4f0d0a220a4acc1df015e37344798df70352152c2a185510356256460d84531bca317470d84d5097e31d46cb8091033200b467095af13b531d66fb88f312b2306c0578dcd08a637943028c7498bb23cc6fb89591836114c6f28605015e373462e8c758f6632ea62ec1a9034e0c6404d813492b302bc6e685d903be23cc21a81a9034e06ac01b89591bca0ffc016805b010209e46708cbb030202343c992d5081a50a425e8c5d1c35256605780850c5623cc20e8464815f37dc057848318b102be6fb88f308b2306c4ac8cbb031602bc6a381ab03524ca4018844b1bca018c22b8e090c0a10d404687910d0a4d9c59a84df09c2338403f8d6b10860c9c0d1816692b302bc6a380571bee23cc22c8c1b0062112c6f2806308ae382421a81a9034e256404693e510ca224c70d8b3f89a631724accdf711e6116460d842d832a36d2057cdf711e6116460d803112b232ec02a8df711e6116460d803112b232ec22b8e090bb6112c6f28605086a069c59f8e1b1126218405790e7262e33840b7842d03dd2cfe4ac8cbb1bee23cc22c8c1b08ae38242ed844b1bca06a40d384d3026e05bc87349599bee23cc22c8c1b08ae38242ed844b1bca062c87348f391e62cfc4ac8c9300fa01c463a4d4b8bca0c14a38495992b237346fb848318b2036468d4c759bca10fc60d4c4f846e338403c80df1925256659f8959088a306a4acc8f300ee10dc6f248f398ea38244798dcd08862cfa479cc4f18b231d4704838503520dcc0d381ab07fa4ca41448d4b005a4afc70b937f1bca10f447980b312b1385e64981e11ad60e140d3837b1c2e0af414c88e7016625226a5c04b1836313c62c92bf01ae324a627cc751c1237dc2418dcd189e011460d8447167d313e63a8e091bee352c6f2937f1c2e18041ff84831b9a17640d481a7035651240618c55005a20f412a8d6b03be324c6a380670532010c6274da1a4ca4d8a6a5cc751c122cfc6fb84390906373263acdf72626379468d8737087e31d460d4c7981c6346a63ac38506e6069c0d5822f046201641418045018531c670d87011c4131560d481ab03c2020c0164c4fa8764d8a625c56507421caa622c1c7115d30ce3f18810827f4e4c09f4c038c3e50ba5fcc6ed09f92fae21f8f38846f0604273882681ab035402c8237188a038c06c8c0300e231f211bc0e901ce03845f580711865035602c8cf71872036c0728c7100e22fe202cc0d5046e026c02c8373034e0dec1f39399189630e211bc059046e039c02c82371897036c5b3d2bf18e108de61c80590e6e08dcadc80e1186508de11b80d516ce12041c2837b189e0ae415a93031895313e11b80d516ce12041c2837b257e4dfc1598c4b8452312c62a8439189d314e63a844318a531d66e1843d1b91314e21b8de0984f352c24f8c7493b7139c4ed4c2382ba307e37a8348982f113ca744c07835206ac1fe804b00592ffe3af8734968b0e141bd8b4496cf314c02c80e71a19263695f82b28eef4afc64b463f8d6e1a9206ac63f01aa304a31fc0592b6603563bb8059182e26341c2837306f618fc14080d5183e2d9c6078223056a127cadc8bee97f7127c63c40d581aa529c02c4bf3a5fe48f25b3c1df035206ac6134b45856a56e24a5c031006e312a06ac373070a18fc140898d03560e141bd80d504460ad231fc23700b21204a788059131a08dc2f48beb129619a431f81ab0352172c2e4802d168a1c146164b459816307c1c2837b16ce2d145f782b9052a2fca5a2d4b9181e182c1118c071846178c01e83f506e60e045fd831d03b2097418094ad168a1f143e6885726321aa42074bf398460dcc1c0822317f6301c18e825d06022cca5b3cc0b1846178c60f838506e60dec2a183810aa22ffc15a82932b722fbc0338da100a62fcc26e831f16ce301a6d0cbff17f652b493294009297302c60f838506f6368411182b504462ffc1498c2d0e5e301c0ef8c0b06e6150c2a88c230e6a252c02981f717e613745b3c4c506062d9a4a5c1a9035600b44a582cf0eda25d26d0cda117f550ee93282089b43179ca5685e7007a1f3498c80db26d22fbca5c8437181d263611b8643131a36842f486690c2a0dcc2a5837b0a8619f43af87350e021d626d0c77700b2305e62a80e5182d330e02995a2931b1ddc02c8da1131a039462a4c2787fe498a4c6c615046e190c1b983850502571c2a5837b1986309c2a88615035606a41b9838505024ca411b85f503be190c2a183810e0a135435285d10cfa006438283850ebe4a1c4c64cc38c2a08dc3218373070a0a042fa95c7035606a499481df0a860e042a887030e02135439a943b005a263418f8d970cfa068437686ef02d926360d481a7027a18f44e489d1131a330c47a543b8c2a077c00c943a9b431ddc1b983850502571c60b863d1b41571e0d581a9265210d49bf92df181e10dc60552df888a10fc6e14777846e1ddc96f95c7090210d49bf8449181e10e460555c7982656cc02c52df8eee112496f5303870a0dec0d580d5260620f2642c49f190957069f28865278956ce0728c52a9e3) (q (ReplayFast.packedGroup 6 0x30d26bec07b268935be02194c68ffb01bc3fe4d6b8ac254426b2c44528513586020931488ab01cc22a4d478ae648c26a1c56b29ed2176036885c90a7069c4294d33874e06fa13fc5f504fd346e1d4954a9a2715e4ac34ce18106443240dc0571035336e1e7867b04224aca65fc2e502620c7a65dc3a10aca1eec92a81b3297a1ea265ac3af02561b3c18f4cab841a3dfa649c58522b132362c583cd0eb132261c882cd07ad3216845904d20f61bfc38285e711e64224840886119a132062bb959498fb158cac84c79826231d636484d8816f0ec405b4335a49e1d0c39f8533066a1ffa638cf3f0e8131b61e58ecc98d714ec2a28c5d8d9253ea399c6c30e6531661bf836f18ab07c41414c358aca06d2613c66707e1304e375943897f719dc5bd427f809e09fc1004b458be22582547c0370bb2439c30285d9278e00dc430885f25aa4d9c206850d1669252e01a85db21cd0bde03082f691e74b5498b8e8689df116c277477780e603d40cc81688e5f187c33e4555860a07ba216c299057a2b7210ec011260905ce33e86ed26f50356197820a80a30354057848900a2304c10e8059129602bc4798173086a123c0d581a7018609542448dc706f6002a10ec09302e703544a580af091223cc247821d289201dc03a800b085a314c30a8172885b06ac0d380c304aa0dec6e3421d815e252c24788f30912087421683ff18aa08d2216c0af0356069c061825511e6314c3978d431b920dee2f38554843b02bc2448229085608743bb8172843b02bc4a5848911e6123c0d581a7085608a40d483730a960dec2a183810aa202740b7821d005a10b4382870309aa0c7427e8347027a05b40ce442d86e60dec1f488831a1908761b9854b06f6150c10e859b07d210b4686421d815e23cc0d4854b06f60e042a887050e0613f41a3816d151e4f04146821c951f02bc0d581a70186197c9ae8172885b10b449b494b8022011402c48f3834e06ac13f80c28e5f069c0d580c304aa371c2ec800b0aab010c397421d9aca002c7008daf19b637746ff860f207505ce6fd838506f60ad40b9413f8086179c9b14051815e014409f92df090256d20b9c0d1191a127c6ee413f81aa155405780df0912323403e92be80a304fc0288ddd02e64afc636855482e7155403e8c6c80a30354057805102e600dc20e8085091e08746814173890212244a54051815e0354244805101aa15540b988f312b301ec9ca421d88c21cda0b9c38506f60ad40688c6c80a303542aa80af02e617a432180510cd2122413f821d015e122430a86430d020a344ac82b118d92566057848900c6359462c87fd2526531a10ec0850439014605780d500a2069c0d5866701852096010938a8eef007c01085e90c8618542e8867d0a960dec1c08551151d1cbe9b492cb26c515566c4813f815e122406a405180220164028813f1b0211140088059009a04fc655804f1a6601446c080651af904fe0088059009e01440178555027e1cbc3bb882500c625645fd8c35168a309a61acc851ba12fee0088059009a32fc24f8c6a968b26340c493e70f99209606f8c888eef00449ca80588e5f004402c805125bd04fe0b9872f0c36004402c8019015e17a4321813f27051cbe3bb85550022016400b8019015e05cc2f4872f002235846b78b4517f51dde2aa801100b201440b980af0406018496f8777168a56f441287910d0a500410486131bd120960088059009a00bc046818b10491dde0088059002e00642f4872f8c8618542e8813f8eee190c00b801906e6150c33e813f0e5d1dde05f86688aab05cc00893130aaa004402c804f009a01443bb498d8bce52aa3bbcdc7196a002c0328dae8aab0044a3a817382e611240b980d5015e123c61a417382e636340748d1282e705cc06a80af0aaa01f42448c708aab1ddc0b98555015e0e141bd898d1805155606a8c7501be1a342aa477782e603543bb8083257e31f406e8cf68eef317404180df0eed3176041944d18ba31c66c48c6d81be323262ec489015d209665580df18d51dde95f85550d1a31f22aac5550a96150c2a8877682e7035462e8c7502e600dc62c80ae82e7021405781a7035605cc24480c3104a095413f882118e208720b9c0af002201340b992d5104b3df462c417398f206a43c98825011a037c074816f1a12181421184e1257e0594635817318d931e60d5806300c20174a7a4c718f06022262ec0d5015e31746384c75815e31c62448d8898bb02bc34684891bf53166244848f1b8d1cbe2a5837b07021544352872f0eb1313e10782b2986b11146e44c1ba5c61caa4acc9591b71207e40f946893b705740ce4959893e3202479cc8d093e37ea441c1a71242072c470442d834e563213cc1a9035617242e5802c815f23cc6fb82791836114c6f2845d1c1202bc6e688831a8e179c21a947d11e637dc13c8c1b08a6379422e8e09015e37344418d470bce010c21a81a9034e1034a5284bd1976011c09e82f3051509e613c8de500c602bc6e688831a8e010c4798435085a33840c0808d11e6021413c80af08ca37946e684350f261e4496a9367285220fc638442d885a324c03c92be885b037468d4279815e37344418d47008623cc21a895904f210b4046427984f232ec4418d471bee23cc2288e09010a02bc6e685e7008610d40d3879327ca4b5498b8865081a) (ReplayFast.packedGroup 6 0x530c2fe8751182615bc941438187022ae2209c71d0c9a199432f84128ea70b4c1ca875328520f7440587e70f5d2d1616e89a695730e54a1483dd101a49546c092411571269e16993e68f5f50a49ee80d115ce2c1433a8f6905420cc47c7475385ca0f341a3820327ba2b9c1dd93390cea202c3f382a08e9b49045404747a7ba03447c886498cea2b9a13cc30f04f216dc3d7448d84064cf213ccb2f15ee0c3c246874f0e8e1c7413c82d32576192431e839528520f744069255134e1c32324c2dd05a610d419382e5068e0784310863d0c92421c84490810d36180c9e48dc88c930e5435d89a711361e3499c8b3912fa195470d85d1015e2a44324946084f31d3c3a3871d05a609e431e83950cd60b4ca1483dd101620b440692550e9a1c323a8c04d28c91d3635386c90e5214ac293856117020324252427987560b941a4834700fe07c46c0863d06361b2435d824b2b8a08940cc874c849718840f08b450ba2092c1c58289009a09e23a6c0f50c7a10d411e8099026e069c1c5939107fa3212246ccf3091a0b4c98a448d8c7a1c4435d870f0ea61d44695848c8c8f07c4190448d8dda18741d5871d252e0e5435386c9091a1744169897d25064ce42ac9504891b0eac38e86430496191c1c582e7062212ec1448557091a121c9a24325a1b6433c34490d6861f1d345978af7061e0c9469244138e56304c2ac9282864b315416983950dde50ec1ee88110f461bac38186ff10760f3ca52832503f252aca6392e50826021411282bd018a03b2192d4a70649529649d8c550dca1bac38182d3079e1c74a5e94a5289b0dfc1b883852899529649d82d3072a1bbca1d83dd10221e8c37286eb10760f3ca5694c7294a174401281e1019a0af2a63c20f012608e2a52c2d325ca530ca6382bd044a5292a63c0c5298e021407654ad8dd620ec1e781df0456087c60982bd298e01f423294ad08cd531e972930908ca119c240864aa97b20ec192809b047a08ec0ef95b118261194233824f295b1204a614325864a41e47f481831439104e2098464a9570dfc1b8831ca94f07e404d823ca94b119c24084649a4b0b4c1e783951d9a50ec1ee880d24aa520c4d3c6a70d92269a62ac30f127634942de85b918a934961e787570f5a50ec49d956f0a96151c16983950e3a34941ee8c13101a093c32592550c9a1c9ca3ac6a728e318f438842e985d21a924d3c7270e5219542b08b5a8e9b2cbc57b8679061e1d343a389a728ea19a24d3cb2f15ee1d343a389a7221b18e4a38481f903e35824d3cb2f15ee1d343a386790cf60c3c16983cf0e3a44344d394838c7a1c32a34c93b0ba1269e1ca86a70d7649ec32a80af0e4e349444d85d10f1a269c1dc83dca4f725944b385d0a21b1d1c1e78ecd85ca33f610683468e9b0f3c3a686790cf633f431c86c70e2134964b292971c360eb447e4cfd927624dc2e8474d85d21aec7f3430f8e9a33f418786650cbe19341ca871d1a4a1bac16980870a9649e4a1d83dd101a495439587270aca15843538ecc861f52941ca8cfd048e443438e83cf061e0b4c69286330dd6021c2a5927928760f7440692550e1a2ae635386c90e521ea42b08ab89a4b24ec1e7871d1a4a021c37f83ab079e1c74a348c130702077c18e4d258a96529a67ec3ab079e1c74ab787570a964a5c49d8cfd0cbe19946094cfdaade24ec1d583cf0e3a152c94b8757048e44346798c1290771bb441d4cf38b7216f42dd8c558d8e49ea47fc2e700591d361e7871d0cd619ec33c94830e8e1d3462a864d0cca23fc16a805091ff51a494182d30aee23fa62ad4a50e3a0f3c33c867b18aa0aa4a53838119fa33cc692834706622c12a53c93b28d1315612383ab18a952960ff86390d8e17f2a41c2d5290523fe1ca88ff0aca4dd2187c2470756069c2bb80c124ee0a2418781c2a9070b4c84554758be217a438654718d8e1c32a34c3ab24ee4a5c17485d0a8bb046c016478b8f16204a37cc3cf0e3a1be437b944da52e51741c5543b87722c12a1cc2c7059a2ce2a14c3bb285150be94483dea69f4d3c83f542987722dc2a0fc8250ba2009c06743239c2e0c8a9f6c38b252e092c2e853e781a23d049eec0c915cd4e4e0118168a71715dc862937989124e7a932d26503dd4d9635185d0a6bb15dc9cf848920fd4d1623493dd08bd3b365908ecd15014c5616e908aa607104424852ff8262070a965c67b0ba14afe1639338a527092ca61527b8e221c2c31c8c12a4631e341ed515987620304143510d8cf2530a83dc2d5211540ee3c683dc9a8f0eb46a34f47875604c406081c29e7f04ac26d4ecd82623882743c5652b2117f620985fc9c43104426d4e1b90921594955959084371744700821b068d385e1bf82889c13079c1344e018dd21bcc2e84dff875a0f826fdc3c32a7d169e30385a69bef1c5c7a34a8f88722a3a6f4c06126c9379621f95be98c300ec630428b8bce0a2a6eec44327d9374622193789a83004c6a04cbf8d9232fa6e6c3c3256d31e62b98c789b93175c66845558bca15526e3c3cd2a9d36e61d4955e9b6b023cabf4daf896255da6cbc1c92b51364e2c3959c9b1b0ecca694d89873249ea004c031001136061d594d08937112424d47198086520a020c04129491a76033941e848b1c6434e41dd83ba091266dc2d519b5324e1e08c928e670ebc3994c358742))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2246cb8104ca0eb4125877315aa2b9c5969537078a32fc597839f04820b0c59086550ce61584246888f0e5554de5828b2f073e1c5412082c30ce64f24b014b8184962e049a0d34105ba4f9aa1cc3cd2a6d1cb61cf826b191e1cb29a0d4392c0e2dda5c0c26517024bfe3618d12970309941d694d517014a8618e838b03ce08fc1334b81965a092c13283ad15aa2e041cf8ae70586090459786550ce64bfc24687dd111e4d04950872a891b57a438a924f0fce4f2439f829b160a1b4c24652ff8ce609041cf871506ee0f1418e8b0503ce4f243ee9302826304c492d4b8184ca0eb4a6a8b80a54302ac2b092ff16412e061258ad515ce2cb459782c3073e195433992a1170157ae05592ce97031a9c39685610d922c82400c235047a01d497b47e5808e04da132ca812bda0ebcafa824b034a58245c096072bde0e74059824104ca57ac16f85750e72193413587e50fc61f04ac8852d2bfa0eec4005607858e0b0c5a94b81ac1257b41258b77072650e4b0385750ebe2e045c4880d29e15826af6876d2c0d2e061258b39073a1eec9688b80ac0f57b41d795f52add1d4e3a9826aac0b17d495d55f7abee1caab01c6552c0321b434a53c987861f9c9e454f1877a0f72132c39d0f721f740d894f104c957ae1ce831d063e079c07f95eaabff090413255ebabd606c2a78c0ff29e157f616f82e50ffe0efc5da55fb8f1e0f72ab1c3c32ac557e62b78490abef149c3a155f58d8657b25e1c3bf07862f0aaf9c64d07e157c6447924f2b6157be1258ad4abdb092ca8255eb8ea60992a7dd4fb16915416a828b2cabd30f0c59755cd95aa02cc5404a6d94da0d54a938bc294db549c536424b8496573427b55e7a5120f6aaf2c0c901d5578e12382d50505573e2b195cea497161c92555e18ac60e4cae7c10503655736361824aaa3b0564a8e431186fe0c4414155a984f22c425ecc5c30b9219f23a6c6210cfd092eae7824b078e5732125c24b2b9e1d341e48b108e9b092c3a695a917b131661d088908e9b2cb416d8c590e990ba625b86e70d760ba2aefd07706624272aeec2e50689576e0bb8e5aabb3223caebd24f192552f68318f410532421262cc1f107560e8462c8d8106361a9c07f87a92556224262cc56507420dfc62c92870c9a52f2ae7c24b2b9e0eac1f38b10abab011404e4f478ae63d1aae9cc9d185a035c6334b5b96b63c4aae8c76707d5573e16d95cd84962c42ae5c2e50dde0d1aad4cb770ce61dccad455c98c565292ae3c63d047156fe0398168ab7b10d431855b9847a08d4ad1c0752775092e1e9824aab3b12fc8d554a58c9a1a62125d241049549c6a559270a5ff15cc97f546187ba202c94ad24f256d092e169824a99ef0b94a1492790e3e5672560c3b906aa0f6a125c24b28c22b045f3c393248d2a7e07f95a2940f4e1c359424b965e092c38e83cf140e0b9493c8cf70a961bbc04382a9068d281e125827928762a7c4068be7140e0b5483c4be7965a0e5494a424b875609e45f3871d03e2529417286ef079a50a46c0831b06920d1c36486bb01ea01fc09b816500321634125875ca94b0c3c13c8a9f101a2cb41ca94a515012f9e5f38ac317120e54a52880d267156d617380f506352a7e1ef83dd0726281e5038355153d56561ca87288df71bec3ae4279ab2a09e2ad9cad518fa2c8213cc2d304f2491c1c98a80ab6316146e655a98d06436aad1c0ab03615676172927907961c8410d4e178d9204ac1904e0985a6491a5b1c3ab1c2e0c6a5adc0d71d4d09e613c95a32ad655fc5b182cd07220ebc3618ac301663824406959d17860b9418f831d16b6079c3df87e304ca0d9c940559d8d8655fc5b18ac31c1220341c8959c9c1302cc1668391075e1eec968857516b63822ad1d58704f156761dc9280ab2b048cab38278ab0f1b0c27b557f8d860ebc3af956f8aea1cd213cc2791659553e0598ee6aa9707dc18d4b5b81fe04ac0d981b10ac602cc5ad4b81875e2ce40598c7d03622e0407f86cf1c131ce4190864d1c1154fe093831aa56f161c95b55118da61c2a13cd48f04f1541e0b6819e84f309e4a82cad51c362a02a7dce1b153d53de126838aa46348c4453411382b6109c281410f8226000c08754f58a7a153424c54d38f760b34a6954f183ce0c82a69c80d07b953460f288fe99ef33e467b529585aa4a5213cc2d304f152f6055872b295b4aac61a427984f252b43ed907ea52b49543dd8565186a1cac055864d252952b616a8278a8d319ec33c9468a94f14eca834cf799ee49e2a52d2550f76224498ac7a901fe4c5213cc27928cb0b4ca30c395248d09e613c8b2ea8530eac0ff86c706394f2619a829a8f171e2c0765341913e2b52981c6550482099a13cc72305e61cec13c9302a62b1a9c323530381a24f742558f48a4ef2b547438a809f1f12c49e64f6981564d02692c5650e5533ce2b092550e553216315869698ab06a417392768f5f15941d087af03652d160fe812706412ae68a9903f065e46fa096c12d2b251ebe95587a88ea71f8c3df475181a24f747a14747823604b401645fda5120f72209c56f26050e0601380cc861f0eec5734279861e2bdc59782790e8e2d141ca82d30ea61bbca1483dd101a495437f870307560e046c081f106fe0b9c1908413013608e49dc81a088271d2c38e92970e061bfc3a484130512) (q (ReplayFast.packedGroup 6 0xef4b03546188a60272a2bc4ab21894a563459224a4bb515c11942ef8e3e0bbc1c54b878b8a172c33e4b698b9a00ac1784a918d5e1584083925c82a7054c3e880ea82a72a040fb8af701d6054c573823f2bd22c44163839907660f7440686670f764bf45a48b20847f0b6ca864153965e054c11f8a9107260f4c5c381f716d21dccb1195b3213908fe0fb8af702a60c3c1c782c728c1054e59781f715ee03ac573815316222a0416d83a507320694af48717165a2c142b282e1252a30d4055962b1142495411f8774ac5757a495b41539622053e1d282db2951001e0a98007029d58a636084f6aabb22443d480ff2ab909e6170835104f158961c79246a5572d249558d6aac470ef494055e786ae579c6c4561f83e6025411e5295a52a1ee2ad9d27b1019483e2b8920eaa8719c433a8b8884cb042c13255058b6e19faa06c14502112b0e175834881d72b54aa1940d15560b340fb8a97072e03aca82875f15862aaaa06d54301d6588ca06875f2a0950360599627281a5894b0880b3073a2cbc1de83dd1016203492787bb2b2206c4ad9852701fe0c0c219961f210d58961ce80b32c22589ca0683df20f2202c406924f0f7656440d8852701fe587e59795b32a3610cc36981a304621c32a06d40d06ae2872a06c1f72c3e5032b11d543162103ae0758a80991310fc30990f281d703acaa18c892c222c44af6cb052c4e0d4483c4c89aa0a03acaa180b3073a2c44a1d8b052c4e0d44644880d0f7606c407f95ed2c465892b13c1f715ed5896059839d06a2322440687bb0362587e0818a1cab9b10d425546fb8aea1bea075d54301d6584484552a9846a4aa411d40eb83ee03ac57b46938d821c2a075c0eb2a0a0afc2ba83cb041a02cc1ce81f71df64274349830305fe437c83086bf2c3d1a4e77d81b11f521efc02688712312030c011824d027a0af436095cd0cd61cc4315864d0d25588eae68231034558869238b96aa8754143b69542ac3f013c100554381d6550ca8240eb81d62b5237dc6610d7e1cc21f8c3cd0df509c62ba83f10e6a196c330827081d70b440758a80ac3b18642e840eba7ba02cc32480eaab9b1b043884bc38d821cc21b5c7f106d52dc65e18b7107822e22ad4c63d0475557e1e686ef0ece1d62aaec6a724b553de57b8351160950367748f9b26370134a06527b874249ea97fc2eb19552b0e9238ac2a58f0efc339858523d54aa602495828f030f0419dc65505a25492084c3c10db20cec6494101820204243c052a1900e226c393528584320aca151c2a3085d0a8633991c8853b0a841b3829c847f08fc98d872aa4f71eec92a889106061ea23fac7f510a11b1636286b9259549de2f586d08feb1fd41eb4bbf860a1ea25a4c3990ac6042c0d949f387720f6a37cc3a10aca1eec92a86f88e93011c09a46f9986a4aa439546b18f7606ca13cc3d7250a0c22132d2c70615092e36285d083ef092c5a483af03ee15e413286b107960b9438d81a728564a5c1068bbf068e4bfc361831d2c2207e437c86e90de6380493d89bd265e27ca0fbc2650d620f2c1728b49075e09e4655820d068e1b0c18f831d03be07e40fb934d0ae2493432d92768df31d2494186f8a4ef3804910c40307fa1352536c3af244109e6125826516921c6c1d786b105ca0f2c950955d195649dc13c815902aa26f44dd8a6d005a30e4a7b52a1a64e4a82358cb492afe2d2436186b104962d24aaf92bd2b9a3ba2536cb5301662aaa358cb49075e15d439c864d04965874358961114d9557e5a4824b0aea587435883af0d862ffc39c864d091258448488a6d94da2c4235ac3af2abd1ac6b0e95a88b531ad42d486b0ac3b2d2413295ef878e36e2af6d5b3150154fe1de94e4aa470e4413352cb8cf24b2a135c39104d553fe968826a88c74e5403e807108c553ee008813692b30ae44ac82b4a683009c00c80c2a5434d0406181ab071549de0fb953ea49b0ebc36785710e7103ae92680ea99e715bc24c854d09b92ed6326952496932cb41328b4907962ed410695ca976b2cbc5a48265079633cc1258b11072a1dcc6978d2b2c220b945da94f115aa0eb4406865528564b4486b960925412ed656a8b1124ee0e7c5da4cf3969209945dfc2d91e592ed694494f09693092ca91961129fe2d245da839f28761954a7d83dd1a8e20346798bbea9ff092ca9196112c3a57bc1cf95ed1a8e2c4450e8b2128760d5432a856129fd5876ad4952384ca548cb0dc3cf07465742a91c24b2bda351c5828ad5165e2c841e0839f0caa1584a915619911e1ea2b0bc3c12a49585612680b90151096e12d8726ac2717bc2f58320ac230b4c1688b52ac1f0514593524d8f3e1e84416924cac1b12c4b05c41125d158262f88668ac0f48c43a15603841a08d2afec39f05a2195444f95f5991e1c9aad5c0cd2b55552e2fa86688d770b9436386bb043550ae390942aaa6f12c42b7841109a951762df8668a7cf15bc92d534186fe09340619327809a552a5ffc3af0d862ffa6ffc56f264d2e06361875f1a2504b62bb83ad02592ce625c855684cb092c1329340891b0e441ee426584ca1db45c042658496123416e826505964f9a429cd47075a069c2bb948f10a635046ff426584ca0eb41258b8716720b4432a848d05ba4d74841448d891a1d9c5c04dffa8ba37fa65fc6550ce63862098c6c90ae6) (ReplayFast.packedGroup 6 0x8a43f0475b8542422a1f6c2a101a24f747b242a7874e0fb2150c29b12f62dc45ad83cf05420a9c3ab82a9055e2c14387863d046212ac3fa80dd1d850a9e49d93a7274a0a6c1e782bb05aa0a3407586e516d24d7ca4782a70eb6036456a8b11165a53dc32a96488eb703ac14d82d50aee0f3c7c4875b157251c404d900a957312ac7c2475b9f0a12ac7c19470854f15dc16a83cf28260a9c55c85470eb52da637583cf0e3a3d6a55cd27302422ae4a38809b26052ae6090927309560a9411c808f272a1c440de928f09250a9640d82010bea1242150c29b16b60f3c16a8b7112f603ac0fb82a10eae19ac1528ab915aa2c449e5943b07ba20444388b2d0caa1a5255cc3cf034e1c741da8d130d7e1adc94b838b16d24b2a3fac4ab1b190a865ad828d05360f3c15d897b16e20b54369871d01d607dc375893b1eb62c147b3816f26be2b5458893cb28760f7440692552c4e2cb41a88d6b0fea1954b258b210282471c0928ab909020a829afc29b0dd618f4113822d04624f6c2559153001647fc76191c1806a3222805c2a9047217e40ef92ca9f071d6c7c885450d123e342e384812aed3d9e0b387e71fed3d6e0d383b5252e09c274bcd130d820ed4694802b04e139b68f084451d8536367c18d8d1ecd38ee1978ff69b1b0cc47ad4b7185360f3437787ad16b60aa41a381e505da1c3c31d946896b725ec075897da4820b724bdc0eb05360e9ca6a47e7ac1e2872245cb5b1ed50a8689c91ab2382122c7e140eb81d60a84b2947e1a6be38ec0738e968e8b23f40e589ba85430a8414d83c925b519267738e6d01ae3d021b5d28326ca155a1a7c1e50052007c0b2834e85e30bc41c542a186d60a84a9e829a85430a841b5d65301d50a8614d83c92aa62bdc5968ad501d62a041f782d915ce0904b1a8655057e1c5414d85650166192439682a10d4e2c14377870a85430efca6e429b965e0a843a882a106d654d43268745077a0a6cb0895248a670e64299474585362c421b5c29b2ca60daa299c56320150a6e9d482a12bde0dac15083a91b1a388cb2a956b2a6a193495e80ab16e20fbc15f8b052ace045407f95a71a26560c353853315aa0a6c4ca89932c5914ce15096551a263634ab592bd2ace0454ad3958312fa25ecb16429b872e0b8438b8673048254eca6e87dd0fc214cc92787e70fe21d1414d8331061559561b582a12bde58d41d48ad52be6388c58283c10e2e2b9c33982cb29ba2bdc361956ea9bb0904170839729da0364a6e5635834a2a026c6c2a106d60ea41f783eb078a0f1c57385a5160a344ca9a8d8d2ace4af4353864d15aa03fc05596350d862bdab1ac2e1072e54ec3f08a1d0fe258d25dac57109a90a8659682a106d62ed49209652abdb17c43684bb58542584458883bd2bda2b52090c57702422ed297fc15525fd594e58881cb1501205640a8c92abdb1954a9242a1a7520a82a82c6c9296d0a865968ad505420e7c1f782bf05b25412150c3c52aa62bdc32a83ef057e0b6457383c30542309c43795ecac0309049635505960a541457354ffa9fe21baa82c6730e2e195412093c92c010a861509505238d4a861cb825906020bd495056518dea0592b27c3a9241d59361b7939e86d70dac597564b85520a9c113822523923dac8e08ea701ae1a24b24d1bf2c433c4c24491c6976b02f40de436b86d603ac5da962096870e3c1c88b42976b0ef41698bb52a6958861b583d303ee0b4cb248bad072a5882b24c36b2c8f0b4cb12547783b651dc103564584f60b72b21c80b249e54fa9b8c3950e552e2631193708eeb09041cb877486d72e2458880eb27520daaa89c0ff06150dae68983b527ea483ca89964306d558b61da80b92c59590eab381152b4e4af40fb953504fe0ed405c8937127658b6138802d19f718d4047821704710dae5978ae72c4e58b438b8b710d4e2b545908a1d160a0e5c120810706a60c2c67d836aac6b0d4c185562d85c22c12a89c3b51c45163e2c78556a607560c11c4d29aace569c09d4b8996224ea459680eb074e4fd40758ad505a21954a898b71160a34a4a928b889a53589c1708ad50e2a0b441cf8655048234a49815513aa2603aa17dd2d10eea0bec13355ed8ce61a52613c655073e4954613852f0e55541695d86432a094c0eaf594dc984f09041cf871525a21dd417a93028ea30ecc613415386ae50bc6c440eb81d6054cb1a87512c860b5458882d32bd907ce0f9962cab57009400f95aaac870b541e78247041a31b4b0386ef068e0d2c0f2807907020b541e78247041a31b41a3834b06de0bb403c92cb272a07d4140563787660e2aa5fc4ab231d2efea0b854d134d1d463a88a80814f029c4d3475183ee2bdc07587512c6e0c3c1d9838d05a60f744068b2d24aa1eec1c6927b112241e4139904e91232efc44847f586a21fd24d3c56f093252fc24b4751ac6e1d444d3564185a60f7a132c39904ca2d22b1ec025003e032a3a8c0eb02a658f43a8563f80460074067563d8ebe309a3a8c751150158ee37693fa8ea32cb40fb8af707420afcb1b830f07ba203493d8750ac731bbc3ae5637962258d60a980eb2c670e9416d83ecac630a7c3f687e90a661dd2b17c64d050958b605f828082a72cbc0a981f715022bdc1cc8b112c46491ab15c2ed068d588e1698b1086130b84184560785aa08341e592b2ab67))) (q (ReplayFast.packedGroup 6 0x120c21a8e411d263af4b4782bf045a46fc18085e500764d4c0f7832706520cac19787c50f921f2c73486850f361eac99688790ffa0d7c01d8c2f1856120476782630b52028414b80b503960e4ca6c45a988e60a346168c311ca216a472d80552842134427c94428b53130c08785a9035e1e2c99c5353a6a6210ab48c4e710b60cbc3ea93d5000d5a3e7208ea101ce3a02b10c7032c42052aa1ac4830452088c11391bf29f21204a1a9621832a064c7405435a86a10fcb1054359d423904767803b029a0c9c06d8e51286a1a2c7685621a30a039479054f99da610fc90b51cb9d8610fc8ff51c7832a063472d51bf9d1a10fc88a4fe385fe0c047f15139a30a10dc8bb5103888a4762789c03502991c6621b843f1d65122e27791148297052c38c87031e263a9c21f91bf236e120c2454f1389de08bc1188229236e440c8b4913900de184c8df84810906471c78981ed0f8a1a14104869d051a03447b5482b80e202720a5c7030e3253e475384ef236e18ec38091cb08b658840258229227201bc309968f2046137c0a5882b02de1fec04e823100e208248b482911ed55a3e31d87190e0653e4753804b08b6508438091cb00e6027411782310332440c70b91691f860fbc18282d31721122e042848b297246fab3dd25b27b5588625e84c3284201547e1559d8dea058aa7cc7030e3242740718f13090646fa8d5c32729f11c6638187191d4e46ac8b480e9213946ae38191ab0e02472c38c8ea71aca20843cc80372cf6089c89c8061011a064484e47198e061c641189168a713184c9c447198e0646fcb3d87030e0256748d5822f22061c6412f825d2c4159ee38191ab0c2e10d4b3d568da36e10dc8d551a1a35a10dc8d0568ba3c210dc8ff5689832642b2b43c6b30b5e52829c3d38703dd39860be8e60ad0b01dc9895683a476073c2fe542985ca50a2b40c7bb2cff213c91e5561877a1614ab0944cacfb15a4823559dab3a472ab3dc437088a3a9c21591b6a29f453c21b91448a7f153429f84d487d70fac71183c90df959e62c494c8acef064c73c4c718b0231c2b3ac56f09a959ce0059227060246faa7dc01d29f559c6b388195088a46aab38ceb31d4e10dc0c18ebd0f2e39a2b37c56709aa15142cf566da22a10dc88547358ede1cd2b35c56724b50c8e1d581f1064525ee0098011012e25eaa06c2e1281959a6167848caccf16041ca8595109a213c92792552a361ca436996658d4e1c32a5bc2e5296d598e1ca82cf0caa53f424656618eda4b5aa89c6c32a25597e16783d8acbb0d441ec564f8eda593ab2dc3cf0ead596630c93daa987196ca6146cb8cc21b2c39c53ad8e2e09049d68dccacaf0e640d9534f8f1a0f7a76cced9269d379601a8de49a83069c6a054d58726535295bc3c3256d155601f85549b2f0e646cb4385870a01443268373050d051e03c8146866b0f0419a51eb878247aa60dc55d18350bbe0d482eeacab23840e488b2ac971bd427e5649a51e0c6ab1ac39f0e5158be2ae855f120558b61ce81b4ac570574a1f562786da0d22a6ac39d29a9588e57e8c9316294a6e08b929aac2324840e788e0ac1f16042be8b2aabf7213c2ca55dd810210c2ad5c6270ba13bbe594850916453b5e5878e438a122c32324c6491dde390c0728ed696b328c428d8b58a01715e4ab383192a25192e8058f4884a309443255577901a0f62aa9c39d0365544e1d7873898e331c42ca437786ee0db418e54f78b020ef499554bf83be52faa78c5790e7153761de8df6956715742af8ab2a9ab0e845aa5303896a4c0a5a2c4b502d91d1e3a383e086230eac0fe8b4506220c6aa68c393036952fe0f18282a93b1e5c38654698aba156c4f0544d872a53c2a0fc64d00a14a6e25c929aa7db18349aa53dd8bd617bc18e53ab8bda50829d2c55d0ab62f3a19ed3ab06792f8655e8517141529565f08a550a222f2a5f0c5170a12295a534c3bd173d298e5348a630a222f82534c5170a1229a241bc8370e514e4e1e283c70a490c461d583108d7b0ebc35e8738a6cb0eb4a68831f063a077c3a3535f83be52729a1c12b24713d9e0ef8f66a6670b341638948a6070b9c9a1529b85ce4cca805d07f01be39d27c4c3ab27d93e0e2ae855f0ab62aea7b3c1e104653d6e827826321291bde1e686f72c553bbe06f80db1c6d3a5e7a48eef01ae39d26d7c06b01a936362c8929a97872dc45e14d2580f201ecaee48ff875a069c94b88ff07152f1e3c783de97872b341618ade97731a9c5cfc3952bf656525b8c2cd058e2b1a5b4c591274d006e00d93928d730074008813c84971ae412547dfaa761f7c6e64b5b8ae22f0a55cc3bd165d25ee97581a28feb0e843dd9255186a3494055962e8fcf1a9ca89475b8cea3d82384c15904320d2a1f6c5e90be21c22075c0eb12f6588a153c7e716090a862b98dae853758f4a0f40eb81d60a6c15083ed079e56ac3ad8d130d7e1adc15394690ead0a9e075875b1a260a6c5c083ed079e0aec15095ab054e1bbc375870115721fd404d95c516d12ae625593db22c245e48c3843d17722f1c1a88b9e8feb03ac14d8b811d2d1d6e150875b258a52fa217c20d085e31b23f0c07902c91d6e14d83ed01d60a8415386e50dd61d6c9d3893b0fc252fca38809b247208f4a4781250bf21b423f0c3cf2b561c7431e863b09564b2ca268959056a) (q (ReplayFast.packedGroup 6 0x18745198c2f1b95369e1c3837d056a383424f8c9100e2033c0518d7998ae039c68b4c2f9032385437f8e0f0bc630ba6aac19901ea50b2633c61d0d0d28ce390871f03be0ff42fd85d090ef08bc110822b0e42154c1c485490a82077c1ff88771b9628cc7088b890ba617e47078c2f897e101a519c22f044208ac43b8dcb07ea0ffc6b48db30e421c7c1be871d0706077c369861106620d1c51985d10ba617d42fc8e0b1c1e1a6c6178e0d18ce3276146868698cf35a4198861100ee081c3ea8847299e1b82617c2930c8251da519cd6906620e1c1be861f056a38341498b6d084a026c5b78a3309d2063466f8777197121de1ff8d691b661c841c385530e3e0e242a4837d0a820e0c0ef85fb089e2e242e88e11068e187c19882b51c1a0a4c5b6479b8e421c7c0ef879b07fe21dc2fd85d10c3e1a3c3c5c68d0f16386243bc3ff0e421c7c0ef88770ba217fc30f93c510f31a346e948778bea17e443b86070d1e35b243bc68f264a38723cdc79b10ee30bc43c8c6729c23712633cd590e421c7433e861d288e375a617cdad1ab236aa615c6050c0e358a43ccd631ab2357a43bc7210e3e077c1fe85fb0ba2187443b868f1ada12046b3487790ee1a3c43c94471bce12046ef4879801e120470148779b7e33442ea87348f371e6c43ac68d1bd51e6e346868f1c3235646e9878b890237f239acdb7090236c238cc68524da35c424f8d628b5f378c6e5843b183116a6254949489f30ea439a44f584be4d8a277c4bf0bc61aca265c4e50c1e1b8214fc3bb05920f741b1829e891719cc6fb421d873e195460d4173875e15aca9440a1806e177c206405982961c04381843500b202840b9822f046208a48a2915d21d644d48a78043060253143cb87cb201a4cb40c1835f07aa41da0b9c059086a1c0cb38870300b239b438c80a102e6087411384451d250cae38c91031d79087638187010296016405087191cda05cc222821d1da63a847468043060253143e5932d06560d7a0b9d1451d66476411394b922ee037c7ba40a18e061c040a58059086a02848f98173046208b438c96711d66442c8ec80350f2e13bc0a64173a3c245dc0b98f750522122c06f8eb289175a248f9822f22160c04245968523b1122e3fe87d5265a0d7c1ea90ac82e747cc21a94b923b21c6411780712cda0c040b9848b013a132c9a984ef865e40b2265d17723e60fbc856819907aa136c1908fcb09862e4a245d1f3008e025426d832127463f2a0b9c16f031a02740238fca81431c0c380814b00b210d4222843701421e5c75e9217045e178c25f966d008653143e69319081d0286381814b00b210dc222843502e60284117822d1cda59c47348ebd1d4252e4197806b1ca20a4410287d5265a0d74750832b87aa3a020b9c7030e0210dc2229217244e5a1476940a18e06052c02c8437097e0284b3690390602122a050c703029612fc2f184450142010c18094c509161f143e5903f1cd21a1443c94b904621acc79d90170b5e1a72050c703086a185c2158e8c80b31c0c02c80a102e5087611782231d2505ce8a98229299a472a050c0a100b210d40a5863b0e02185c38181732396012c1178231284212f47029227001659cc8ff918f043a132c245903f06561bb427c84d108f211b4911867d2529122e0c1832886571ddc19393530326431210ed2271fb206342aa87cb265a0d7c1ea90c482e701643818e050e061c0402c80a1244e05cc21a8797207e052c31d86170306002c0ef9495097a0ca41818fd927b60ff437384f5043a1742194c32f06b61fdc194868510e905ce0a5870300b210d43cb903f065e18ec18085e509de05cca1084bd0652060c1ad43298ff21fdc43b86852d0d087623684d082e700bc02a91c70299028602c87031c0d01661fe84350c76185c3818483014252e4195805906fa0dd438f83870e42327c0b985d11c5a077c0f084810512355c6bd82bd1c4e098c14c894880b30cac05094b9086a1e5c241814b0e021c0c10e8e3119d632740c194cd1af20ca4616823100ee0162194c32f0062037c0a68da7045a355210ec43501420ca405084350c2e0872195c0a109061c0c19594cd1e090cae2418703029610d405087971dc2060c63387011e6631a41978329005e015c0a68f0086530a5c31d87010c2e508423f847309a259ea14bc4f526f50286241814b0e021c0ca1a80a1045e08c424082971e663c847808f0f1e5e3c1418085e504be07ac3e2868505961ff214bc4350142012c240822f04621c0c380814b286a0a5c8ae913521d6456c18081ed0f964cb406d8f5d00e202740b782d306bd0a5e050804b086a052c3818297032605bc0c193611fed0a5e0508483090208bc118828502961c0c14b803b0072122c89490fd1f620984b48900503320fbc83083d5144d0a5e31d84350142012ca108483090208bc11887030e02052c14b83292336039c86f4329850a0c04a62814d0f960cbc996835f0652465c80b826300e6422c04e8e172afa072c5434329860253143e5932d06be1f1434283d521760d7c16387fc852f18ec21a804b284211fc2418481045e08c4142814b0e021c0c245912b225243f413080db2d223d648028071013a385c0cc8fb1037a418418181af150d0286050870309060a5c381843f01c642ea14bc43f1e410286b1087030e0253e431d814b286a) (ReplayFast.packedGroup 6 0x10d402485fb0a0a1e5c147822f06ea2fa42408483050e2daa5f4cd8b0d1a37f25b5d33f04011e6e115822100360a3c3cd8877146615242a786f109f9293621e8d0a8f371e6c1c1837d068e0e1c1ba8877087a36b46c38d631bde0cc46ef848109060f9c6858de7050e31441ea8261168d1e6e43b879b146521de21e84431b891e6e21a8049070e0dd42a0854f0b6e10f422186f31b8a377c3bb94950902120c26c82870d92080238cc3d51a150a3e00d822b045e0a3c6f18d8f086e37d46e584831af110961ea8db0851f08ac1178d8f044235a400d8435051e109414982911c1a53a464844259ad236cc66f832f07060df41a28435070e1c64a7482b508491c666b48db319be0cbc1c1837d068a0e1c15984259b1e36cc1ba837d0e310a3e147822f044235a46d9801b086a1e5c708833107060df41a3822b1b1e0e1c1ba8425056a1c661f38d1707aa2daa147c22b045e363c1108d6905261094706401b845e006c14787191bc50a3e00d822f10ee1a146d982211ad208ac6c7828f19be4d9c38e806f0c261ff4421938928021a7414683271aaa1384a028e0c8e3308bc110822b0036363c1ff88770d0a36cc6b4828f19be1c842a983890a9215040ef84251c1a183414982070e320cc45c48e108e3338346c785f50d16382a212c77d19050a3e390871d00d6528419794010bfe0814034cc9d1c19006e43b868504560884390837d0e3a0e0c60b801b068a01a4303926d051e1c7c2a4871d0a9e33546378071084a33a438c8cd909fe01bc37e94010c3a339238cc62319ba114c41e44258a92153c3698331288e14041038cd905264fac672428f80d652849f88209280236ec6df828d18cd01a6110838306fa006c1a2822b10ee305c9b383870e3e1c7466780691856358c036885d084635d427086fd0c3a0ad438c8c7a80d3006c1108ccf1aba0e0c1be8345045621dc60b879b10c64c2c43e85490a9e01a43118d750a0213a41998a4d01362eda034c28f07fe1c8438f81df146617446af85f91ae601a46ba833306bf1a6ca2d40698e3e1c7403486fc851f0ffc390871f0e3a077c2ff8603146617446ba8d5f0bf21bf46b9806989c212fc0c18520803708841158877182e1e6c43092d5003617fc30384251855006e110822b10ee305c3cd8863265a1a1438f871d003601a4936820929320a341938d55051e0bf631184fb0df90a3e9b38685280252641938d5b04120a3c146926d0aa61c7c1ba854906fa150438e854f1c0a1ddc37e861d1bd62fa464b8cc12712160c1f38d1f07aa061464c835f01360bf48f58bc89c0b1c8438e84e1084638126adc71f0e3a36ec30e86fd09c213ec2118dac9aab0c9c43b868528024d9c6aa8dbf1b76320ca0c8dac9aab21dc342940126ce4e3c64d8e2b190637bc915938899334d9c9c484e1028d01a600d8221045621dc60b936700d2358c6ad8c990e421c7495a4c99a83235d2034c2211aba08ac43b8c170f36218c985886125aa0df41c18069068e10942db8c99194e1ecc6af844f0a0a12f472f84e1031a148264cc073102f066497a442584420ffc02487210e3e15042a781df146617446af85f903f235cc6b08d55194d01a621287968037006c3be801b000208841158877182e1e6c43092d50e421c74034806f102e32641498e0598ce37aa64ccc9906ea0df41f38da707aa064c7024817870e0df415a861d146637142ec840d097a205c9ff8cb31bda066498740698442006c1158721070e0df438e8069256a0ad2034cd6300d231ee0688c7a9c0b2dcc04d8a34803708841158877182e1e6c431932d003632641c1837d068e0dd42a4871d0a9e0f9c6d383d51c0a35d46d88e290e6e026c52e86d909fa295a714c07302de061497a8ca69c0b01bc6f783311b63064c1ae4da79a1601bc67a4c999b5a01bc6ae401b844208ac00d8c831931356e3468d7099330df41c382b501a1320e1ff822f0e421c7c0ef861f2a5e174200dc01b044208ac43b8c170d0a32649368c9b0662320a64ccd6708a60a5639b8cf480370e0c1be8221068e08ac43b8c170d0a1c841c3871d00360acc6ad829524da0a4c63f8c98852b1c8438e8c7b052a31fc6b84d5b840e356a00dc38306fa08841a3822b10ee1a141c3801b040e356c15a842529d1356e2128b6c803708841158877182e1c8438e828d003635d41498e2b18ff187c343401b87060df411083470e3a006c21294e9177a19dc6b8442588a6359a00dc221045621dc60b8293051a0e0c1be834700e621f463f809b07fe1c8438f871d03be033c00d84e1084a1b842e886870d3617e47144c7f844208ac43b8c1705260e0c1be8347018a107438e8bbd0b0e4adc4528789094d305e342837d0706356c6bf86072812334c6d3886125aa36c41a38da306624e3c421820700ce361c63f871d1c0a360c2278c17177a19dc6cc4e05800201243d9930d27fe32b425e8d9f063206649da4db18d0a35fc6d3886125aa502466993671b62361c3cb84531b1536c66bf940919a60dd41be85410e3a1ff44219389051a0c9c27094050eee36646568677102e362c6c1845907ce0f8467c8bc903962ad243bc22b044208bc42f88771b1e356c6d3c6070c62501c2ec8d951b0630be2408d8a90ef217c40c8221045e1e6c6d98d6910ee378ca23822f044208ac42f879b103221dc6f18e111b4e)))) (q (q (ReplayFast.packedGroup 6 0x3e0231bc4050d1221746fc943309061f5c62d93e50062076e2248de88093006c0248dab146618dc6d686190c3e08ec0ed8db290cf064467f4637809236ac51986370c6a36ca31bc0491b5628cc00d8c091aba01843158441047617fc38e8bbd1b6e1a246dd940710be1a149f04049809236b431b8db300362a3c6044637803630240248dad087635741c3837d0e3a077c11685ef1afe219c31b8615056a36ec149886b8ce22df2433cd7f1aba1c841c3871f06fa1c742e88859056a36ec14986711301216638e8bd882f30e1c1be866b05260ad431e897680931c8438f81df07fe01246d985ef2c3901266ae81df005e006c6048061009236fc1ff862b047605e430f81db9b761a245de8db682f31764308801b18120fd403081db0e421c7c38e81df0ba217d42fc8db71b7a536c34d886110be21643428641041232746dd404987fe1c842a9871f071215242a0871d0f2e13ec3118b89086a1bf42e9863b064e082c6d9402f80360124116802f181235746d98cd500c2181c4338dbf10d605e46d593c510ca4f940c08bc082f3006c604822d1b6621ac30387210aa60e242a4854103be0ff42fd8b891b5a05e42a481df07fa15043908553071217ec5c48dad003630241168db310d6181c4498dbd18de09dca038db698df15240ef83fd0a821c842a983890bf62e246d68cc3195e222e019823690d7111c2208dab1b5a188c5194867803600bc6048d5d00c23354024822d1b664fc43eb868527ca217c43384491b9236f46618caf0066528a433c049045a00bc6d9801b181209dc6db886708821b8c6d648678da631bc371c72f0d1236ea017c049045a006c371886b005e35a466f80610c2250cc0bf87d727ca325c6e58037011a10d42d78f5705e6219c63d95830402383c2db94df1115219e00880531972219c9ec4c97845a35a40bf8c7b10360bcc7ab4c7b845a2fde13a82d518ae035c0688c90805f0124371802f177a2fdc3448d6c97ef2ef4435806128661f5c9f2868919c605fc7ab82f317ee2f046e74bf7977a206c13a8c5b01c6347242ecd671abe12046b6402f8dc601244358603177a00bc6b68ccf1ae2175463d863110be4d9c42e8bf698f711045fbc72f1ac500be5de860300c24e3c342885f005e3394671940708821cbc66c4bbd8e421c6c63d402f80c24e3c342885f0fae4f94301817f1eae0bcc2248f81011a0024a0385d3005e080413b827518b51cbe390871d0e5d21ae116801b183230045fb8bbd1906308430f8c11087a21aa641c7210e361a2460e8c7b84ee552a5ded3f10d0a217c00d87210e3e1c740ef8a33181a356460883ff0ba217d460e86890ef319f461046e3809208b400d87790dc630646008bf71852181ca0486230d0a28cc42f935718191b8e1ff87210aa60e242a4854103be1b8c6b48ccf1aea017c0bf8623171228cc2fc8d5f1ae6320c5e046e380c21b8c2ff86231c2233a4a04817f0fae1a149f2885f08922ef25e0c44729651b8e03083ff0e421c7c0ef8a330ba2174c2fc8bc10dc6181c03080d50c62335c6738c7b10c11b8e5e08cdf1b96383c0bf80370dc5320e3c98c7ba5aa35925e0c449177711146e54779809208b41c1837d068a006c3bc8a3316d6387c63d8bbb18323004a488c0c977731ec5e08bba98f71c7c38e8cdf19d2336466b8c2b0dfa138421194031ab12f06197817f1782216ca048de297831c7c38e87d50fae4f549f293f3011a138401b86fd1bad2eee6b48ccf1ac6357c0bf85d929cd1de600d8e1f009208b42ff8bbb1ad230046678d6308821de40bf844100120234621803304ea329c6618d73264a05e60bc885e977717fc00d8e1f009208b45dd861d1c2230a46748def088250240bf87d70d0a4f9442f8bbd801202349928c65006638bc13a8cc3198d2eee2ff801b1c3e0124116838306fa0d143148bbb065e33646728bbd10be1a1433a87fc977715242a784ff0bfe5264342885f0faa4cb42db822d00361c8438d8c83177a2eec14682d50cd22f0463d8c1918421a2460e4bc18bfe006c5e08c19280e30725e0c5b70bfe05fc8798bc106b5320e2ff801b1bc6320c9928df30dfe37b2641c44918212eee2ff94990d0a217c3eb93e50faa4cb49ea822d057e006c5dd8bbc98f7006c0bf844106b616bc179881a97830bcc0178200977b2fdc66f8441264a33b437f8ce697772eec21a8f3897771c7438d8c7b17823084706817f08824fcc1ae8737177655845de4bc18e3a19cc2738bc098f7139c5b74049803608ec31a8048982f376c21d8c308093077c1c1837d068a006c11d85ef00921c8438f8a33182e1742637cd5d19aa36b44358dbe982f0ffc5b5863d0a92153c1ff850707060df41a2871d134227344eb86d91b7e35d41978ce896d70a3c606843f1b890a3e21b844518210126390871f0a921c7430b86fd2b5e174200dc2210456006c21a828f00922dac7c58c168b4f019c2d34c1787060df41a2871f0a921c742a784ff0dfa187421e88751b0d2fa621e8dac96d70124147801b044208bc5b58c2b086a21dc21e94951b5a358c66c8def09d24f6465984d30e192dae024801b086a15242a7850124f921e61ea91168f375634b2940498092006c21a879b0f2e0ffc147822b045e1c8438f81df0e1a17e42e8861f088621e46c1450587aa3412024c38704561e6c519861f0036) (q (ReplayFast.packedGroup 6 0x34ba204c737199509d639b8cfe82f31c8438e82a90e99028668f849f18e501266ef843f182900be3d5879c803700bc11180a10036378c10f8d8702f221d200dc01b005e087c11181df0c4e07e42fa804908121c8438e827488133654390871d0d1219f46cc428f8e6e345a13ac68f0d1a19f470c41f98e421c7c1ff95aa80370284017821f0446006c390871f03be30646028c1107fe189c0fc85d083f71c7433e40a18036028401782231832087c60287210e3a1a3482a8c2083f317d43478c1c81430284017821f044601220bcc7210e3a4152050c02f043e1c8438f8605088205e41fe85fb27060284a03878b185e3652050c02f02f228cc312821f10be4d9c050885f26ce20fc0748d2682f32a3c0bc8dd50bf200bc10f8d830e3e1c743478dcf0d1a374c5ec896083b71c7c38e862506861bf20bcc02f043e05e46c180e91a0905e60bc8441006e3df20bcc5d7088251f20a3c7210e3a31fa050c83f1b4501a603c93308093363c0748d16805f006c017804903b605e4147823b1ad201a470881f900ae2fdc0a380a1197107e603485530a82372c0fc827704ea12620fcc0371c2250cc3eb93e500c2051c65c8189088a02320a3ccc30e1902860c488891eae383c179958280d3152403481df0a821c842a983890142372c1fe8b891bc610fc0508dcb14661874706854900d2077c2a087210aa60e241fe8b891bc61bc4700801b028e127c648807901ea4ca40b480a302de315c01886751911051e24f8c9100c232e4a4587910346051a050c01b080a00dc0fd80a11bd21e4c96a84091c16177c0fc440984ee330c2048cb88143006c20280a103f710d43cb85ae8143383c01b8d6500c202820fcc03700c24da4050c8210f3202340c78d1680d3018400d871f0e3a16dc2fa85f903f617ec0fc8e0b1c1e372c01b80691bc616bc30980a129320c9c37e84e1032a209a034cdcb1c1e0184390871f0e3a1e5c27d84350dfa0c9c0509499040a183403440a1806e1f4c3eb92d527ca3584050808d197212f40b793b4851f18d40ef85ef05fa08b40bc804900361c8438f8a330ba20a3c6e2803716d61de43818df28ef3358c6f785d5a866111e3eb93e51bd10a3e2a4837d0e3a0e0c2a7828f0876111c1a385d50c7a275c4d086d909fa27322eacd751b460e1c1be863d10b20ad4715829312ed111e147843b0a82153c38187010c7a13544e484bf1c650a3e1478dd70e06376a147cd5f28661f5c414883e82f3076c00d81df183208b42f786351466303417e87210e3e17446028c010e421c7414781790ef10bf6390871f07fe58720edc049005e006c315823b0baa076c6008c0d0bb2111c60882fd0002019c5f8877d18520cc43ca94e3086a320ca748c208f2b006c61485d90c0e1c7c38d886110be4b5443e879509c21b8434d84430f6630942068bf50bf2310a3cac0810036260497242fd8036111c60886070e3e1c74a70885f0d0a4e3ca4c8c29064e0bf2223c01b1ab2176421c806f1f0230a4303871d10c2217c96a868526ce0824a4c8423051a0c9c27094051842127c5f880792782102c5f641db8baa006c315823b009200bc0ed8a8f088218146af84471bae1e5422080630c0a1c7442f88650d0a4d9c9f282092932108c146832709c250146e9849f190e01e49e08c4d1a0a063c0044447a8664df442e41db8baa006c315823b009200bc0ef81db1abe018422394330d0a217c224885d8c0e1e56a038bbd1b9d111e6e2871f0e3a375c3ca84fb0c461e5c2e986fd086a4efa0edc049005e1764223885d18be076c96a88610c62538c615877d1ae9076e024885d088e17640ed93e510ca538c61b41db806e012442e81db186d317e22385d90c0618c4430885f25aa1a14a198c379aca35ca42ec4470bb200dc42e86030c623894430485d8bf2111c2ec87210aa61c7c1c485490a821c6c0ef8c3707fe17445c485ff0c62218443292d527ca50c442e8c43897a0c643684c37888e176401b8d6329c621949f281da90bb35d4663806103122f023cac7210aa60e242a485411bae37141ff8b888c6f1cdc68245d58092006c315823b0c6e21743ca8c43186e17542eb8bbd1c3930de018819521cd1e5661b84d30f29310e024885d18be06546214c5f8baa175c631848f1c39310e024801b0c5608ec31b885d186e310c2208063083a28cc2ff802f1f02538c42f868504120a340648c650c3a31bc13b827518b61a2462f4c6fa9c6218c996881b05e631ea632c62918ca326c03c9348988731bc0188c430906359a637c19518de439c13b85d7198635ca61bcc37194e00cc5de8c6e986f06542208a330bfe1c7461b8c97006632da61bc195146617fc64c8483186d3266220871d192f439c87985d50cea0a343418bbd1c311e562208063083a28cc2ff85fb0c56006c38f871b292a1b4423382f303e20c642418481186e31bc0ca808d21e61e54146932d18f74f0c16e4c6f9ada06542ea90e6986f00c40198c3690bb18dc00d862b04760124600801b146610f4a238c290c3a217259fc057167d18de519801b0c5608ec31b8c111303187c42ecc83184118de024801b0c5608ec5198bbd0c6e358c6f380610baa1a246f5861d10ba37ba31bca330bf60ff43908553071215242a081df1712187c31b88939c561a2400746379466187c31b8e191ae21754030885d8892) (ReplayFast.packedGroup 6 0xd642f181850b8608c426285c907fe006401380c3090e069c3228957020226f460a82d1138e19f4338917e8c8b069c21a83a707de0f9c1be89dc86e7178c0c282310c8a0dcc1d2923486e706142f183590b8608c432282850452008426285c9004e040424389bd06e625d434080cf0cea0b2c4b3c0c91ec10dceaf1836d06e64acc60a8bd88c8b178c11781848bc713140c2843507fe008400c83fd0bc6473c04e816f0c8a08ac1128c4d220a44ec99a8fc503324094a04832f222d191632285e307fe0ff421a835918a637145da492189de0fba322c4c506b20ff41ff8c530bc637140808645137904062628019086a00840c2809d07fa143c28a89b9136a0a8446788f11382073408045e3830a10d40108019013a0ffc22185e3221e061411583ff088645ec1c08f7701c242c2441c4c51241178e262892107fe110c0c291af0bc645241ac822522f60ff4629888312ce097c5194967844a010c2f383ff0886378c09f87cd26320fbc2778bbd12ce14542074bbd8b8600843e8814f25ed220e1ff81851e3a0ffc112917b01ce42c22f1c0430bce13140c283ff0bc61f2c3e6932d2632103c0b7844309820d747e7832f033240c22f1c0430bce0ffc2218de307fa314c1ac85c90056006409f8bbd298a07bc12a8fcf240a0bcc2f18f1d03da4804b0492bd119e04f22f1c359086a16ec2e68bf886b30ffc1ac8c0f086e110c8fa4359830a0d6421b822f00160ff41ff85e323410d661ac83fd07fe47321accc4307fa0ffc0c291a1098a1c1411782290e064774005913d23be0c040378358898b31cc4418c0f07fa0ffc0c291a1046245b41ea84c4910731941fe83ff1106314c6398c7b087a372c27795cc9107006421a8021030a02740b78c7b18e631941e983fd046208bc11487050e0613144418c7f1b56277263fc3d5225e43bc8b9917506620c049a94c7b886a319463983fd07fe370c6e289dd07fa31cc1ff8185181e08c48b5919f07aa427a639cc73088610dc6328185086a0ffc1fe823118a6378c4ee91f498e710dc2218c7b07a60ffc4418c73235a10dc632843507fe36b44ee4c7387a6319421b844318f6220c21a83ff18e60f546c389dc98f70ffc26290b098e742bc1ea917898cb06141ff83fd18ca31bc1ea9139046231cc21b843d23cd31ce1ff83fd23b2110c9044c6f87fe42ec1fe8437215931961ff83fd2d19318e2b6859e98bf0ff420193d2989b0ff46268437087a468a626c3ff07fa46bc221919e98870ffc1fe968a981f0ffc1fe91cd087a476a1acd38f06624d441ac4c0b830a0ffc1fe8c53046201425fcd341024a122436889dd2a692ed61f789dd89de12aa454c02b00320ff420188a90275268621f8449088a473a4cac437087a3ab2467c6c1103d22a626a85730269207e1fe84031769190e0e680ac830b190c21a84ab0309031e2c680c68d9b0cc49a9464f87fa26f4462850f0a2a26e44da82a12c21190e1fe83ff16d606143278437087e302c321466f88863ada327c18507fa0ffc5b5864f181e190a327c18507fa0ffc5b592df088a191627791d88c8713bc195460f87fe100cb25438180420e02277c4010806165c2cc8556815b02b41ff83fd098a13bc84f843d214513be0568437015a0ffc2628443216113161ff84c50c1e42ec3828059216e42e4847869b088a39cc1179053060213ba307c437098b0ffc1fe90ad213e1c1402c90a92156423434d860f087e39c4114906700de0cc426294988bc70ffc1fe91cd088647d4b45870500b247ec8fe830109971a6c27744c58faa211c2654185830a0ffc1fe8eab086e3ad20c2c4450309108617283ab2a150fce4388690815b190c056810107e619144ee43f38d9a249a080c3fd08064ba46108c42818f0ffc2018bf8815b159491e864307e60ff4426884f105a1eec92a84c518b230d43d48c4b01fe02ac4d086a70c9a20644108cf31152386c32780ad0afe257c06386ab06462642063c5e3103e215c080866f018e10842534643932a190c49385650806233c3d488990f82202462c80ff2c1648f44ee48cf8c8626543538c4313ba159491e884f0f7631641fe88cf031a4232467c9950d4e310c4938c37119d310e2b79220986f0ffc1fe863d013611924cac6430aca4aac4ca857f0b2a213c617c7bb24aa316426187a88c8730bc32183fd0b2e16646828d03250530be1fe90a08d9b12a43664c2b877a0f6a366c5690d9926560fb8994898b1eec92a8c59098a1ea2610c6a701fe1eba60ac71d0b164a0a366c40107fa1b34249864d01563036a568c4a8c8b12fc26087ae8c870ff4856418587fe0ff421f91cc821f06bc0c2810e8573190c32282b8980b0cc4149820689df1794021938709dd2fd602f8bf497ef1a149b392dd29312fd601a817f01192fc636794b697db0e7c32a855d0e552ef617f803f03de26342f091cf09024802519c489240127360c6835a9343177c205498193023fb427490b89303139c2728ff492c325847ce84bf1f49258626184c1215113d62f084f4911342f421e90ae90eb010c20644f98ad613e242ec6250e1921663448e268f3b0e849458c4a8f2b113c93e478b9b0e13946d147798d1237aa0a3c28d028d1d3639b8d0a8bf70a3417b45f9a6e64ffa0fdc7210c2a07ea2faccbd0d1e32b22f7ccbd0d1233022d7c06300660624046449f8e6e))) (q (ReplayFast.packedGroup 6 0x13f4198877719920bfc4e6442580de184c6d486f7064e109469746f78c3a1c7c38e86fd09c2108c21e80591c29051e390871d028e37cc03787fd28024e3c1468e2d18ce38d20a3c7971c6a18441988c05040e051c71645bb9c0e16ec1188e150dee10f42218df31bb64dfc24088591c591bde1188e150b7601dc21e8df28b7716ec37b82311c291bde6e0801b1aae176c303863110c2217c98b868526b250246648ced0c9f011c322c0730c1f066404e45bb844a35ea277c019050e0a0c0519262870b00641e5824705ca49e462a81ab070a4c9c0168d25250912461bf8371063502b652a80ac890f00549ef40c780321bdc96540ad979a2f4c2868a58814329c40e48a0c80431b0cac2401989de191405688b30042231400c88ad11ea145c47c80c70c9e241cb1784911205006646280a100322fe445495670b7651a40638487077a160445985cd85a64caa2ddc395071e2662050c01917f2031c24388c5075a02842bc87390c9a0b4ca9344c585a61a62050c8c5018e121c46488b301421314a3484918c7a599a00cc0190d4e231445980a10d861b2426294692b2a00ae44c88092479006635385bb005600642e684910276559c3684491918a22cc06388cf0922236c46a855d05a629a2248c941018e2314459855d2b2a226444d88090f1a23ec478857b0b02124430789ac91e322cc2ca48c5916602b405088c511e2144428b80c7137226d44e38131119e2fe42c0898713821a9c1cd855d11cb4b8c394481fa49e4ada327c02b0032249c40f86cf026902b605080ad0c9e231428b89b48c9f02b406381cd07263824243c8db0a2e279a056c0c7039a02b42af81ad11ca0e4c46789330c9e0ef4af384871331239605081cd015a233c4e048e1871e0d5c1ed48b78b161d52321c39318550ff61d081b681970b2c1e194b481430284065893b17b2190c1fe876d13ed190e48880a1019624ec5ec80c7019624ec47089470abe100a050d2410141170e2c08dcc88070f0c2454401878e0b5c95943fda38a02861fe80a111c10ff6065893b07fa0284321855f0b86213c3dd884d249e59542009591018e25bc6cb894f0abe25dc4af94e508060d8433ec0ff0365170e065893b07fa0284b2a84010b8616542bd85170cfa1d8c3da4643916e566c456440181420ff4065893b0802190c05688e512d715fc10e46439206566c4b5440183a6190c2004977ab9e0d841ce94e512dd24b61ce95ce9193008446447338eda1cca45dc2d91779028645d83fd014215dc1d3802b00320f8409d890b85b2208a45dc0cb07fa028449d80c7117624ec28b892c814315cc0d380a12506593c4bb80cb127615ec485821d128125de1fe80cb116624ea45dc8b711b6364c45d495b9dda414c13190b28b9306941ce849387864eb2248c5810afa27b21fecc3707fa032c25543fd89de032c49d88b307f9100648181c911a90ff605083fd13c2124a1fec5c90b7610041fe853b092219a4249876d13b90ffe1d394a88143008438d871d019624ec050895b13a2275c39b83818b020872050c9772b8a0ffc2e18381019624ec04d88b30142342a560c3c30cee032492549778c7a00841ba837d0e361c744ad89d113ae032c49d85810caa37ec95c897693930e1c56046438c8622b2464c9c90a2e2322607c3c11bed2ed61dd83dc9583006c14149f79582238233ec0cb1276160446789e68c9f193c4fb45c38b92170c5da867c98171db47114495a15e139c7f744938b9216ec20083fd2682124c24a85750cd12fe62b9922097b307344704bbd874e0f9a5dac0cb018e24ea499c8d5015a22b2063c4ef018e24ca459c1d3116528ce1e48a32958302b44a04a338ece551a4f4c75f0ea124ce459851112651e862af81cd0f4127860d3857725052776a9a83b5271526f6361876d1a2526463648f3e82a7071c0a94975876a070a4b1c3a32a1113761d7831e88070ff420186cf0ae213724abc3952a011e961cd87a51ad5249e1fe84030ae2135a490d289036523ee1ca8ac091070f141a2464f815a241a322c0cb1275178e1e695ca89df008461b8926898b00844e889c1090e278428b8c3711a9121e1ff83fd08061b24a228c7909b614ec48180ff025648ec46a87b90a22493c4f480c709fa27dc36984858b02546a1f5c54b0b3d0dce1b98e3f01ba3b721b9c0e301b239321acc35901c603a478643599d36039c71e418581b2037471e41019c96038c76d40cb819618f4010892707fe0ff4254845e8197008449340278b1213fa010c021003210d40c2809d06e6220c0c28027046249aa013c37307fa0ffc6298359020210dc21e8dcb09de220c8518021004e4ea449082d907d6162494180cb0ada3dc49a080d91e2d0fae080843707fa10f40c2835906e6220c6e583ff18a62484115910909de31349d485c30b9a121428584e509ce4794813819918be3f1c17f83eb07462642242c37307fa0ffc6298359020210dc21e8dcb09de220c2e185cd12c61c3c1f583a7268223ec0598f1686e757341ac410186b213140c285e3046204043268c0b06e612144de850f0a2a146c4dc89b50c9e31bc06388cf0ee512162e485c307fe12242428c150cfa271c338917f1e3e039c85a410182020dce2f18435030a0d64118926b095504060c285e304620dcc080822f098a0ffc4ab82d122fa43c41318f068203) (q (ReplayFast.packedGroup 6 0x2cec169878a8bd71c142dd80470e06191438285490a9e140415582290a9e1524280838306fa0d242f5837507ce006c30d861719e23334698911307aa49bc5d9461b8a9e1524280838306fa0d2466a8d5d1b7e0cdc27482d31765185e2a785490a020c046918ce71ae638bc1ea832f09d22eca2f5c01b1afe34d41808d9e8baf0ccc2748b8c8b77006c2dd8d371a9e0c0c65245bba6ee0c041828cae8a0f17a433441f9803607e469a8c4704c63652275c3331ae9127e31a9466851f006c6a882ff198d04fe09f828f093e006c1c183750636363c6d9837d1a2e0f9c1ea8aee893f0a3c24f801b046a35146d98d8f06ea0df40238d1707ce13ac39b85bb0a0e097c70584891be9141e68b8d8f07aa16ec2eb82130a0e372a2ebcd170a822cec0709273231232422ddcd8f01ce315a275cd8f1b66345c1ea837d06ea0f9c03a801b1a8a0e1caea8c5705020974566428f803636cc11a84eb1b960a3c283c43727fa378a275c01b1a8a0c0417f8e0f251e32e224fc01b047904fe09f828f18322eec6fa849f1a2d04fe09f84eb044a006c6a28db31ad24d8400a8047009632e46e582ff131a1f143e5868526ce4cb428395bf0b76384419889cc8b7713843cb8de3086e4e22283cd6906fa0e0c193834710861e5c6f144eb803635146d9805f06ea0e0c66f84eb05e60c7418d928f1b9608942f380431ad201ac0f787c50d0a4e3c37f8e1089d7337c09f801b1a8a36cc275830105fe383c65c928f008e372c1128d69013a01dc6f184371e7113ae09f822519be36cc1be8383068a35a41978a3f02f6345a09fcdf5003635146d98375070613ac3978e0d027e141c18e831b251e06641128dcb19be35a42f380430c1a4994a50413f8e5e383400d8d451b661c841be871b07060c0417f8e0f19724a3c0cc8dcb044a337c1a28d69065e1834a5087d3262e04fc12a96091c16195458345079a2e0dd42a0871d0a9e16ec0cc8cb907c2141c6e584d7098219c45d345bb9b660df41c18cdf044a0d146b4832f15d913ae6f18d17003635146d983750a820e0c2a784eb03320c6c65c83e105fe141c6e584d7086e13045cd45079972006c6a2838706ea1204705848318ae0a240d78263150d13ae6f18d17003635146d983750a920df41c1854f19be13fc0ce873709ce10dc1128dcb068a35a4947832f063a383c1808b8c893f038c2418c568883018c21f92c0885b1dd440644258036176c2eb8d4e83f3006c21281f91a91109612f825d18b5084e00d838706ea0a0424789c883f3098461f41898cea19c45c2417f8cea21aa0a3c8252609017e00d8d571b82051c618821303f210b470a85db02fe06246f9879719da112402f8bf501aa4f946bd8865277618c411e8601055238b20c4c01b084a355a0bfc01b1aae10b470a85db03f2084c6e08147186238d4301849f27fa37cc220894b278e05bc0bf818910be33b4664936701ea4c7c59a449f885a006c0a38238885b10b43858019085a38d40a38c311b82065400d8d57006a1c8438f85eb093e174417e861b1be650746bd449f885a38d40a38c311b8206540fc801b1aae07846bd83311eae267c17f844519924a3c6ed442d8032370400d8d570e421c7c1ba83830c2e18ec38080590ba238cc18e82178602262a0fcc1f9042e10b46f98ce106fa0e0c60f87970e1d07e610b81e1085a37cc0fc8dc10036355c0a38c31006a17ac2f68e331bb653143e693191ac910b600c821703c2051c6e0801b1aae1c841c3871f06ea0e0c2168e150c3617442f585ed0bd24f741138e33182e389c6d482830602097c59e442d8036355c0a38c311b8210964a5818f1a5d085e1938dc10036355c0a38c3106fa0e0c6bd8347068a1e5c21242139b82006c6ab814718620df41c18217064e084c6bd8345010210966f983e9908610943eb42138426085e6e0814718621c8438f85490a9e0fa4041807f1be633b40bf842d1c6a141c19984eb176e085c60b8441104a17b470a442d810637cc618801b1aae1c8438f8625104a18ec4a58e1487d3006402d801f1b821c842a983890a9215046bd83e91c6a10b46f98081171233b431d87110bee0cbc70a8dd11bb510b61f48e351af63704390871d0c2610b43eb87fd29420a346768079193e0a646338e2c885b370400d8d57028e30c4212d3e51bc90fa66e081471af6016c9c787d710520cc421283e91be5109641f8c3087d335ec1c3837d00fa327c397842d1c59051e6e083870a920df41c1854f0b7636a40a3807100ea01dc0398c9f056635ec6f98ced068a0a4419788591c6a141c2758b6e828f051c6bd93fd1be6127c00c81e10e421c7c21e84371c2a376c30d85ed0ba1051e6e085bb028e33b41f48df310b63ce43e9931711510fa600c8ced1b820cbc1be838304060d14390871f07d2188c21280590c76267c2e844258406006c11a43e98406006c2a4854f0a02441c11a4147840637042dd8da906ea0df41f48383028e1f5442384250f2e38d41a3861106621c3c00c87210e3e441c30c84e10dc21a6c71985eb0ba222b44ce44259b8216ec6d481470fae20a43ea932d0fa64c5c101837506fa0fa41c38df30dee109471682b5052622a45b988ad87aa34ba454c01b1aae10dc7038ddb0906120463481ed1c4d216600d8b6d00b256e237bc2031b82006c6ab854906fa0e0c2a78e35068e) (ReplayFast.packedGroup 6 0xe0c1ba928f06361b4425e854f0a92189427e86a70e3a07ec13a941909ca00045ef8bdd0a3a0224108855d2c6a2dec40f888e84eb36b417f8cb283f70a3c6df417980320124003805f03c218ac390871f02f217cc42e85d082f301242ed8007052a18ac0bc8db71bce387430293c70602218442f931726ce1c340f784df0002338c21184e103b505e602485db000e017c14a817903f616ec30293c700aa217c432936727ca137c13a83011bca339c612807f0c1d05e600d838306ea0c7402485db000e0a5414581eb167a4c5c4e4886102f24f1c3bc428b852a1c6c32a8ba080bf0a54003804900be0a6419a863704ea176c0a1828b070e2a3c6f6837d06b90e1e2ed8c11278e21841bed2d51add0a2e145874c86bb218466886ff1bdd0a2e03281430bb61c7c38d860505164f1c179886110be4b549b3887509be12f41ae8cc50da208942f885f486bb10241a4c0f50332011c479433580361cdc6784299a7fa001a14ac00700920a540248007087a4ff46ef84811bce1de40bc868f1b0d0a569fe8876800f0124315801b000e08e20fcc58125c504fe1a889f281ab3e2c27f40078092017c38d871d027e07e42ed80070c9e1bfc06a8d751aba329c3019359031a1ecc3e59317266a357c985886107a6012c2fb86310ee6508421e8591097a358c14c851e81ab001c327860701aa0cd467f873717d21b8c39a40d5800e193c0fc80d5052a0d241ae843d196e32cc240872f0bdd0d7639b8ca28693181c65884432586374214ac3310dfe331a06ac6070bb64d640c682ff0f661f2c98b932d10c20d6ca718331087a1bfc6f78e031bae12043978892800f07e40038d5d199e060c06a8ca7251e357c221829481ab4d6417f87cb265a0d6c37f84ea800f07e40038cd501aa32bc37f93e31b7d0cd665787b31b5503569478dab088609d2003c00701aa32849478cd70886102206ad359031a0bfc3e5932d06b61bfc1988ce8800f176c2a4854f03060cbc03594091ba203543e987d5087a4c5c9ea93590dfe1404003928f24fa32ca003cdd709d2001a0fcc01b1a62181c69b85530a92150438d871d0a9e07e4666864f194a06343d98d39009617dca1084bd0dfe354419883350faa210ca4c8d3b00ce31dca748d4d0d123524240800a866b4cb4985835d07a61dcc2c8841b0a3e34ec14cc4e11cbd07e6303801b065e01ac6e88d39251e32949ec86ff09d2354209fc0490036154c2a485410a9e109409f8d371a6207e42dd864f199a0cbc0358dd101aa34e421e800b1a761cbc2408d4d0d1235220fcc01b1a6e34c40fc8ccd0306084e197940e83f3006c6a7838306ea0c7431585530a9215042a7864f09b232942618b9b087a1c343cb8d3a827f0124315813f0c9e16ec0fc870d0f2e084c6b984c3194d07e62a0854f0706193c26c85bb00360dd418e862b173652740fc42138092181c09f842500360e0c1ba831d0e261c6c38e81f929c62e8c5d0886110be4c5c34281ef03d600ec1cf865500020824105953b048219cc19a87dc83f3006c1c18375063a0e1c2a0854f10ee10f40258ddf1bda4d8424081991bce136465984830986314414493a0827f012409f80770c564464386413f809204fc39b8d0b19fe33d479c8cca827f15242a784ff06fa0e0c1a2801b06ea0c745f48a4d027e10f40c98ded1ac63364194832f0a162e3209fc43d03f5012609f81f9046201220fdcded060236b2024c13f00be07e4024822703f61c1461241fb9802006c5fe8c090e421c7c1ba837d07061a9c180831d028e1c0c614414780321b4c19883471306127a024c13f03f2017c113801b0092084c0a381fb1a9d084e00d8d311a6e0e1c1be8383088a10fc0058d391a7a52e439785ed0e060bf463b82bd1a9a0d1c6a88299066225c20fdc01b1a62018469b85530a9215042a7947b1a7217b40fd8d3b288e1c0c6a841fb803634c469b837d07061c0c17e83471aa20cc44cf4049827e07e402f8227006a01240a387030a0a07ec6df82131ae907ee01a81fb0e06141430c801b07060dd418e8349032a132c1808f568a0b36f46b985d51c5d132e6b983010286262c6af85ed05f90d2601a8dbd1aba01841a4879310ce02321a4c0190bca1c8438f871b25aa4c5c9ff93631b5609542f685070ba236dc141c655139d07ee01a81fb1b5a357467f8191104e13943818dbe83f700d40fd8ded1ac6084ea6287c71bd107ee01a80631bca1e4c3c8931726ce5314a0c87031c5d051e09f870500bd01260a38b6b0092120c21f8d0b01c631420a3c13f0c761c7c30c8721028d07e609f81f90e3e1c8400c8f67093d07e609f805f00360dd41c181f90e0a0c720fcc05f027e07e403987050a82153c0fd85ed0096508430784d883f71c0c03987050bd6153c2a084d503f6084c1a482831b7a0f5469143498a0a36aa141c4bf173610dc98887191b59084e00d8d351b3e368c2658d8283f7153c2a084d506fa0dd41f38b9306fa0dd41f38b910a92153c98884fd0a162e520fcc71b00be1c142f5837d06ea0f9c2a485410e3a153c38185010ee616740fc84d5042607ec5c88b950a162e4a109c54f0a9214041c1837d069235fc66985d71b4507ee00d8721070e0dd438d81fb042617a424482810cd1084e00d83870aa60dd41be8541050612641648959059a2cca0fcc2ab0906084c24081f91682)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e5a39ac34d078a0f2c31e872f85ba30f237bc2dd04651af617f8912869b0a4413081e1002e078c0f28025064e0d1c1a2834d018630ec61c838b1dd2077c77180170e024d7c77884851dbe0c5c0cc9258890b0bfc9ac818d266d0d360f081e5068a0d1c13085bd002e078c00f85cf004a0c9c0d386f50dde1c0437f8c3d26be0afc37b833d07160ed436885730e6a06f424286bd069912160f081df086a1044242872f20ca412c7cb806520cd12168499057214601947d0434d810a07840f283470da60d343a38889090603bc26b879f0f46151492788110b3e24744a1944d090a27ba3a3c9cf13a626bcab089ca8e5f181c25e843508221cbc846905129263e7239ac4bd03c2005c00f81b90332134c7728ef1013a3bac30384350e5f4c346e846f783c2005c00f81df0a820dd46788cf51a2e0f842ed86070332027421a820b2586369c2278d048523098400b81e3003e07940ef80251dee348484c8d2320ba030c35e83830dee421c148838b03723e9417f894d059a2612148c1e120e60f2cb1e82911ea11bde00b802504c23bdc0618d230d7a348439783b50dee4a5a397c025002e007c1308ef701860e0c69186bd21320b740ef905d1a4634842e585bd03c607941e5838b0cd206e48698fa505fe1c664a68655132d0a46999829112e51c4e98285028d7b069c35e46c5921224346c9894284c3242405982610156172c2de81df11ba4af43348f5a84c309844844657aca20d1a24ec09b2b8d0fa60c18e5c8507007c01481e50c7a1bd461e82dd02ca32aa130c1e103ca0c9c3628713068e0d1439a81df093a1c6405980ab002e078c00f81e50e5e0e2c3a38261013a1e5c4ad83e904c639ac205808b0505102e32a88d287d307840ef905920de0fa473c426183c61cbc0f281df093a0e2c205825d84c2416412e908284c3098c130904c893b33bc13180ae881710d405980ab03c2007c0ef8025071a1d1c24e83ad074e1d34208877d12b61de4131904b1e7a4144a3f878b0cae2064205478b91a6265c1ab89be8ef3078400f81df004a41647a6906f214a51fc3a9c8191add127600f81df004a240432a8f4d217e521425490d10efa23f44ad849d18351d3600b80290aee3ffa39ac6c50e260c9c38c80b30b9616f400f872f0cd21d1c5b392968e3302cc06b871901b6172c2de81e303ca1cbc1c587470cd2078400b801f03be1cd4131904d209639ac0058067013a08c422c90571ba241423a3c3af076a0ea447495c306ae23b239ac1e1002e007c73c908320de42fc04e823100ce11648638dd121491cbe2e585bd03be1c6c678866904c6347238cc1a711b91c4e05581e1002e007c0ef83c5079658f416e8233187a3b6422e809c8d8b02cc36288dc8def0f2c16e46c58d8a02ac0b780b1003e077c0128327029a1bdc73580d7019a3cf237bc1e103ca15dc958939f03321b8e1b683448d8b02ac0dd85bd0b9e4af4abe86d10b96077c82e82630cd2434a35ec3c5074e4a5a35dc0ab259e570a328c6cf2701191607687a70b2918de4ca8ea88c4b449c368461b8cce456230bc583083e129a127c24f2985183e33d965a8c070b049b645f78eca16ea2fac0b30ea6567a2f9c39529fa0f722f8c3930166534cb16412f876a15e409795928bdf1eec92a955c8bd703fc3dd8c588bd3136462484d48baf0ef40e3838f0aca579a2eac64d2cc117463dd925518b249fc39445bb8ada54aa28ec03500c23684a4c4505a98a1a6c3e2887d0dc113ae2c58682812f0ccc1979132812340541989006809b025c048802c8033028c0268018843716fc17285c10b6e086a265c2cd285e564224fc6ef191910960818357285e06c220dc6ef0e1d034e2c480d2862b447c7ef427d809e09f418a95828033006486a4409803225ea1c3c0190e8d0e0e00c936486bb00647c4434380321af219ec01911fd092e00c824a84e30064138433580321aea14cc01925950a5600c86c4851f0064429428b803233da13ac019182502de00c80b68437006410d421580323802108c01925d5080e00c92ec83f700649c841db80321742016c019005905e630380610bb600d40bc949903b602341a9945329c5076e2ed941082f3181c2ed8efc81131634376875480bf017c73984371ce1017e222843f213d012616c8772800f001c9fe801900be0a5400381e1009218ac00d87210aa61c7c2a485410a9e022469d860502f2076c0fd86250ba221cc2e985bb278e217c9b384df166a108c6668bfd00b60d0c40b41fb8032153c2a9801b0a92150469d817903c21c8438f871d09fa2f7c38685f7270617446a6821117f5076e00380890a9e154c00d85490a8234ec0bc804900be0a5431583750706076c36984fd173a592438641db8032001c044854f0aa6006c2a485411a7605e4024860507ee017c14a81e104061c8438f83750e361c741c18d510c4a174443985d30be60c749e38d4913122e845d18b9d10be161c27f86f502824ee45c595e307822cf419e865105c6215a0bcc01b09c213942738d5103b63332044c0190092001c02f829503c2006c390871f06ea152438e83830a9e176c0bc85f7251e174418d85ff0c4a18c427e8861262e02245d18b9d03de085401f8b8b0db2331a044c0190092176c00382950e3e1c840f0805f02f217dc2e885ff0c62218c985885f26ce218498b871b0036) (q (ReplayFast.packedGroup 6 0x234c46586af0ac23d9c15f82d905b622e445a824108161aec396434d8ee2005c00f947101390cae18a8185019e017c2de85cf02c61b4400b802902761dc41f7871104620ade0c381910326395a0b1c0cf0ee206142e285cf0ace2bfca998163258a195c37e4163830a00a400f80cf0ee22bfc0b2805f002e02740b18135115e05a60c3819102fa394a0b1c185002e007c04e805f019e1cdc3b88aff0b8a4b942d18e8f09060caa02fc0cf030a195c15b8017004a033c02f83a7018600a40c28135003e077c0b193b3117a570c7718edf05fe3ba202fc0cf0ee2061400b801f0052388c02f813502c64ecc1a6405f819e1dc42d18e23030a171400b81e3003e00a42e781e5034e15b4747885d0b76411c24185490dfa05a4141838b25ca2e1c04e83c7069e017c7f992fb118d0d3e4c08188856f033c3b883a503c6077c2d182db297e122414040cf923a0c540c280cd0eca46e406785c5002e007c014879f056e15a49e784a9260a0f6c09d85d707c249041c680ef05a60f743e3878a856f0d3c48940cf917a2304b2388d6819b07840f1801f004a1e5c42e858b019a2e1c06787b11cc60db415e86c4819f033c3cb885d0b1615242a2856d208e061418a85a3170e007c2e292e5004a03340d381e1002e078c0f292410506120c04e92e910ce06e4077838b07a20adc15f891d002e007c04e85c525ca4f2c37b832b069e231a067c79710ba162c5c3801f0ada411c2e292e5004a03340c283150b7a078400b81e30052173c368813b1ffe0f841b683b1057a0b742d180cf0b162e1c00f8025019a078400b84a909060274433843112c225e2433c32b0e6d21762b69047034e061400b80290b9e3f7c2d0813b1ffe12ec1f0837508ee155a3cbc185062a4e64a8c8797117a234c46088d7073638223cbd519030a4e642d185d7003e00a400b813515fe05949d946f7930a491c4cd45d78052061400b8135062a16f42e786d10dee175c4b084a92841175e4d885d7131d1bde0c286f711951d562e585c50eb21e5c3aa48178c4a24723c5c9972c4a27d23add061213a0bfc3c54185830a077c40b83950eb6072c489885b101a54643cf928090b71eec92a927b1122413a3adc75b248223723adc185062a1d6a42cc6730caa46423adc93d0ad254cc3ad485383c2077c077908b20f2418c82687050e06421cadd90888eb72424aba89428c4b072c46e4185830a2472067c9730596172c2e2801f004a033c34080c90eb5061618a85bd0b9e1dc493593a905b2061411887110c4a162c362483f927a195448447d39202195447141858ee24ea40f0801f005207949af81a1034618f43e9904702da03bc1e2873700b20d1a080c1850201209632a867324651f4e00b80290fa5207e7da84bf1f65205e18a893c8fa7159c2b6813c8f8f202c406924f24aa1f4c6b587c68fa7268caa689e28f8f54fc4cd47a78ace54ca32bc1e1003e00a40f283c50cae1e9a1a6c34d117d1ece0f08017003e077c92e8c3c8f4f07840f288828baf277c47b85d713c50f6e2c4801f00525324ace80d2869f24bc3cf838f06ae0f6c405924f02de07844a1940d0b0a56c448b951b121a1b4c1e5834e8f3f0ef44a14797879e1a023c7cd6b0f1e23823c5c3010f5d1bde18a88bd11a64aac45543158ed615ac18a83b52a6a4de42d14431858e52f218ac4310ed615ac8238315115e24a4286892e8d0f400c7fe44318ed6244c21885a30d0e2d6c36084812cdd1a1e46e8017005224a409e86f68863244c3b581e1002e00a446e87970f3e0db49078929027a042c3c5891d06a2245c1e58779125e24344a185cb0b8a007c91c892308621a1c20f86771fa51e2e3b5856b078a411c3c5479f8f3e0ea4aab479f923a0d4448b81cb03ca1dac2b5871b03c6167c077854b2c6d1e5e3b5849f2ab6245c1a8891c8f17171400b801f0052173c0b686fd033a1a4c09e477982ba506a18ac76b0ad6005c01486c12b1204d418a47478ed652ea39ac6c124b50d36148891311ba22bc0e288af020600a400b8291026a0d347cd472f8b1a58ea37bc10b1f851af635e835306a2230235ec8bd06aa26121a6c29112260d4c4574291802e00a40f281df063a0c6c3648136850712a42d1420b8bb6082ca7140ef83c2005c00f81e503be0a44353834d0d7a0d1c1a280ef063a0c841d1819905060272105c20b10c2000498e40ef81de244a35ec0ef05221a9c0ef8377122509860d3871b076a4a5a077c01f004a03340f281e105221af41e583470dde078c0f083cb057a19ac15982d9069a0afc0f283470da60214130891d12860ef439f925101dd1af60ef963d0d7a032448646bd9e860c0479e434d852209840ef81e104660afc11c86a7002e079401283270c7a0d3416e828d079632ac1a387970da61bd438186ef0d7a030c68987470dee423c21f8e6e8def077c37b8e7320a6065478946f780be10fc2418e748d7b07840ef8ee31dca3ba471b8eed032a47021a6c1e1002e07940ef8025064e0f141a383450e061e5c71183a701863b8c7728ee91c6e3bb4180819526a50a460f081df069a0f141e586f705220d341e283cb03c21af41a587010e5d1af639a8017003e02740b7832704c20d341b685c503ca077c0cc815d063610c435e874d1dd23b7c7768ee305fe4d4a3a6c017004a522406146bd83c2077c832904b0d7a) (ReplayFast.packedGroup 6 0x58c2b683e105e6077c82d81e120e2079484b831d0e0a1bfc86490d90662082c21a8443251e429a156c2ad0e9e2e1a3a0c5cb0b8a0f249cd42ad855a077c1b681e30e820a04a5f848921891d060ef9061211609842e585bd0cd2025c86b825f0aab02444a942ad8b961714156868086570f3c48643158656025a130c85d0aaa1ac41f582d3062a4af405582610e820e4418a924112111d061db83dd1016204492787a32bca2434a9f83cf128517ae2af8741077215fc995431591ba217418a85550d621d142af83930bd65a040da45eb83c6077c05580b30bd521762aa891c8bd724241d985ea90b3157c1c994f6862b1ac42aa874501d623f44dd831517ce1d7c4f847458e8a075cac545558d6215541308937078e0f241db8579128624342c086730596175444e47c78f8e24da2aac5550e36214c16c809690a70f1c16b832a8aab1ac449b87c71b720edc1e485548f8f073446e47b38b02032a3d8c3932d051e8616982cb12e51e7e16180c90f411e5e2af95968eab0e442ad94f68e8323ac059895086f70f2c4ce4315857e0c541bd44258726109238cc9730ce6270a358c17302c51896a9289c28bd7199c1444555921a250c46e855f09150fae48e81d7126d0f6e1c983dd101a1eec0da855f126d0a46473867312090976067891c828f0e842ae9683060a2e7a09bc2bf2655033e1ed813711ba0f4c067829106da0fac0e3814707260b4c12e87650bd5097615d85ea828f23741f581c707a6033c1ed829107560db409b81df028e0aec12e896d05a6155212ec8dd07d6071c70d414787a6033c3b281470f3e09721f5c8af07b7078409b87790c4a23741e980cf0b120f6c35d839307a60fac1b683ab028e09742f5d24713e90fae18d893c84bb077c2aa825c87b71d94376875482870eac18d413791ba050c3b2858b287224f41ed8c450d7615941e980cf05220eac00b802903be0dec7ef813717720c821edc1430eca162c46e893d0bd60f4c0678029003e50e40b6871d07d60eac0e5837b07a6033c1d581e10342067418b8711046241e47f49063065e0f6a1f5d2970a860faa2f5c3d3019e0db40e5831a828f07840f182bf028e2e1c15a45558aca29a4a2686a7101a17ac19041438286250a12ec5652cc6155418d414391ba24f40e583bd07a6033c0f081e503be0c6c1b683ab04ba1a9c19080ff18b21ee43e1924f1136312c35883470286324c49746b18da61d042c2892e84bb0f4c067831b0756159453487a911321f0461a82bf0b9616f40ef866904ba242218dc1e503be0c74610831a8aab0eac4b6434f81fe1ac21a6cbf307bd0d162ae923c842f577c8704143869a2542048c0970b7a078400b801f03ca077c01287b302de30f47b3863d06f6085c1798e1728420d3c1c18377064206641a283db01221c0c0a5805921fa466c0a1917687b7005c01280c311d61e5caa78950869f07840ef87050e0244d487e9169233a45dc19885e70086530210bc097187a0dec06783db042e1c141a743db8e060d3e84581d701d5085e04b80cf0f6630f41bd8f6703c2085c0cc834b012226940eb8852842f085c04b80cf187a0dec31e81df2ace0d3c3b986f70aaa1c643d8835107b51ec60eb89928e33172c2de866903be45947db90ed22c60c1438c4217812e033c61e837b0c7a077c3c7821701fe0d3c381879b0aa91e5e0e588ea869f0d3c385478f8e0a1e6c8454217812e30f41bd863d03be1e3c381814b00b243f410b919a8f1f025c06787b3187a0dec7b381e10f1e06641a5809111d6072c429478f8f363e623c5c70518791556826908721123e642f2869b09860c1450385548eeb077c7db916520f243b40c3830511791cb62ae8bf28e4b1e3c1b28a908def07840f283cd068d1b162ae95948d7b0b041eb46bb8772245a32bc5890b35175e38b82410ce64f22218c0b30361102e2bc897487b725442e585bd03be19a41a6919321ee0c048b1437b85a60b444a9434f812e077c0a58059131626bc7f182d321f90a4e35e8983133a0d5c45f4147828e25241678972828f0b141648952812f07940ef814706da0a4c18e911b187902461a780970122403a04bc337012e44b21a7d167012e4052149c34f0526051c1e38909121a0b140b18937187a157431586550e490d3ea86893c85270d3c49e83db06f6157438a8147078e0f141e483b703c2077c48489131286245c486839f0b020b841208293111e1cac33b874311421dd46a9825f1b490a4e92787ff0e8636941498d7687b70d3c0a383c70792172c2e285bd273a19a44848943121a0b1442c437b82c624da1a7c6a70eda051c1b6956e828f051c1ba83e6828f078c0f2814707520e2c2a185d500a1051e1f3838d07460e9c0a38969129a0fbc47181df0ee21d9c4b2896d039a16042b2885b2bf5051e0a3865512790d3632a89a8828f014494b8147187a0e9c00b802501860e8c2e5850703be3bcc84a83ef20b20974382894d0602434a0a3c051252e0e8c1a6834f03c244c40ef90f70b96173c0f2916307de30f4382919306021c0c0a3800e869f172c2de8668869b014494b83a3074e058c00b80250186172c2de866901ce077c1ac8eff1e4612ac21a84591e320b441bd432b83c607941d294bf283e0e2a18ac667076652fa0c2c35105c204220b1c185019e16f42e7831502c61b441a6832b117a))) (q (ReplayFast.packedGroup 6 0x88c82f82291cfe426c113908903c2039477c844b0f264c5c10f90c28897037c5fa844a843f00c4855822320be089c84482291cfe039477c803709ea1224007407b806242ac1148e7f2136089c844822320be26343e693e501be3d4c34e843b0b5d00c60188e7f00f6433410f822920e9087e03d90cd006239fc0bcc231045e4224037905e80f700c473f88bd093500ce9e390b8806305e4866821f1fea00c485c8081264500c60198179219a01ec82f909b043e3fd4111907501ea06540ef843f0ea63d4c03c80191df200c400488270f22138434295b68ea701ec82f8179219a037c45d421f82f2433403d905f2136087c85c8beb044641d210fc03302f2433403d905f010a05040d0909b032a17b402a844d264653349479421003a41d486e84bd06520bcc40d9241026901ee0bc90cd043e42e422694cd20ea01ec4599310843f00cc0bc90cd2136087c86e928f08ae430a10fc5e5006a379418094d682f305e410f907482f3126c21a909b02f2417c45587531df2120c86148ab8c0e126c21a80330f224f94342886528124c947fa90dd01ea330c9208b3e8ea700c421a8de888973fd400c8f52843f087c844844b0ea6021424d862b28f1087e22590b9213606544a5821f20bd112e225849b8c5600cc947870c8067426c46390b9006643344558e7f089223048448fa70936417c0bc9493090a41d4300832721b20aa4292449b806643344558e7f089223048448fa7043e41d4303849b27ca2194a0388bf001d231e7d388ab1cfe00cc86684491182422420e86052136068c2d794930f22417c3429367166a13844c0821f20ea518c42148ab918e417c45588c1211200cc8668fa7044a41d4a4f909a91934ff483a48ab8066433421e90b9218612043eb88ab001d231e46088c584564222460c033219a222c45fc481218522f622c90c291171a3c0074033911642240198f532186120c06d8ef89117222c1188e7e911700cc03dd0c31ea6120c06b8ef880673e9c019807900e201f403d8ff51cfe42e4445907480674c8c01990b8917708b484440339176417c1178e7f044641d47d3818b0066018411b8827087e3fd4270808d0f221a143fe91ab108522ee7d388bb20ea089c84490c309063be407282291cfd22ee34e806f211208c473f90c309063be40c5843f18c2120400748b380de42241188e7f006a01e403e8ff5046e42e217bc0f31a9501be03790b905ee39fc03b90c30fae4364989868d21990bde17b88b321990bde03790b90d1e0bdc346800f051a300c86c444b8896430a459c8b31173037c7a948b380de1a7685c94b921850bde17b8685116501be34e806f086e42aa037d0c30c2601bc45c469d8c2601bc861869d215622e62408483001e3be40f687c50d0a0b2c104475381ca3be234ec7530c2601bc34282090d3a0a340688f52916700d42ed87c505a24d8a456c685295e49b47a948ab8d124362454c4df1fe9224e2ec822b044a426c82f90751b5e0194a708ff51f4e0d244304891831606047d380191fe922262a3854526962a7cb0542a1834e1634258847b0541016638580590e21220e25495f890fb0ed4a784877873e0b3c5e3872a90eb2a0c6b58a7c84f30e3c13c486b878e22ea433c43f132921761a9940c8def1bbc37b46578ace195a39ac5710e6920ce0e395e09053159c91b47f5875e2fc2365c5750d95127e3b2849e8fdb197c94947d788a64fda17dc39705f51e8613192a08f3b0b14613474b8e2e4f2238cc3972c0109e61dc8278866b0f2c19a4311824e0c421c3c3ad070d13ee24792bc894b4af436092fd091e13521bdc75f241d0cae26d848f08150aee1e4876705750c6e1dd85270a5612943f6883306c640ea02fc2610596017c18d924104ba0cac486425d84ba0faa02fc31b00be0dec13082bf074a078c0ef8281018213ea2aac1e303ca1c741e4838a89f713ec165897e89f70afc0f181df074a0a0405594bf0c9a303416588e688471c6cb1b437b8f42017e18d82d306f6078c0ef82bf04c226fc21194bf24920ec447687f50aca213c02f923d1375108e3268261137e07840f181df057e1004140836d07620ad4476866b0fea21bc348862b1879100605580c1181a23b21bdc31b0657078420088530e3a2e1a192c1e303be0ec4060828086370afc04b8554855b0a342e585c5042f1a0433a90da8417427410590e103c241dc19882170796243210bc20b21c20cac10b89708417051c19581e120ee18342e285cf04160c9c37e831b055a38ea18dc1470cd60cac2e585bd02960c6c86783250e321a3483d86688417051c195820b06f61c62105c20b08461bd44b84423828e078483b860d051a0f3c1e5821721c20ab47fb831b065e245a18dc1470cd60edc1b6814b219e0c94344938b0f3a2372156c4e109f642ec03787fd0fae20a42118059087a433a10bc1e10da6085c1e581470ce226aa105c1e1065641dc2e2801f0052173c48683cb02da1bf47fb90e1066e245a0a3c2ad21b6077c156836d03c6051c1f18097050252fc24490c0828f0ab40f0907104c20db410583cf079a1d2c86c814706360cc484b431b855a26744b882c912fa42120a3c2ad06da0984105874b21b20f341e781df20b6078483883b7212e0cc44ce88eb12e226a4067831b059226940a3891284171dcc0b1820b019e23b418d89be8417) (q (ReplayFast.packedGroup 6 0x5e600b828a82c7005c13a4147802e08520a1c017180d03be00b8210819f005c10140b7802e02da04bc01710e5024600b81da805b005c016405f80d6509a024c4c3007e0bda014c38f29ed007e1e191bc802f007c00b83250052024448e4029803e0c9404b4017803e172c2e285bd03c2173c0dd8017012e05e41d2825504c202aca5f864d00a2155402f8cf921160c54429939d028e0a6c14894bd181a25fa00bc261028606ec00f8017019e007c0f2878b1b02024200bc143037603bc024801f002e00a409a81630f161dcc04886f704aa0a4c02f877482c7007c067c1b921150126067816304c226fc00f81e303be012494392490c9a1002077c20b01de050e10586b1137e23b410581bb02c6050c024420b923a007c0f081df046a06ec0f2809105a6413483c878f210e360418089128377098412e801f07de1dc43e341b9859e017a0bcc01f03c6077ca258096826f0ed41bd40cf8d62033a077c6b102c655b406740e58d8254da066c2412ac5030e1ca807b8aba019632a93748093033c47689531c3626fa012c3c30aba122a00fc01f04c224f200fc26100f6007c0248065004a030c3b98163019e050c47640c3804a019400f80c30dee098446e8565019e0e5415f81e303be1aec2f983dd07b6193440680ab05120eac42d8912818701ec48e4065803e490403d88168093007c03d8261004a012406788170b96171416a821712e501263a281df1a5e34ac2e285bd0b9e079446e82ad04160d743ad8912804b490400fc07b04c20b74061804901ca007c4a986550b7a172c33490d7019a01948dc401f851a005c0f1801f004a03bc32a80cd00ca22d40e8820b1a5e0cf2077c5bd0b9619a486b81d1019a019445740e5809201ec13085bd0b9619a407580e5072a075c07790d70caa04da072c9530caa0fac86b4049818601ec16e82610b7a172c33480e50092247438e81a7079e4a5c1c686f7026e19540bc83b9134a075c2bf8c1a82f3195438e81a7079e4a5c0f18025003e005c19e82bf07d60e3438a81df20b234641ee85f3101a157492a89930e4e0bec18282591f4606e4779413792ca25442ae81d7077215fc2e640e581860afc00b801f004a039409b81630eca0e0c0328d4712da1a9c45a895d077a07442b08b9e826f0394061807b0caa0e5400b801f004a058c1d6838300ca398c35380ab0e4e57f444d83670f1a46e4b3440e5818601ec15f8017003e00944a986550eca058c1d683831cc61a9c05595fd06ce1892061c07b05ba098415f8017004a030c0728137019e254c47686550166212444b87e3113e0d9c3b28624826f01243a286f7026e254c70d88ec826f0e5446e85651c3625944a883b90afe04da072c2bf02f20e5406780e482f316f42e5866912a623b432a80b31e5d03962de85cb0cd203ac3a280ef21ae3bec32a87d30bd6254a03dc26100f60e941d383e505b216f42e58669002e009406185c50b9e0a6c41f8f8d1e5e036486b407b84c2172c2e285bd00f60b640728555252e19fc16d8669121a250c65f890881cb09842e585bd01ca02bc16d866881cb195416d890880f716f42e583c707921d041f1826105b619a44a1890d104a2422037c6731f2101961d681230e9a06ea030c24b0081017610892f4808315cc101925a807b1db41d48270806f15d439c40338ed6508a018c341067e0e2a004c07b219a00c4855844300660024018807b08ca0192004c03d211200c485580331cfe00dc03d90cd0012180486c909b032a504c7a9805d1782087c3c94009806242ac03d90cd0bb23bf40198e7f00c23d4c03e806f01ca3be4020800881cb00f484480331cfe01ec8668d7d278217ec83a406f806242ac03d95c12199018603d90cd006242ac2ec9411006639fc03d90cd006242ac02e8bc10083065484d403d80f6433434690d9111601ec018803300ca119401e90751cfe300c15888b8807b00c4855807b219a1764a7180331cfe00c4855807b219a01bc82f81df00c2217c432868527ca49b45e080e51ea6224477c403380f6433401890ab006641d4a7080652186114c85c807b219a00cc83a86070446422401890ab10be0104456803d1df100ce032807b219a00cc30290b908a6430a019c223211200c4855807b219a17640bc868d21b2430c3eb8033008300c4855807b219a176443092d5081a12f442f936700ca114c85c85f90082137c86e8fa71fea06641a480f50f9e417a0bcc0312156010c110905e80cb05e403d90cd006242ac0328e7f006e087c4304179806242ac03d90cd0bb24f1c31890b900f6433430388c880cb01ec866837d217218140bc9075006242ac110905f213601946ac8fa710c2217c1a4936711510df6464817982f2003c03d90cd006242ac86184891df200f47be8245a5aa2184a70417982f2417c03d90cd0d1e2312111c031215601ec44990cc843f4b547be417980f6433403790890062224c855407b843e39fc03d817920e9087e84d807b20ea00c48558037043e111c03d9075006242ac01b822306fa2082111c2452172088c82f90c3045a52e445c908886fb1e646f4424580f641d43fe828d048a003ca1e867521b1091601890ab006e177c9b44223806242ac10f822306fa1e4a113c8070489088e03d9075006242ac10f80371bd1087e0188445215501ee01890ab045239fc222807b1f4e) (ReplayFast.packedGroup 6 0x24942fc85210032001448f83930b8a003448c89f306a24d0c48a400d87ca0bdc498850f124a172c4a286ef0296003217bc5cb128a163437685cb128a171400c83e50abe16f43358675010e243a0a5c5cb128a0fd41fb8715127e1d7c6f88dd9089a1c3a002c005127e17ec1f282bb2c9e17e2002c5fb05760012006c5c500320f942af81a50afe0bda002c93100321c542fd85f302de17141f2855f034a16cc006800507f616ac1fc857d0a120dac40288990f521a9c3b387110e16052c18185eb022117ee2e589448be717cc49f801907ca157c0d287150afe171417b45f3ac9e172c2f983e48bb317143af8d2c8b9f1b24a9b45cb87ca00642af85c507f60fe4ad2967e8b8b00640e683e48b271b244b142ed85da18fa2b9c1630eb1137637886e701210dae00c81a507f60fe426e43638cc61ce200cc363003224e21aec15901790d0627491d68533590c14c407d8d822d6cae487068033237c1ae85c506ba17e41a0835d127e15cc2c9801907ea0fdcab392bd022a02f4213909f090642ba00cc3f507ee0dacab392bd2ad6427c08a80bd003201f22b9c34106ba172c49f85810e2e17641b583f50ae6340417b45738e6e1454495407d86c60fd403b84ab1d56428406e8f6e8033569c95e956701460064016807d0ae6173c28145d9868224fcab392bd022a176421380bc8bb3559c08a956b0ae6173c1b485028b9f4af41fa83f70dfe21f4247827f23aa467c882830112290bde17b95fa8b9725141a0835d127e172c2fc80898ebe022430f83b50ebe07822e5c75f0ae754d41fa83f7257a123c8ec436b876a173c64085cb08150da60ad8361a57a02f605c80bd00590d761a0835d127e0ed41bd86c12a62236428d851113aa54dc4f5435d897a0d0449f964f06c20dac1ae43618a22146c360964f0ae6176425884d5082224921a0c34106c20da22f9c5f30a2e14444f282bb13b117ce46c88cd05761424468436986d217162e288b08bbf0d443d245c58a2e24aa1b4c3691162144449882bb12890da61b485df116116c632a887686d3251429083690a3622c2290c8b10a2224c21b4cd47097a157438a85b30b62138437680090db6221442085210afe245448f923d07f60fe442688550a721e341b488e08b7b16f491e436186c2075c1a085c51a66247a2f5c77f10f61aca1b0c3410bd624ac28a855d0afe1c541fa83fb07ee0fe4492948f122a35ac44785391a0e340422783608b8b17cc2e285f3138a27942bb8121259e145496c80b913aa0454026c04d2ae600b22f9c5f3146627ac28489e48bd74bbc69981bf2afa0dd42f589c512aa0a844db857d043917ae2bf855d0e2a06fc1c683fb07f217342ca836928d90d061a089310bf6143c1fa85f9124a104468085ea8bf724c428881d7123e17e469988b08bf324c4284892a8be726dc28489b28bd716042ae871507f60fe429c884d06890d061a0855d0bd634cc0df8f8f071a1a9c3948899101217cc48f45eb868217ac49545f383ae0d122f5d48f0b02157438a83fb07f224546b5888f249e14e41b494e486c30fd41fd89151ad61abc44a8835098e03fc0d143419162146c28b892b0b02157438a83fb07f20d041b083690a72223c39486a72a6e24921a0cd47122a24941cd855d29ca228492a83410e51007e120801e8bbf075448f45d986d626da2e7c055251e540c43e45cb891e21f22e2c2bb123d16f6426882d07ee0fe42bf84a08b771db407545af8ebe03aa24dc0cf1119112e3b980ea87cb24e41b1c49b07ca0d8c285892487cb16bc1f2844b138a1e9c4d945af889616bc4a2858b224d16be22589e50ed2162ca8b45558ed216ea225c5550936112c1b189251256237c69985ae8937126c498444b89361554225857b0b0a449c4ec444b8aaa24ac3b8871706c6593c0d283fb07f2249449f80590aca1a9c22545af8a2622c22aac3e5123d13be3b88c6289bf0cdc9eb44dd98b215949fc449b8b120f9448f85692aa9122eab487612ac9112e29c9618888f16249fd440d81de00b420c84d688131b3c27b4401800e155a1f9c83909d90fae3b5875087cb54641b5894487c7020498243db8f1a190a1c3c04b00ee02721c2c6712b650d8e254923f128a0d8c1b5c3bd29ca20c41b5438385ca371a1bec2c726d90dae2c383f707f219c4250436389524edc48f435d918626cca9888ee869315a497843438cd620ea1a0c6a72a6d0cfe3b4859e867b0e8c9c242a3841a0f2c21782a305790cd619b851c863703241dd81d70afe0c6c995923d06c649d4426432b90ea29d2192c6c1065621f218ac2e509b90c16239925f26750bf6201852b15810bde1fc83fb10050ab61d08c1a85370b5463642998722597a14ac58116490a4e1c894f6852313a4272901a851f13dc3b9428b902620242c0855d0b2909d61f9889684e31d9445b426190da21bc92792552bed0976a52887c84ab4a94a72424ba036139481042238446092c501810b14bd092e08181071561088e5498a43020a2e6a030c305140e07ba00bc01700c1017600b805c8083005c020403d802e00f200cc0170031013600b804c8437005c10d421f802e0e1210bc01709dd031e00b80c6842b005c2044211802e0bf2105c017070d080e00b834283cb005c1b541e3802e092a0f0c01704e1077e00b833483b7005c14c41bb802e0a520dcc017051d)))) (q (q (ReplayFast.packedGroup 6 0xb5414047c78f8e29441a88a488c7318cc31c80908fa7408c0c08ea68f9f12dc28047c786aa0d5c5c747338aba156c39947b583f602a2352c4b70d491e5e0ae93ee8f270b540f8808f2b011e461dc8b090dea1e2e0ae9578827f0e3c09f476982b61da2399c2fd17051ad617e8ae2833701dc0cd442385d6108a2e1c07728c10dde28b8b228623285413bc517161908fe35a86c30e66543413b837681971644920879b0b4a0734065823f1505032e0e682bb150a1f4453986730596170c45288710d2e18ac45092550b02032c326855d0f161e3c53e851506221cda3c7c4b10ade3172188c2db2536043418880bb00991e2e391832b14ea12c42b7839b0e521a9c38684d50dce1bc420b878581221a0c3f647838a2a1cda3bfc51516151dd603b85028ed3055c016475982ae04540ce47418eda543a044c6ed0112140a2ecc7830009163e2b98751004911f623e8025031215cc2bc92cd24e64b5c13f803daace04542bc92cd007a33ec05e4573804a1db40c4447d804a06242bc9661259a12243b6847d0b4603aa23ec5d913b904ee23e858e803b0074008813a8a4329ac28b8be2831315cc0c48521161d0626920802503121d04587876b0bee54d4595864d2a4d1d4e06e8e9c8e731eec29946f996b61a4c32d81468bf355942d14573961e0624012857307d616d61698739165515ce37c8b0f031200943b087510b160b4c0b986fb093e16d42fc8a7f0eb20f5c3a9920f16b60db432d85728eb32bd41a88b028ea720343dd8ad318fa2c7a37cc1890df2009239cd32f15a51be63b589dc8def350c012460f8766483a27bc1632cb50626593818903ae2c3a0c4c6f90312009427b82d30dee0b4c3bf45b587260e3c54a44f78df206240128aa917aa157c3cb859516a2213c1d987bb0cce13dc97e86c317962d245ca4189804a183c37c8189161e1d04a988b2b15a61d5458f4189804a0dac0c4425d8c561c1412e41898df2490416e85b503111be637c87530ed229fa37cc0250df21bae1da875f1a261bec0f086b70dd51be637c8b0e8dd7076c375965a8df30c6c572460f8c1e2f4c37c87410eb207dc5d48b5f072e1dd430780eb0ebe009237bc6f70722491cacd8abe8def2a3442c8b608c1f1d6437c8b0f0c1e1bdc3a0873915a50a8e97e86cb0c9a196c44e81470cd60a8a307cb0f0df21d04012860f0aea2ffc50d8a7f0abe054c57a46e58dca076a307c6f90eb200941da87410ebe55940f0907f0dd6183c16e42f7896a0bda351c6a301f612ea37cc6f9164e49043ac8025161e1d4c3bfc77f0abe156cb148ab68eff1bdcb07932b072629fa3bad24717c91d6e331865d01211d663ac8a6703a22f4a3acc1d703a6295a3a9c9e900491ac61e59550804b1ac401282bf24d61d4a358c6b1004a1d641688b5e8d631d4c01287590eb60afc1e38bbd0d621da6acd8ad28eb70b2c1688b368eb31d4c3e8802505962b923a0c74105a22d423a9c0250df30b4c58743db868a213c42a927b07b516d616582d316e916ce1cc81b4804b2ca42d985b50df200923a6c5690b2e12a4200474b80e605b237cc2d924d51ace32694f48b6b16cc2da80248bf719cc120874b111d16d62b487712a661aca2d9c0252a322c3c1ca85b3039616d22d9ca7f24822cacaba8ad28a43072c53f426184c21a52012cb270b660f4c2908025039a17ec37c8abf0fa22a34338807a8df316cc1e9886b0a4117ee2d983d3004a07345198a7e8b672c9c2fd8b0f03ae16cc2fd8b0f03ae157437c85f914fe48f442788550f7649543c68c590d8a0f7c07f86a706062bd41d595088bf72c3c0eb92410bf51be61ca872d07b914860128b0f0a422c9a2f5c8490b97323c44f45218a42073453f4521a48228cc96780ab0a4114e694f8d6a804b009429c8b0e8b672b4c70d8a7e8a732c9c2d985cb2c1e14e22d9c55d078e0e9416b91c5177a1d9cb0785ea8a6f1be4afd438b815603fc3538bbe84e714dca764025961e00941e4876701d64b6c2d9426f84de09cc1c54025804a2c9a3a2c0c523751ce639c848c8e830b3456947399016493ca9f8b2a8def0ef459546db908e1b6a0c4c683031242122dad2471655001600285b48db7001442246bb800a215a359c0d103121a0ca8a8ae4820b040c0828ba48d630b44546469d8ad212a4a79452196562b94569839f0a411a6616d83fe8c47117c31193448cff19d406487848cd31594321c2d302a509ae2b28d888187495438a937126d614bc17d40b183a60b342ae96630b62030c5f6865506ce0d5c44b87e310e209aca9186990162176c0f786010a364c8218dc2d30cea0c6a31fc84f10aa49ec9a74631a5a60d12312c1c51c35186e427834480f70e7c03d46078156269a2fdc57f0a7117e61dc8b028be71d9c8e245eb8b2a29fc37c884e8bb3074c50d45cb8ece16ca2e2c3c92ba116f61728cba804b2ca45728025165516ce2ae853915a615ec1cf86550f6a16ae33593748a73087456945218b0e19543ef444d877a0b249228dcc882b0ef4b3143fb8ea210cc27b43f987224a621fbc2c907764caa1fac3a1055a53dc34594dc87cb19c4a6e436b848e0b5430d42f7823a582a145c28b2899052e16b882280331dc4711400d882a5682002c5cb00320f942af81a507f60fe44a282f7126215f4002880b0a721c542ec893e800b0f9417b89310a1e) (q (ReplayFast.packedGroup 6 0x2c3a429d5a7276a559a10fc1790712087a422c55f07c921063b68a6c907355345a3480790d64b223f6c76d27e91e8610682388f0b0f2c9c24779872a0e4c541407b8cea01ea3aec1d3141d1cce969892c8e4b283c28d8ae08e27288428d8b1c8de31ccc28d851716f11ba628b8b248c9719c457542a18e3a0a82212c3570e490ade0e3842480db01b43254099856e0262066c2c501990da60ab8368867b0f1419e45c58822220a0eac1d5100d163e011858e85db1ba4176444f874617121c3c44f070d0a6e123829a8d8f0f2c766421b8796086a352c3a110b517be1d085ee8b9b075c2e646678e2a1e82325c61317ed17d61ce85f48997072c26545f1839617c210fc3ab043d19261dd83bd15d5180e1aa86028c530eec160848c8c070e4c4f944718722180a03dc2c500f5094617486c70121014e2388250809f0804029804f0815169e3388c0e866b184419a42ef9d2a035c78341f3848e07cc123884b041e076c17787b489ff14eca0544918a7a14ec27f428783e21244943421989620a1410c809c850b012c02384d6843301cc03b94c8842f0bf459841e3a7fa3e2c1a5416b83f6085a099cf51210e037c73e403181922baa011c0230062199c1f741138982468a065d4cb09f9008e01887d1004502660b58e55031a39ba049c53b0a8e1262011c0230062024c06882db0c7a026c11e81f50476587c15d83a50d06026421385252726308c17587b48133119423384830fda120426e82870a06044c0ab81fa81270344011863d00620b6c3b683a5019652a41428093013204ccad1822125ee1d7438685c10b6e1ed4ada80f52c1a1b42099c03105761a0c01180cb050a0b6c31e876d046a07d409987ed09ba1c3431481e3043104ce227845302650a161d282db295218f411d85250c7a0b6c232846709061922140d4f509f902fe84881951ce9008e01887d101a2192c05f8095011e1ed40ab80230e0618d43894023817e192c04a808f0f6a055c011803105b60e940658591295206743ae80ef046a52542558133a17a4284835907f0b4e3d2205fc64b00620b6c1d286f10e0a1c0c31a822f050202fc0994281850a0a0432f837f0d491bc6325803105b60aec2c88779017e027403b807500e6140c11a86f10dce07d43c2477985b61dd62558ed88c97034401882db01961644255864a8ebb14949dd85028e6728e428a8a368d6b145c571466785b600c2328d35b24ed086641f86b50e66100c412416184320584a0d4133813a01cc3ba405d8892110c7554031806204cc02e80cb0fb64312099c0cb026600c41bcc0d1062319947aa4031806201742c895870ee500c602e803110760ba40ed83ab10950a3e2b886508063164402e828f00620c44333929b022603441bc46678b22017401883112b0e1dcc39d828f0ef119960648ade862304cc18843838eb6544a1bcc7b5024e02540d141ff896213f404093fa826707fc018c05d0d9212c41d585910f1e54dca0b958702660de4003811f051e1dcc2c6872f09fa02040fd802d25ea06ac01885e286f3017436480cb0b2254dca2b41ff8706164406583790726017433381ff2b0e1dcc695817925020a261de83b9161107fe17482470196157c1d5883b03b607fc332828901565a04a68438381960de41c9805d05a61d741f883dd15c60ef41dc8aeb15ba0e0c412c517141d1d761bc80cb0ccf157c5f9437980ba4904065837905d2561c7c1923d10aa2a0c3c683e505a60e5454283dd10760ee40ed942914ed0de618d8a72840715d4101405d80ba490406583790cce1d7453c855f247a213c3dd965701fe58323aec3792482032c53c855f247a213c3dd819a8ccf0de457743f1858e2ed21bcc05d2482032c1bc83f10abe48f442788550f761e3491d8b491b2e04fc07f960d1432276c5804479aa6e3084b0643f187e20ecc23c855b14fa199c97e44798afe165442a878d027e29dc23c83e5150911e62c6875f28710fc61f8855d15050fc62bf85951506213c42a92550f1a565409f86a714ee1bd4a41437980ba49040658a750abe48f442787bb24aa48ec1bc8af90ea21d7c1f28afa86f3157c07f960d15e6130caca419b961a2bbc5a48a7880bb066cb14819b0b22032c02e42238aba157c556405d8962001c25590c51a1a1dcc2c686ed0e5e13f4a658081217a4dfc41d83f121821d7406883790d121a3485f907f04f615bc054847900ba4a8a0cdc19b2482032c2c884ab218a1d7c111958f104a157c2ad8aa6904b1654586884f0a2a1eec420422384460f9425cc55f0ab629f2111cb250a2a2c720cdc5912482032c25590c50ee61bb42c6873b04461de4043867b0a02066c29e854d096e12e40ad865f092e4e5405f87b48ef3164425580cb01a21de40ab815b0f6a02fc41c42238b2212ac09c82228337140c9bf86b90335140628084fd02b64dfa3bcc591095620943bc850290832f145528b49172120fe5928517144120e604a8e96906306a459c428f8dda1bfc1474827809650521b1c3b30d7e0d8a412cfef09c20024281852520d601ac36fc611066e1b7c44387fb29311ed63da80bb0059088e7cf88250445117e31c845e904b145428d8a1887c30ec41f0477f8efe2c320afc16102be00b240bd62b0ef34ff43bc48138a7a4e5a32fc6650cbe02423dac7b50059201e1de88e0900b11bc0674803848e) (ReplayFast.packedGroup 6 0x117c36380ff10ea165410e884f15061eecaa9445f90ea1ccc185c96b150509deabf837b04ee0bee50a8a0d07f2288213bc37b2afe0bec6a3827706162b644468ad086170fe437442fb86f655fc17d88570a2216d217dc57f04060ebc36180370cb60bcc1fb82fb06f655fc22f85b90616165428d855f14f516e625c923c88bf21543c6845f15962b343018a7088bf21543c6884f0f7616e453c85f50abe117a2dcc2892cd1080e2db85b904051dee3bd87e08cdf22dc50646378c6e2684433866e918b50ac0ef42ef944a324c51840df85de036c06f8e3891870934054472582620fdc0e988b525910fde11f813107ee230c2278725116a23142018a208e4b593c39248c58aba157c50448c38a2204c2460cbed15a114b65f68aca87ef04c411f852d0a22285445a857d13f221d41c983f686471a9c19148b59a8e1c92296c131047e55fc45a857d0a2227e4510852d142922d60988d470a221c962848a188beb2c344968a78826304c4392823f074611f4012857314fe0b2c2c78ad32be617d2458c1cd150904c6392823f026222c4a47837b004622d245fc1cd150522d60e688b514e122ee03d8ad89163523c01182bb116122e65428e1b15b122c645888b8915f22cc56b41318e4a04c411f48ad81fe1b1a2e7ca210e26145c2e78b2482630dec15d8591004604c42d288ad115e172e96780ab0b9504c645d88bd004604c445f8581043a22e245fca21150a189456c4131804604c441f8d93115122f62018b3091771ec409888748393287c0e48a8291730bf456c48b792d6287a399c96b247a1ccc59148b580f62a0a459d59b150522c62bf959905fa2a12457c1d31419172e12082c50b962fb2456c1d3143d22ae5688515159d22a650688958a2e2b4243ac55d0abe2a0a392c189047e0c6c392486594e22fb454147b18aba156c59147258e4a08fa3cfc58d0dda173c25881ff09fa4c4499f472580462b34392875d96d2523cac647258e4a1e7c53c472582622c342ad8403162a2e0435ac96b16250b9e53e8b25052a14b2137c2c9058a2b3211fcadb0417082c083948f0c8d041e105810705ce2bac11f86b50b0215741d1858f0b2a2134427924f19262b7413785bd14e508fe35a823f15d11ad635a8ac707022baa35ac37b15d10b9e227810784160b9c35a8ae30256041a35ac0230a122b92173c8ab05cd17c631a870c85cf082c2f883ab00461ad409586c92a0a542417386f1833a1d2c93446b58be2109c2c745f1841616442f8812b1c2e1b24934819d011e08bc388870d0f1e047c0b687f50cfb1bbc3b945f195be2ba45e18ac715c6156c33e8a730be255fc575467d97020a4c575426fa4e6150409181a707460f1417283ff04de51aa323c1cd14e5082e1058ada88bf0e7433e86c68417082c507875d089e2bac1bd8ae90aba117c539851715c615bc91e851715c6213c2f7851115c9117e2c0837b15d20874563858f1e8e109e2848ae28417283c105842710ca2252213d5870d8655fc56f8a730d6a192432387b101fe3884392420b915215dc1d6859116d249046a38d41273e2f0c16e820b21161dcca89865b0912123c378887505d2109c22f48ab92d62b1a454d57f2482225656f8ae901622b1a449c1c914e51ace61a8c4b01561aca209c41304f64d2a448c5110a122992446c55b07c921d643a85110a2e2dfa08fd303023e03eca0b48759472142451d42c187220b04aff47578726073c3ab4249849202a23abc55f0ead205616e8bc321151ffe2ae855f15311d5e2bf83f68df70d1456246f98db231c22f8c55f077a17c22fac2410be91b8e1dc86cf8abe0e4c2e6444d87221132363c6c927cd0fb62ad923c86130fb495d40178b1a20ec376867b03fe005a127c58d10761bb40dd824e84b70b841cb880d04b61fbc18446678346330c388440d8ade103212dc715101620343ff925504b50bd60aa8ac284cf090432a871504ce0bd433383d68d6f19347b442678e2a54e417c95f504cd017602e88748cc33e4c0c08e548c2b3afc21e8eb482cb02040b2452d87261132280c36f0dc513de175811929dd0f5e162954486f715d442041b187720e441eb880d034a06c2185c6cf2a6d06c608182e103610c1e1a8829882c71d7c37d837b0d822d6c1b7836d1fce196c0b180910eae185438342fb828e1b1a12cc6fb0df1093ea9b850083631fbc3dd81b303620c1c185852d04c6096417d41e1879e1d7c37d84f703c20dbc33081db049e0242330c75f0d6e3f9a27bc5bf0cf613da101c66104051eb612086291866548a238c39108e1013e1da85792a5a013a061c39506a2030cabb4731877a205235fc673059246620fac63b03ea08f21e6c75f0d7d049e1e69638822f045c093802c8d7f50e437787ad0a8a14ec33d867905da024435f83ed0e61222e2c484ee910b032450745a18ad61dbc2d041fd83fa00b2441c5832af511c6a9d8c3308e121f62aa8a208d7b159c26c45d187421742216c3bb06a20b8421686bc90f748c4a8d487786a227fa43ad1db088a3afa211c2470796108a31bc9a10c6d179616582d3146901862f280608d7b0e441dd86bc90e70e8c711486d8d921c42323c2cf158d041e3648646820b041454a8107156d0dfe1268784863f0dfc1b8831e862b1b0c18a48658a22163a42dc3a918151916062864490b3575c42648578a22))) (q (ReplayFast.packedGroup 6 0x7e56f8b150ce6007a12bcbcf12d62d3a0e7c1cf0746095a00fc26f003d095e53c81cf84ae034420583cd039e157c5f981cf108a2b6416980211592157c1ef81e1115e15fc93d95fa8817566c1e643f582aa13da1e6c3cd08150f962848a7c84af095c1d18a7904af095cac683cd0abe0084acd8ac9247a1d5c4278ac70f762d24a688ad101560f921e6d58d14e215fc18d83f703c229ca12bc25714f20e8eacd8acc84af56341e6840b0726157c0d28021074615fc2ca884f10aa1eec3c683f524765344a7b825701562dc41f2c8c307c9102eac68a8507f229c21e6d58d079a157c01083a30afe102c2ca43cdab1a008425c83cd07450a4e0d5829286f71bbc1bd43e587ca48f2226caf10a1e2bd21f2c8550f1a213c0108ac914e204fc1f28acb15b249543dd856f02c61bbc56b837b0ba2106435943cd94e248f41fc83cd1509102e42788550f1a102a1e6ca71109e215492a878d10ca04fc3148a77079a29ca205c7bb034a2d242d9965715a2095c59243a395920fe457d413d827a06a492f437b8e120f2c17a802c86ef2a4cacf8b3c852715bc2ab846f0819095e1cb8717077a0a4c12b8c2a869b026c31e82390a4a119218ad03d09ce47f2189c1290832136a128c38f04a10b3e167834c85d30ee42e642e7ab362d7216fcc93248604fa128c3510e6104b6338806480430084096825116d10b0641c8b5684a3523c096958d0041082e0eb8b14825b0bcc096890b0e4904b6a47812c80cb0e7c032412d8042113c083816d025a0bcc5f6888f249e242c1058dcd03f35664542416d839a29c2096d48f00420dec45f41078b0222c2010c12703f215640108bff02d900860fc855b0abe1564179812d026215f40838127004205b6a47887480432104128828f0246102c01095310156079c0b68b0c851f29e42268a8484a329c4a988ad083f30bcc0968131020e094414781f90a120b04179812d0262143c147810704a215f4093812b0d9209bc16f83bb07224caa16fce2116150b065918b0d0776598a0fcd57f05e604b40988107051e0b7c287859104de1dcc0fc86c90e1651c43698b0b058222f216fc2f3025a04c428481272ad60a3c128857d020e09bc1738e17249a32d40f3864d05be1eb458a85c914f10b9e1738b0c8583558458e41f98a122c9459181f911810a3e22783a305e604b40838251026215f4093837b051e34cca8288bd07ee0b7c1cf88b9034a124a147c2f3025a04c4284810708062c92128c2f3025a04c42be8107051e2b341dd825115b20b041bb8ad685831d7c40a428f84a2113c56c425185e604b4201810682db18a461982c0825b049c096878f02da0a3c012857d04a20ba41fb8a7084a3049c096828f0f1e00942be816d0d9204ac26e82510516143c2ca855d02f3388458d416d824e04b42c8878f051e385c364812b02f20f4c0ce926900e608bc08f8711267e19f40b64179824e04b414786c9025605e44b1831282f306b42968127025a0a3c3c780250afa157c189961b062a2134427924f0f7605e464983f48a5b049c096828f0f1e00942be812b15ae2b342c9961b062a2b2c42c88b889bb049c1d783131a660fde10e8a82875f29c46998acc862b049c09586c90b2a143c7108ab282f3495418a884902f10c565f68aa0851f0a3c3fa85710256317425a86f084070ee4583412d862a049c101956b0f620ba40918251025a11f42be85950517213c42a92550f1a59a41dc852d160d04b6093812d0405094656b8acb07720b4c145934715b209445694315824e080cab5890b06271ad456642e982460eb40d382e507962314a84412da536048c1d6812d0aee070c05c80bd0ed2023c0cf420384060ba41fb8ad885d3080c25c8313024e0ba42a5420389720c4c101831514f20e4416781e129ee2a12101c4b90626078410185512c1e049c1748289073a0b3c995420386260dec1018ed6862b57bc189420386f6080c3bf42e9875e1c6c13b831484070ba436183af040600dc32d84dd0b4f18e4386455185d21b0c1d78203006e196c04884dd0be10fde0f0831284a30ba4376883b0cf619e40ed82512c261c321c1c21d15750c4e7c1812706260e0c568850915a60aec1fb8ad90a97169c5654313ab362a0c18983811171150e14483dc87ef1bd43cb431394fa142428a8025062629ea1c1cad114e222ac5668509004a0c4c56c837f8b020ef4367431385d21bb4189883a862f16041de85cc862744340ed42ed863a006c13bc2e52a3a045c10fc1ab06fd086e18b831282f356645a5412784ee0bcc1fb8591029616d40bc821f043615442a1854b1a56049c3b982ed0705049e2f182a9024d16d629082f307ee09dc0a5858f116a15f450a8a130dc627e2290c5110b1e09da22fca1b0a1e285a20ac8910a410fd6542959115b10dde1ca85cc84ef09dc33783f51a8e0ddc4b588a886ef0fd413b8d4706ed0fd613b866f07ea15fc2fa82770b690fd630183f50b9e1e7c4b5889487eb180c13b887508be0fd453c841514e10fd62c0860304ee21d422f85b911322fb41fa8acc8b731f044048c59115a16e2301c27710ea2a0c56b86030b9e1e7c399460384ee117c589887507c9117e13b844f0cde09dc22f960f0b6a17d610e851115a516d62888b2888bf09dc43a85cf0b02117c5388ad70a2e2b442b784b10ba257ea22fc58104ee) (q (ReplayFast.packedGroup 6 0x163a083c01f071e0d1443a8257020e0b4c10180ff03460214322829a868b058c12b42cf80f61d7c4f481e11029095e3678a82826f01ec09b858f003e285209bc1370a120e6c2ae857d019e01ec2c88a79161a0d142b78256814f07cc05180a684af306c427864d0f7617442d9854d0c0d04de03d813703c22c4a09bc07b162601ec3af88150c1e390a067c257026e033c03d9241003e2da4167830506ae0b4c39683de859f01ec12b81372482007c0d3871d143e144428d8189163616343768dff2c1a07fc402425780f6095c011801f16d2033c1a682cf0aba0c1428b83570b622b4212bc07b04ae0d845b4425780f60624067834d04ae1424920830501622b4212bc34d04ad0b3e1828ad70f620d5c167434d80f61d7c375834c87230eec2e64257a482007c53140cf80f6033c12b8023003e2da212bc07b0312033c5b4801f03874bbc72140cf834e1c7412b81c30b1a1bb42588dff03fe11bc067849b08f64ba20e1c07b0386095c09b924107032c4c10e8acc85e3034433282f086234bbc00f425780f60c441c08023274a095c91e884f24aa35ac589438180f60c440c492410a12095a1b0d241003d0d364f48814862301ec37580d10ebe0c42185d3a525de088a0e4c01f0042284203dc1c900f61d9c8e2801f100d0a8600f959b145d072618581c9069a0a84375807a869b0a8418bd24106090a86150830b83c201ea150c07b0be60a8450f89f91c362832150c07b0be6007a063d607041a031a03dd53d00f6072615d8511004901eeb19807a8143007c50f85cb141901ee3b383c9060a551c00f80a1039201ec1504305803e19ba178c2dd17863d02161c53f134d0ac60648ae284e7032412082c304e658c2150c893141d08561b79626836f0854508410da4aa1eec1d08c4b036e1934055810c852b1c742c684b10e5e055c0ad82938526103212ac1690cc100ae1c7802a835306a4211424982de148210ac2f30e4904c6179813083e702ec124416d856207ca030c47f0609013e3388254809b00fc030403d8b2a213c3dd92550429007e02680211592007c0b682950abe00f4b278ad72cfe15bc3dd92550ba2013c352416d809a007c01e8d3302d90a56026801f007a0f4c1d742158d661742027c81b0d65013600f803d1a66013402782151c3622ca10ac04d009e007c01e8d330615082eacc8a72820f21d454196810365013e00f803d0042593c02782bb0ece00941f782d90a1e1cdc10a92390c7a51c420d958309a60d32027c01f007a34cc083964f117e21d41689599009d04b69568200809b007cb27803d807a2b4401e801f025a22ac2848ad30eb20132096c03d00422b242ad801f14e205b45a487bb109e14242ca8ad30b020aec56c403d807a007c1058a33164a0a5459187b102590a5600f820b146600f43b68db9078e54d43268b250f662b8a105c01f007a29f4acc857d052a0aec58f403d841600f400f8a330ab60b4403283a310d6007a01ec01f007a082c5198b310542364c57442a1803e21ac105404d82424b3c05c804c825b0b44096420b807a082c00f82bb05171424012420b8042007c01e828b0542082c955824f16610a862ad88bf039a0b44027c12d150900f601e801f0042013a145ca752b3216042be8afb05762bd2027c04f0eda0ea46dc8c0b078e026c962863d2472199c11c86b92775013e3b683a9009e4af4aa3953518160f1c247834c807b1454145803d003e28cc39b8b1b07022c7201ec01f0042013c01e428b803e14542848b17057629ec58e824f8b025662105c3f70b0222e456241cf87ca29fa0e1c57d161d058e1dd8ae880570ee4b2e401f8056007c56641618db61b7200fc02b003e1ad40b0802b03c22f0c0f0875f05ba03443328f6482c300ac566802b003e073cac7821d16262c54a988b0d0ab61654201884d15be493c0b1818929ca0edc1e08afd0dea058417a836082c754c4721402b8386082c0b1802b003e2b5c1a2802b0386082c0b18ad7039e049442792550d8a1a9c7c78e2115a6143c567420b839e00ac0e1953100424f2c56c8ad70b020ef42ae85cc838700ac00f81cf0386082c42a878d109e49540108ac915a20e3c6b583f115ae1bac563420b87da2b420e1c02b00422b245688ad902f30e3c2ad83168057073c00f82cd072200ac145817912d62c8c92384b106362cc41278ae882f3073c00f802b0afe062410e802107220b34145840b0aee2c8c923812506362cc4574817907ea1bbc13c8709038505e6092820b0a1e1a9c0bc4279879e1bbc67e420b824a2c1c13c850f03ce2c6c10582f70136541a0e1c0bd06de070a145d531248e0c6c59281e115c500ae010801f0ab60bc420582a1051600ac6b5428b859a0e44a7b8b31063648f43768ae90f160a2a205c96b15f10bc600f81cf059a0e442ad94f705420da4044857f26561e4432442a18a12062200fc01f03ae2b32107c48309ad082e31e94c6803f075c00f8b1305a21574032866b039e19fc3388adf0416083c092957d05422c3c28792390e6d083e2058b0c803f075c1078adf05ba073c95e9567022a02f41da8021009e1c6c16881a70afe034433286751b6a3d9400f8f610e9e517ca2882f0841f073c95e9567022a02f40eb9531161a0084027808f041e08e431e87828817142441d8188879b14e4a9f43a38cea192a137c8bb15d5) (ReplayFast.packedGroup 6 0x1b0412e826f03121bd425880f70e6909be288821e84bb04c42c08135028e07f4111c591015a008c10f85172b322d3a10fd599144d051e09a8131108a007c1d981470407390c10b413f84062aa209ac037079600a409f8217031215d437a821f09621cd436080f7aa6e59d42f48055287e04d49fe80f6843f00a4178802913f1080e50085170a36080c553413f826200a4288813f2c8e280209fc50f0a1204c4014801f2c8e04fa0a3c5710d824bf41b1865d028e1f64111413f87662a9c12e8aa4826304c409f855f060a04c409f855f00f6087c10b858f14ba1f1c137421f826204fc2af807b043e297444887c703fa09be2658a30843f142413b413f805201ec5518aaf05c20e3c09f8351101a1fbc1378be11416144428d8abf043e2ad2137c02900f6007c10b85092c522af2098c07b026205bc288851703121c4c0728b24826301ec0988217144104c6137807b09c2142413b841503fa04c213bc01f00f658a4592426f805201ec1378be11416144428d8abf01ca2ad2137c02900f6007c10b83b30a12143c55e8ab504bb1b0497e86630cba051c3ec85a684931f4401b423f80522a0a111c70d0c6a1d6a0eac383151505e61ab887682bf0b7c01481791535033e014807b150902c6af78036805300a412480b1019e04bc2c0821d24822b22067c0cf016200a41248af9047e097423e40cf8052092405880ce825f01ec57d40b1825e00a40ea8223004600a4097815f00f62b640588b3082bf057c03d8029044604bc1e9816f0b22277438984332a6d088e11f847c82bf00a40af812f03ab590c0ea415f805201ec374412f825e057a10fd60d0fce54da0afc21f02be00a439185810a22163c1c0421f8446087c589815f0052097423e885d15f9087e10f8223844608fc23e8b1304bb0ed42588577094908fe288802884472c4c014816f049234a442982eb195600da10fc15f15fa2c34338855b181d057e05c812f90d600da08ec07b166102e603d8b1480530c5c0148361047e087c01b836b01720ed436092fd023a11f425884fb2ce9047609383bd05a60474405924f00f60fe417740b9806e0dac10f823f077a0d8409382d301720476246822307b902e61da802925fa196c36586c1028e1f64048812f064a047412e92bd08fa02e405e815f0852140a12ec21f09c2204443883b500524bf49078361047e00dc16983bd0b02117c95e826f04ba1044244846280530d8411f803706d60b4c10f81270052288c3aa8a4480530d8411f803706d60b4c10f80290ab60fe4515426f876a0a8a11fc3b5006e1fb41b08a14843f0d8410f4223871e288a10fc07b1441085e2c7801e8417388425540a78b020ef4053420381ca2a920fec07b0b220fea0fcc6311b2d072603d82e7157905b62c7959b16c904c6acd8a30819f145c5794037819e163c0e48581006e04c4563821d15d104c603d84030aba085a01bc1c90b02033c2c7816d0ade00dc098820b158d04c62c0807b08061ecc2af864d14e259841474037819e163c0b6803702622b1a0e4c0cf0b1e01ec56c81f9039209bc59841f980f615fc0fc41c980f62bac01bc0cf0b1e0b2c01b816c819f072406782fd0a22283a067c1c90afa05b42c88311019e21d42018595047e2ba4539884f055a1eec92a864d2cae16cc1c587a8839315f40b6807b03922bec0108127025610247a38b3110ea2a1415685950c9a213c3dd9255186a1ea40558322839301ec0e485111441072603d857d02da16441888a850abe165442787bb24aa595c2d980ff0156072459887a918961a9c3268bbe8393033c0b6c16d0b1e007c0e482fd104a2b8a0e4c16d0b1e007c03d883e82db05b417e842682db01ec2848b2482630b4401bd64f076a01ec2c882dd13ba4d742198036819f58a400f40a7871e173203dc0cf014e01ec3ae40a7814e01ec0eb8aee819f04c409380cf0042091c1d583cf0f260b549438959272a05b415941b78756087c13b82e528d654740fe4131814e0b3c09881b7014e0b3c0e4858f0afa29d457c82ad0c9a04c405382cf0ffe15f42ca884f24aa2be436286a70f7629d491d80ff186a02ac2c88509177e2bca0e4c2cf0262029c92081b6802f20ec33c81a70e3a37fc2378016836f072456480b115f104c6053807b15dd033e05380cf063608fa067c0a700f6033c1248aee819f029c03d81310afa06dc0e4820316262bbc2ca884f0f7649540678a79262a3162101c55d0616296a0dbc75f00f60de2098c0a700f604c42c7801f1481033e0538361036d029e10180a7019e157c32140cf814e088c03d816f019e0bcc288818910760bc42b784b10e5e06ec2f442f18a2e29f2111c20300f6029c111855f0a22054c2c78bc28447029c1018357019e01ec0b78d8d0a22163c5e1881507be203492a875f10c9080e03d80a702de033c6c682f103c2088c1018305ad02365a178c0cf00f6029c0b78d8d0a22163c178420380f6033c53c40a7819e01ec2c8879b014d04de0648a72820f032457440a7820e1c8c053858f0609029e0838137019e15f41a6857d0aba0e3c06782030b2a213c42a92550f1a1ca4395813f0d4e19341a2801f0a12033c2c88a7d14ee0c4c053837a840715f42ae838f0b2a0b4c31f8202869b27e41a2c55d05a618fc2ca42e985d229da101c39114e5041e0678137059e287c00f81070afa))))) (q (q (q (ReplayFast.packedGroup 6 0xb7406886750d06259a05bc01f07a60e6c39182f3061e2c8457386af0ac20b1c4ab924115aa0b7413386551b36171c6c8406f824a01bc890407b8f4a2c92037c3f506ba0672011c02100f6008c56f83a71a6615545718aeb1ad6555c44783b72a3d008e03d8023016e15541d3802107361c5427787712aae13ac71183b701a219d405c80c900dd02e656c8b0905c209ca05bc2db24d5008e03d85f700462c5203dc01f00422c445738d3314662c8459795f11ad5008603d8ae9004201ec0b182c9016202e42c286730e8609444528b070fd6498405b8ad7020e033205cc07b016217dc59840b1803e2cb203dc02107a60ed403d80a71cc617dc169876b18c654d42759645015b0e8c8cc40a7803e2b9a03dc02100f602b41da8e6307a6029a056c02100f60ed473183d3058e1daca9a85f72c8a318c27580d100620e8c7b040a78ed654d4b228c6309d61afa03dc01f004201ec1638251160a4af4ab381150143498405e407b803e16bc597402180f602840328ae9004201ec050806524820e9c39d80a71c460344341867715ae041c5838c950e31029e03d87710143007c03d8021165a15dc96c8115259e34cc39d84e10eda1c6c0d38d132a6a04ec35084ba804749045e182dd0e7603443418671004501ee010802916264af43b595352c8a2b7c33982cb18c613ac06880238cca3d82010c02114662cc401180658ede55949db4021803e008458a801f0916220401ec01f01d500a600f8b108047007c2dd402197ae17dc5ed401f8042075c00f81cd0041007e00f802325920082011c02910d6008a01bc2d100c900a600f8029004600840e98723141e49040504023803e2da4010401f805200dc1b0801f0fa2008401e8a7d0c8e01ec5428723003e008c012857d0ce60b2c6e687b30a1e229432987370fd621c4208869701a204dc3418f73053a0914203403d803e1c8c011828a806f00a401085910f361c8c00f802303860092014c029006e22fc01040378042074c50f801f25de008c7774029804200f401492c9003e008cb2781ce805300f401b802910d615e401081d3141e17543d9403d804216443cd802116d2007c97780231c8611f201bc07b166201ec54280b90042074c03d8a2100531d0400f4021815a00a41bf803d0042049c01b814b014e02c42ae80ad042e04fc57e4029807a00840938037029600a405380b10aba085c2be8a79072a0ba2058c0ad007a00840938037029600a410b857d014e561c5838b130782095a053c037007a0084123812702960eac03d8591014e1dcc6958d2f0f0902b606780ad0e4600f40108127006e052c2c882170afa01ec3b98d2b1a5e49e458a82890d9d02b601e80212b0e0472053c71b035206da01ec0ad01ee02c40728581025e1574053803d0052386c2ca82ad1446213c32687bb24aa316461a87a901fe02ac3538cf30822146c1bb40ad81ee02c4072812f015a163a097c0e5014e00f400f8023016205e422640f7807a04ba072c03d15f2029cb278131014e00f407b80e5049e057c2c781fd0a22291a072c07b175e292428d8511174603945d540f7826200f409a80f7028d04d600f80a7007a04d20afc37f1675051e1bf8b98826b01ec0fe8bae8263029c01e80291532593c01e8029014e03dc4fe851b0a221b045499537152903de05381fd003d029e0538581007a02c4579803d0a2e142410b858f2b32288a058c03d005229d2053c07b007a2e9c05385171491029e01e807b174e142410b403d816203dc0a380a702be00f401281310ade17bc30d4131807a163c95581f92b3628aa01ec50f0a2216040568131007a386c51440ad8a1e14442af8581006e02b401e837f026a294a01ec56f0abe00f2056c4e10abe160401b859106fe04d4056415f8abe057c2c783050541057e288855f0b0200dcacc837f145e296c2ca82d7074a21349278c932952293a053c1470b0203dc058823f0736029c2c780250052057c28b816d0392146c10e8a8883931574a9b86a711c905b601481d482bf00a410e89fa814f14442ae85810052087405389fb049228020a3c0f7016200a403d814702be4aac0b6858f004a072423c959b16b105b62af807b0afa1444287889114c215bc01e415f80f629bc288816c828f00a403d8be114162b14288851b0aba0e6c0128ab52a6e1a9c41b86fa81ef007c12480b101ee051c0af83db042e143c10181791615057e1bf8b12828f03dc2af82170afa007c01b8147026a051c07b82170a1e15f403d815f02f20d145e441798ade157c10b857d0079057e0a380f7042e14242be807b068a2f4201ec4110079051e058811c826b0b5c1d2853681ef007c058803701ee1f4411f807b0b221dcc1cd855d042e15f42ca884d109e493c92a87290d4e544494e40f7842e143c01b801f005201ec55a87d100f600a4562839b0aba085c2be85910ee61654427925528ea1ca2058c0b101ed04c628885092b3228aa07bc131026a0dfc09a813101ee051c1c78581005205e41c24147803e085c422962902bd04d607b81310b0204d42af814704461b0412e858f031254dc10f851b2b322d3212ec511027e292a0a3c13101ee04d42af801f2c52085c2848bb1027f0f0437c4135805204d45008511027d04d6014801f042e1424b148aa681ef04c409a837f028e04d401b83cb0262160401482230ae2) (q (ReplayFast.packedGroup 6 0x2ccaad8d1b01a21a0c1d18ef5038a0dcc5078231013612047948ae108863c6a0edc1cf05b201640eb8e8f14e602ccaad85a109d60e8c79241d780b21dbc2d180590912346a02cc05905b22ba20e7c2db05b22b1a02cc2d905b62b1c3b8865505b20afc06880591d1e15540e78f8d09123e120e7c683006219c432a92330912489202cc05925f219ac7d78a7280b30e7c32a8283039e01643538727112e21c41d1869483ab17142a390128203040473c8ef301ae3d320e9c5b728b9073e5be94732a4907360d6879b02be4aac01141c9869e20320e1c45b009650820a5c18d029506fe198869b0a0a1b8400088870ff64e3a0d4c4e72161007e00f830e830b007caa14179803e11020b6c01f054d058e00f8ab882bf007c0fb415b803e57a20a7c01f2875052e00f8ddc8293007c50e4147803e28b209fc01f147904ee00f851e826b007c2914131803e2c82097c01f126904b600f8b04824f007c5cb4125803e2eb2090c01f16a5047600f8aaa822b007c54b410d873a10c2063c2d5018e5524425406983ea01a2084c303031a291207bca8503962c52075c56d24e601ba066c5890691023638f8721012101b61c99497106501a63b28069079e53aa034c6e52ae1018e97083c90fa2018c16d8683003e2b9c00f82cb210a19cc59740638fa24b841e4814f05b6029c16580cf0ce6018c068806d00d21d4c7b0406d803e49043e880a725c20f24067867327521db416582db047618ac0d180ff0d2e2a04596886f0aca0432034c62125ee01fc92b40638fa20b6c04d806301a21dd2031c08f0fa2029c16582db2782018c0648f5e80c7026c255402b8056033201ace6f209e419401a908d2122120403440358c26018c01a843b01d63d0c6b7881910421a149b387990412210c9c4808d051a0c9c270816f00da58fca408fea81d710ec2f3803526d2184c03188190d0a03241044069a09e42542f086131cde00d42418ee91eb607b428e87c5064e4d9c11b843f1fd631849c480d702de026427080691e8503a600f8ad48187007c5938b2f2b622b9a05cc01f150102de00f94e5165d0226117870c80df001423e9241010e01bc06180890b1217dc1a4881715de02dc5a78b550a720b0205bc00508fa030c04485890692205c2fb808700de2c4c050cafd0f022c52044c01f2482021c0378bd7179a15845a9800508fa007c5eb839f08960b4432a867f26ea0d0c5bb406f803e01bc5884087a482001423e80870b1215b42cf876b279e17dc1a488170512022416980a115ae2b4456485df15950286050957505122bec59285df161102861448b3115f20c1c583408989620282043c087000a11f40448295003e001423e924101722cb456a8af705a62c8405b86550ac216ac41d40898042021e002847d010e0da40444087803e4af49208ab900462cbc00f8ad50532364c1a88ae7010e2c12066ce9f1ec6037409940c3824a55f43ac819d02b602f205cc01f168501ee00f8b18805703a40708e4e8043007c2254005a91e0084002955900560014920806f0bee2bbc57c8afb2aea2b22037c76b0bf100ae00280212ab200142fb806f0056318c2d185452482559405080b901ee01ea050c56d024a083cabe402b80de00142fb856d0ed6490406181252afa041c353819d028200ac06680a1030a03aa066c0050bee01bc3b59241018606fc1c6957d0ada049408386a7033a068c03980bd096a0dd40d384d708f615ec015827d0906002c17b81410e0a1bfc5898afd05c21b6464980cd02120024451852905fe1cdc3c384ed087a3f72015cb1516622c241a8802a820f505c26d854509061672061c00524821dac03785f700f6030c07bc0a101ee03aeaba8aca818700142fb806f0ed6490405cc07b16262bf464983c1114249546b5833b169d01ee58a828916622c24169835100f5028607b8b0680df01bc002828302424904631857b00420f2c2fb84e125fe08349308087005a4484731824d06de0e34655834708aa1b4c05082bf01721e8438080c301d60ef402c951b0e6e4912075c0591639030e02c8b0a817308b433340a1856a04b4119406f800a01bc002802109c20484920856d034e4bfc9308087005a4484731846f06de0f2c1068cab068e1154381954104721d341524087a5fe0282015c28916122b6416680ea800b007c57b802110d6041c01480b9003e1c8c010828d089650ec920893505a62c1456a82e106a200ac32a87a501d6202c40880c316421a9c35686ab0fe621c4121812509b64f3420b85450966076c0438695098a1b4c3008851067200140a4911c820f007c01080b90e46112c090857706f609e4b0a80a32c9903ae1cd83d912ae14bc12d40b9803e02e439d844b003e03ac01480b9160a03de169825081d7008497f80a125790396062829a8173007c596801f00421bac5974021804202e4ab68adb2482039405c956d0042364c56440e5817217dcab6802115f5033e00f8b2e819b576439440b98042523c011c01f15ed00860118021017203342fb92ef0c922dc40678aeb04a201bc56e40cf8bee4bbc1cd80cf04a256c445088a70f1a0df43ce806f1595033e33f8ad8819b007c09283d307360c3c57382c725de55f456a82dd0156090432a95fd08e20c0c65482668173008c01080b70bee02e457583cd15c502e601182c7004202dc2fb83d32482) (ReplayFast.packedGroup 6 0x73c16d8ad1048205cc032874710b62bcc53e8b1f16020e5c0d292c681af035c32682d300d2286409880ed0ed605cc3a8953515e62b4453e831703620c7459240ed9646067c0768b24833f0e541928e0881af0b4c06b80ed80d20c8c50c40d7aa4e2c92034c3d3026203ac53e8317164a04c40348b2306422b441e980eb061e29f40d28325093e005c0b981e1041e2c0458f8af315c60ac40688289191610b2034c3d3026203ac53e80d7033e2b4439182d306362c94076806905aa336c04d808f260a1d9400b918505122c7a076c2d3064a2b8c95f88110f460ac4076419f864a0ce474340d7810a01a457183bb07a604c40758a7d05a60e4c19285fd010a0f4c09880eb14fa15941c9832518b206d407f80d700d21c8c1e9813101d629f418d8b250eca127c00b869d033e510c58f820f05123dea034c72307a604c40758a7d06362c941928e1b15a20b5403443398e460b4c18d8b2502620c941c987bb101a0f741dc831c864b0f4c09881cb03a229f40758a18864704c400b869d05d22c7a190c7610ea10c7624f8b00862f0e4c18b8e0886370c5ca328b22862f0f4c17b407b879601ea189c3a1073e29c2188c4a926950c3e254956886170c2c85882ad21450c2e16b82eb213d0c1e82383058a7a204c7c5802685fb13a47f84217a21e0ab488440d58b1207a406a821685ef072c58642f189ce139482442efa2de0ab48bd42ed85ae45aa0d4c1a91fe104d621a813480b3111402c42eb88860162174c51300b10b9e285805885cb10fc02c42d7887a016215dc43900b10ab621b8058852b112402c428f8c5e01620e3c62d00b105de0bb82ac8363071c0d8426f84de1e6a107c017041d093e033824e84af13cc35141c38bda070a0b9c173036d07962b285d0801b004400641b186aa06c20e6c08d03c906ee2b69121008e3ffa091c48724b1021e0c4964f0049005e16b81230b1a0aec376827504ae021c9fd84b105a60a549d3856f002e17a435381cd010e12c42b781230dda16349fd8295002e17a40dd883a839b007c147401785760a549d38257010e0b4c2c6801703990a5614a808685c7129c29884a2810f095c13a81230576021c9d38023016205242128130839b034412e897d1e81021e12b827502460aec04380b101720734098412385ae0aec091948d048d0a3e05880b90aca2e7a12bc2bb0051048e09182d70576095a11cc28f0471032e9fd84b101950b7e82c906f037e434a091c2bb05ae048c12342d78eca59f2167c51900b10b362b9818925ae0092164c4b103fe4fec0ab8292858f1b9c3e742c189ce139480a42b5a42a40dc28184e9031213e401242b3a02213a48c142ada06213a490342a781ea1dc431e82ad03320a9c3a4886d0fc90ab615684a9046d0ab63b8877d0e1d0a9e445801902cd09262c4824885470e8c1b9408b8116016201bc87d0ce2161c74793b70912346c254805924820a8caa688a50f1200dc445847c806f107c250852b141a00dc50f42a3874e1dc47118a128543185c02c429d8ad24f3a041c627010616249724299a60e397c0d094fa851f0654147405d80ba11a402c4291a17e42f4347907e851f060c732401b803652542398dfe851706340ca8fa908aa3a02144c41f00b104963b6812484fb071413cc15f004509de2c3873c846f119c11b8058809b1a6c02642538c6e01620dbc1b702be4e9c4de85a4836f057cab5879b04de05fca9e81b6848f00a40af83d30f35079e074839f10d6029c12082c52bd600f413c889f0ece04b43ee85d7019d075e0eb80a7039e0f1c5de41d781d2075c09681e7137a02c20f3c2c51a8e04c41cf8561048e113c06741d781d20b1414681a704ee079c00d81d7067a4af4129900a84f30e9c13c8241039e52a213cc03d0caa0b441cf95eb074e227c3f188970e56149ca548767039e1f7c0674277874e0b9418e88731e5a1a6435381cf01d20904af595fd01621d8c0dbcd93019d05fe0e78823014d03262b7856507421eec92a85d1036a312c2a686b680f731540db405984ee1cdc03d827907de016416c951902fe1a0c06880c91e9d09e63b8807a84ef2c2c13b8b1d2a3201ea13bc3bd04ee29eca908393077a1cdc9404277a4822b3c39b83f884eb1d7c01e42738ed61b045ad966f0902168a138c0b3056d025e933809708da133a137c0e900c61692133c767019d099605392b7019d089e35482e3044d047608e81270726045208ec38f0732047212ec0c9014d096e08180b31f324c6c7734257a74e057a12ac567286e3f7a127c60d293505c60b88fc2849b3b3c3448ed0837f18440df4035806a423a124cd3f0b3d01b60e3806c848f19542fd872a848b0e4c0e5892107e1090e78381af1f7108fe13a8c4a8477493ca728a20847340740c08ea282133a2c35380ff06423a142618108846f1854224843f23e9087e10f83a304473fcc0c19096843f0e8c0bec19302fa407a0f4c53d03d1087614891b482ef1394273904282d305a412a818b02ee397210bc813279d083e9ed937b0c3e09c2104c3bd10f5080e2c5833e80330e9c00c41fda4161a3c90141f985c20d4c13241f785ca0bb4a8441f5ac2e033a0edd1bb0ce2161c32a839f01b2227434a836729fd075e07480b12bd6351c1cf865504d21f8c44b872b0ac204c20e7c2d9014e01660ed81cf05b201640eb8e8f14e6))) (q (ReplayFast.packedGroup 6 0xdc0e280b9058200f40368573025a099c286885d00ca351c011406d82de01bc05c85a504fa057c03680e905a2096c059815b056e00a2036c16f00de169405c827d002e00f4036876d016209ac3dc924f0fa20992036c06f017209f400b82230052058c169835700da58a406b406f802e033c01e806f0eda06dc16080292c8e008a037c017019e00f43b980b1014e03a40eb82d10caa008c0378133025a1d1413d4133802e07d2053c03d002e1dcc0d680cf0fa204cc053403787fe006614e8019029e0a7408e80370aaa059c16c8683043d053e445829c825f39740c1819e823b0a743b880ec819306440428195033d01be011815b016d007e00f823d0582057c0378149002e09d4014812f0162008c1ca835707be203492a924101d2195439386ab0d5a03240b3816d1fd503261ef881110e21cec19386ef00120d0c304866d02c1007e11e82c102be047400f80b904ea00a40a783dd101a1eec92a80231692035c0588c590f5203fc353820b0191077e1d5807b03ee1c840ef438581d608ca1c1c29500b2479a1c0d03909d24862160c79b058201bc9d3437f80ca2d240114223802e00820bec17d04450df626694b086f754fc33892a48583057ca4793a72482075a159c2c105650b6e239805509a24eaa14ec2db02b5091e14e927c83cf079c12382d723a10d9e8d280591d4900ae1b394b900550de690982ad23e10dde8bb82ad23090dd68c082ad22e50bde17b805905ca427a1b9d17f055a45c21b5c043081d0da61b482e500b247621b4cebd055a3aca1b3c3671d620ab475d436785ca01648ea4363a72a4c2424c420f8c22083a1b0d44126f50d7602c8e4a86ab16642004353903a423a1a7c0811e1202621a6c64907b90c6e2618fd085f30be416b82951d710be676282e524010b2e1658eaf05d63b12165c059052a478a161c2c31d720ab475742c380b20b948e842b9a6261c0c27e424783ce478a122ce7b05ca42d2063c2d71ce5022618d8e76803f00a413a80b105a6091c06386ef057202e42b281cb0726007c053802307ba2e7c122880d0d4e03fc0d180890d49031e13a80b90f3600f40588e1b018e03a215cc0b9029209d4014827d0cd202c2145c28b213909a60e7882283cf0bac156920082b700f4074826903ce056a134c03d039e02e4120815b8eda02c205bc2f301d20b4401e826901621c5432a8d9122c60ae48c986af06020be403281790ece206c16180e9072e02ac05b815b07ad0ae60748269016219541cb86a70e4e225c3f182b9015654ec05b42b981d20b4413480b10caa3c34059835284d303a401e83a90ec6033c6c9938d014d02de07482d1015600f43b682b9016e02c432a826925a221bc34a40b7839e03a41cb82d1015600f43b68767016219548b183010e4e57f44478367249e02da15cc03d0ece19c4067427b85e600f43b68767057209fc1a683a504f652a215cc64d078a0b2c1aa81cf014e0ae4aa5834e86ab03a4058824106a74b3c05c42cb819e1f4405382cb02b654921a6c3c5007a1db43b3834d039e029c15c834f8a0e580a1a6c0cf1b2603a2099c3c30596549405880b90caa4904074402b805604ca08ac27d02290d1632a8a0c821b03fc086432386460d140a48037067619c41688faf13f10c8e0a48323143d0d160a48a0d0ee20ce21a1c2d10d2909060598240867f0b447d74339867228842c3833f238a1a0c44280d10ce23e4219fc7512762288450a8a1f0ce228841de8743114e1e34169944c867b11cc268433b94420ce6a8c814885df0b9c03242c5851242ea120c241058a17aa176c2ef05d60bb2192c28920f90c8e3b583a92ab64fd4a868683039e034444286751f2100ce32d803286430b4c1688a26862b0c5427484e5205d0c7676382eb1d650c6e1758e70862f0c5c7b682eb1eed0c5e15682d71ee10c4e76382d71d790c3e144818885ef39cc1568e7085e30b8478e82ad1e2d0b8616b82eb1e290ad60ce966b168a1af2130c23d00c60b44074424b800a11f211ec2d30051048616882d3024108ce17b8a7c843b0b5c15691e482f3098411e82611d0608747fc8181049643ec0bc90f105e20984741821d1ff2060412590fb02f243c49fe823284971c0c87e421d84c23a0c12582611d060c3c87882e121de016423082b521ea05e487d84a904390c3e1308e8305c243bc02c82b521ea0bc6228800a85c30ad487a82611d060b8415a90f508ae002a170c2e5299643c215ac2610c5608f2130c00b026b098422e845308b243d487890ef21da052c7d5813509ca139c17090fb275e3fe209ac26108ba43d422c90ef08a643c4302935704c243b4431930b056a04d2170c4e109ce1ddc7fc4261a1da098487882d721ea43f438190fb0452438c198884304c243c416b90f5055a43bc87e870321f613940e184bd0faa4c2c09d82b583264132158c5891bfd0986215800b0fae43e430c90f505d643bc240868921ed092e0c8904c843b1c0c01e420f80be0cdc9b741e1802250820d8c24b09ce08720cfce6f03023faa098c2f1056903b62b68005208e11f2032c0d7161a0194592963315a204c42aa8a7d01660694aad8b230e2a162caaf8b0106261dc41f7844f039e2bcc1df82e10caa0f5a032c0d7161a04c43b883ef057e073c16d83c30ce62b440328b23073e1954130406581ae2c34098877107de) (q (ReplayFast.packedGroup 6 0x51240a886d1253600b415a84f129ea0674052821b00d60edc11a82bf03cd014e00480530119079e175804e837f04d4001808f0136014408c800701620c2c11981bf0a0606642608342837f19c404d86d3253a22943c482e301c20bac953415182fe049423a8831005a06ac15a84b709e2074c0ce95ed0fb607ec15b4135823203aa033c305235d000e08c80eb011e026c028817f024a001c0588149012a05bc09a819d00ce05447c593fd00d6000a0a8d1cf0a0645ac347868d03ce36748e9406b82fe1c3413683190279019e0bf8149044a08ac00186ff1f1647548cf91cf204a44ec88283010425000e003817f09c2140c136937f085604f42ff82f30006409c89f91e500ce468a001c28f0006469c8d49137203201ac33886de800705440018ffb00ce43920a8d14323de40ac33a93548007000c19883332011000e1ad87f90fee4c5c2d681ef0002000ca2a8151201104d6047809b053a014412d817f000e02c404a816f03321da415a84b709e613c438691d70616467c8e78fc5037e0894115913b026a44120dfcfc5239e467c8b583d50d1e1a3499a81e723a6441424495ed050e581209ac3310909046607a8384816305fc25892e902320a4a046cf4505d63d2a033c06b28a9014e029806721260bac8464053a0de41b4344907080a3207402980510462065c04682090162066400f84bf06a902c628180270e0614f40db408d8e021c14124405386a608a4029828d103a02c4834808d001102c638190ba811b138436983310c22081c3ea88470dc21a6c1248705216d014e31d8635011a08c40cb8229045e0a7404d808f012a05fc270838502661c0c38280b1001220c401681ab04f612dc048813506ae014c3eb906920a606fc85b4357978612dc32f4135826a418c0df908680a301443808705103a0922033c06728a90146028881d23a901461bf8385046219340288229045e0a7404d808f02fe138438180b104f60e2440e8356871313848cf9137235213c434d820f20310dfe31d8635045208bc14e809b011e02541c2837f103a467a1c2c125036d0dfe046817f09c204cc38180b1106200b40d5827b096e024402987d706af441489d81bf23ad0d562608fd4860b0bac8cf42c185820c148ed434985d648221a1c343055a0bac7e743439f8e0b5c7e2431185ae467a183c2d723cd0c1615691f485830b5c17591cc856f0f4410d42b5824a06ac94842b189624ba2153c4c3097e207c7e48fbd037e3eb214ec12503ad0a0e90e82d723f1007e1c2801e848f091c00f427da89e007a13dc355003d09e6182801e81db03b400f4275860e007a139d679003d04c6098801e804f009c00f40338066007a138c311003d09be158801e8407080c00f426b856a007a041c083003d09a6153801e819b033400f41bb8376007a06ac0d5003d0926124801e84cf1bdc00f426584e6007a12ac255003d09863d3801e84bb0fac00f41d583aa007a0f4c1e9003d096e3a3801e820f041c00f40eb81d6007a129c74d003d090691f801e847b111c00f42238692007a069c0d3003d087e275801e84170a0c00f42099052007a0fbc4f9003d07d62d4801e83af4f3c00f41b7a08e007a0d6caff003d065e935801e832b4f4400f418ba76e007a0c2d2f9003d05fe2c4801e82db159c00f41638b16007a0b0c4a9003d057e3b5801e82b71d9400f414f8b46007a0a4c59f003d051e2ce801e827f166c00f41338b32007a097c597003d04b62b6801e824f15ac00f41258ad2007a090c2d72179047619182fa8197007c2c486570e06032a08ac671067503d63b8801e81d32b6470d8b3081af54cc00f40cf803e15242a0859f0aa60e242a7874c818715cc05cc50d00c902de9cc898081634c4c2ee40a78fa606540c18e68810b0324097407f80fe576c734407f831606047ca406f9fd6139c847406d80ee4faa031c2e9031100f62749008806f11941294035819200d40c9812e806b067c0648e6080530a248bd402380260044022849a80430a548bd401f8042052400f806302b6007c01e876d003e00f43b3801f04c200d41f3837100c6008c01480c504ba465495692bb016d00a601b80b9003e018c01480b1019e46ec1374035806a007a01bc261003e00f408e8767177a00d61e380d104ba1a0c0c28f60805303a470d80b0803f007c014402384f20b040118021006e00d4134813e806b00dc010806d028e008c01a824103ae02e2036c037277a09e201bc023006a018ca4780b902fe09040744035806a06dc0584035803e00f40928126803f00f41e98035036e0b4c1e982c100460e3c00f9247019d008601b8029006e00f40108035803e1dca010c06f02be00dc01a9641101a1eec010803d00da15ccab380b9003e0dfc17484331c4100d61ab8022804300dc037815f0042008c1ab8028804300dc03780210f6e203cb208028804303fc01b806f02be00f403685730042065c27484e3004600a41c7801f0412033a010c085006e007c036816f006e029c037815f00420ed495e95a7033e4ed407a8f0925fa059403f827f0069029e01b801f00de057c0b78139022a02e401b80212c520484014827101d100de01e876d00da01bc0af8037014e045405c80b104d6386c3dc924f01861f4407440a78ece00f201bc06d006e01bc0af803d0ae6008c096885d04cd01be0e280b90582) (ReplayFast.packedGroup 6 0x4940eb81010ae6012c1238137082e0a0c341828d032a092c07b828923ea071c8d680ef0dfe4a3c8fe8fcd0db2121400582210456451c8bc8879040d03be8d6808f024a051c6358241029e1a0c14681d703d2505c38691fb033203bca128d9d205e4fa410680bb228e08049aa8301001506560a7857301ea07a404e93b1273201cc63c820100160a2418a86ff235a47ec1808a10826f053c07a824128424ab4141810180a6092c08a40ada732490416e8bc3015903761548f7e81a719940e881cb110a03ac09b40af80621a0c0c580f50ce2436c06c80dd1e623b4404d927d09060de202fc1c514fd00ae02f82e50056003c8fb405f9d82003e01582f9001e00ac161400f8056017c007870305ca4842026c1250291003e02f82e50056003c026816d01a60b34174810105ca379c05782db025e4842080c4832562068c85983232731013617294952756444402a804d241a1c14908404d9fa20c6c026405f9d4a59dc02f833b020219c4764405f80560b0c17c8473024a307475c80af014a09bc02f410180560b0c2418e79024a035c3418101055e0d6202fc289059900ae015805f080a0b2a015c05f00560164760402b81961864381800f00be10141b396592996024400380af04de096c382883d06ba04cc988805b02fe13849fe802b045a0b7c06e81951ccd00ae202802b097e01920cace91066e18442028e890bce0654765835f097e21fc96a836a832b02bc328836705e6060ca2a40cb870a596202fc1dd03c2032c0f5819527fa455409280af243611cc0f3800f00be397c16684e92081017e30880af09c205fc2ab84f120820cdc02f87d527aa211c620835f1fb64a3c914419583d607740f080af2cb24c4400893ab04de11cc0ca41eb83ba478c30c94cb2052596427093fd228204940f080af01225104007820f0d3647a438291ec812305fc163846d0c7602420f0ce0b1b9e17b410840cb83ba3abc76285ed183a02bcb2c93110022508413784730195077605782951d5e307476081e11d964a3c72c812508e6079c9fe800f1d220774270817f0aae13c426f8e6683c33b0460e80af03c2003c0f3c12508e60d820f0cec1183a02bc092847327fa3a440ee84e102fe155c278818f1ccd07761668e5f09d2399a0ecd30727b616dc0f04135940a04d454e41bf9d860b948ff418f8d36083a0abc19321b500860ab82e50041055e74a82d71d31054616b8d08827b0e0c18e413ba386063c7644135828a29fa033c48726c100ee01d80668227044c27284e72055044e1a090248113022414a80592145031e14a80c6816305fc0b68218814b4eac0e1809580aa068a046d28f0345014e33880f6804f000c20e817f024a088c01384b1050a09cc069800700d5009e1c280f501d6009a01dc135055a468a013c053000610741c2819d01fe00ec28187030616009c00b825b0da608cc07b8671253a2294438808d0c9a0b5c348408da53a22843dd94f501560234589856107fa29e2046c2d305ae4a9a029c29d011a0e14029823300760e14046817f014a005c07b867104b6001c001841d01620b4c073809516260b840358a790502193411f40b1870a02340bf80a5002e03dc0398199102e000c09d864d29ea0ae405881128277549cb0b8afc8163055c0398003083a001c17680b1012a00b2058c199000605bc009806b044a08ac09d821c814b01cc0cc800700061074270816f008a4e543b4806b03e60294382821d022602c4176822b044a04ea058c3d5016104ee16b82ad083a085c7e3913f05fe1b32089c13502263f0209ac41d05760c42052c70d045208c411780a505a602c61688acc814b0a9c1ba408d82ae01cc0cc80bd2561014e001841d00760c2c0cc870512c2019201dc12502fe075c23980071062012c01d808f005900ee001804b0386540ca10949524ce04940eb848308e6001c08c805305ae01ac0ce86d3024a05fc2e9825b002e4ab401d80eb027900ee04f8003083a009c25684e102de0bcca479271295602a4068828d007602940468f26814b029488091232002182c345935502f2089487440a5814a097c32a92a7166102960f587c50d0a1ff40468f291e061a2c1128f0a811b03dc07392a68077345482b90c71de23fc486590931a2243240ec826303da00ec305864114e21f143e487cb029a53540ee86bb10d24c2c1968659044e04ea035c17f0ed213cc15a40538096014a028c0f50291000e0bf8125029203d4001808f028602340e1805100d502360ca81ad096211cc129406b8006026c40b808f012a05fca109495024a16dc0eb848308e6001c418802d0f6a230c16e880080a3023c984806b01d60142035c08f0006050c04d809502fe04940eb814904f612c412b80538386499c386405182fe0344146808f2612025400b80030286026c0b7827901aa09d40ce848104f64a3c00384b1027a070ca1082f30e1a4ab47c58053044a01440fe868d0d164802029c06b038e014c8d8903326aa452a035d149240646bc9f6903080a7071c34491b3229a4d5481a4051a2fe45ec344917c8007005c12d8051053a026c40b808f012a05bc08c8125000e02c409a800301ee0c2c9bf8f8b27fa10ac38685c10b6e0544368836305e6014a001c1350006023c04d829d00a2046400b825b02fe049400380b1102e02540df8f8b27fa10ac38685c10b6e)))) (q (q (ReplayFast.packedGroup 6 0x11420e8369000e000c17284e7185a015c0bf850304e61c049d588271da60b6c72d801b0092042202bc09503110116001804500b23af41b4818100aa015c7eb9115012202540c4807507010256026832280eb3af40c080748123000c28180758e02012490b4059808a00449894045808a4eac09284810906016475e8f2104e60b3407180ae80b34eac2398483000e52e4b2c95d304dd01160658368800733b4675903f02c2000c822804520721864989881d2cb20044734817f012237fc02c93ab2059011681f8161008a0b947344045a07e0584022804d004e0c3a022c003208a40fc0b08231202e0ab4816848300963b8441580db1e75000e81f816105d60b5c14a902d207239a43ca8003070d005600a8045037500de03a80370462065a03ac037045e08c4033818900c601d405b82b3064217941d880c1100501d6031833b0e7600dc31a807504621c0c37e8339255e0c8408a837280eb00dc114823100ce0d2c280870328de018c039c33906420dda038c345143d01860d3848323164ac41d6833d00c101463359399030a0144338805b838a2a12028c671144100fe01b803b007e012c04a403f806e499c388403b80760bbc0c4403b831200dc240848305d20ce401d9399058900ee0c480371a8e206c1449211222a3c841318a0c806f0c2c019c03301c2039c01b831701460bc201bc03701c2494c18b403385820bb401b8051031200ec01980b528b2193c02d807500e208ac18b82e905ce049401f8177042e01cc15685e70086378409b914906d60cbc40c814d0d0a4814a50824f040a1a7c2ff9203051a0df4340821f2b5901ce8e784e7204d00fe01b80b528b201c403a864f00760bac16b81c71b864094882913b29420cbc3ea932d06b60bcc180801d23aa1334054847704a6075a019c2ed00a200cc1a1818905ce0a248e7803f042e179c4c687cd26320daa01fc22b006d00ce019803705da0d0c17582d7007e08ac882403f85ae01440c482e7006e4d6417f803f090a1f2c19387ab022203c4079874b026d00ce019803a80a3013401d83230067064c185402f831207dc012402d824a0142014c4e9031d001604d8005009a009c0c480ed24fa00a4002802724fa0bb423984830902012c125804d0312049405a82e705ae361c8af8fb91b0a45f4783808d00e603341219185025e094c07d802d013e00bc01984c921fd00ce002870c805f095c20b8039005e1874979402f9b0a361c092809723020c0c0e6802f0066195454c40ed800a02d40b7812101d900160268005004e0622002c0f909c20aac19280b5000a138415580f90202070c01c822f02f218ac026828904c2457c7dc80f705fe0dec577410181f21384155810122d613948ba870306ed040607c82e709c20aac00280b5009a0ab483e823304aa1c1426d40f989c20aac22e917909ca053c381918c81db45b48c3916102963eea05ac199011901ae05a812902fe01aa06ac1a1011b026c046841d000649f2046c027049601340c4805302b6023431587050e0604c44c081b101ee023c06a803905ce08ca06ac22f15de0c04343408f87aa0dea046c19d004e01340c4808d02ee1c3494782eb022502360ce8053009a02340138189026604bc00380d5011e06a40a884730aae0cf407c408f804e092c0268189000e0b9c119808f02860cf206ac6ff0da6056c125804d031205bc01d830b020203dc2c18289253a228c45287870f121284171853509da0b9c07082ed254e0894175913b23aa0ca4115830122090236029816f011a1c0c09082c0811b013406a83150311014e04d804d011a062493e8053015f42ec2738ff680a704940a481630af602bc369808d24fa01340c480ed01ee014c1448107230a1cf4452878901c20b8a083c08d24fa01340c4828904621c440ce928f03ad02be026808d24fa06241448380811b000c0db841d09210136026809b032e041c04682d9009a065c087811924fa02bc08f82d70d060e8c7c3411f8d060e8c7bc410f85b20342083c19704620132054c31706160364178408d824a080a026c0f50152013408c808c809b041c0cb804d0346068407a826906d101360c5848308ae03d40e782d9009a03440b1821f054619d41224107820e11440c541078c320464aee81a0816b05fc158841900d502a60d18269034100e69a1812b02da264420c8039016a056c07a8c6b1c2e1b2463a86c7267e49a40ce8147045607c4240831f020e047c25685731cbe1b4c0a08073005a02a4062810f04d61ac433582890b060fcc171410f978600a434182d725e645f2066d07d05ae4202035c06b0591031e0638e7705ca42c205ac16d18d6052201cd269045e385a017c039035e043c01780b480df3fac03784e9103a1e540f540c38192067c05880cd0416058406184110ae607a47f5806f09d220740f5c623001107a6058816122a1030e058820b019a030a058c16f05d20b3c064819f024a07a4058806483d306242b982cd24fa0fbc0a78481046200ea0cfce61033d005e598801705d2099a0f0c5c107c60b1a01ed38f0079077672282ad1c8d0236387871126f6023401b4195832a075e1a491d8832b0ab41834137a0620bac812412181de04940a781d70ae6091c857812109ca09f400440ef829e07a409281d7048e15cc077827d03861c14a0b864f062903be120814f01ea) (q (ReplayFast.packedGroup 6 0x15143dd925503ca06d40d98c4b033602ac07f864d294e024c0fa8b628027002c0068b130aca00040bf8163162a19c40c4853b0a8a006c00f801d0026228445292550f12312c3d4864d0d4e075426c82a101fe03641fe40138002006c00f800b02c62c54338800d16260cfc566817f031215ec2a385452c461d0cad8929d07ea0edc56f86d30e1210341068013068e0dbc01a88970f1200ee14d80bb018a09c415040359092312c566864d05360b540b5401d8002006c00f817f001600345898163162a19c40c4853b0a8a1ee43e1924f105a226cb1195b1253a212462587a907ea2b7c3698acd0c9a1a9c384870d03aa1364206931105120a8405a82d50176037a00dc00b001a2c4c0b18b1502fe00040c4854900361ee43e1924f1136588cad888491ad62b7c566807b15dd006e0058001001a12f458985650742058c58a867100360ff407f923902fe0b9c0c4400982fe00240c4401b800205fc2a3853b0156039c9ba864d092e024c0978161014a076401f400d82c6002c58a867102fe06240b98aef001a00741328065003614ca00ec15f01b2007200dc17f031200340af816300162c5433887b90f7e493c438929d0da6007438780e119090036005817315de0e640af8163162a19c438b891b034a05fc0c4857b001a1ee43df87bd249e21c43f888350e864a741b286d30dae1b54349870b0e1e0194353862b095e158c0858883061a131c34b869108d6010c2f385d909e900360b9815f001605fc000824b0a7615140cd860f0d822b3408684d880170b4c0e58393248e002c0e5800102c615240068afb02e62cc407483ab00f616f41d18aeb00621fa4406829e801b058c000800b0726072c169817f031200d4406882f07e22bac106800d01d20a6cb0382d5018a19ac00295a905410036179800102fe062400d806904ba003417340358016072c0b1853b0a8a1eec5a4806503ca2cc400dc15f04b1002e1c981cb05a605fc0c481630a7615142a1880b101a204492787bb10e254fc584803515f62d241a8806503ca002c598801b0512057c03e877d236d00d60b182d30726072c2a1880b249e54fc406800118d605cc0348c2f166100760b98aef041609741508265159a20bc03280b30e71003604d817f0a8e14ec0b0800d054a127200dc0d50001002e0b088888013082c17340018012000401d808302fe151c29d8545001649f43ca8453268a1354a2285bf0d8209c40ea827f2c12104c11a400b8012000401d801b02fe0d3c0058711025e08e2005c16909a6017409780a6801300ec00d817f0c32207497280810069000601d800100120074000800b0076006c0bf8099053253ec97292e70091002e01d801b02fe523408d8165006a00260bf927d103a1e5422986230e19000600e803b003605fc000948d0236059401a80770371000600e81730076020c00d817f03124e64000848702ce02040b2877d1cbe4d3499e92e501320db42df863308a656d4210822b2a960a42000c08505e6020c0bf927d103a1e542298623268a00242ff82fd276601bc18c800b0bb656f4430885f262e1a140f78001008600f200ec01b003a4e6409c93b3008200ec0bf80810efa397c97285c10b6e18cc368815f0e1d007600d801d01320074a44837106da14ec0de83e1008200ec041817f103a01b4a4382bd05ba4aa200ec041007605fc00e92e50b8216dc368815f2a6a4af4244814e808300ec0bf80470082007497292e7260e0126319870c808300ec00d853b0a8a52240de836f008205a407e80770179010601d817f0081011e01d801b02fe4e6409c93b300831df4a418e5e8077010401d817f03121254020803b02fe062409780ae808b05fc2a292e9013211640334041807601140238161007605fc0208455003642440c68f9e808f05fc243806705ee4eac063404582fe0114031801a808b05fc2a2804108aa582a020c03b003602fc097817f051500ee01d81610036064c0bf819101863efc22a8ea28077006c0bf8062803705fc0c481631442006c020820b029e0a24014803b142a46dc315808e8083006c0b1833905f500a60bf82972cb21c3a00dc029003500ce11b80ef006500a650a815f143e058c51093b12aea283200dc15f142a287c1ca816314420ef411d880b2501003e0d6800f015e0092008c12502fe12c411e81ff056a01042f4400f801e114c0a7400f803600440078125029206540bf927c8037000c00d8029008a05d40bd8fa8808b05c484e4029801e2074008800f011a08c4014401b801e02d400d8231008e053c2e1801100530fbc039401b801e02d411880471056000c0c1909d22d203847b54011829e003c029800f009620ac04e838709020494241814902c605fc16680af00224e6401d918b04620db41b88c4f043e02b2008c2e90645003e00781bf0022487c14a8ec2802359640bf8125027d003e00d800f00220c4c14a82e524110046008813d000e079a008cc2d052a384a007c045003604f4001804909d2015c0bf850327f607d42408483001e00a4933801127fa4dfc02a824d1d8d015614a91251e56455c2f08263066900a602484e90051012676a8295245d00a69fe8029052a455c0c7922c80533b4c0148e92808b006c09e8007000601fc9478181062630b40f387068037011420e8369003601fc9478055275609cc174802e8037) (ReplayFast.packedGroup 5 0x1441780db0541005e001801b1626386c566873b0ce200943dc924f105a553457e881703120394150400d801203540088001002e002400d8003162a2cc407482d3001a1594111802902ba009c2a181c9034500a658a81891cbe0a2483e908f05ce019401c8afb24f6203416a834c802f2a14008c12501ad002600080110676006c00181250446035c0a38017162a2a142b282d301d2054c57d87db00110046001873b0ce2008c008802581a21a0c3328f4e804700347044011800204940a3800f0036000c589800314f228543128acd0aca19c416a87db15de040c6c492ab0f5e1ee403286a7249e09dcaa686d315fa55e4008877b085d007e0458e6f0c9e02c200ec7b90f7e1f0c927887111361cfc34b87290da618acb32401b8002049c0af814880331a0c151400d8726003200ac0230029004e2b283fc801f033c687400b809a03aa001c02d0003000404a800b01ea000c0ab91c88017003c000804d02c60e8c1e3805100160002001c001043e0f1c001800b80322ef2001c21f000201340bf81630036002c07a8003284a388c439819706de048c06e4003800203d40bf8095001e0714009804d003a059c53b81450005007600080f5009a05fc71188730246085200dc001012a061c007400b8002003c0bf809502c6071410f800b025e4714538801d284a1bcc42d930100350076005800f000202540e2821f025e4714538816300b6004c7f286d914ee216c184801b950619547f04013801e05fc000809508fa017a007c17f0002003c01285730752388c0098001009a05fc007847d004a05cc0438139012a04140b381351f25004e0bf800f004a05cc043802f0d4e000404a8b1f15ea07e4581400f80020254174800b025e000404a80132c9e006c06480c3001e0fa200dc001012a013413480448027000405c80948017062c000400981a21a0c1d180311e9d00060bf80010496058c0058a79150a0b4c1de804f2a4e18ac326800902be2d6c0a7820b005200fa004c00102c605fc125800b150a29e4a9f82d301aa06240048a7504a229dc0aa8159114a1e2445092552a4e1934338854515060cacaba81d5081a29c415080c503e500260b1817f0002092c0058a8514f254fc1de82d3001a382406a88a124aa549c326804f0c5605bc635817300d22a0c2b0872900121a9c097870d09fe1df401981c1046d00361c7877902e629d2005c17f000206240b1857b0a92151c2a2800b162a19c40068b13067e2b34009801b114220bcb1187432b624a741db8adf0da60bd403d870915de4aac032803b0819006e009800b0002058c58a8671001a2c4c19f8acd0aca0e840bf824b0a76))) (q (ReplayFast.packedGroup 4 0x9c05a818905123cd200cc0d10d06006405a8f368027002c33880d523762b3453c873b003a553457e881703120a24150882f0f76495400987a9003e008e068811e803f205c0c4828902b2077c14d8aef272a0c0c788401d914222943dd878900260a8407f8189004e068a00bc01b00062c4c007800b0ce2031407080d90cca29e47d7856507422b3414d8afd0782007400980ff002b0b5400281a2801f006c001800f2732074409692411626035c5668b1505a2076a006c001002e07440b7800d0102006c0019399162604b406b8b152482088c3388acd260a00549bf865503a604ea00bc00d001e0004040877d0036088c0038e5f26224c14035802703c213c438685b703461b4415a8116801f006c001833b2762003a006c00301aa4e6400080d50036000c09680d702924904111800d0676003e19080712a4e2852006d3fd03a22c4c58a8acd0ce2028432a817d03c60d2c6ce802a80130024000812d028e035c005800f2482088c030811d001a005404494cb05ed0056005801526c10036000808b025a051c0a4800b2766007c1f480150b8600dc28187030615002600680090006008c53c400980020024006873b0036000c3388023004a2c4c70d8223159a005c61a8c5901fe068c013927d03120a2484782e700ca00e457782d524f6) (q (ReplayFast.packedGroup 2 0xb5406982d7004500160028020800f000400780030036002c39d822301aa001c09281470ce200345898017237629e456685650742004c05580e701c606bc9ba864d00320074946807906c606ac15a801500024a3c16d833d04ae1c3200ec0010446001c0928147003a068c72381dd17de0b6c16b8e48803b) (ReplayFast.packedGroup 1 0x9001e002c0018001002203da000c0010006003c005800d00361cec111800703960b4c1bd9527150618ac32a8a71000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40026 : (runProg 6 (evenMask 217) (s40026,get4 s40026 0) p40026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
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
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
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
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7314,(R u1 Z3 1)⟩,⟨Z934,Z4910,Z7782,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5980,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6622 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3854,(R Z7428 u80 80),(R u65 Z129 65)⟩,⟨Z1142,(R (R Z5068 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u102 Z1962 102),(R Z6126 u92 92),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6792 u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4182,(R Z7516 u92 92),Z465⟩,⟨Z1322,(R (R Z5251 u15 15) u79 79),Z1322,Z1322⟩,⟨(R Z2238 u108 108),(R Z6309 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3080 124),(R Z6958 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u44 Z574 44),Z4420,Z7657,(R u44 Z574 44)⟩,⟨(R u93 Z1494 93),Z5567,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6454,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,(R Z7148 u40 40),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7351 u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),(R (R Z4936 u15 15) u79 79),(R Z7810 u40 40),(R u84 Z1018 84)⟩,⟨(R u39 Z1784 39),Z6016,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2614 113),Z6682,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R (R Z7445 u40 40) u80 80),(R u1 Z195 1)⟩,⟨Z1173,Z5136,Z1173,Z1173⟩,⟨(R (R u39 Z1998 39) u40 40),Z6172,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2927 113),(R Z6828 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z496,(R (R Z4212 u15 15) u79 79),(R (R Z7545 u40 40) u64 64),Z496⟩,⟨(R Z1357 u92 92),(R (R Z5293 u15 15) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6338 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7008 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4476,(R (R Z7689 u40 40) u92 92),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1510 29),Z5615,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2485 u80 80),Z6486,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3393,(R Z7196 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,Z7383,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4980,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6050,Z1828,Z1828⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4078,(R (R Z7464 u40 40) u80 80),(R u102 Z293 102)⟩,⟨Z1203,Z5185,Z1203,Z1203⟩,⟨(R u44 Z2151 44),Z6220,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2984 124),(R Z6858 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z512,(R (R Z4248 u15 15) u79 79),Z7592,Z512⟩,⟨Z1403,Z5437,Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R Z6372 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u64 64),(R Z7070 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4548,(R (R Z7722 u64 64) u92 92),(R Z721 u80 80)⟩,⟨(R u29 Z1566 29),Z5697,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R Z7242 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R (R Z7410 u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1111,Z5020,Z1111,Z1111⟩,⟨(R Z1866 u108 108),Z6090,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u102 Z2777 102),(R Z6768 u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u8 Z361 8),(R (R Z4124 u15 15) u79 79),(R (R Z7488 u64 64) u80 80),(R u8 Z361 8)⟩,⟨(R u29 Z1255 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6274,Z2189,Z2189⟩,⟨(R Z3023 u60 60),(R Z6931 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z558,Z4346,(R (R Z7635 u40 40) u92 92),Z558⟩,⟨(R u29 Z1468 29),Z5498,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6414,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3293,Z7114,Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4668,(R (R Z7747 u40 40) u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1632 u64 64),Z5841,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2529 49),Z6578,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3530,(R Z7286 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7322,(R u1 Z10 1)⟩,⟨(R Z959 u20 20),Z4919,(R Z7786 u64 64),(R Z959 u20 20)⟩,⟨(R Z1734 u38 38),(R Z5988 u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2586 49),Z6654,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z148 8),Z3861,(R Z7432 u80 80),(R u8 Z148 8)⟩,⟨Z1146,Z5092,Z1146,Z1146⟩,⟨(R u102 Z1966 102),Z6134,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u56 Z2841 56),Z6801,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z476,(R (R Z4194 u15 15) u79 79),Z7525,Z476⟩,⟨Z1329,(R (R Z5257 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u44 Z2243 44),(R Z6314 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6974 u40 40),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z579,Z4429,(R Z7662 u40 40),Z579⟩,⟨(R u93 Z1498 93),Z5580,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R Z6462 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,(R Z7162 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7357,(R u65 Z31 65)⟩,⟨(R u84 Z1025 84),Z4956,Z7834,(R u84 Z1025 84)⟩,⟨Z1811,Z6024,Z1811,Z1811⟩,⟨Z2626,Z6692,Z2626,Z2626⟩⟩,⟨⟨Z244,Z3946,(R Z7450 u80 80),Z244⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨(R u102 Z2067 102),Z6185,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2952,Z6839,Z2952,Z2952⟩⟩,⟨⟨Z500,(R (R Z4226 u15 15) u79 79),(R Z7560 u64 64),Z500⟩,⟨Z1362,(R (R Z5301 u15 15) u79 79),Z1362,Z1362⟩,⟨(R u45 Z2298 45),(R (R Z6345 u64 64) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),Z7023,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4506,(R Z7695 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5638,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),(R Z6492 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3413,(R (R Z7201 u64 64) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7395,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4990,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1838 44),(R Z6058 u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2720 113),Z6742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4084,(R Z7475 u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u56 Z1210 56),(R (R Z5209 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2170,(R Z6232 u64 64),Z2170,Z2170⟩,⟨(R u124 Z2988 124),Z6874,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z532,Z4314,Z7599,Z532⟩,⟨(R Z1409 u92 92),Z5449,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),Z6384,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3243,(R (R Z7074 u40 40) u80 80),Z3243,Z3243⟩⟩,⟨⟨Z790,Z4564,(R (R Z7729 u64 64) u92 92),Z790⟩,⟨(R u93 Z1583 93),Z5716,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6546,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,Z7255,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R Z7414 u80 80),(R u1 Z101 1)⟩,⟨Z1118,Z5045,Z1118,Z1118⟩,⟨(R Z1870 u108 108),(R Z6100 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2782 u120 120),(R Z6778 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z370 8),Z4138,Z7495,(R u8 Z370 8)⟩,⟨(R u93 Z1287 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2199 44),Z6288,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3029 124),(R (R Z6935 u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z562,Z4362,(R (R Z7642 u64 64) u92 92),Z562⟩,⟨(R u29 Z1475 29),Z5516,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6428,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3300,(R Z7124 u92 92),Z3300,Z3300⟩⟩,⟨⟨(R Z904 u20 20),Z4688,Z7760,(R Z904 u20 20)⟩,⟨(R Z1654 u92 92),Z5938,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2549 113),Z6586,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3538,(R Z7295 u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,Z7334,(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R (R Z4924 u15 15) u79 79),(R Z7790 u64 64),(R u84 Z969 84)⟩,⟨(R u102 Z1749 102),Z5996,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2590 49),Z6668,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z176,Z3874,(R (R (R Z7436 u40 40) u80 80) u92 92),Z176⟩,⟨Z1154,Z5110,Z1154,Z1154⟩,⟨(R u102 Z1971 102),Z6148,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6813,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4200 u15 15) u79 79),Z7534,Z483⟩,⟨Z1342,(R (R Z5263 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u44 Z2249 44),(R Z6325 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6983 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u44 Z583 44),Z4444,Z7678,(R u44 Z583 44)⟩,⟨(R u29 Z1502 29),Z5598,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6473,Z2435,Z2435⟩,⟨Z3351,(R Z7169 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,Z7364,(R u1 Z36 1)⟩,⟨(R u84 Z1034 84),Z4965,Z7844,(R u84 Z1034 84)⟩,⟨Z1815,(R Z6028 u64 64),Z1815,Z1815⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6706 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z259 8),(R (R Z4055 u15 15) u79 79),(R Z7455 u80 80),(R u8 Z259 8)⟩,⟨Z1193,Z5150,Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z6196,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2969 u60 60),Z6845,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z504,(R (R Z4231 u15 15) u79 79),Z7573,Z504⟩,⟨Z1369,(R (R Z5312 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u45 Z2303 45),Z6352,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3205,(R Z7033 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z692,Z4526,(R Z7700 u92 92),Z692⟩,⟨(R u93 Z1534 93),Z5656,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),(R (R Z6504 u40 40) u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3427,(R Z7214 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7401 u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),Z5001,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z6068,Z1850,Z1850⟩,⟨Z2743,(R Z6747 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4099,(R Z7479 u80 80),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5215 u15 15) u79 79),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2180,Z6246,Z2180,Z2180⟩,⟨Z2997,(R Z6880 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z536,Z4322,(R Z7608 u40 40),Z536⟩,⟨Z1414,Z5458,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6396,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3254,(R Z7079 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u8 Z794 8),Z4584,Z7736,(R u8 Z794 8)⟩,⟨(R Z1604 u79 79),Z5737,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2521 113),Z6554,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,Z7260,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7419 u80 80),(R u65 Z115 65)⟩,⟨Z1131,(R (R Z5058 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u109 Z1917 109),(R Z6110 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6783 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z406,Z4148,Z7503,Z406⟩,⟨Z1304,(R (R Z5237 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2230,(R Z6296 u80 80),Z2230,Z2230⟩,⟨(R u124 Z3033 124),(R Z6940 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z566,Z4374,Z7648,Z566⟩,⟨(R u93 Z1486 93),Z5527,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z6436,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3309 124),Z7131,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4706,(R Z7765 u64 64),(R u84 Z920 84)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5960,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2553 113),(R Z6599 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,(R Z7301 u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7343 u92 92),(R u65 Z23 65)⟩,⟨Z979,(R (R Z4930 u15 15) u79 79),(R Z7796 u64 64),Z979⟩,⟨(R u102 Z1756 102),Z6008,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3878,(R (R Z7441 u80 80) u92 92),(R u84 Z183 84)⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨(R u102 Z1975 102),Z6156,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6823,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4207 u15 15) u79 79),(R Z7541 u40 40),Z489⟩,⟨Z1353,(R (R Z5272 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u44 Z2257 44),(R Z6329 u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6996,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z593,Z4464,(R Z7684 u64 64),Z593⟩,⟨(R u29 Z1506 29),Z5606,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,Z6480,Z2475,Z2475⟩,⟨Z3359,(R Z7190 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,(R Z7369 u64 64),(R u1 Z40 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4972,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1821,(R Z6042 u80 80),Z1821,Z1821⟩,⟨(R u124 Z2668 124),Z6722,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u102 Z282 102),Z4066,(R Z7459 u80 80),(R u102 Z282 102)⟩,⟨Z1198,Z5173,Z1198,Z1198⟩,⟨(R u109 Z2122 109),Z6212,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2975 124),Z6851,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z508,(R (R Z4235 u15 15) u79 79),(R (R Z7587 u64 64) u92 92),Z508⟩,⟨Z1382,Z5426,Z1382,Z1382⟩,⟨(R u45 Z2312 45),Z6364,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R Z7053 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z714,Z4532,(R (R Z7706 u40 40) u92 92),Z714⟩,⟨(R u29 Z1554 29),Z5667,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R Z6518 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z7229,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3767,(R Z7406 u80 80),Z87⟩,⟨Z1101,Z5007,Z1101,Z1101⟩,⟨Z1857,Z6082,Z1857,Z1857⟩,⟨(R Z2759 u38 38),Z6759,(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u8 Z355 8),Z4119,(R Z7484 u80 80),(R u8 Z355 8)⟩,⟨(R u84 Z1232 84),(R (R Z5221 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2185 u108 108),Z6260,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z6893 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z546,Z4330,Z7625,Z546⟩,⟨(R (R Z1435 u20 20) u60 60),Z5472,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2329,Z6402,Z2329,Z2329⟩,⟨Z3260,(R Z7094 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4651,(R Z7740 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),Z5746,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),(R Z6567 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R (R Z7271 u40 40) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R (R Z7423 u80 80) u92 92),(R u65 Z125 65)⟩,⟨Z1135,(R (R Z5062 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u102 Z1956 102),Z6118,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2828,(R Z6788 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4164,Z7508,(R u65 Z441 65)⟩,⟨Z1311,(R (R Z5245 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2234,(R Z6304 u80 80),Z2234,Z2234⟩,⟨Z3043,(R Z6944 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z570,Z4394,(R Z7652 u40 40),Z570⟩,⟨(R u93 Z1490 93),Z5544,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R Z6446 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3319,Z7141,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4904 u15 15) u79 79),(R Z7772 u40 40),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5970 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6612 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3582,Z7308,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,Z7318,(R u1 Z5 1)⟩,⟨Z936,Z4911,Z7783,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6624 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3855,(R Z7429 u80 80),(R u65 Z130 65)⟩,⟨Z1143,(R (R Z5071 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u102 Z1963 102),(R Z6128 u92 92),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6794,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4184,(R (R Z7521 u64 64) u92 92),Z471⟩,⟨Z1323,(R (R Z5252 u15 15) u79 79),Z1323,Z1323⟩,⟨(R Z2239 u108 108),(R Z6310 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3083 124),Z6965,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4422,Z7658,(R u44 Z575 44)⟩,⟨(R u93 Z1495 93),Z5570,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6456,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3328,(R Z7150 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7352 u64 64) u92 92),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z4953,(R (R Z7811 u40 40) u64 64),(R u84 Z1019 84)⟩,⟨Z1789,Z6018,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6683,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7447 u80 80),(R u65 Z221 65)⟩,⟨Z1175,Z5137,Z1175,Z1175⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z6176 u80 80),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u113 Z2933 113),(R (R Z6831 u40 40) u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z497,(R (R Z4214 u15 15) u79 79),Z7553,Z497⟩,⟨Z1358,(R (R Z5296 u15 15) u79 79),Z1358,Z1358⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6340 u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3158,(R Z7011 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4486,(R Z7691 u92 92),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1527 93),Z5616,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6488,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3395,(R Z7197 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,Z7386,(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),Z4981,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1832 44),Z6052,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),(R Z6733 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4079,(R (R Z7466 u40 40) u80 80),(R Z294 u72 72)⟩,⟨(R u8 Z1204 8),Z5186,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2152 44),Z6222,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2985 124),(R (R Z6862 u40 40) u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z516,(R (R Z4250 u15 15) u79 79),Z7595,Z516⟩,⟨Z1406,Z5438,Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u64 64),(R (R Z7071 u80 80) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z722,Z4550,(R Z7723 u92 92),Z722⟩,⟨(R u29 Z1568 29),Z5701,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),Z6534,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R (R Z7247 u64 64) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z7411 u80 80),(R u1 Z92 1)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨Z1867,Z6092,Z1867,Z1867⟩,⟨Z2778,Z6770,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z364 8),Z4130,Z7489,(R u8 Z364 8)⟩,⟨(R u29 Z1267 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 Z2196 44),Z6276,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3024 u60 60),(R Z6932 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4348,(R Z7638 u92 92),(R Z559 u79 79)⟩,⟨(R u29 Z1470 29),Z5502,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6416,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3294,Z7115,Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4670,Z7754,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1641,Z5842,Z1641,Z1641⟩,⟨(R u49 Z2530 49),Z6580,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,(R Z7291 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z7323,(R u1 Z11 1)⟩,⟨(R Z960 u20 20),Z4920,Z7787,(R Z960 u20 20)⟩,⟨(R Z1735 u38 38),Z5990,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2587 49),Z6656,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3866,(R (R Z7433 u64 64) u80 80),(R u8 Z159 8)⟩,⟨Z1147,Z5095,Z1147,Z1147⟩,⟨(R u102 Z1967 102),Z6135,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 Z2844 56),Z6803,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z478,(R (R Z4196 u15 15) u79 79),(R Z7530 u64 64),Z478⟩,⟨Z1330,(R (R Z5258 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u44 Z2244 44),(R Z6316 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6976,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u44 Z580 44),Z4430,(R Z7663 u40 40),(R u44 Z580 44)⟩,⟨(R u93 Z1499 93),Z5588,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R Z6464 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3337,Z7165,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7360,(R u65 Z32 65)⟩,⟨(R u84 Z1027 84),Z4959,Z7835,(R u84 Z1027 84)⟩,⟨(R Z1812 u103 103),(R Z6025 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6696,Z2628,Z2628⟩⟩,⟨⟨Z247,Z4050,(R Z7451 u80 80),Z247⟩,⟨Z1182,Z5143,Z1182,Z1182⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6186,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2953,(R Z6840 u40 40),Z2953,Z2953⟩⟩,⟨⟨Z501,(R (R Z4227 u15 15) u79 79),(R Z7565 u64 64),Z501⟩,⟨Z1365,(R (R Z5302 u15 15) u79 79),Z1365,Z1365⟩,⟨(R u45 Z2299 45),(R (R Z6346 u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),(R Z7026 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4510,(R (R Z7696 u64 64) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5642,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),(R Z6496 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3417,Z7203,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7398 u80 80),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4991,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z6062,Z1845,Z1845⟩,⟨Z2731,Z6743,Z2731,Z2731⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4094,(R Z7476 u80 80),(R (R Z347 u72 72) u79 79)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z5210 u15 15) u79 79),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2171,(R Z6236 u80 80),Z2171,Z2171⟩,⟨Z2989,Z6875,Z2989,Z2989⟩⟩,⟨⟨(R Z533 u15 15),Z4316,Z7600,(R Z533 u15 15)⟩,⟨(R Z1410 u92 92),Z5452,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),Z6386,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3244,(R Z7076 u80 80),Z3244,Z3244⟩⟩,⟨⟨(R u8 Z791 8),Z4566,(R (R Z7731 u64 64) u92 92),(R u8 Z791 8)⟩,⟨(R u93 Z1590 93),Z5732,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6548,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,(R Z7256 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R (R Z7415 u40 40) u80 80),(R u1 Z102 1)⟩,⟨Z1119,Z5046,Z1119,Z1119⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6102,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2787,(R Z6779 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z4142,(R Z7500 u64 64),(R (R u8 Z377 8) u40 40)⟩,⟨(R u93 Z1292 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z6290 u64 64),Z2209,Z2209⟩,⟨(R u124 Z3030 124),(R Z6936 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4364,Z7643,(R Z563 u79 79)⟩,⟨(R u29 Z1483 29),Z5521,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3302 124),(R (R Z7127 u64 64) u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4691,Z7761,(R Z905 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5954,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,(R (R Z7296 u80 80) u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7335 u40 40),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R (R Z4925 u15 15) u79 79),(R Z7793 u64 64),(R u84 Z970 84)⟩,⟨(R u102 Z1750 102),(R Z5998 u40 40),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2591 49),(R Z6670 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3875,(R (R Z7438 u80 80) u92 92),(R u84 Z177 84)⟩,⟨Z1155,Z5117,Z1155,Z1155⟩,⟨(R u102 Z1972 102),Z6150,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6817 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4202 u15 15) u79 79),Z7537,Z485⟩,⟨Z1343,(R (R Z5266 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u44 Z2251 44),(R Z6326 u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3105,(R (R Z6991 u64 64) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u44 Z584 44),Z4450,Z7679,(R u44 Z584 44)⟩,⟨(R u29 Z1503 29),Z5601,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 Z2448 44),Z6474,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3352,(R Z7173 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,Z7365,(R u1 Z37 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4967,(R Z7845 u64 64),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1817 u103 103),Z6030,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2662 124),(R Z6708 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4056 u15 15) u79 79),(R Z7456 u80 80),(R u8 Z261 8)⟩,⟨Z1195,Z5155,Z1195,Z1195⟩,⟨(R u109 Z2115 109),Z6200,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2970 u60 60),(R Z6847 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z505,(R (R Z4232 u15 15) u79 79),Z7576,Z505⟩,⟨Z1370,Z5418,Z1370,Z1370⟩,⟨(R u45 Z2305 45),Z6354,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3206,(R Z7035 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z694,Z4527,(R Z7701 u92 92),Z694⟩,⟨(R u93 Z1535 93),Z5657,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),(R Z6512 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3428,Z7217,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7402 u80 80),(R u65 Z69 65)⟩,⟨Z1091,Z5002,Z1091,Z1091⟩,⟨Z1851,(R Z6070 u40 40),Z1851,Z1851⟩,⟨(R u56 Z2745 56),Z6748,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4114,(R Z7480 u80 80),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5216 u15 15) u79 79),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2182,Z6248,Z2182,Z2182⟩,⟨Z2999,(R Z6882 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z537 u15 15),Z4326,(R (R Z7611 u40 40) u64 64),(R Z537 u15 15)⟩,⟨Z1416,Z5459,Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z6397 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3255,(R Z7080 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u8 Z795 8),Z4586,Z7737,(R u8 Z795 8)⟩,⟨Z1606,Z5738,Z1606,Z1606⟩,⟨Z2522,Z6556,Z2522,Z2522⟩,⟨Z3500,Z7261,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7420 u80 80),(R u65 Z116 65)⟩,⟨Z1132,(R (R Z5059 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u102 Z1951 102),(R Z6112 u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u56 Z2796 56),(R Z6784 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4150,(R Z7504 u40 40),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z5240 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2231,(R Z6298 u80 80),Z2231,Z2231⟩,⟨(R u124 Z3034 124),(R Z6941 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z567,Z4378,Z7649,Z567⟩,⟨(R u93 Z1487 93),Z5532,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6440,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3314 u120 120),Z7133,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u84 Z921 84),Z4708,(R Z7767 u64 64),(R u84 Z921 84)⟩,⟨Z1659,Z5962,Z1659,Z1659⟩,⟨(R u113 Z2554 113),(R Z6600 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,(R Z7303 u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7344 u92 92),(R u65 Z24 65)⟩,⟨Z980,(R (R Z4931 u15 15) u79 79),(R Z7803 u40 40),Z980⟩,⟨Z1762,Z6010,Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z6678,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3879,(R (R Z7442 u80 80) u92 92),(R u84 Z187 84)⟩,⟨Z1170,Z5131,Z1170,Z1170⟩,⟨(R u102 Z1976 102),Z6164,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2895 49),Z6824,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,(R (R Z4209 u15 15) u79 79),(R Z7542 u40 40),Z491⟩,⟨(R Z1354 u92 92),(R (R Z5275 u15 15) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2260 44),(R Z6330 u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6997,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4466,(R Z7686 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1507 29),Z5610,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u108 108),Z6481,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3375,(R (R Z7191 u80 80) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7373 u40 40),(R u1 Z41 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4973,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1822,(R Z6044 u80 80),Z1822,Z1822⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6723 u40 40),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u102 Z283 102),Z4068,(R (R Z7460 u64 64) u80 80),(R u102 Z283 102)⟩,⟨Z1199,Z5176,Z1199,Z1199⟩,⟨Z2133,Z6214,Z2133,Z2133⟩,⟨(R u124 Z2976 124),Z6853,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z509,(R (R Z4236 u15 15) u79 79),Z7588,Z509⟩,⟨Z1383,Z5432,Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7067 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z718 u80 80),Z4534,(R (R Z7707 u40 40) u92 92),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),Z5670,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z6520 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R Z7230 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R Z7407 u80 80),Z88⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨Z1860,Z6084,Z1860,Z1860⟩,⟨(R u102 Z2768 102),(R Z6763 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u8 Z356 8),Z4120,(R (R Z7485 u64 64) u80 80),(R u8 Z356 8)⟩,⟨(R u84 Z1238 84),(R (R Z5222 u15 15) u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2186 u108 108),(R Z6262 u40 40),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3020 u60 60),Z6896,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z547,Z4332,(R Z7626 u64 64),Z547⟩,⟨(R (R Z1437 u20 20) u60 60),Z5489,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2330 45),Z6404,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,(R Z7099 u40 40),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4652,(R Z7742 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1629 u64 64),Z5752,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2526 49),(R Z6568 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3517,Z7278,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R Z7424 u80 80),(R u65 Z126 65)⟩,⟨Z1137,(R (R Z5063 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u102 Z1957 102),Z6120,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2831,(R Z6789 u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4168,Z7510,(R u65 Z447 65)⟩,⟨Z1316,(R (R Z5246 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2235,(R (R Z6305 u80 80) u92 92),Z2235,Z2235⟩,⟨Z3044,(R (R Z6945 u64 64) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z571,Z4402,Z7654,Z571⟩,⟨(R u93 Z1491 93),Z5545,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z6448 u64 64),Z2382,Z2382⟩,⟨Z3320,(R Z7144 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z925 84),Z4906,(R Z7773 u40 40),(R u84 Z925 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5974,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6614 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3585,Z7310,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,(R Z7319 u64 64),(R u1 Z7 1)⟩,⟨(R Z957 u20 20),Z4915,Z7784,(R Z957 u20 20)⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R (R Z6626 u40 40) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z141,Z3856,(R Z7430 u80 80),Z141⟩,⟨Z1144,(R (R Z5072 u15 15) u79 79),Z1144,Z1144⟩,⟨(R u102 Z1964 102),Z6130,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6795 u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4186,Z7522,Z472⟩,⟨Z1327,(R (R Z5253 u15 15) u79 79),Z1327,Z1327⟩,⟨(R Z2240 u108 108),(R Z6312 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3089 124),(R Z6970 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z577,Z4426,(R Z7659 u64 64),Z577⟩,⟨(R u93 Z1496 93),Z5576,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6458,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3331,(R (R Z7151 u40 40) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,Z7353,(R u65 Z29 65)⟩,⟨(R u84 Z1021 84),Z4954,(R (R Z7814 u40 40) u64 64),(R u84 Z1021 84)⟩,⟨Z1799,Z6020,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6684,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R Z7448 u80 80),(R u65 Z226 65)⟩,⟨Z1178,Z5138,Z1178,Z1178⟩,⟨(R (R u39 Z2001 39) u40 40),Z6180,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2942,(R Z6834 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z498,(R (R Z4215 u15 15) u79 79),(R Z7556 u64 64),Z498⟩,⟨(R Z1359 u92 92),(R (R Z5297 u15 15) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6342 u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3179 u64 64),(R Z7012 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4494,(R Z7692 u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z5632,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6489 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3397,(R Z7199 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7387 u64 64),(R u65 Z62 65)⟩,⟨Z1065,Z4984,Z1065,Z1065⟩,⟨(R u44 Z1833 44),Z6054,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2714 113),Z6738,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4080,(R (R (R Z7467 u40 40) u64 64) u80 80),Z300⟩,⟨(R u56 Z1205 56),Z5192,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2156,Z6224,Z2156,Z2156⟩,⟨(R u124 Z2986 124),Z6869,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z522,(R (R Z4251 u15 15) u79 79),(R Z7596 u64 64),Z522⟩,⟨(R Z1407 u92 92),Z5441,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2318 109),Z6380,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,(R Z7072 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u8 Z788 8),Z4551,(R Z7725 u92 92),(R u8 Z788 8)⟩,⟨(R u93 Z1580 93),Z5710,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6536,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R (R Z7412 u80 80) u92 92),(R u1 Z99 1)⟩,⟨Z1116,Z5041,Z1116,Z1116⟩,⟨(R Z1868 u108 108),Z6096,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2779 102),(R Z6771 u40 40),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u8 Z365 8),Z4132,Z7491,(R u8 Z365 8)⟩,⟨(R u93 Z1281 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2197 44),Z6280,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3026 124),(R Z6933 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4350,(R Z7640 u92 92),(R Z560 u79 79)⟩,⟨(R u29 Z1473 29),Z5508,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R Z6418 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3296 124),(R Z7117 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4671,Z7757,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1647,Z5856,Z1647,Z1647⟩,⟨(R u49 Z2531 49),Z6582,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3533,(R Z7292 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R Z7331 u64 64),(R u1 Z16 1)⟩,⟨(R u84 Z967 84),(R (R Z4922 u15 15) u79 79),Z7788,(R u84 Z967 84)⟩,⟨Z1736,Z5992,Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6660,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3868,(R (R Z7434 u80 80) u92 92),(R Z165 u20 20)⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨(R u102 Z1968 102),(R Z6138 u40 40),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2847 56),(R Z6805 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z481,(R (R Z4198 u15 15) u79 79),(R Z7531 u40 40),Z481⟩,⟨Z1332,(R (R Z5261 u15 15) u79 79),Z1332,Z1332⟩,⟨(R u44 Z2246 44),(R (R Z6318 u40 40) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6977,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4432,(R Z7665 u40 40),(R u44 Z581 44)⟩,⟨Z1500,Z5592,Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z6470,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,(R Z7166 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R Z7361 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z1028 84),Z4961,(R Z7841 u64 64),(R u84 Z1028 84)⟩,⟨(R Z1813 u103 103),(R Z6026 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2634 56),(R Z6700 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u8 Z249 8),Z4052,(R (R Z7452 u64 64) u80 80),(R u8 Z249 8)⟩,⟨Z1183,Z5146,Z1183,Z1183⟩,⟨Z2083,Z6188,Z2083,Z2083⟩,⟨Z2964,Z6842,Z2964,Z2964⟩⟩,⟨⟨Z502,(R (R Z4228 u15 15) u79 79),(R Z7567 u92 92),Z502⟩,⟨Z1366,(R (R Z5305 u15 15) u79 79),Z1366,Z1366⟩,⟨(R u45 Z2300 45),(R (R Z6347 u64 64) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,Z7029,Z3183,Z3183⟩⟩,⟨⟨Z671,Z4512,(R (R Z7697 u40 40) u92 92),Z671⟩,⟨(R u93 Z1532 93),Z5645,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),(R Z6500 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3418,Z7205,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7399 u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4996,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z6064,Z1847,Z1847⟩,⟨Z2734,Z6744,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4095,(R Z7477 u80 80),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u8 Z1215 8),(R (R Z5211 u15 15) u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2172,Z6240,Z2172,Z2172⟩,⟨Z2990,Z6876,Z2990,Z2990⟩⟩,⟨⟨(R Z534 u15 15),Z4318,Z7601,(R Z534 u15 15)⟩,⟨(R Z1411 u92 92),Z5454,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z6388,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3245,(R Z7077 u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u8 Z792 8),Z4568,(R Z7733 u40 40),(R u8 Z792 8)⟩,⟨(R u93 Z1592 93),Z5733,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z6550,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z7257 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R Z7417 u80 80),(R u1 Z103 1)⟩,⟨Z1121,Z5050,Z1121,Z1121⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6106,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6781 u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z4146,(R Z7501 u92 92),(R (R u8 Z378 8) u40 40)⟩,⟨(R u93 Z1293 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,(R Z6292 u64 64),Z2215,Z2215⟩,⟨(R u124 Z3031 124),(R Z6937 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4366,(R Z7644 u40 40),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z5522,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6432,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3303 124),Z7128,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4692,(R Z7762 u64 64),(R Z906 u20 20)⟩,⟨(R Z1656 u80 80),Z5956,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3543,(R Z7298 u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7341,(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R (R Z4926 u15 15) u79 79),Z7794,(R u84 Z971 84)⟩,⟨(R u102 Z1751 102),(R Z6000 u40 40),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2602 113),(R Z6672 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3876,(R (R Z7439 u80 80) u92 92),(R u84 Z181 84)⟩,⟨Z1158,Z5121,Z1158,Z1158⟩,⟨(R u102 Z1973 102),Z6153,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z6820,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4203 u15 15) u79 79),(R Z7538 u64 64),Z486⟩,⟨Z1351,(R (R Z5267 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u44 Z2253 44),(R Z6327 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6992,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u44 Z585 44),Z4452,Z7680,(R u44 Z585 44)⟩,⟨(R u29 Z1504 29),Z5602,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6476,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3355,(R Z7187 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7366,(R u1 Z38 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4968,Z7846,(R (R u84 Z1037 84) u92 92)⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6712 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z272 u38 38),Z4062,(R Z7457 u80 80),(R Z272 u38 38)⟩,⟨Z1196,Z5156,Z1196,Z1196⟩,⟨(R u109 Z2116 109),(R Z6202 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2972 u60 60),(R Z6848 u40 40),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z506,(R (R Z4233 u15 15) u79 79),(R Z7577 u64 64),Z506⟩,⟨Z1375,Z5424,Z1375,Z1375⟩,⟨(R u45 Z2306 45),Z6356,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,Z7044,Z3207,Z3207⟩⟩,⟨⟨Z695,Z4528,(R Z7703 u92 92),Z695⟩,⟨(R u93 Z1536 93),Z5658,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R Z6514 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3430,Z7224,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R (R Z7403 u40 40) u80 80),(R u65 Z70 65)⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨Z1854,Z6078,Z1854,Z1854⟩,⟨(R u56 Z2749 56),(R Z6749 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4116,(R Z7481 u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1228 84),(R (R Z5217 u15 15) u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2183 u108 108),(R Z6252 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3011,(R Z6883 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z541,Z4327,Z7618,Z541⟩,⟨Z1419,Z5462,Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R Z6398 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3258,(R (R Z7081 u64 64) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z796,Z4587,Z7738,Z796⟩,⟨Z1623,Z5742,Z1623,Z1623⟩,⟨(R u49 Z2523 49),Z6560,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3503,Z7262,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R Z7421 u80 80),(R u65 Z117 65)⟩,⟨Z1133,(R (R Z5060 u15 15) u79 79),Z1133,Z1133⟩,⟨(R u102 Z1953 102),Z6114,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6785 u40 40) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4152,Z7506,(R u65 Z434 65)⟩,⟨Z1309,(R (R Z5241 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2232,(R Z6300 u80 80),Z2232,Z2232⟩,⟨(R u124 Z3035 124),(R Z6942 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z568,Z4380,Z7650,Z568⟩,⟨(R u93 Z1488 93),Z5536,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6444,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3317,(R Z7136 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z922 84),Z4730,(R Z7770 u40 40),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5964,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6608 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,(R Z7305 u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7345 u40 40) u92 92),(R u65 Z25 65)⟩,⟨Z988,(R (R Z4932 u15 15) u79 79),(R Z7804 u40 40),Z988⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6680,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3880,(R (R (R Z7443 u64 64) u80 80) u92 92),(R Z189 u72 72)⟩,⟨Z1171,Z5132,Z1171,Z1171⟩,⟨(R u39 Z1994 39),(R Z6166 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2916,Z6825,Z2916,Z2916⟩⟩,⟨⟨Z492,(R (R Z4210 u15 15) u79 79),(R Z7543 u40 40),Z492⟩,⟨(R Z1355 u92 92),(R (R Z5276 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6332 u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7003,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4470,(R Z7687 u64 64),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1508 29),Z5611,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6482,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3376,(R Z7192 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R Z7375 u40 40),(R u1 Z42 1)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4974,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u44 Z1826 44),Z6046,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6726,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4070,(R (R Z7462 u40 40) u80 80),(R u102 Z291 102)⟩,⟨Z1200,Z5177,Z1200,Z1200⟩,⟨Z2136,Z6216,Z2136,Z2136⟩,⟨Z2979,(R Z6855 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z510,(R (R Z4246 u15 15) u79 79),(R Z7589 u40 40),Z510⟩,⟨Z1386,Z5433,Z1386,Z1386⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R Z7068 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4536,(R (R Z7708 u40 40) u92 92),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5671,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R Z6524 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,(R Z7238 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R Z7408 u80 80),(R u1 Z89 1)⟩,⟨Z1107,Z5011,Z1107,Z1107⟩,⟨Z1863,Z6086,Z1863,Z1863⟩,⟨Z2769,(R Z6764 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z358 8),(R (R Z4122 u15 15) u79 79),(R Z7486 u80 80),(R u8 Z358 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5223 u15 15) u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2187,(R Z6264 u40 40),Z2187,Z2187⟩,⟨(R Z3021 u60 60),Z6897,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z548,Z4342,(R Z7631 u64 64),Z548⟩,⟨(R (R Z1438 u20 20) u60 60),Z5493,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2332 45),(R Z6408 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,(R Z7106 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4656,(R Z7745 u40 40),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1630 u64 64),Z5777,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2527 49),(R Z6570 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,Z7281,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3850,(R Z7425 u80 80),(R u65 Z127 65)⟩,⟨Z1138,(R (R Z5066 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u102 Z1960 102),Z6122,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6790 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z455,Z4170,(R Z7511 u64 64),Z455⟩,⟨Z1319,(R (R Z5247 u15 15) u79 79),Z1319,Z1319⟩,⟨(R Z2236 u108 108),(R (R Z6306 u80 80) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3051,(R Z6951 u40 40),Z3051,Z3051⟩⟩,⟨⟨(R u44 Z572 44),Z4404,Z7655,(R u44 Z572 44)⟩,⟨(R u93 Z1492 93),Z5550,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z6450 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3324,(R Z7146 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z926,Z4908,(R Z7774 u40 40),Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5976,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R Z6616 u40 40),Z2574,Z2574⟩,⟨Z3586,Z7311,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7320,(R u1 Z9 1)⟩,⟨(R Z958 u20 20),Z4916,Z7785,(R Z958 u20 20)⟩,⟨(R Z1733 u38 38),(R Z5986 u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2579 49),(R (R Z6628 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z146 8),Z3857,(R Z7431 u80 80),(R u8 Z146 8)⟩,⟨Z1145,Z5089,Z1145,Z1145⟩,⟨(R u102 Z1965 102),Z6132,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2839 u103 103),(R Z6798 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z475,Z4188,(R Z7523 u40 40),Z475⟩,⟨Z1328,(R (R Z5256 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2241,(R Z6313 u80 80),Z2241,Z2241⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6973,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u44 Z578 44),Z4428,(R Z7661 u40 40),(R u44 Z578 44)⟩,⟨(R u93 Z1497 93),Z5579,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6460,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3333,Z7159,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z7356,(R u65 Z30 65)⟩,⟨(R u84 Z1022 84),Z4955,(R (R Z7816 u40 40) u64 64),(R u84 Z1022 84)⟩,⟨Z1800,Z6022,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R Z6688 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7449 u80 80),(R u65 Z233 65)⟩,⟨Z1180,Z5141,Z1180,Z1180⟩,⟨(R (R u39 Z2002 39) u40 40),Z6184,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2946,(R (R Z6838 u64 64) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z499,(R (R Z4216 u15 15) u79 79),Z7559,Z499⟩,⟨Z1360,(R (R Z5298 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R Z6344 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3180 u64 64),Z7022,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4496,(R Z7693 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z5637,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R Z6490 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,(R Z7200 u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7390,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4989,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6056,Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6739,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4082,(R Z7474 u80 80),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u8 Z1209 8),(R (R Z5208 u15 15) u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2161,Z6228,Z2161,Z2161⟩,⟨(R u124 Z2987 124),(R Z6873 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z528,(R (R Z4252 u15 15) u79 79),(R Z7597 u40 40),Z528⟩,⟨(R Z1408 u92 92),Z5443,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),Z6382,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,(R Z7073 u80 80),Z3242,Z3242⟩⟩,⟨⟨Z789,Z4552,(R (R Z7726 u64 64) u92 92),Z789⟩,⟨(R u93 Z1581 93),Z5712,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z6538 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7251,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R Z7413 u80 80),(R u1 Z100 1)⟩,⟨Z1117,Z5042,Z1117,Z1117⟩,⟨(R Z1869 u108 108),(R Z6098 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u102 Z2780 102),Z6774,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u8 Z367 8),Z4134,(R Z7493 u40 40),(R u8 Z367 8)⟩,⟨(R u93 Z1286 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2198 44),Z6284,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3028 124),(R Z6934 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4352,(R Z7641 u92 92),(R Z561 u79 79)⟩,⟨(R u29 Z1474 29),Z5514,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z6420 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3297 124),(R (R Z7120 u40 40) u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z883,Z4672,(R Z7758 u64 64),Z883⟩,⟨(R (R Z1653 u80 80) u92 92),Z5868,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,(R Z7294 u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7332 u92 92),(R u1 Z18 1)⟩,⟨(R u84 Z968 84),(R (R Z4923 u15 15) u79 79),Z7789,(R u84 Z968 84)⟩,⟨(R Z1737 u38 38),Z5994,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2589 49),Z6664,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3873,(R (R Z7435 u80 80) u92 92),(R u84 Z175 84)⟩,⟨Z1149,Z5108,Z1149,Z1149⟩,⟨(R u102 Z1969 102),(R Z6140 u40 40),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2853 56),Z6809,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z482,(R (R Z4199 u15 15) u79 79),Z7533,Z482⟩,⟨Z1341,(R (R Z5262 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u44 Z2247 44),(R (R Z6320 u40 40) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6981 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z582,Z4442,(R (R Z7666 u40 40) u64 64),Z582⟩,⟨(R u29 Z1501 29),Z5597,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6472,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3341,Z7168,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R Z7362 u40 40),Z35⟩,⟨(R u84 Z1031 84),Z4964,(R Z7842 u64 64),(R u84 Z1031 84)⟩,⟨(R Z1814 u103 103),(R Z6027 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2640 56),Z6704,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u8 Z250 8),(R (R Z4054 u15 15) u79 79),(R (R Z7453 u40 40) u80 80),(R u8 Z250 8)⟩,⟨Z1184,Z5147,Z1184,Z1184⟩,⟨(R u45 Z2084 45),(R Z6192 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z6843,Z2965,Z2965⟩⟩,⟨⟨Z503,(R (R Z4230 u15 15) u79 79),Z7568,Z503⟩,⟨Z1368,(R (R Z5306 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u45 Z2301 45),(R (R Z6348 u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,(R Z7030 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z682,Z4514,(R Z7699 u92 92),Z682⟩,⟨(R u93 Z1533 93),Z5652,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),(R (R Z6502 u40 40) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3422,(R Z7207 u40 40),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R (R Z7400 u80 80) u92 92),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z5000,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u56 Z2736 56),Z6745,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4096,(R (R Z7478 u64 64) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u56 Z1216 56),(R (R Z5212 u15 15) u79 79),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2179,Z6244,Z2179,Z2179⟩,⟨Z2991,(R Z6877 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z535 u15 15),Z4320,(R Z7604 u64 64),(R Z535 u15 15)⟩,⟨Z1412,Z5457,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6392,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3246,(R Z7078 u80 80),Z3246,Z3246⟩⟩,⟨⟨Z793,Z4582,Z7735,Z793⟩,⟨(R u93 Z1594 93),Z5736,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z6552,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,Z7259,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R Z7418 u80 80),(R u1 Z104 1)⟩,⟨Z1122,Z5056,Z1122,Z1122⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6108,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6782 u80 80) u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z4147,Z7502,(R (R u8 Z379 8) u40 40)⟩,⟨(R u93 Z1299 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R Z6294 u80 80),Z2229,Z2229⟩,⟨(R u124 Z3032 124),(R (R Z6938 u40 40) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z565,Z4368,Z7646,Z565⟩,⟨(R u93 Z1485 93),Z5526,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6434,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3306,(R Z7129 u40 40),Z3306,Z3306⟩⟩,⟨⟨(R Z907 u20 20),Z4702,Z7764,(R Z907 u20 20)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5958,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,(R (R Z7299 u40 40) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7342 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R (R Z4927 u15 15) u79 79),(R Z7795 u64 64),(R u84 Z972 84)⟩,⟨(R u102 Z1755 102),Z6006,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,Z3877,(R (R Z7440 u80 80) u92 92),Z182⟩,⟨Z1160,Z5122,Z1160,Z1160⟩,⟨(R u102 Z1974 102),Z6154,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R Z6821 u40 40),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z488,(R (R Z4206 u15 15) u79 79),(R Z7540 u40 40),Z488⟩,⟨Z1352,(R (R Z5271 u15 15) u79 79),Z1352,Z1352⟩,⟨(R u44 Z2255 44),(R Z6328 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6995,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z586,Z4462,(R Z7681 u64 64),Z586⟩,⟨(R u29 Z1505 29),Z5603,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,Z6478,Z2469,Z2469⟩,⟨Z3357,(R Z7189 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7367,(R u1 Z39 1)⟩,⟨(R u84 Z1038 84),Z4969,(R Z7848 u64 64),(R u84 Z1038 84)⟩,⟨(R u44 Z1820 44),Z6036,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2664 84),(R Z6716 u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z281,Z4064,(R Z7458 u80 80),Z281⟩,⟨Z1197,Z5172,Z1197,Z1197⟩,⟨(R u109 Z2121 109),(R Z6204 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2973 124),Z6850,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z507,(R (R Z4234 u15 15) u79 79),(R Z7578 u92 92),Z507⟩,⟨Z1380,Z5425,Z1380,Z1380⟩,⟨(R u45 Z2310 45),(R Z6360 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3208,Z7049,Z3208,Z3208⟩⟩,⟨⟨Z696,Z4531,(R (R Z7704 u64 64) u92 92),Z696⟩,⟨Z1553,Z5666,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6516 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R Z7227 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7405 u80 80),(R u65 Z71 65)⟩,⟨Z1098,Z5006,Z1098,Z1098⟩,⟨Z1856,Z6080,Z1856,Z1856⟩,⟨Z2752,(R Z6753 u92 92),Z2752,Z2752⟩⟩,⟨⟨(R u8 Z354 8),Z4118,(R (R Z7482 u64 64) u80 80),(R u8 Z354 8)⟩,⟨Z1229,(R (R Z5220 u15 15) u79 79),Z1229,Z1229⟩,⟨(R Z2184 u108 108),Z6256,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3016,(R Z6886 u80 80),Z3016,Z3016⟩⟩,⟨⟨Z542,Z4328,(R Z7622 u64 64),Z542⟩,⟨Z1425,Z5463,Z1425,Z1425⟩,⟨(R u109 Z2328 109),(R Z6400 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3259,(R Z7087 u40 40),Z3259,Z3259⟩⟩,⟨⟨(R u8 Z797 8),Z4588,Z7739,(R u8 Z797 8)⟩,⟨Z1627,Z5745,Z1627,Z1627⟩,⟨(R u49 Z2524 49),Z6564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7264 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R (R Z7422 u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1134,(R (R Z5061 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u102 Z1954 102),Z6116,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u39 Z2807 39),(R Z6787 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4162,Z7507,(R u65 Z440 65)⟩,⟨Z1310,(R (R Z5242 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2233,(R Z6302 u80 80),Z2233,Z2233⟩,⟨Z3038,(R Z6943 u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u44 Z569 44),Z4384,(R Z7651 u64 64),(R u44 Z569 44)⟩,⟨(R u93 Z1489 93),Z5537,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6445 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3318,Z7139,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z923 84),Z4732,(R Z7771 u40 40),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5968,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6610 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,(R (R Z7306 u64 64) u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7349 u92 92),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),(R (R Z4935 u15 15) u79 79),(R (R Z7807 u40 40) u64 64),(R u84 Z1016 84)⟩,⟨(R u39 Z1770 39),Z6014,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),Z6681,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,Z3881,(R Z7444 u80 80),Z194⟩,⟨Z1172,Z5133,Z1172,Z1172⟩,⟨(R u39 Z1996 39),(R Z6168 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2921 113),Z6826,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,(R (R Z4211 u15 15) u79 79),(R Z7544 u40 40),Z495⟩,⟨(R Z1356 u92 92),(R (R Z5292 u15 15) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6336 u80 80),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7005,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4474,(R Z7688 u92 92),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1509 29),Z5612,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6484,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3392,(R (R Z7194 u40 40) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,(R (R Z7376 u40 40) u64 64),(R u1 Z43 1)⟩,⟨Z1042,Z4979,Z1042,Z1042⟩,⟨(R u44 Z1827 44),Z6048,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z6727,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z292 102),Z4074,(R (R Z7463 u40 40) u80 80),(R u102 Z292 102)⟩,⟨Z1201,Z5182,Z1201,Z1201⟩,⟨(R u44 Z2150 44),Z6218,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2983 124),(R Z6857 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z511,(R (R Z4247 u15 15) u79 79),Z7591,Z511⟩,⟨Z1400,Z5436,Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R Z6370 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3233 u64 64),(R Z7069 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4546,(R (R (R Z7711 u40 40) u64 64) u92 92),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5688,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R Z6528 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R (R Z7240 u40 40) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R Z7409 u80 80),(R u1 Z90 1)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨(R Z1865 u108 108),Z6088,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u102 Z2770 102),Z6766,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4123 u15 15) u79 79),(R (R Z7487 u64 64) u80 80),(R u8 Z359 8)⟩,⟨Z1254,(R (R Z5224 u15 15) u79 79),Z1254,Z1254⟩,⟨(R Z2188 u108 108),Z6272,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3022 u60 60),(R Z6902 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z554,Z4344,(R Z7634 u92 92),Z554⟩,⟨(R (R Z1439 u20 20) u60 60),Z5494,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z6412,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3291 124),(R Z7110 u40 40),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4666,(R Z7746 u40 40),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1631 u64 64),Z5778,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2528 49),(R Z6572 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,Z7285,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3852,(R (R Z7426 u40 40) u80 80),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5067 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u102 Z1961 102),Z6124,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2835 u120 120),(R Z6791 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z4172,(R (R Z7514 u40 40) u92 92),Z459⟩,⟨Z1321,(R (R Z5248 u15 15) u79 79),Z1321,Z1321⟩,⟨(R Z2237 u108 108),(R (R Z6308 u80 80) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3079 124),Z6954,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z573,Z4414,Z7656,Z573⟩,⟨(R u93 Z1493 93),Z5566,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6452 u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3326,(R Z7147 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z927,Z4909,(R (R Z7775 u40 40) u64 64),Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R Z6618 u40 40),Z2575,Z2575⟩,⟨Z3589,(R Z7312 u40 40),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40026 ok40026)
