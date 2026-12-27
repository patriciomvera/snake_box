import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s30759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 1008918473160097859) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 123159664394326) (lf 417835) (lf 417835)) (node (lf 9076798002144061571222) (lf 17181573200) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 8264852999531353325596) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 1098997066737025112) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 9076770962947600744504) (lf 1826975) (lf 1826975))) (node (node (lf 7527046286980976582788) (lf 3416479) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819226791) (lf 8264961087021922041886) (lf 12819226791) (lf 12819226791)) (node (lf 114912455598217) (lf 1153056753664835592) (lf 114912455598217) (lf 114912455598217)) (lf 7449927751)) (node (node (lf 99516339626131) (lf 864783498371137576) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8264952088618760306734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978771065127054) (lf 90170020102166) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 7852679221))) (node (node (node (lf 1335435) (lf 3440925) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 7379400270195359711248) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 828747553117241358) (lf 4362575901) (lf 4362575901)) (node (lf 15101272279) (lf 17181818990) (lf 15101272279) (lf 15101272279))) (node (node (lf 11342585993) (lf 3440973) (lf 11342585993) (lf 11342585993)) (node (lf 101716168319113) (lf 7527055294175667142684) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878448541828) (lf 90169080578056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 9002947964452679057476) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745239183) (lf 734173611149213724) (lf 11745239183) (lf 11745239183)) (node (lf 11611218065) (lf 7379481348182792060968) (lf 11611218065) (lf 11611218065)) (node (lf 13758980235) (lf 134149814779916) (lf 13758980235) (lf 13758980235)) (lf 7047274537)) (node (node (lf 12282159251) (lf 963864889196724268) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 7084369478396991160372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 108862657576996) (lf 123709085556881) (lf 123709085556881)) (lf 135805928128694))) (node (node (node (lf 78582687194285503361908741) (lf 3260711) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413499013) (lf 7379472327789397770256) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 13959913552) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 8560172045895129923620) (lf 1827027) (lf 1827027))) (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 105563585773596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 6789149491433807593480) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 8560262142076933308496) (lf 1892547) (lf 1892547))) (node (node (lf 1225023080250851336) (lf 963859940924637212) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308936883) (lf 109962437656616) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 90169483231246) (lf 114912724082829) (lf 114912724082829)) (lf 16040943787)) (node (node (lf 14563860629) (lf 900818886352986164) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 112162266251316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262711205908) (lf 135251071254566) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 1693417238545760312))) (node (node (node (lf 1543626759) (lf 3391797) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 105562780467216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 828753601303609382) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 7674737338654227218470) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218149) (lf 7084324430306089467934) (lf 15906218149) (lf 15906218149)) (node (lf 57730333810761) (lf 7969885227341442498568) (lf 57730333810761) (lf 57730333810761)) (lf 7852564517)) (node (node (lf 10134659219) (lf 878307491057238046) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 7084369473998944649260) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027415751) (lf 114359142055956) (lf 14027415751) (lf 14027415751)) (lf 7449927727)) (node (node (lf 253979) (lf 900827140743299136) (lf 253979) (lf 253979)) (node (lf 101717107974313) (lf 123157516910646) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441748167) (lf 130855037943876) (lf 119311441748167) (lf 119311441748167)) (lf 17248813248)))) (node (node (node (node (lf 155659) (lf 3162383) (lf 155659) (lf 155659)) (node (lf 34636696838159) (lf 1008923970718318659) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548459) (lf 828747552714588168) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 134154915053656) (lf 1777753) (lf 1777753))) (node (node (lf 9740061023700435124228) (lf 3547567) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 7895963154052764991516) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 1108016360619688046) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 1153049060304551992) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040583343) (lf 8265006123018195828766) (lf 16040583343) (lf 16040583343)) (node (lf 128107668971721) (lf 8559955859918876213260) (lf 128107668971721) (lf 128107668971721)) (lf 6912794663)) (node (node (lf 99516339626117) (lf 918826693899681832) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796967) (lf 8264961095818015064110) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535388905489) (lf 118757322850326) (lf 44535388905489) (lf 44535388905489)) (lf 16443547829))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 7084261372214724771856) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 972862741596012564) (lf 12953559221) (lf 12953559221)) (node (lf 778333) (lf 6789149506826970382372) (lf 778333) (lf 778333))) (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637881001) (lf 7084360458003596869660) (lf 15637881001) (lf 15637881001)) (node (lf 12027736542807803314182) (lf 108860778528776) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153045214430691536) (lf 9002983993249698086980) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 96217938911367) (lf 96217938911367)) (node (lf 105564794618024) (lf 8264952085320225423400) (lf 105564794618024) (lf 105564794618024)) (node (lf 44535388921925) (lf 7231871351402665394188) (lf 44535388921925) (lf 44535388921925)) (lf 128108541542600)) (node (node (lf 14429708439) (lf 11544059948) (lf 14429708439) (lf 14429708439)) (node (lf 105015777091751) (lf 8264961099116549947444) (lf 105015777091751) (lf 105015777091751)) (node (lf 712787) (lf 130852890460196) (lf 712787) (lf 712787)) (lf 7986913369))) (node (node (node (lf 13221568645) (lf 3424553) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 95667175669776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 15972810779) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 9002902910864219226148) (lf 1728667) (lf 1728667))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124849165) (lf 8265060165114212745244) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852103) (lf 1153012773199069192) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925283) (lf 1153051260938453072) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059469) (lf 10940022812) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 117659019165736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323589) (lf 114358739402766) (lf 130306155323589) (lf 130306155323589)) (lf 59930162339885)) (node (node (lf 12416360585) (lf 12080930868) (lf 12416360585) (lf 12416360585)) (node (lf 35737953558581) (lf 7379562420672666271798) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 114361557975096) (lf 1761367) (lf 1761367)) (lf 17248788669))) (node (node (node (lf 4764917767) (lf 3408183) (lf 4764917767) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 109960827043856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028284) (lf 882806692436803640) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826911) (lf 7305793459875714990136) (lf 1826911) (lf 1826911))) (node (node (lf 95118293082253) (lf 3162479) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 6641611579735509680158) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 7969930263337716285448) (lf 114912455614661) (lf 114912455614661)) (lf 15638241477)) (node (node (lf 14161207443) (lf 918821190502998046) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 7527136367765052981292) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027382927) (lf 17181081620) (lf 14027382927) (lf 14027382927)) (lf 131407344877742)) (node (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 7896125303430559924288) (lf 12416639145) (lf 12416639145)) (node (lf 122610110881943) (lf 114362497499206) (lf 122610110881943) (lf 122610110881943)) (lf 3227907)))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 14362894422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 1107970729612066824) (lf 1564827) (lf 1564827)) (node (lf 53332287348809) (lf 134155988795496) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9740205152083120300038) (lf 3342661) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11342766217) (lf 6715389547731715719196) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 78074452492296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 1153055657374416952) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9961448981879765196810) (lf 98966985793588) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8781505959233624260750) (lf 112160789856286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769540) (lf 101164465455116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257831)) (node (node (lf 47830836371463) (lf 13087604776) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508519) (lf 7896071250339426730030) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513254010118275088) (lf 17181098006) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 974935))) (node (node (node (lf 2483101701) (lf 3522847) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338053) (lf 7084306408210998558736) (lf 29140078338053) (lf 29140078338053)) (node (lf 12685058221) (lf 738675561106538518) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 7305739405685070168100) (lf 778315) (lf 778315))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 130851011411976) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 1153056757691367492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6420178585566483398790) (lf 819740898585133084) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105564660367504) (lf 8264961092519480180776) (lf 105564660367504) (lf 105564660367504)) (node (lf 59928820162629) (lf 7969930265536739541004) (lf 59928820162629) (lf 59928820162629)) (lf 128108541313192)) (node (node (lf 100615985488019) (lf 819750793317302307) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 7896071253637961613364) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 101166210285606) (lf 14430134419) (lf 14430134419)) (lf 7986683961))) (node (node (node (lf 11074183301) (lf 3391789) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 98965710602256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516127) (lf 16510050422) (lf 516127) (lf 516127)) (node (lf 794717) (lf 9002983975657512042532) (lf 794717) (lf 794717))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059428) (lf 6420223629252828135454) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 1153022668803866632) (lf 48933166964745) (lf 48933166964745)) (lf 1876069)) (node (node (lf 114908697043081) (lf 774708756708950046) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 7084333445201925619756) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793800333) (lf 135249460641806) (lf 121509793800333) (lf 121509793800333)) (lf 15906726093)) (node (node (lf 101165137297544) (lf 900819985864613942) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362543159) (lf 105565330604086) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 134152767569976) (lf 48934106488855) (lf 48934106488855)) (lf 140753864720572))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 140749836845083) (lf 17248559295) (lf 17248559295)) (node (lf 778327) (lf 9076680890955053170744) (lf 778327) (lf 778327))) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013063) (lf 1153035862943596552) (lf 119311039013063) (lf 119311039013063)) (lf 15906676901)) (node (node (lf 1946329107) (lf 1008893184392585246) (lf 1946329107) (lf 1946329107)) (node (lf 134702591025317) (lf 109962706092076) (lf 134702591025317) (lf 134702591025317)) (node (lf 13624729743) (lf 7305793440084505690132) (lf 13624729743) (lf 13624729743)) (lf 16443662547)) (node (node (lf 10478164980977407000588) (lf 918844280247222339) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526441) (lf 117660629778496) (lf 12953526441) (lf 12953526441)) (node (lf 135804116164807) (lf 135253218738246) (lf 135804116164807) (lf 135804116164807)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (node (lf 8191210140077751713934) (lf 15033983072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855787295240175770) (lf 882790748511567884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 794713) (lf 135255768875116) (lf 794713) (lf 794713))) (node (node (lf 13490004103) (lf 3260743) (lf 13490004103) (lf 13490004103)) (node (lf 128104447402121) (lf 94568469331996) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878649893058) (lf 7674512142180183867400) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 141302345474265) (lf 9002902928456405270596) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 87420906365063) (lf 9663963152) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953444521) (lf 6715389554328785485864) (lf 12953444521) (lf 12953444521)) (node (lf 8560262142083443769480) (lf 118756651761676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16577781959)) (node (node (lf 10256777044239291965458) (lf 864785697394393132) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 65424633159703) (lf 8265060175009817395246) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 7305658333195195957270) (lf 15101206729) (lf 15101206729)) (lf 135805995245751))) (node (node (node (lf 4630618117) (lf 3309861) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 92368640737296) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548461) (lf 12349300792) (lf 1548461) (lf 1548461)) (node (lf 1827037) (lf 9076626836764408348708) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3408215) (lf 13624270987) (lf 13624270987)) (node (lf 11611234443) (lf 7379562406379015110684) (lf 11611234443) (lf 11611234443)) (node (lf 14430036103) (lf 6125057697579801018376) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 9076734941847163109446) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 900827138327379996) (lf 44531361898505) (lf 44531361898505)) (node (lf 7717969971) (lf 8265006128515753967656) (lf 7717969971) (lf 7717969971)) (node (lf 59928551661581) (lf 9076770938758344933388) (lf 59928551661581) (lf 59928551661581)) (lf 7449960523)) (node (node (lf 118209782210711) (lf 918829992434565166) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 8265042163909842763828) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852466197) (lf 127554489745446) (lf 7852466197) (lf 7852466197)) (lf 7047159865))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 100065222246416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 828752501791981604) (lf 12819292335) (lf 12819292335)) (node (lf 761885) (lf 9076626837863919976486) (lf 761885) (lf 761885))) (node (node (lf 95117487743115) (lf 3195235) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218155) (lf 8264898036627138740254) (lf 15906218155) (lf 15906218155)) (node (lf 44535120437257) (lf 8560172030501967134728) (lf 44535120437257) (lf 44535120437257)) (lf 7047258149)) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 7527082324569524437036) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707800064226900869260) (lf 1153040261392826382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906480301)) (node (node (lf 118759605059720) (lf 1008906378532118582) (lf 118759605059720) (lf 118759605059720)) (node (lf 3825639465) (lf 8265060179407863906358) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 114362363281476) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 210014640652350))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 6715326497336932417564) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 1044943975603830854) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 8707800052675719594040) (lf 1843423) (lf 1843423))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567594852366) (lf 7896017198347805163550) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502125705) (lf 8781695088973470040072) (lf 119310502125705) (lf 119310502125705)) (lf 1892455)) (node (node (lf 3556941829) (lf 774711505823563816) (lf 3556941829) (lf 3556941829)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159878) (lf 7674737328758622568468) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16309182643)) (node (node (lf 103914386137229) (lf 13422362659) (lf 103914386137229) (lf 103914386137229)) (node (lf 499755) (lf 123158724870216) (lf 499755) (lf 499755)) (node (lf 122609976533143) (lf 129756331606096) (lf 122609976533143) (lf 122609976533143)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 90117) (lf 90117)) (node (lf 990895282651873420) (lf 13691543628) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 10402988040) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076770979996205891734) (lf 127557845188696) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 10920940896786378440712) (lf 86871887822876) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1614019) (lf 1071984265065775208) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 8781695115361749106744) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 100066161770526) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906181) (lf 78074720927756) (lf 128107668906181) (lf 128107668906181)) (lf 7449927719)) (node (node (lf 10537312389) (lf 900812295390167080) (lf 10537312389) (lf 10537312389)) (node (lf 9002857884217955877012) (lf 98967723868206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978770662473870) (lf 107762206408726) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7852564533))) (node (node (node (lf 1597579) (lf 3473693) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 85771570872336) (lf 417827) (lf 417827)) (node (lf 4094074925) (lf 1044920335231418382) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 135256305746036) (lf 14564384969) (lf 14564384969))) (node (node (lf 13490069641) (lf 3457357) (lf 13490069641) (lf 13490069641)) (node (lf 128105521160357) (lf 7895990175650529263644) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 91268592222216) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 9076734940747651481668) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938911371) (lf 711654507528044572) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953428113) (lf 8264925063722461151272) (lf 12953428113) (lf 12953428113)) (node (lf 1925323) (lf 135249326424076) (lf 1925323) (lf 1925323)) (lf 7047028777)) (node (node (lf 14429642899) (lf 1008900885470511148) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 7379517383576880857140) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 114360215797796) (lf 123709085524113) (lf 123709085524113)) (lf 1112522164304265398))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 94567664025616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 14496784472) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 1153029267752779812) (lf 1827019) (lf 1827019))) (node (node (lf 42333143932939) (lf 3440987) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417261) (lf 7527172387765978988572) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 8707908152260916215888) (lf 1892515) (lf 1892515))) (node (node (lf 1225023080250834952) (lf 963856087936163868) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12282388627) (lf 8265060171711282511912) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 91268994875406) (lf 130305886871749) (lf 130305886871749)) (lf 1071986469458493610)) (node (node (lf 12416376969) (lf 1008905283517022260) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 8265105214304626065460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308436063285182484) (lf 17181229094) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 17248985325))) (node (node (node (lf 2617368583) (lf 3424565) (lf 2617368583) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 7527172381168909221904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 1044926383417786406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810637) (lf 1153030367398641702) (lf 1810637) (lf 1810637))) (node (node (lf 86321394720901) (lf 3342697) (lf 86321394720901) (lf 86321394720901)) (node (lf 12684992653) (lf 7895981169550786134046) (lf 12684992653) (lf 12684992653)) (node (lf 48933703852041) (lf 8560181037701221892104) (lf 48933703852041) (lf 48933703852041)) (lf 6778560549)) (node (node (lf 12013707411) (lf 900806791725080606) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 7896026213243641315372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730827) (lf 127553281785876) (lf 16040730827) (lf 16040730827)) (lf 1648378493627318318)) (node (node (lf 221203) (lf 918839888039215168) (lf 221203) (lf 221203)) (node (lf 12416639157) (lf 7527172407557188288576) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748119) (lf 134153572876356) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551816850382935736334) (lf 1008923977362178134) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 972862740790706184) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 135254426697816) (lf 6510288983) (lf 6510288983))) (node (node (lf 9740205138888510980100) (lf 3178821) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92919941079177) (lf 8264898035527627112476) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 9003074058645175894072) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25840603750411) (lf 3473791) (lf 25840603750411) (lf 25840603750411)) (node (lf 16040452239) (lf 105563719991326) (lf 16040452239) (lf 16040452239)) (node (lf 119311039013001) (lf 82472767504396) (lf 119311039013001) (lf 119311039013001)) (lf 16040927463)) (node (node (lf 810733704834072708) (lf 963862690173468712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796951) (lf 100067235512366) (lf 31339772796951) (lf 31339772796951)) (node (lf 53331750395921) (lf 127553416003606) (lf 53331750395921) (lf 53331750395921)) (lf 134706416615604))) (node (node (node (lf 1089541) (lf 3408159) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 8264852992934283558928) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 1044920335634071572) (lf 12953559213) (lf 12953559213)) (node (lf 761939) (lf 7969741127546529169444) (lf 761939) (lf 761939))) (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 15637749897) (lf 7527082315773431414812) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821732469624815622) (lf 114358336749576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843877) (lf 1153049061109858372) (lf 843877) (lf 843877))) (node (node (lf 10671480967) (lf 783715955829489692) (lf 10671480967) (lf 10671480967)) (node (lf 95669055717520) (lf 98967321215016) (lf 95669055717520) (lf 95669055717520)) (node (lf 59928820162635) (lf 7969741114352389636108) (lf 59928820162635) (lf 59928820162635)) (lf 128108541542568)) (node (node (lf 12282159239) (lf 11543273516) (lf 12282159239) (lf 12282159239)) (node (lf 135802505339063) (lf 100067638165556) (lf 135802505339063) (lf 135802505339063)) (node (lf 942163) (lf 134151425392676) (lf 942163) (lf 942163)) (lf 7986913337))) (node (node (node (lf 10000375941) (lf 3457321) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 7084360451406527102992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516151) (lf 15973179502) (lf 516151) (lf 516151)) (node (lf 1663131) (lf 9076689887159191650340) (lf 1663131) (lf 1663131))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723173) (lf 112160655638556) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874311) (lf 7231952413996934955016) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 9003074076237361938520) (lf 1990851) (lf 1990851))) (node (node (lf 9731956873) (lf 10469531676) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 118756785979406) (lf 114912724033677) (lf 114912724033677)) (lf 1639370194860933196)) (node (node (lf 14563844233) (lf 12080144436) (lf 14563844233) (lf 14563844233)) (node (lf 31339772813353) (lf 7527136373262611120182) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106587207) (lf 118759604551736) (lf 48934106587207) (lf 48934106587207)) (lf 16443613373))) (node (node (node (lf 4765048839) (lf 3424567) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 112159850332176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028280) (lf 972878684984377400) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338135) (lf 7674728341350577111096) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 7084333437505344225310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 8560226073697495678984) (lf 119310502125765) (lf 119310502125765)) (lf 15638241445)) (node (node (lf 7748434236364146507923) (lf 918841536971112478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 7896071249239915102252) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040845521) (lf 7969741118750436147220) (lf 16040845521) (lf 16040845521)) (lf 1990771)) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 8265060184905422045248) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804250415303) (lf 118760544075846) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3490067) (lf 1335429) (lf 1335429)) (node (lf 999886538786652302) (lf 15033172003) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 140747891343368) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 135255500439656) (lf 6510288983) (lf 6510288983))) (node (node (lf 9740205152083120300036) (lf 3162439) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15637749927) (lf 7084324429206577840156) (lf 15637749927) (lf 15637749927)) (node (lf 125907840344261) (lf 1152999579059339272) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490649) (lf 7674737355146901635140) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9961448981879765196806) (lf 878288798419763216) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11745468585) (lf 117658348077086) (lf 11745468585) (lf 11745468585)) (node (lf 7969930299079227113608) (lf 107761535320076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577847527)) (node (node (lf 47832447049751) (lf 783720904101576748) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 8265006131814288850990) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 6789140491931134230550) (lf 14027432137) (lf 14027432137)) (lf 974903))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 55528894341157) (lf 7379454313390888255504) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058205) (lf 1044920335768289302) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 7969822192339821985828) (lf 778267) (lf 778267))) (node (node (lf 11476770955) (lf 3473749) (lf 11476770955) (lf 11476770955)) (node (lf 3154485291) (lf 7896026204447548293148) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 134149546344456) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 7969930297422576746566) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 100066832859176) (lf 1466419) (lf 1466419)) (node (lf 44535388872717) (lf 8560226075896518934540) (lf 44535388872717) (lf 44535388872717)) (lf 128108407095464)) (node (node (lf 118208171532435) (lf 819750800632234030) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 8265006135112823734324) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089988771729391762) (lf 108862791794726) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7852597337))) (node (node (node (lf 13221666949) (lf 3440941) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952419553314) (lf 7084369458605781860368) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 2097179) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 9076770951952484466724) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532865973856059404) (lf 6641584558137745408030) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 7305793433487435923464) (lf 57729259986953) (lf 57729259986953)) (lf 7315726437)) (node (node (lf 14026940557) (lf 783715955963707422) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 8264925065921484406828) (lf 33538930286629) (lf 33538930286629)) (node (lf 130305886822541) (lf 17181032462) (lf 130305886822541) (lf 130305886822541)) (lf 15906726061)) (node (node (lf 118757323341960) (lf 918834390481076278) (lf 118757323341960) (lf 118757323341960)) (node (lf 3825655849) (lf 7896107283534492270646) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 135252279214136) (lf 65426915254295) (lf 65426915254295)) (lf 140753327849660))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 6198817663272125448220) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 972885282054144068) (lf 12953559225) (lf 12953559225)) (node (lf 6376054815) (lf 1153029269094957112) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 34637770711055) (lf 6715425577628246376478) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 8560262102494514708488) (lf 128107132035271) (lf 128107132035271)) (lf 16443547845)) (node (node (lf 3556941843) (lf 10940039198) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025301) (lf 8265060173910305767468) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966907023) (lf 7674728321559367811092) (lf 14966907023) (lf 14966907023)) (lf 16443662515)) (node (node (lf 10478164998020038606868) (lf 963880277192015939) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845495992488) (lf 123158187999296) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 118211661586583) (lf 17181491270) (lf 118211661586583) (lf 118211661586583)) (lf 3457285)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 5829873768000938803216) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 1044920335097200652) (lf 1548349) (lf 1548349)) (node (lf 729161) (lf 17181802604) (lf 729161) (lf 729161))) (node (node (lf 9731907717) (lf 3293511) (lf 9731907717) (lf 9731907717)) (node (lf 12416524453) (lf 6641611578635998052380) (lf 12416524453) (lf 12416524453)) (node (lf 918844288368394372) (lf 8559955857719852957704) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 141302345474257) (lf 1153030369411907652) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731956871) (lf 10939924496) (lf 9731956871) (lf 9731956871)) (node (lf 11745435793) (lf 7084324435803647606824) (lf 11745435793) (lf 11745435793)) (node (lf 8560262142083443753096) (lf 127552744914956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577781927)) (node (node (lf 10256777044238822162438) (lf 900827139401121836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855654) (lf 112161863598126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 91270471270436) (lf 14027399313) (lf 14027399313)) (lf 135805189939383))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 6641602564839673528336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548445) (lf 13153894427) (lf 1548445) (lf 1548445)) (node (lf 1810643) (lf 1153022670682914852) (lf 1810643) (lf 1810643))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 7527136358968959959068) (lf 15772000427) (lf 15772000427)) (node (lf 15503777927) (lf 6789140484234552836104) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 8560262136579375169606) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 918823944650850332) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 105564391079976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947140) (lf 8781695091172493295628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960235)) (node (node (lf 7896026205551422750854) (lf 11678277678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 109963242962996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852302357) (lf 129753513033766) (lf 7852302357) (lf 7852302357)) (lf 1693418338862825560))) (node (node (node (lf 1543577607) (lf 3195187) (lf 1543577607) (lf 1543577607)) (node (lf 100617059377319) (lf 7379562399781945344016) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 1044925283906158628) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 1153022670817132582) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787531) (lf 3342691) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 92369580261406) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 9002893888271801679880) (lf 57730333745221) (lf 57730333745221)) (lf 7315693637)) (node (node (lf 3422724115) (lf 819741998096760862) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 7896017206044386557996) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 90169885884436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1067481769849749676)) (node (node (lf 118759605043336) (lf 12215148598) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362543145) (lf 112162400469046) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 118760409858116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640521278))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 7084261378811794538524) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 1044949473161969744) (lf 565315) (lf 565315)) (node (lf 15101321375) (lf 9002947957855609290808) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8264952079822667284510) (lf 11745452199) (lf 11745452199)) (node (lf 128106595147913) (lf 1153049057083326472) (lf 128106595147913) (lf 128106595147913)) (lf 7449944167)) (node (node (lf 10182836931262867980292) (lf 783718705078321192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999913480043151502) (lf 7969885233938512265236) (lf 999913480043151502) (lf 999913480043151502)) (lf 2007157)) (node (node (lf 121506572181645) (lf 13422362691) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 8265105227498765598796) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 130855843250256) (lf 135804116066455) (lf 135804116066455)) (lf 3178761))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 90119) (lf 90119)) (node (lf 8117414155484147122316) (lf 13690830915) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 738675560167014408) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061472918) (lf 129756868477016) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 22541129293829) (lf 3506497) (lf 22541129293829) (lf 22541129293829)) (node (lf 10920940896786378424328) (lf 6346436651858344083484) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1630403) (lf 1108013062084804712) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 9003056044246666379320) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204107) (lf 3383707) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040452263) (lf 7527136360068471586846) (lf 16040452263) (lf 16040452263)) (node (lf 119310502109321) (lf 6124985642184786214924) (lf 119310502109321) (lf 119310502109321)) (lf 7986798663)) (node (node (lf 12147990677) (lf 900812289283219496) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 7084369475098456277038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 108861718052886) (lf 1712209) (lf 1712209)) (lf 958517))) (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 6641539514444890226704) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 10403086356) (lf 4094074909) (lf 4094074909)) (node (lf 15101272265) (lf 17181868148) (lf 15101272265) (lf 15101272265))) (node (node (lf 110512261177481) (lf 3490125) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 8264925057125391384604) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736550504451858498) (lf 101164197019656) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1153045214564942032) (lf 1153035866970128452) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10671480971) (lf 878288799225069596) (lf 10671480971) (lf 10671480971)) (node (lf 12953395345) (lf 95668786282536) (lf 12953395345) (lf 12953395345)) (node (lf 1663115) (lf 17181016076) (lf 1663115) (lf 1663115)) (lf 13282128667113555558440)) (node (node (lf 10671546503) (lf 1008900880973979692) (lf 10671546503) (lf 10671546503)) (node (lf 101717107957911) (lf 7527091336166825705524) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229187940496) (lf 118758262374436) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 135805122822326))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 7084333429808762830864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 532543) (lf 15570526312) (lf 532543) (lf 532543)) (node (lf 1826971) (lf 7969885242734605287460) (lf 1826971) (lf 1826971))) (node (node (lf 24740152582149) (lf 3473755) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 109961632350236) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 7674593206973476683784) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1153049061915164752) (lf 1990891) (lf 1990891))) (node (node (lf 79724190736521) (lf 1008895937198424092) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 112161460944936) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 101164599672846) (lf 112713566560397) (lf 112713566560397)) (lf 1941613)) (node (node (lf 14563860617) (lf 1008905279020490804) (lf 14563860617) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 117659824472116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262308438036) (lf 107764488110136) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 17248985309))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 7896107262643771342864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 1071947981182058534) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 8707908129171172032550) (lf 14832738461) (lf 14832738461))) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906349229) (lf 8264916051025648255006) (lf 15906349229) (lf 15906349229)) (node (lf 57729796874249) (lf 9002902895471056437256) (lf 57729796874249) (lf 57729796874249)) (lf 15906709733)) (node (node (lf 14161191059) (lf 900827138461597726) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 8264961094718503436332) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415695) (lf 134150351650836) (lf 14027415695) (lf 14027415695)) (lf 16040943791)) (node (node (lf 1286299) (lf 963877535526600768) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 7896107289032050409536) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610110881991) (lf 135253084520516) (lf 122610110881991) (lf 122610110881991)) (lf 3195139)))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 14362632278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 1044920334828765192) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 17181638744) (lf 5973401673) (lf 5973401673))) (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 92369446043676) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167980613) (lf 76974940848136) (lf 5167980613) (lf 5167980613)) (node (lf 1585320401457315920) (lf 1153051259327840312) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 25840603750407) (lf 3506559) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218744414351) (lf 109961766567966) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035209) (lf 90169349013516) (lf 128107132035209) (lf 128107132035209)) (lf 16577798375)) (node (node (lf 1237015) (lf 1008898686447255592) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 7379562416274619760686) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 134150485868566) (lf 53331750363153) (lf 53331750363153)) (lf 2023543))) (node (node (node (lf 872488965) (lf 3473695) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 86871082516496) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 1107970730417373204) (lf 12953559197) (lf 12953559197)) (node (lf 761931) (lf 8560036937906308562980) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160329) (lf 8264952078723155656732) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736550504384708614) (lf 118756383326216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827427) (lf 1153052359644790852) (lf 827427) (lf 827427))) (node (node (lf 11745222791) (lf 810737553593761820) (lf 11745222791) (lf 11745222791)) (node (lf 105564794618000) (lf 7379517376979811090472) (lf 105564794618000) (lf 105564794618000)) (node (lf 59928551710789) (lf 7674674273965792755724) (lf 59928551710789) (lf 59928551710789)) (lf 1049465172316979368)) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 7379562419573154644020) (lf 101717107859607) (lf 101717107859607)) (node (lf 679955) (lf 135250937036836) (lf 679955) (lf 679955)) (lf 7986815065))) (node (node (node (lf 11074117765) (lf 3309867) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 7527082309176361648144) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 16375832692) (lf 4228243487) (lf 4228243487)) (node (lf 999920077649821850) (lf 8560262117887677497380) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 7305739390291907379208) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1153056759033544792) (lf 1990819) (lf 1990819))) (node (node (lf 14026940559) (lf 13087506460) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579237) (lf 6641611587432091074604) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323533) (lf 127552879132686) (lf 130306155323533) (lf 130306155323533)) (lf 13429720636300764741676)) (node (node (lf 14564139157) (lf 864791194952532022) (lf 14564139157) (lf 14564139157)) (node (lf 3825655861) (lf 7896071254737473241142) (lf 3825655861) (lf 3825655861)) (node (lf 52232775721031) (lf 127555697705016) (lf 52232775721031) (lf 52232775721031)) (lf 140753864851676))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 8265105194513416765456) (lf 1384489) (lf 1384489)) (node (lf 175926223011896) (lf 1044936279022436408) (lf 175926223011896) (lf 175926223011896)) (node (lf 794719) (lf 8560172056890246201400) (lf 794719) (lf 794719))) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7527055295275178770462) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 9002947931467330224136) (lf 128106595147973) (lf 128106595147973)) (lf 16443613413)) (node (node (lf 1220629) (lf 963857187447791646) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8265006130714777223212) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966988943) (lf 7674674278363839266836) (lf 14966988943) (lf 14966988943)) (lf 13651122103080490516530)) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 112163071557696) (lf 12953526453) (lf 12953526453)) (node (lf 119311441649815) (lf 127556637229126) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 15033720928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466523) (lf 10403020812) (lf 1466523) (lf 1466523)) (node (lf 5973401673) (lf 17181769832) (lf 5973401673) (lf 5973401673))) (node (node (lf 9731907719) (lf 3211591) (lf 9731907719) (lf 9731907719)) (node (lf 101716168335497) (lf 7895981168451274506268) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713432342661) (lf 7231790284410349322248) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490641) (lf 7969885260326791331908) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 87420906365067) (lf 819734300642795536) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953444525) (lf 123155906297886) (lf 12953444525) (lf 12953444525)) (node (lf 8560226109437932765320) (lf 108861046964236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040911047)) (node (node (lf 10256632915856606773254) (lf 810742501865848876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 105564793733166) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206733) (lf 8560027923010472411158) (lf 15101206733) (lf 15101206733)) (lf 7986667575))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 7895963147455695224848) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548469) (lf 11007123492) (lf 1548469) (lf 1548469)) (node (lf 680011) (lf 8560118002699601379364) (lf 680011) (lf 680011))) (node (node (lf 13624254603) (lf 3539285) (lf 13624254603) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 8264961085922410414108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118210990497927) (lf 135249057988616) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 8560226107782356140102) (lf 1925349) (lf 1925349))) (node (node (lf 9346855575561) (lf 900809546141335580) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 7379562412976084877352) (lf 3691421747) (lf 3691421747)) (node (lf 59929625501773) (lf 9002947933666353479692) (lf 59929625501773) (lf 59929625501773)) (lf 1925227)) (node (node (lf 118209782145171) (lf 864786796906020910) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 105565196386356) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852466245) (lf 114360350015526) (lf 7852466245) (lf 7852466245)) (lf 7852597305))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 7379517363785671557136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 2097307) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 1153049058962374692) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 7379454321087469649950) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852101) (lf 7674728314962298044424) (lf 48933703852101) (lf 48933703852101)) (lf 7852597349)) (node (node (lf 14026940553) (lf 810737553727979550) (lf 14026940553) (lf 14026940553)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132676) (lf 1153011674090078222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906676941)) (node (node (lf 118759605059732) (lf 963870381587324982) (lf 118759605059732) (lf 118759605059732)) (node (lf 35737953542185) (lf 109963377180726) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 17181376568) (lf 65426780905495) (lf 65426780905495)) (lf 134156258083004))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 6346391615862070296604) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559293) (lf 1044942876092203076) (lf 17248559293) (lf 17248559293)) (node (lf 778271) (lf 8560181064089500958776) (lf 778271) (lf 778271))) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 7084360459103108497438) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 9002983960264349253640) (lf 114912455614601) (lf 114912455614601)) (lf 16443547813)) (node (node (lf 1946329093) (lf 10603749406) (lf 1946329093) (lf 1946329093)) (node (lf 134702859460773) (lf 112161729380396) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040648847) (lf 7969876226739257507860) (lf 16040648847) (lf 16040648847)) (lf 16577880275)) (node (node (lf 10478164998020038606860) (lf 963880284506996808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 112163608428616) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 118761215164496) (lf 135804116164759) (lf 135804116164759)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 10403037198) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 134156391448686) (lf 6510288969) (lf 6510288969))) (node (node (lf 11342520453) (lf 3342663) (lf 11342520453) (lf 11342520453)) (node (lf 11342749833) (lf 6715398554930970476572) (lf 11342749833) (lf 11342749833)) (node (lf 8412634141899923931268) (lf 6124994647185017716744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441489) (lf 7969930296323065118788) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 96217938927759) (lf 9664225296) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953444497) (lf 8264916056523206393896) (lf 12953444497) (lf 12953444497)) (node (lf 1663051) (lf 129751768203276) (lf 1663051) (lf 1663051)) (lf 15503777959)) (node (node (lf 10256777044239291965446) (lf 918828892922937388) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407855638) (lf 117659421818926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206673) (lf 101166076067876) (lf 15101206673) (lf 15101206673)) (lf 135805928259798))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 6715389541134645952528) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 13154607172) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 7305793448880598712356) (lf 1810635) (lf 1810635))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 7896071240443822080028) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 8560027915313891016712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 9002983994349209714758) (lf 1925351) (lf 1925351))) (node (node (lf 1224988445433233416) (lf 918820090991370268) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282405043) (lf 7527172394363048755240) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 82472901722126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726059)) (node (node (lf 10134659209) (lf 13087653934) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 7896125296833490157620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711205956) (lf 130853024677926) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 1693418338862694456))) (node (node (node (lf 2617319431) (lf 3309875) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 7896071233846752313360) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 1071946881670430756) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 7674728331454972461094) (lf 15101305037) (lf 15101305037))) (node (node (lf 95118293049483) (lf 3178857) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992677) (lf 6641602572536254922782) (lf 12684992677) (lf 12684992677)) (node (lf 48933166948361) (lf 1153029265873731592) (lf 48933166948361) (lf 48933166948361)) (lf 7315693605)) (node (node (lf 3422740499) (lf 878301993499017246) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337380) (lf 8264952087519248678956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 101165002326036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999)) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617616424) (lf 8265105215404137693238) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 103367511432038939215052822) (lf 127556503011396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 210014103650366))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 7526983236581629083676) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 1044953871208480856) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 8560262128882793775160) (lf 1827031) (lf 1827031))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452175) (lf 98966650126366) (lf 11745452175) (lf 11745452175)) (node (lf 119311039013061) (lf 1153052355618258952) (lf 119311039013061) (lf 119311039013061)) (lf 7047274567)) (node (node (lf 10537312403) (lf 810740302842593320) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759972) (lf 7084360467899201519662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071971074081079438) (lf 8560226080294565445652) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 958579)) (node (node (lf 846763051944411276) (lf 13423370312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 117661435084876) (lf 516139) (lf 516139)) (node (lf 9076798002144061571270) (lf 134154378182736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 155655) (lf 155655)) (node (lf 1302559) (lf 13691805772) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 747682759421771784) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 130856380121176) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 40134926016521) (lf 3522881) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766245) (lf 7084306414808068325404) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 1099009161364930670) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 9076843020541638803512) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204103) (lf 3408255) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819226767) (lf 7896071241543333707806) (lf 12819226767) (lf 12819226767)) (node (lf 128106595131529) (lf 6789068428839538032652) (lf 128106595131529) (lf 128106595131529)) (lf 7986798631)) (node (node (lf 12147925125) (lf 900827139132686376) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 114359276273686) (lf 53331750395977) (lf 53331750395977)) (lf 16443662517))) (node (node (node (lf 1597587) (lf 3522845) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 6715326490739862650896) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 828747553519894548) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687688) (lf 17181884534) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 13490266249) (lf 3178833) (lf 13490266249) (lf 13490266249)) (node (lf 12416524425) (lf 95667980976156) (lf 12416524425) (lf 12416524425)) (node (lf 12027664485213765386246) (lf 107761266884616) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1153045214564909264) (lf 8560262135479863541828) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 11745222795) (lf 11745222795)) (node (lf 864786797510852752) (lf 7084360464600666636328) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1679437) (lf 7969732107153134878732) (lf 1679437) (lf 1679437)) (lf 128108474212521)) (node (node (lf 12282224791) (lf 1008913530458210348) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669491) (lf 7896026217641687826484) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 127554355527716) (lf 1728595) (lf 1728595)) (lf 7986913385))) (node (node (node (lf 11074084997) (lf 3375401) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 8264925050528321617936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 15838961772) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 8560181053094384680996) (lf 1728715) (lf 1728715))) (node (node (lf 24740957921293) (lf 3490139) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 7896125283639350624284) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 8560036922513145774088) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 9003074071839315427408) (lf 1925315) (lf 1925315))) (node (node (lf 9731956877) (lf 1008892084880957468) (lf 9731956877) (lf 9731956877)) (node (lf 16308920467) (lf 8265105207707556298792) (lf 16308920467) (lf 16308920467)) (node (lf 121510062301381) (lf 108861181181966) (lf 121510062301381) (lf 121510062301381)) (lf 59930564993069)) (node (node (lf 14564139159) (lf 12080021539) (lf 14564139159) (lf 14564139159)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711091220) (lf 108863999754296) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 17248919741))) (node (node (node (lf 2617434119) (lf 3359031) (lf 2617434119) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 8265042144118633463824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 140748629696550) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810589) (lf 1153049059096592422) (lf 1810589) (lf 1810589))) (node (node (lf 112709673787525) (lf 3244397) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 94568603549726) (lf 15906218125) (lf 15906218125)) (node (lf 57730333745161) (lf 1153030365385375752) (lf 57730333745161) (lf 57730333745161)) (lf 16443580645)) (node (node (lf 12013723795) (lf 918823944785068062) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 100067101294636) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040730823) (lf 135249863294996) (lf 16040730823) (lf 16040730823)) (lf 16040911023)) (node (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 109964048269376) (lf 12953526455) (lf 12953526455)) (node (lf 135804653084887) (lf 17181474884) (lf 135804653084887) (lf 135804653084887)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 14362001475) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 1098963530357309448) (lf 1564843) (lf 1564843)) (node (lf 729175) (lf 130857453863016) (lf 729175) (lf 729175))) (node (node (lf 9740205152082650513412) (lf 3227973) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524455) (lf 6641602571436743295004) (lf 12416524455) (lf 12416524455)) (node (lf 4899512325) (lf 7969624018563054534664) (lf 4899512325) (lf 4899512325)) (node (lf 1585320401323098192) (lf 1153052358839484472) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9961448974183116652550) (lf 3539327) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 7896125284738862252062) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 91268860657676) (lf 128107668906121) (lf 128107668906121)) (lf 15638257863)) (node (node (lf 47830836371475) (lf 11275624488) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 7527136368864564609070) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396644407632368042000) (lf 135249997512726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 974963))) (node (node (node (lf 1409359877) (lf 3490079) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 6641584550441164013584) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581245) (lf 738672804676984854) (lf 1581245) (lf 1581245)) (node (lf 778323) (lf 1153012775078117412) (lf 778323) (lf 778323))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 8560118005452542083208) (lf 98966515908636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430052551) (lf 127552476479496) (lf 14430052551) (lf 14430052551)) (node (lf 843843) (lf 1153055658179723332) (lf 843843) (lf 843843))) (node (node (lf 11745353871) (lf 819744752848519196) (lf 11745353871) (lf 11745353871)) (node (lf 105564794585232) (lf 7896026211044618059816) (lf 105564794585232) (lf 105564794585232)) (node (lf 51132727140421) (lf 7969876222341210996748) (lf 51132727140421) (lf 51132727140421)) (lf 1049465172316979368)) (node (node (lf 14429905047) (lf 810743601377476654) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 7527136372163099492404) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 17181212708) (lf 16309215443) (lf 16309215443)) (lf 7986815033))) (node (node (node (lf 13221601413) (lf 3375405) (lf 13221601413) (lf 13221601413)) (node (lf 30239724216359) (lf 8264952072126085890064) (lf 30239724216359) (lf 30239724216359)) (node (lf 516143) (lf 16509747227) (lf 516143) (lf 516143)) (node (lf 1810525) (lf 8781623046772594769956) (lf 1810525) (lf 1810525))) (node (node (lf 42333143932933) (lf 3473761) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068316684945203691532) (lf 123155772080156) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 8560117987306438590472) (lf 57730333745223) (lf 57730333745223)) (node (lf 8929278100447367282850) (lf 8781713156148537688168) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731940489) (lf 756694358199435294) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 6715398563727063498796) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 130851414065166) (lf 130306960629957) (lf 130306960629957)) (lf 13429720636300764741676)) (node (node (lf 14564139145) (lf 878307492667850806) (lf 14564139145) (lf 14564139145)) (node (lf 35737953558569) (lf 8265006136212335362102) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426915254343) (lf 129754720993336) (lf 65426915254343) (lf 65426915254343)) (lf 140753864851644))) (node (node (node (lf 10134560903) (lf 3178809) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 117657408552976) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575609) (lf 1071957876786708536) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 9002893914660080746552) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 8264925058224903012382) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 9076734907762302648328) (lf 110514274869385) (lf 110514274869385)) (lf 15906676933)) (node (node (lf 29139004465171) (lf 963877533244899358) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 105564659515436) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730767) (lf 8560117993903508357140) (lf 16040730767) (lf 16040730767)) (lf 16577896691)) (node (node (lf 10478020865789331144716) (lf 12885450816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416622761) (lf 8265105220901695832128) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 130855172161606) (lf 135804250415255) (lf 135804250415255)) (lf 3326211)))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 1138823) (lf 1138823)) (node (lf 999903581552459918) (lf 15033172035) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1400987) (lf 738675560435449868) (lf 1400987) (lf 1400987)) (node (lf 6510288969) (lf 130857722298476) (lf 6510288969) (lf 6510288969))) (node (node (lf 11342520455) (lf 3227975) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160359) (lf 8264916049926136627228) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840311429) (lf 7305577260705321746440) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961617) (lf 8560181070686570725444) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9731956875) (lf 900827137522073616) (lf 9731956875) (lf 9731956875)) (node (lf 11745468561) (lf 6641602578033813061672) (lf 11745468561) (lf 11745468561)) (node (lf 8560262138234951729288) (lf 114358605185036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040911015)) (node (node (lf 10256777031044682629126) (lf 819749693805658147) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65424633258007) (lf 109962840309806) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 9076536757075279380502) (lf 14027432081) (lf 14027432081)) (lf 7986667575))) (node (node (node (lf 2483134469) (lf 3227941) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 8264898028930557345808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 11141341222) (lf 12684992669) (lf 12684992669)) (node (lf 12765570287955020955674) (lf 9002839860469435924516) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 100066027552796) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 17180983304) (lf 15503909063) (lf 15503909063)) (node (lf 1990885) (lf 9002947965552190685254) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898509) (lf 900805692213452828) (lf 44531361898509) (lf 44531361898509)) (node (lf 7717953587) (lf 7527136365566029725736) (lf 7717953587) (lf 7717953587)) (node (lf 59928820162573) (lf 1153035863212032012) (lf 59928820162573) (lf 59928820162573)) (lf 7449976939)) (node (node (lf 100615985488007) (lf 900827139535339566) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505322663) (lf 7527172400960118521908) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973254165) (lf 118758396592166) (lf 5973254165) (lf 5973254165)) (lf 7852466233))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 8264961079325340647440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 747687708499165220) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 8560118003799113007142) (lf 761933) (lf 761933))) (node (node (lf 86321394720907) (lf 3162467) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234445) (lf 7895963155152276619294) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874309) (lf 7969876220142187741192) (lf 57729796874309) (lf 57729796874309)) (lf 7047258181)) (node (node (lf 936828446616682632) (lf 810734798842003486) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 7084360466799689891884) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 1153022669206519822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906676909)) (node (node (lf 972878684649324680) (lf 963877534855512118) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362543157) (lf 7896125297933001785398) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 108864805060676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640652382))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 6420178592157042720796) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 1098986071620747332) (lf 17248559289) (lf 17248559289)) (node (lf 15101321431) (lf 1153030368606601272) (lf 15101321431) (lf 15101321431))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142112669538808283150) (lf 7527082316872943042590) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906183) (lf 8707908112678497615880) (lf 128107668906183) (lf 128107668906183)) (lf 15369543845)) (node (node (lf 3557007381) (lf 13087522846) (lf 3557007381) (lf 3557007381)) (node (lf 134702859460757) (lf 8265105209906579554348) (lf 134702859460757) (lf 134702859460757)) (node (lf 16040845455) (lf 8560172037099036901396) (lf 16040845455) (lf 16040845455)) (lf 16577880243)) (node (node (lf 85837127663780156267462668) (lf 1008916274136809539) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499763) (lf 117661166649416) (lf 499763) (lf 499763)) (node (lf 135804653068487) (lf 127557308317776) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 6715317483540607893520) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 738675560569667598) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 135255903092846) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13490004101) (lf 3391821) (lf 13490004101) (lf 13490004101)) (node (lf 15637749925) (lf 7084333436405832597532) (lf 15637749925) (lf 15637749925)) (node (lf 1026930679425286276) (lf 7305586267904576503816) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191888) (lf 8560226106682844512324) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10671497359) (lf 13087408144) (lf 10671497359) (lf 10671497359)) (node (lf 12953428137) (lf 94569274638376) (lf 12953428137) (lf 12953428137)) (node (lf 1679563) (lf 130851279847436) (lf 1679563) (lf 1679563)) (lf 1908841)) (node (node (lf 10671546515) (lf 918841537910636588) (lf 10671546515) (lf 10671546515)) (node (lf 93696104703966975552176150) (lf 123156980039726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 107763145932836) (lf 123709085556937) (lf 123709085556937)) (lf 135805928259766))) (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 7084324422609508073488) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 13288824902) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 7969876235535350530084) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 8265006121918684200988) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 1153011673687425032) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 1153055658313941062) (lf 1990887) (lf 1990887))) (node (node (lf 1225023080250851340) (lf 918841536836894748) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12148170899) (lf 7896107275837910876200) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 1153003977508569102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943819)) (node (node (lf 12416376981) (lf 819754099167117364) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 8265060178308352278580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200349672228290580) (lf 134151559610406) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 1693418338057388088))) (node (node (node (lf 4764803079) (lf 3375413) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 8265006115321614434320) (lf 100617059360903) (lf 100617059360903)) (node (lf 864796144030826654) (lf 140748495478820) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843421) (lf 1153029267886997542) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093899) (lf 3211625) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611185293) (lf 6715389548831227346974) (lf 11611185293) (lf 11611185293)) (node (lf 57729259970569) (lf 7674737322161552801800) (lf 57729259970569) (lf 57729259970569)) (lf 7852564549)) (node (node (lf 82814444134824463330082835) (lf 864780749256523806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 107762072190996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449960495)) (node (node (lf 237595) (lf 900825489529700416) (lf 237595) (lf 237595)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 129755526299716) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248821441))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 7895918118056491204636) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 1071975468972752984) (lf 614467) (lf 614467)) (node (lf 14967038111) (lf 8707836081472738623544) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 7084369466302363254814) (lf 16040452267) (lf 16040452267)) (node (lf 128107132035269) (lf 1153055654153191432) (lf 128107132035269) (lf 128107132035269)) (lf 7047274535)) (node (node (lf 12147925139) (lf 819747502097350696) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 7527082325669036064814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159822) (lf 9002947938064399990804) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 7852679221)) (node (node (lf 990878240020267148) (lf 963882481382768716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 123158993305676) (lf 516123) (lf 516123)) (node (lf 8191327264458147414166) (lf 135253889826896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p30759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a42f1864c9f5b3e8446e4605890a13bc7d646038c06190430250198ede1bcc36750178de63eba80ac4831df1065e23e84ab032e206c44c5013811e2006464880087871c6403984bc87830f0420683c2a023010c0a287a4a01f1b9c397483b843a20ea806c83f101723cc405500b8d961afc804c5ed0979401e10f827504aa40167e1808e91db087c0ac838f04ae066c420881b91da206a1c2c59d1f190e061c284070701400e33e84af0bf9400633b86a09e7f01fc79f4fff8cf21a927fecffd1ffe369c13d8dcc9fff09fc1408d9c9ffb32bc652827d19413fee112804d04853fe6221866f1f0d3fde28f857a90ab23bc42a40b98b0215e405c81309feb1cec3b44ff3816203da10bc40b080a19ec10b4ff1824a00a27f7c3ab074e1062135c45b08ba09aa7f6c45907753fae3598fe98d6a1da2564c0cb1591238e43d88e28fc71f8c46e4237843a00dc16682369fcf02c409847a5816203ea3d0c7a10d7e1e92786c1e71e1a19327f2c2270e3609aa354c6390d513f8e33c86a10d5318f42bc42158d020852353c6a90c721a9a43cc403111221e27f0c39d121221ae47c886a9fbf120c37984a09e8b11747a2420383ca080a7eec67b0d413f6e05880f89fb308a415c80289faf303c3d48c0a9f6b017c7da4fd58722095a449c7fb0fc71f8c44984a89fa7006c3674fd18e1212a623e84a88933120c24c4fcf86121da27e6c47d00d612aa7e5c6790fc13f26241804909413f1e19e84189f8b089c38b86ce9f873bd43fd4fc182d2178c2d94fbf8cf215ea7dec06d016d20d641a8fbb91fe1ff27dccef511b93ede7d088a69f6b11f4254808d1f67224c47e87fa9f6316f4481c903120a22b2458c8f911613ebe24185051f5b012424f4fab8e161caa7d4c40310fa24144384fa7888211927d2c8cd0d113e8e3918b3a91ef108423347f18fe223da248c47b0921129623e84a49f4323f44494f9f8c7e192c2ab4f9d843a08da7cdc07f0af53e663918a389f2f314462187ad18893e5623d86d709ae12427c9c807106d3e4628f85569f1f0b6420c4f8d8cf21a82437c7710c9920ee1aa86d9007608e2080c83b11fa21ba05bc2b7016e04c207ec0fd001e04027c5c58b027d3bf622d8efc9f0f3e1c34447d78f221f5a7c4c68b1f0f11a47c2c8d111a622127c1c1e704293e0633187d29eff1f443e9876f0dda1b3a150c225008e1bd41b882a104913df6029849a9ef716c42b485fe8fcf1ff43f2c00b0fce1f922a0c0b50a8203ea7bcc68b1eef1f747bacee111953d9637484989b67089c1d6829704d1351e02d805d00be016402b8f651a8e36146d98303044e3dc46f68f750e3637c43d78dc7051e0eb41314f759ee237b41138f7504d6371c1dc87af1be13dce36c82369ecb04ec02d80591eca361c2b48d3c9ecb04ec02e805900ae3d946a48db506061c747b88f431eea37dc1dc8dc90f5e37fa7b2c05d00b2015c7b2871d1eae3dd47b985691ee23ddc6a64f738e3a3dd47ab83031ee63dde6a587b91a893dd61138f749eaf12147ab4f73844e1c741818d4d05263dcc7b54f75851e0eb41344f73835e09a27b8c2270e220a4c133430d816e0c340984f6f8dce1caa7b6c34508313dae24284f30e1e12f27b4c33d07793d9e161832c9ecb15a46a14f638a8e19327afc4831ebd3d86241822500aa00a27afc4a10b26127a40ac8ff102923a647e88e89ebb17cc3264f5b8dee015424e4f5991fe20d27abc5ed09e212f27aac16308313d4e01480bd83d602f27a8c30105f610627a7c53916793d3606480cb153120c632e851f0b2a155a3fcc8310d161fe446a4f47803e06ea414cf4710513d2e38d82689e93089c135459f8b3e1a8276cc6611db13d1e48288ca9e8b1a040f3812f042d3cde0f28f369e87089c38e826a900f23cc4034f3583ca3cd2473c8f311cd21963fc88649e8323fc4464f3f8e3a09a279ec8e711e6223a45bc905116d3cee40f88cc90a3240442848bd91a622f279cc7f1117521b645e88d310d93cb60f28f2c9e6f199479ac42d04053cce331855c81eb199407a4f3190c623e44104f2d8cce3cb2797c88d11fe237a796c43b04053cae222844f1719217e481890510bd3ca638687289e4f1acc3cf47338e661ecc3da8dca8e6737343db8e028e631cc435987329e4b374470487b91c213c8e1ec822f1b393c86389879e9e3f0f1478ec41306213c6e07882029e3308a411584189e2f1eac3d48dca9e2b10e43ac87d49e271ea43d38e029e2309cc6d647f58fea203c09f4f0f90fe207e480881e9e1b05a410a486192022182785c48709121932784c60f0b521702783c5a90bb53c1619e8f03856e10c420c4f01886606141004eff87d2076277ec1e7034e085277dc2a9065d3be6379849e9def20cc77ac8fd10753bce76d846a9de3243c23288878ff2221a46bc7e311ae1ac242cc8ef10b1215e48288569ddf05840144eed83ce085a775c23f055d3ba60f0844308d2083c773c87d1dcb24144144ee3921a20be469882e9dc324144814edf8d62237447e88d69dbb11a476dc903120a21f207ac1e501ea3b6621b82029daf110476ac42103be11a4063888503ea1fde3fb882488db1b1435a843b0cce08043ea81850f1508060f2820088d711b41fa846a9da7077c32a842103e53b460f0866f08860832347c0a703b51a3634786290d19) (ReplayFast.packedGroup 6 0x4dc6864e39a12238e2865cf2f2191390627084d51c81432636b8724a18f1c5425e50c5897a1acc83250b7a16e070c6ce50c39b4e36943d68dac9c7338cc71c87ad1c6943062998f94a16f01bc85b81c5037a4244479857d0e161cb46ad8da50dd242fe2db8d9ea16f0aac85b4f8f9f1e3f4285bc1c5212142a66d387af1b5942466d287b91b4d423632086470af5417e20283bca067035c014502b8cf63bb280cc66103fd401e087900d04a923fe47f8e45099639327c7c89d108a09527b9cf8d0cf242c2792c3051e371c5c1334905920a39142608e3e920b13542648e3c920319e47fb48ff89c2132472348f98e3a12f2479c70f0979042e08587e491e33e3433c90a891df1bb47c748db9e164242134c28f04d1065e034819691a7017480348d18e264232464c70120551cce3998f24918f120c85f48c580ee42da460c70b20f522fe033905e91571b9481948a589064062451c21d1ee51f5e33887d683e7077c0f9420b83c2082a107c1e1041d22263328f1a8477087411d4235843a08d211cc21d047107d60ef81f483ef077c0fb41ef83be07ba0f8c1df03e108360f0820c84b3087c12c4251843e0942255c47d0955095610f825484a7087c12944ad88fa12b2413c889104d2046444881090b7234c42d415f91a6057a44fc8d311a121ee46988a48fdf21ec3f7480390f6200a3f6c8c90fd90106477804090ef23bc451484b91de212a407c8ef101d218e47c8862909323e4424484d920221323f9c9010fe521d6480889e90bb241442e4867920a219a439c8f311551fae47f87ea900b23fc402476d91e21db2358c8db0d6118de462863690bb22fc31b485b918e18da426c8c10c6d100e43b8402902721d420147f390e6100a19dc85d06751fae42d833a856b213415a415f9026057a020c7f30081002e3f5800a8fd31fa400547ed8fda002a3f7c7ef0015415e0329056a01701f4805503180d640c21e1c48507854096268902484d7089c13542378dba08da7e0c4891f813f460358fd0907709f441d4f7d89063df27b2c4831ec93d5e03e8f56861b01dc1864ed983ca3b620b5c1e902d50b0611482c084cf089c1334265844e09920fec1e503f907fe0f281fe840b0794102424b844a092a124c225049109161128244848f08941234263844e098a24dc4830935128624184a0897b121425e434984560d222d9c4890b65090e11282428427079c109421983ce0862108c1e704211276241849c877301ec1dc507d8e3241f26d9c07b1b653dc603b8f709e8701fc7a14f5b89063d6a78ac6631e2942fe2a5849ca17b104c20783bca17700a43608266a173067c01450b78522052c05450b586d61062859c071044e0a441818266a16318f42bf50af8de61812856c4f9090a17ac1e150ab8c7242a631e857a8aa31bbc2a84f0588b23c12412c8250806234c43b429580e20a5481f484590f6211282ec27720b9429e1d18418a14b147c2ad4fb98e261e727bccfb90e491f8e37e87e29e9719b47bc43b9844e0ee47a54fad9f5a1c92851c7e51129428640b88dca13f191c303509d8cfa180284dc2ed021d426634090978a3e15e2134c22704d2099c1d18f50a07f089c81f48af920222ba84ac28f1e7d424e7878462918711f4461509190de19340b485b2a11f0594326508da03a1e72845c21f05ea095212bc21f04ad417610f86ff20b9422621a8418a057087c82b82f52055224e37e8892a10f04d404650858dfa12a279fc2271e7d420e017808ea103049c01448c38ba212aa45dc5d70c6e22ec47c88c29e7f0eb479f503f8e3640fa471c80311c61c9282cc8e3100517de2fb9058a01301f4804507f8ae6193283ec48500fa17ec25e48ed80ce23b283dc2ab0e5923f615587308013002408748e588a60efa2c0c8ff11c915f62be86430b01202647e8808a0f3147c2f1502f8dd240ba24fc483009e127a83bc0ab021d21c64828871080541063879040a0eb1af439550738ede1e72838d06b011541be3728092a0db1aac254506b900621ec44e84a788fa129a813c06b204e40c2834c2271e7d409e8138844a0cf1b9c7d550658906127a831c6e720c31c3439550498c8e190c2fe488d911a23fc0359048a0971c4414c85072095205e47e8816a0bf1ab4355905d871e095a2a8c483009e1542814c05f2052023a82dc51f0afd3f5610f8fd487570e9c1d582e2842b08547f3501f82b2066a804c70f090a13dc8044f7186063dc244dd01f113515462a9849c8a8b15442a2864ca0831ba482050598be2193282bc7010951415632f8384a0a706bc0ec502580be4092828c77308310ede1d983b70831236647f88d90d613e3e3ad87cb1f1d413e1138268a09b1c3c276904b8dd21cba1b9c3730f15412644a8fd0a08f40a40455045803e03fa821c21f00ba3f563838fd481271cec3ad409181220004049504189da1ca281fc3af04d140be241902ea07b1c247da45f98bf2193281dc2bf08313eee7dd888ca07307e40c55037843e1c1c1cc8256a05f014c81750358e2240ce149872aa063087c38482569b671c446d9502f8a06127a816c3870b921e8a815c89b203e0952814c803204f21ec44e8fd0a04b11f438285cf0955408e1828f709df3003400e8ef885c70b8c16b8418a0433d0444a501f9192210a790c7131e4240763628768a0370b9c2a980fa8bc7)) (q (ReplayFast.packedGroup 6 0x44563708238a19b1b8c86651118e024442889c4ff0e594446016813b1f69443e387872ca21b0cf41df510b829a0caa884c4bf0e61441e0b08f82a20b1c0c12a5103a1de1fea880c6e90a061cba87fc3c1071e2cb287ec07f04d143e6381805d02720bd40468fc39f86095287bc5090e6143d638784f70e5d043e05682f5021d43ce03d8f1aa1e343b413486b30492091c1b282d51ea210641d48262a1db0b741b68242a1cb1c7413350e385aa106277dc30708de3bea86fc02d026a0f7602c90571f66022a080c10107b93cbe2488f2f0e49437601e83550471436e033838f04ad432e37a8248a1470cf422c83bea0db1acc123502181da1562808c1a302d50a96152804700e23c6a7dbc6eb048d181637486049f2b190435045f98be617e27a4c70b0e513c6e38886eb1ca7413c13382491e0a091a727c0490a0202a2726c6f7048d392e532857c9c93012424d4e4785be091a722c47d2146211a71fc04704851fbe3f7889d095938f67ac83cd047138de33e85fc9c633d6411c4e2b80e613ec0544da18d023e0a6c0c0490a0e02a26adc185086619941004c2f8a96126a536c03f0db21c9446f8f411eb212447ce852705864042434c6ff04f209521cec7fd0ff63d6477a82391f3a095412b8423069e0acc22387f310d20e7247ec6830fc1157e02e8279210515662ac863d0abd230e7c8851f115318e42bc430f861e1c5c7a448a7861e3c6a424d0cb218106560ac8194908f01a446142db85b61cf639e88468e3f00e4299848a8b1f1a2442688cc8917164445488a71e823e848364295867a0dea089c71b04cd044615f86ce800b044c0028110832f065c47e848b052a36b42c7850f1b4a1ea46d586e72069163e2c781cf1b49122e24584a3032e23f46ce871f0a1e36943db87b121e51c7e6ce8da70f5e1ed46d68a6d1b551736322864b0af514be81090568917065c47e85cd1c7a2124245871f0a5e14440e78e310f5e1ed47258e4914db1c6c8394a358e82211e05982c08b9b17344238da090932124723850f1c89212627c84fb1c9914be29788fc8b1f163c6d3484791fa13ec6d345cd832e1c7c2c7d0dd0f5a0a546d6452f89f23692142c70b21f5065e6a08d9b11fa38ac2878da511fa028c25f8e3f1fa22254384847d00c6087c715850709f6143c38f90ed010638dc0e181c91b3e0a146ad8d8121c6056401e87e5020a065a142c3c7050a184c87b8848850b368c2c78a350a5e14a4142884714da17442e685cb185e2172536c8f114d938de47e8e2b09f643b471b8d9d0f6e43ca71bc7b10f5238dc833857c9c7f23f471584fb1b4138ae47e8fb71c56393c71f4e518a623e52727cd9b00ca12fc7e8889d108a36940e790f51b4d38fe47e8e3f09f2368271fcfb71b49365e6cb85909c573edc71588fc9c7b38fc27c8e3c9c7f39142778e3e9c5712fc0e281c31c9a38ac86d8e330f6a1bfc03187af1ca2394c86f8e4f11920bd4722825509de3bd48728e3e9f6f43e47db88fd0c12122c2888da70f661eb46d690f11b5528d63078a34a1f3128c6d387ad0f6643ce87c857c9f6f367c47e84ef1c8e1eb43d990f31c95163e7e88fb70b1d43ee372872a94bb11dc197488188ee0cc2424ca3514ba0a14424888108d543e66d690df1b554176033905ca1ef11dc6d750f59b3a41746c04e3d8a0a38f2879ce4921be15f2878c71920e53eb67d684a8a1df3e847e850ed814e23f2875c6fd21ce12a2874cfd121cf3e84872473f8c9a1cfc3b450e591ba4322860c0392181437e3b78fb8a17f10141e247e98fd2043a85bc0491c731ba424e49058c861a9247fc70d0e5d23f685f8e3911fe241485b88fd0086437c0a790e180e20a4405450df839e4382862c42d0401430e22b8210a17f38e447f90b721c62fda854c45b042138e603983c311e638e40e790a91b3942462bf851f1c8302d407c4e3980e623cc1e190c291ff368c47f8e391c82368a813c29900e202a259ec70d20e523fe47f8b3d120a010c24d8ff70cf2189a6c9c34302d523fe59e89050086368c86988fe967b241402190c494ab19940ff49059a1a368c85b90df120a073c813909114aa367c59e85331b46072c6cf90910afa42ac3858f9114c602848078d5b0b7636aa59ecd0d1b46437c4829091216e073c8138a551b3e14cc6d190910afa42ac7c88a63014202546ce8da7167a3c9413b8d9a94ab01cc1e188f311f20f046c98d9d1b4e29546cd50279c7239066d084c11b3d38e603988f31b3e135c6d347e990161fa26cac6430d41241648290df21ca1b9c6d28d9f0b6a36aa532c29100e23c92482ce390392368c8488d9521be241485b857d14ca367405080951e4a409c6cd4e39a1be39026cbc873111d365686f83c31c7129561c78277165a028452a4d939b2a364c3d78d969c7339040e48e389c83369485f8d5a920b241403988f31c8238fc26b8e4ca1cb435c8684f53842619047a94a6594ca438e6d08da50ba2360286fd0d921bd43866cd8d9d204f409c1c78d80a04f409c13b8da6a04f409c6d050df809242ac832849b0dde429286ecda70f72367286dce331c9a09dc71550d98092431603990c4a1af01cc47950d58e1615f2869c6e920c93d4e1088213081a103c321816b1ea54346460857c8a43148405e4f1f88b23c7a867c681042543362998490a0db41b424850919a82) (ReplayFast.packedGroup 6 0x4a6e0b887e4a31319d48c4529991fe180294bc4fd09313066016803318314a563889294985316ec2da8c28a52b0a5c395529383d6079c2cd8130a5231b943ad86bd0e513e4e7c980d4982f00c40168c16a4bf014492f528f84da1caa943c6ef250d4a2e377928aa51b13f4943528b8a92024a255c05f09554a261bc818a9f8b1cec7e252858dde4a12943c54909314a162a4849ca50712fc832528180be49fe13d808ea4fb09d4047527b83d2104420a81e70376071c1de5275a4ea08da93cc05b011149de61f84c5188949d641c880122b149ce2488fbb011949c63379244a4df17241c3805b203d49b63888266a4d717ac1df52698886119a933c6fd1f69394e38e807f1ca549961b88244a4c703440fa52619e5a012c8bc525f86f248c292ec7870f121b3a76fc66d23923dd434447498e921d1c76f525b88b619fc0dc8f82a4b31afc359878aa4af116c0d38210a4ab19fc0d48212a4a719fc0d48f82a4a3116c0db8210a49f195491f4f3b8caa48fc79d8688a49b195491f8f3b0d15492e346813f2493204446a4087810e050a923c6f3224241940788204a48b083c921c8290d1149067708ee508a2480c107875d0206160a84fc67d213e160a91fc427018e07d291ec4570fc148ee28f855ca4733a7c67584c71d6948de26c84d719f53aae7528cdd09ca3aaa91ac11b097215f2919c25d07813b7e76f8724a43f10ec3e851d98cce47628bcc667243d217e20f91da86c30cd48bc885f06c148c637a824aa45f199c780522d8c6a14a42df522b8cfa12e42c151fd886647f2914c6210709470e33984510b52195c3c291c2a44f096c1e04ba387ae0f445d15225835a07628cfc7db23020f5c8cf51d58f224752911c6611e0148860758f2ca43f10ec100521d88763cb42a68f80a437119490ccedb0fb547de32f91f6a42f1c6c13252158b6205aa909c4550655484602280a8a41f10bc3ef8d98a41b10bc3e9520b88520fb423c520980ee098a903c65f232d481683e88f90779480e22886750fb948060c3802886c7108c11783d906c547fe29280bca3fb06140fe51fb8de2091a8fcc7df0fa21f4c8a6c6ed229a1d6a8fbc7df0fa5407635f901ca3eb19841c247758eea16ca8f9c65f0fbe465a3dec7bd23021f6a8f8c661232d47be3788244a3db216412782f6a3d710a46cc453f8a7e18c4342435d88020d728f4c60903b5479e2168478a3cb1c4c3b451e38ca2186434251e18dea1bc43ea51df81d63cda8bcc66d22f1477630c85c0a3b70acc16951d988761f4a431c51f0aa9214e20f91d310fe11941fe83fb05a60d7c4318852a3a7214443091d2a3af12ec2be51d58b52183c2ed51d385a610041af48fb90ca23ea8dec5252379474612f8feca35319c48d451cf8f22473622287da91a30eec1de81af11a1472e77091c98cda45ea8e3c43701d207f40be818322da18f404a80291fb2052c05e51c58b52470e30787910b82240c3ed51c18b42197435040d981ca03628dfc23d06f5036606c8028a37b045c05e51bb867a0dfa8dcc6ef20c946de43288b4a36b19d48bd51b38cbe1f428d8c6611db2080402580dd02fa00a28d7c6f3093946b638b8264a34f10dc8d34827904e22d28d5c88711f546a63c887daa34f19848b651a587e2025c0ec51a39e5a199c17387d2a34303a4796519f8f0a1ef28cec24f0735466e19a8793049e0e6c435890922f546662ce86a697a71e4c5e951978b3a3ffa8cac6770c421a8a8c9c6211f19464631084b9035a180a8c7c6790d4546368c1917aa31719ec77e517388ba45ca8c4c4510fb63b8c107518790de1e2a8c2c3151715460e3de91818fe224228bfc661218945f63cb87daa2f7112c8bcc7930fb518de31b853aa2e345c429e51778846195c068917582ee07da8b9c11d205545c643b8822917b22f4486516f8dea09128b6c0e9040545ae0288242a2d306343c683bea2cf1bac1224f8b8cc2080a6ccc45307ce11e2661c0cb0212083c7c58c9f901e20b264ecd99193e01ac0348c9c993f36646618067193d366602d805d00be36628b2c05d09a21c240478fb30955458e0238246a1af13ec86b5161a1ba20d4048515f8096062c0f281fb0c993bbe03a8eeea2bb1c2412a50898f160cf484445c5915a17128adc16306910c3e03b830e90271b6401887fd0ff63d6477a88a3047221a421182b3102545660478d470121204e37f805d10d2095c19a844705f2216440951578dd61caa8aac50320c9454e0998fb4914f01dc45351518dd63eaa8a7c04b2072062c78c9032a29b1b143c546af809a091a085c7fb102e3bd43fe821f21b60e3c0ac86af04a2042c0ca514b88e210628a4c3550469451e41a8238a23b014488e51458cfe3bb28a1c00d049145063b98348a073012c81c4e538dee0154729513f80a21bd41bc8248a27b22e42eb513b809e126a89cc6f700aa128289bc87f08cd44d6019808ea2671b1435a878aa2170c0c8855087805a016484351318bda13ac47c512f85360dc4124512d805a1bec09d912b91c60232894c6f700aa4192893c5610bcb17942f0864c985f013c617512585ea21a27d6c6fb1f59231e37484ff118d448e02a8f1aa243014c80a48c7809e231a31bc8770c6d447e27690649e370a3478d507f8ae241fa88ec2a30dd6446e1b78248a22b0d5c88a51198dce1ca288bc6e30921))) (q (q (ReplayFast.packedGroup 6 0x58c8a0486980ba21a2632c4f52571318e02984a098bf1c4414c872c9137211c44d90da98bb17ac3d04c3380fa41f46194c5b86b608e262bc6ef2519310e14d9264986717b493d4c319ef20952616c5931fed30ae2b38310930f30f462184c3187d260e0f481eb130e260c0144c1b80d6306a464c06b119130a601f86e31f39309e1468880984700747e94c2189fe4a1260fcc11202620e260dc7091f1d304e371916098231b8c86e4c0f9066205c0cd4c0d8dde013c2a984a098131b5c2484c0589d24a12440c04d253100266238009110230346048c5f18221914609870f181e1d743258579181a30247cb826d180a1cc423b85990fc1304e372928e981309b437282e123f6302402690fb0d7a1d6c7cf85930e613046372826d20c1303e1368285181a220437287a704da319462e8c7f191209d41708c6f24ca1ea46434c0d84da4b32605c05123f5302602a91fa910322047cb87c3182522067cb87a70dca09b48308fd71821002662387a71f2e09b444080090de20b849328c092552303460587b3181d302662380090de209b4170888124ca1e9c8fd805500a2003481f8c0918e630a46404c09983630246164c1b98121eb46154c098b6e31d43d98c768013002497143b980ee4b3a004cf9718c23024004800d00ee307c1dc8133026a319c60d43b984da1e9c4408f9718c20ee46188c0918fa002403f8c790ba2134462d803100b641c2004c26d0f4e22047cb8c61077230c46048c5b006231f402d86450c9240fc6428601184200243fd808b097e134447c8c788013174c02d826d1f42202440b902518f2439483482ed06060e1c60f8009033530867cb8c611812079409992cf183e04d409c8c1b18f60b9c2a680fc877307a4322864903ce01ec1dc83ad1e7e17f40dd4c0984fe30d2440cf971102301e60392d318d9301e60492d5181922067cb8c070f4e09b48fd82e100a20134006802b00aa3c94440910b18063e5c603826d1842308c02c8c2718fa306c63a84dd015a04d404583dd0ff631e4404909b21c9309e1408c2718d216dc6354881980e09b40068f2518c51e9e7cb826d0c9618fc3d3888118661bc48fd82e1009a01542ab9075180e4a9462b4c07a5ae303460382771811315e32587a7186609b48fd800d0c8a4ad2611cc6f0502320a610cc2305023082619c8810f4e3e5c136864b0c8a30149528c5718124b546198c0c98af1e9c1368f9711023014952864b0c8a315c6198c6c98af1e9c1368f9711023014952864b0c8a4b4c619cf6109ee15ea602cc57180a301c1378c0891031e9c7cb826d0c96191461988811f361b9494f488184da102c31f86f105c2499444087d09f3709b4325864518c24a9495a86450c963e6c6304c6783ca07ac9644c3384da1e9c63392a105ce09b4619800d23f61e9c7cb92db18c14a861368c33001a47ec3d38f970c8a4b7c9508c6100fe01dc7fb52a184da1e9c633c6e521ea4a8262ecc6504e2317262fcc5f04e2319a96fc26d186600348fd87a71f2e07940f580ff25b631843729074a5b701dc0ab4c338f4e3e5c136840b0c7e30cc96d91fb05c2013493287d108ee4b1e194812102ad41d683a92c6a5b730cc3d3826d0c96191496d929fa1ea4a7a96dc26d1f2e318479287a718c7191432592a50afd30ce7cb86e50de230ca630cc6325b6303262cc1210096055a619d2df18051e9e970859b18b24b8c1368c330de20b8487b826d188a09e41408c37187240fc9328c510f4e3132619d2e325be4b8c1368c3298b34b8c136800d23f63182619d2bb18b1307e611827f183d30c6619827f18614b8e7cb8c02a5c33e5c601826d25c20b8419892e308ee3152971c26d21ee4b7661c828118894b5e96b92dca5c309b4630d2df2576142462ccf6118af316413d827518ad3166630827118b14b7e61a827f188931b6636827f18b14b4e14092d298c74b7c631827118b54b7e13c827f18ad4b76636827918c14b6e603827318094b663778498a5af0a0413a8c62a5ab09f41408c04a5a7303413d8c5aa5a306bc0ea4f618e223d82967c1eb03ce0c0c09852c985ce03da94cc6f105d2091a7cbd2991f2e30dc455c71111553e5e7cb8c3904da09bc96452cba59609f413b8c56a59731641398c60a5333e5c1368c39188a09f49644f9784da073c9659299207e3e5c966c6e525394a660e181cf04da191432492cf259a1b9427d929921ad4b3e966826d0e6209b428692a0a59709b4036807100e64b2c966c26d258a4b269648c34a597191432582850b054b2602391faa58f1b943ad510f8dca443a612cc2518854b1661b82731889309661285b7187947ee17091faa25f1bd489752c38dd60a7c3964835906a20ea526ca3b01a2293294bc6f3252d4b0677b8f9ca57f131c25452bd809603da95dc2a921ed4ae60a8804301514ade0f481eb044e01fc01452b59e4a15fa959c64b0c8a07ac0f38131061615e2958c28101214a9618180771e4a4a92957c27101194ab61d68262a00f0bd43819006a55719d410752a9986e09e462252a78da609e439252a58c9619148728578a5473b9c23350e580fe4392896c4e50db209fc896527790aa220a888c4cd22213d86372872c983317448b24a63a4ee30f2520c4850af128865318a2101a2290260bc1e903d6305c7b08c18a543192c322929f850a15e294ec7110e55) (ReplayFast.packedGroup 6 0xcf41dd536f8862062407781fca6db3fc4108536b8c7218f42c153698a3e160a9b3c79323114d9625793638cfa15e2988d31119914d6e23b8dc326b62e7a96ed2dd18054d8638d807704cd4d7e03680a9001e04c29aec5b30c994d6e1278be0a6b319cc228903f03263b8a9abd35704f609d46cd5357994609bc6505355a6aa09dc13a8caea6ab36e41408ca2a6a7113c8d453518d6e1caa9a7c33d2697069c9a58c7ea6731a047c193391dd94d3613e8d9aa6970efc38d826700ee08429a4c3b9183934f603b807b1a794d1e3c98e26a68b1da4710532580e2413a990c07b213d4c6684685fea62332fc1398cfaa6170cfc0b0837a847b48bc11e52a790fa11aa638c133066108f611e8c71088a11a4992887e98e3108420f8a9697b33fc4776423d886a08f41e383e30fc231d4638423d847a05b49a38bd90cb22b3a5ecc44508d221fc40f81f3159d08f65ec823d0fc24a9a11ec43517b20cf41bd823d26214bb616f933697b32f6418992ed25e71f846ea4c71a6422b3a5ecd3110fc2111421a823d06f631d45ec8333263231c25eccb89156a2f642108c6f25e63c3c7d34c7187a211142358c7110fa21fc770881f268a4c2a98cc435047a0dec2098333017e4a3498c875926922ad40648bd8a6930f442358c7110fe207c9a48aa508424bc29a4c46b10fa11149a2d345268f1084567534590ce3b84438879305e30bc43ec530b888a2a943c98421261607d29a1c30f0af14d0633e88f8a67f192c3a1533d903a3f4a946c431251a0dea99dc3e325a14ce60cf8ff0a66f147c2ae92992251475e3b380292102475a99ac46b08d20f4420f8b64a4ef1624043485fa4ee217a999c623266312bc289532fa5d63f4a996d2eb18dd4cae11f837aa65305b4993c65903e54c9640f9323a63e2b3a990c42117c22ffc21f909318dd4c662189318a63f3f4c5bd531d9fa62d9298dc2b105ed4bce1e892eb25e54c6617587c307014c5e20782ea9daf196476b5315830e0dea989c42118dd4c46099832ea61f01b403a81d2a61b071c7c1530b8c521f6a984c2bd08314c1e0d684b50c054c162be906906214c0e83a8ee39dc608328b4d07522d20832980c3db08d54bfe11592e0a5fb06a493152fb8576106296ac67525a942e60d290b8a5f301b405452e5a5ca2e7a3fac7f510593fc60958ff0a33b219c42b824f079e46721cdc1db03aa01bc05442f188020bc41cd52f7889a083a840c12d210104a631181d8824704a409152f59a8a48246d852ed87b64bb28ced19d08020bda979cab518de2f62978caa518de2e62977c07b04cd06060c0818900514bb61e88b30a5d73c3c23452e9834e498a773cee708d14b9e773820ea5cb042458a4123824600a2971c17f005128661be837f134f014412349a39346269c3674a15942a286436752e1867e00a26a6cd431a8209cc6a641119e32044420c52df8666104c1cd824d06214b6e0268fb6a5af080c100804b0f494aa66a08d4d04fe09cc64892a91a854b56084820ea5a71adc35987a2a59f4a341c152cd91ce20da964c4191e320aec3674a41890e29025a1cb4318de2a2a95fcfa120ad438e218836521c54ade3328e010a9a080a95acef704714aa60388262a54f315478252a586ca1062950c87f253f207c63752998b264292723c04d1c8d4a3e0c9867304194a3620982eaa50b0bac15b832ea50310cc100527d8cfa15fa085c0670215330e2268cc28fc713043f1471f89821c7a878c28921e10e8626283a098bf143462f489b8e12226a803c063200d48b637f92a68c5b18b4916527b80ba49f293ac4d12501477601b9274a1fb19448ee50f38e3a43f27d6c4cb1f590a3614690f29093135c4244fd78de63f5a640c66b1901316e3708c5aa4f3017c95f51a3805e49e28acc4392345452601691588abf139c2af512580764522889c6e92225433602e9124a03700dc86641e3809e406a0afc1e302bd0cee111833a8fd7088c3f542b584420ad286ec42721b941d633a9074a07f112c81f50398cf240e263ec65d18f931960398c6498871bd46215117807e445a8aec06b22b945b621b916ca1db0a6c876513180fa44c2932c457205522260f28888a4c71a0410c42e98de20ba2633c36b18cd318e3798c62a48f121495b4e4d80aa39328fbc42f23ed487e333921ea16f141c85b48f980fe23e28d8c1e508761f543aa87510c9a16bc367516188a23b947709160a2fb115c92951618cea41d4106878d031a18021aec35d059d437632d9262a153196c2338f0f24c5426e101926101f541d622887daa08b096c7f6503f8ce245f281cc51f0b2a15fa812c41f08c53f5e24c8665248d3f4e32c923e9f3f19d47728ee1041a0e4c3ed4c6f8cb631ba10cc45d025e08622f8c7190be212f27cdc66d0d113e3e21b91b09ef319ac32a86889ec306e48544f3f879e11aa783c11f02ad32263408c87823e3bb2642c68919073dd43ed4c818c163c1a63fc1a708b60eea63ec51f0b2a156a63dcab901922f8a63cc6eb05d531b6636857e98ef19941014c758eb23e02639c7f9041d31be06481f498db3f9c03c857898d7194c3454c69887e0acc231840307120bda2a7c047053a47ea174c04d05d2092a2a3c51f0c9a151c2bf43fb8a86153c32643a180661bf404787fb1f42183c255439f87420fec1cf41f9809607e4822903898cf)) (q (ReplayFast.packedGroup 6 0xf84198410182664834169843506d60cf422c8b0102020c64822823f047a06ac0d089eb13ce23940148c1526110406099920d05a610d41b5833d08b22c045988d99277a040433193d70f860bf40f581e90c9630542ae9391090639349bd837b044e097c90042fda41a0dac19e866327ae1e240998e4e82030dac099920d05a610d419e845916022cc4230838705da0d2c56493bf182a10647a882ff05fa4dc46878d1f1a064f140318703191a096413a8100966348346384b01941603dc98a81eb27b5282e026804b06f50dae1698f4506d527a63c98bdc91cb2db40638abe8b0316043a5486b91ca21f21b5d22f06d608f45848abf20f22f3a1b5d23b07da0dac917920d10d62d9455a8b01263a031c4f4486ba41a0fb491d843505a60c647cf866327ae0d0420a822b0faa1d5422a836b245e2cc4688939108924d643c98a0b20ea46243b28909020621ac96f4b31a7924cf41e98b30a4770b4c22a920b086a0c641f6836b02661e243e287c31f3e4c8c99b8e4f030e10541bd4e4fa6464a6428f90a5001a061c91d8e4f03b607442f186269f3f48341f6922f1f3e4efa1b5c36b047a2c2411e8bcf245e2afc83cc4490cea1e4c9068b6d198e1f6a1b5d22f086a0b4c906813307da0c641b581eb082a4af21b5c2d308aa0fb421a8319026648bc90680fd0cc64f6c19f930506d600340c3804303b6074483c81baa60b04cc90682d3086a48bc22a83ed06324f6c1a08f1901fa198c99593050faa1d543b25305a41a04cc99582d30f121d921b5c133245e483407b80171fe60b4c21a845507da0c649ed834108263c6407e86630622413c359836b0faa1534982436b826648341698435245e11541f6831927b60cfc1a084131e320dac07b80171fe60c4482786b3016a03f498293810b2619f405486270376074a9edd30925790b4620f82d0a7b3160c25785a4a433486423553d7886a28643ea53d5886a005492e837f00a20df295ed2bd0d5d4f4e00b800d01f54f4693186810a3e160c32685f311b54cae011801501ed4c8e331851f253241947995315a65603dc0f58418847f08fc98a4f9f97c22c54991844b1f3e20729e7c67508a2083299ecb6507a62c72598cb3115b2112c7cf933ca79b11447cf53cb80864382955c45125554c167f980f7260a008c3b253c995160f4c55a53c188664f029e3c4af213d4f160de93c3a73a011c1bd53c1830a1abc8fe53bf826603f45648d109417282c33e8f0aa7034e041885369862241a49b453bd83ce3d4463f53bb84ee33229dcc2bd01be14829dbc43f08c54ed637586e707014ece25793198cfa4c629d8c71b0f454ebe77887dca75b0af48ff539d86f64e7412347658eca1d9c36753ab8eba480a9d4c1b7036200a21cbc44b0cea41d41cb820ca657104c15e80f700964caa5b9c79315690fae6578ca304e63282169d20d02660cb416983eb241a4ea2564cac9152e03245b953a982660caa42fc85f27412b260638ac8a74f207c91f53a5917a175a9d1c5b10c990626219818926552f663408f0b17b14e8620f846884173b9442b820b05ee063412683ba8d5f4e74357837aa73f374c8be87a0a2d319d42288ee51dc245a29cec37b0dea0dfa9cdc13306594e663c68606a72f3f4c96a42d3a45e0b4a997c16d22f13f4e417840294330df43788a18993f04248c4473d8e7a1062634cc9f027927a66908d11103a1eac472cee120e9219e12683bc8fef06e49b84761903e21fc3afc44508d10bc62238ee110ce0bc443845db809e3fca169c8e505a608f455f42d391ca48343af8761018e109c0ef834b047a3f4c40e82d3116e040c0848b090d023bf492a90cf179e2fbc0c687930b52183c33885da8ec3483411e8b6c8ebf2e4c5a983398842111499742d3889e0acc40e8823103e1fdc42b8871101e215443f82f905ee088c09e82d3059e1d843af805d04e21b74018823910663bd412b833918d227a446b53958a62445a9c5c4571dd93306872857c91cb23948be8b9f19822b3a98fc6811df933069068c01263e33049a948e591ca48342278b15159e4e2c40e931e91cb4e545528fd3103a3b847728aef0cea1144106818d20ea1e343c98b89067a23929cad20d16f54e4e3ca85a90c1e064c2ed4cc79fa633063fb890c8fcf1f9c0474cb9998232e413e8cc6a7232b940638a80a71f4dc408983bea71b113c9c5cee525a94d569aa8ca51b6209e46e653898fc245629c3cf4516294e162d28e00a7071f843e95381a0d2160a9bfc1a5219d4d6e3f08c74a637199c79682e70fa94836906823d17e54bd61398db0a55306ac8e8520d863e0c545a592f507be11bc23b931b26b64824131929d00f6084490682e125ca4aa2906d2f507be4d6c9048477235a3d0c906535ba5ea0f7c9ad52f5862a4bd29bec45708f148369b5920ca6931c5c3b452f5a5ea115c5a59349269e2f829a4d253070e1e843c983d31ba54c6e21887890eae1f3a97ad2f526fa11c45f0931b16294bee97d8768a6370cf4218813308a24dec1268b9f02124b549a4882d0832216498d537da5ea10c46cc8be0a5eb2c541c38b4b173e042412783d325e94dee33a8451067a0ef49b893038f1a063498153518e1a4d443cf53798c86037405e53779fe2433a9bac79123113b8e22886751dc6480a1c8cdc3072237525eec79117b94dce2628cdea6e3) (ReplayFast.packedGroup 6 0x5f47f09256874f19648ba43a58cca060c858435983423e7a158cef1207d06e60c98b00833306b403681d8800f04045e3835922b206e45728359020204cc5c4832f056e31d421c81991baa0fcc6ea82ed18aa0e1c22c8419074a0e9c1d18d911c4e370c033870704b2210440d8783083a0ac43c880068f072afc5848beb084a1dfc3c1419987b206625c4cae5026606e47a2832e95cb2e245728ace97130d6463a8bff084a31bc40e8ee5062a2e7c22792d5162a1a0422b8efd17122f825b2c4571b412d760be91789687113c96a4ae5a2b20d6239ecb4b045e2dea1acc101178e06e4099873d06622dec08081b9085a0d64572822f1b5d2b960dc8b4a90a7484c23c473d837204cc19881b916f60664080822f085e36bc1acd16f23de1f3a17fc0bf1e5906e6136873d037206648ac810108c22f741e382ff04b60d645a181a71dfa496c2038345078218e43ce92590fa10d66230810117ba214c5ae841f06b1214e080846117ba1074158933c85ff11849cd41b9837245640cc41b98e7a1184235887d1dc23b94222810102660cb40dc82ff15f619d4955920320ea0834081875d0f1a1e4c0c6920117510bfe235887f10c206648ec8745243e1dec20e8853083a06648ec874508d621fc90f877b04b60ac45728f2d22f202fc0b691d283731cf42308133065a11140cc91d908d621f4770921f0876199c0f2810116ca46a49318bc303720bfa5b2c73d033247643a2846b10fe218490f877b083a2d9442942ff88ba1bb4931812f0366450481d84190eb60bfc9e84b658e7a11841f492f290a73cb48bc80bf02da0d7c429833516c942c607881fe9fc3498409146338dc23e72178cee105e218cc8bd4fd39fe24dfc0144d698566108c3f9473d8e7a35a45f94f0d820615f2774d159065935a60cc831f063235a421d88589c9f19f49ec927c9ad304045e38be1066a04045bd8b9f25ca2f1c58a84230566113c95581e11fa51cf60cc8bf323b2487c21d81e508ae4df4796917907ca319c18c831f0e79219e22c825b08a219d482293030779216622983e508f10bde415882d0fe62164199886705ed222634081e51e321994444851f1e1a2f6263ac43918e92dce21c84189687096c1f48c7e96731bcc3c54b29884a0dac2ae4ad981c20baa545c021003604c23bcc7790b620d220f7c3c9276d06665b981991ad22ce47a28ad908a207bc21c810116522a2c212846910fe207c9ad8b429ad30c540f74bfba76e3b6c8da4bdd97ba4af45d94bdd87ae0f345e74bbf8c7242c25c9c445275d2e269a392530f412dce0cc831303dd06665a58199159d2a5e20e8c70833307bc21c810103322e04212831f172631c443f881f26b64bc20ccc1ef089e066418f8a9696db10842344a97a5aa20ac40f843902021f8463a8bff17e62f1c20e8c6e833306640808afb084a2a5c584930518e1067697a882a83332db40cc8101033a2f1c91d841d16e62a945c483c9260a4eda5b9c41d08d221f443f8ee1103e157455a8b7307ae18cc178c33505e106760808abf17262ecc5e781df084a0cd41e682f1103a15720cccb6d0fc22efa003c19d000e06625dfcb6d03de040421c8c75177e2a945c08b93173210949508c70977f2db40f78acf089e10e463a810117ba2ecc5df8bef88424cb25eec44f087231d42128bdd08d221f443f8ee1103e31bc9a9925b17f52f76212843918ea2fac637881d1dc24d4c92d8bee96db2a5c5a54b1d8f22389a54bc31f03dd1e0e40e8c6e86d705dc1b5434f808603e2178c79305e107be0f78a97163a0d3c3c18f4515ca2db4222810116ba10945ee8fe1198f4c142334bdd84b62f72638c44520f12f761588b6c950321f4469cee123510d66080835883df1e0c3f081ee8eff3b9477092ab2406040c9bd41ef8f0631c43c1834f03de2afc7a28a8102022ab43bf8ab50792393c43e8ee10cea2dca3bfc101155a108c12d82b08deb134438488d283df07bc3c1877f0dea111499a887d10fe3b8440f923f0c5247343c9931c8deb2c245e78793198e41d20f7c77f069e096c2138783020207bc5d9835995f60ac622286751dd211a4081887d1dca3b841069075240606343c6875d1e3d07be3c181330efe0d3c22c825b018e040469283e925e64cf40f7835906aa389437a8dae83df1144692842703be07bc6b4881d17ba012c77082b11fe6480c9bdc75d06214cf61eb8b08a62b040c8c45309920e46a237ac6f5009a092a3c1c34f06322d2a3bfcf45069f2dec5678101178e0d3c5cf46b18efe1e0c358520d82ee1e141af434f85664834227834f10564b5458a530590fe4bd640f855c96e72dcc8e652df8b5216fa95ec3d117510d3e063834ea41b48349cd52998d0210147764bdd88462f72906d20d16f54a3e3b792590f3d48365678b4b263e483491dc44f08962e22906d23b07e2483291dc101178d48369068b890f260f349cf520d818e45f4159834f120e46a4600434f884e077c40f88510fe607bc1a782cea403096c78f507987ae119a7f0cb6507922db27cfc3432089393e21f902497bb2074411887110aa2cc6200834d059d2c0622587971fc240fa564c44308d127ae375824891cb3b94955455d884a19640bb81f288931124947436b9e620d7a17ec04d21950b4e010801301f104069178100847b4bd46e6410186d64834099810107be)))) (q (q (q (ReplayFast.packedGroup 6 0x520e24284831bce13046f954818d821ae4394537389be4dca8dfc33d086246fa9bfc3e326fd51fe11082230fe551bea378c4128ee3802a3ec6791e1551ee2cd851328ea14428b8c0c922e151aea3d946b09061a5434d8c3d1e1551ee2418dd8a8f31b04365879ca8ef1a643498f0a9bbf14dc6ef5475814a1caaa39c60b142151c630c8688a8df1a7462a946d8d221a5c785546b8906379a84cd09915c951a62868730a14f0ea485354678d661af43ad5465826a0222a31c05902721394046527f80b649faa30c6d90e4949fe018927ea87f012480a46db8db650fa6c2d4611c0637d42658dea9acb1c8c56d45cf8b9e36142e98df08b9f17442e78d8e9abf518c6af85b51ac9518e2dc85b71bc55186a308df7099e37a2a30c4e1099237b2446c4c1111a4e52a2fc5070dd22302a2ec5850af9516e5a5872317f1508e32f9422a8b3140c894544d89ea5132a2bc065026e1c7aa2ac30b0af5514e0329084a87f00e4a1f54518dfa49e2a27c05f2105446e028911aa08709d4821472d8e161cb212cc84504b151360aa8e56a4d741a493588f8a897016ca1d544980663942a23d06b011d043e02e8135021d2e8e5d18bc9079a2eb2a22c04d05be510e0a387a4a51301549445441805a04ec046543f8a721242a1ec4bf225150ee26f9134970f1e445c349d78f22275aa11c42f28450a2e0388047051602a2a1cc6970bc950de21681fc8003130429886db09520004248474d8e6e0b343a64c318dfe30c2a1ac3eb04fe09e46cd54338c3219447cd5431888619bc7c453b787a24eda1b8c67b08ae3e0a17ec37105f9226e137889aa85f105420883baa5b70a7c96d52af80624aba96dc2df25b541ee286907a9f9b1c247e64d6d86b635b2a16cd9d1b6209c4652542ba5d63b4a8cdd19b23991cf639e8bc68e9f1cdc3a754298cde1a2c7ba9074a84f509c534858714d5509e2c6858b17e93e7e7cf9210990719b46415425885e1f3aa11c7df0fa150862cc8f8ca83f11448d45079883a41e2a0ec66b0c261a22a0dc42503e5506603b926c999b33342be5417889e321298dc43926354e4e33993928743017c1d05275806249d21acc3e906b14f2e0a793ca98b700ec62d52958dce4a529d6c127275950560188da2873b00ec1ce481384f2204a8d8c66723614a6e23d929aa3f3197c8fc435d88460d72920c6752481471633891c486c3112c1b051d38846474a722c0691c89122e260848aa40b01f4902519f888a467aa09c44b1709424e2109092a82319447bbc66d1eee1a22a07ccd709ae33caa06c37d22420deaa05c57f0a4a03faa04c42703e9501e81f8afea80b185c30589f4a807005c00680fea177089c85d4ad1a6a62b42a00cedf16c1424e84981f4a54f4a9c955501182fe40428a0c109228123de22188f6a7ff19f42c152f782124bda9fec45f08314fee33e85fe9fd319047f453f980fa12f29fbc017001a03da9facb6126b22daa9f9c04f09394fc69e98202999b49f425e4ccb9996131466653ef9cda131c73a52cfa59e126a9ded3af27794fb6336844508423e229deccd7277a33ca9f5c6b309794fa67a28326a7cf10d43ea519ba3362432641cc830d154f96206840506f94f8e20f8f88a7c314e468b53df8cce1f529c0c07727012b7e76f8ade944f3b7c51353dd89be3a7251ecedf14794f6e89482df0ab14f6624486cb0d821e7c30353d1884207d29d7d3af1d4e131c75d53c9903e21fc9e2c44508cd4efe9d78cd7277b131467053af89a6137c74a539f9e7629ea808c5b120214e4620f875ea7034824089910ca6ff06bc9b84f5b9eb612647be86f307014dee33392d6a6bb1b9c375837ca6b719b434553478ca23b7a967c055259d4cf63c98ab2a153109c8544a1f9dbe287a99ac43524ba1f52642c66d1909262e4c5894f26b225fa1a0c6630aa90cfe19f834126b9060621992ff06fe0df41128180a65b1144938531d933a031c49d4a0b941603fa073c0e70051404619f9010a60710847fc52f58f6a372211ec23d1b394bce007800d02614b2621892c8a5e3380c6db82771b954b967598ec109a633a2971c04525c54a966a28dc9026e3442921c4411e1d340e68192431a2e04d46555243826e04e46464e5780e6011c0544d039a92340c09d8c909c5b19bc921820c9c53110c9734cbd86da4a9265dcb6114a63cec5584cb9997a38a465d827304fe32e2714ccbd050209dc65c4cbb997609e47144cbd997a38b4137827b197138b672b8271199d32f671a8e2d04ea32f2970c18702fe3fc2967c431009e014c96752d59a32346c3d68d22a57b37dc6e487b51bf94a9e77292a6a54312f435f85b2a48b05fc0c39080a47f0cfc0bf816a95270324549523b8892294a909cf1925c210628dac5ed0c4d466e44f868aa2f703ac63b5175a546083a8a0c44d24e142c638188eca07719bc22192449fd3191c2c14fe1823e49527cfc019001a062a787d0dd1e1e4e82778c4451de246a26d0c6cb0d721e2a6c8c45b19110f2e228867507960c748cd8b9e9ad33eac3858fe896531e145944c878d02115c6434c1f866a35a25f5c1ab04be0f025eecffb22d607f25d4c033183d0c3618683b695cb2a2c57286ce971303bc0c181fc9613432c12486f10f9d007e00f801902612c061378da295cb308c0118130908315d42b78510874f10941d34783a2f2) (ReplayFast.packedGroup 6 0x25ac48b94b7253e22a450a8005090a120c6558dd91bd237ec6fb80331812222c95f924a92ef02fc4548a1523be24e432a842703ea207c46688a91f36285249fc005090a1aa2397d4812909179e24384830aae1cbc2ac40a58bce0294a4289fc8bcf5204052c6b9090a00542418977133e14540528da3053a091a052c6c70d721d6c4bb8a07090a120c4cf851512ee179c05289ad002a008c166893f1a6502962f389ad059a120c242899f0a22182428a86c70d721d6c4bb88a9142a00540118477014a24fe0a780fa814b3cb4696893f04fa247c05289908bcf120c36386b90eb625dc4cf8ec3090a311c2888d1d1d8e1f1478584771cf21ebc2f38e189a3b1ed423b8e78933f267c24184850a261ae436082ab0e55281e00a84830046476476480ff1d4a347469b499f940e182400a802301f61b1c35c875b12ee22a450a84831e5a247c49f8555133d24fe7a5893f0cda3cea7a5c4830aa9281e36086b9122525de24280050d5225dc7a58a0692ef1214002857d0206121c2bc8681265618244548a1529624cb44bb4a079152281c50a532b915228545038005090a15f4241814b0a254a7e0e582009a3b0b344cf48a9800a12142438a4111521a4c34e8578915300145208485090e22a468e523788de11cc18e94ba91531a5c4544f77899613946694d1d8cf2525a4ebc65f1ffd249629985311a39244e192872a912f110c9d0472f8d8e1ae42bbc6630eb515ae22084688aab37649f08df8800b1b1c360856b090e12142aa80050af619e450a8769124a25dc228872f0c121d74a084005800a15ac36086c70ed215dc090949d12d5155636086c70ed215ac002830b090a121c24190ab0eb21552405c6510d111e9e2bd8103255512a63c989d6800b1b0400284bf0d721ca42544705a46e3aaa254c0050ad65212002c6c70d821e9c33c8a150aee19f431c876905da1cbc304875d090a1b2c48981331e9652c47bb8d531f3637cc46580651dc21e7471387050952225c405920300093dde36386c10f4e19e44898769063a1f827a5c6c70d7210ec8d0875b295e1f52489c6c10d8e1da43d386390cf228542b58023140e244c21d909b1c02260e18a87e08f4f1b0436387690ad6121424394548ad71b0436387690e5e1ae4242801d002a120c2b58f4b0d3a166434b85951e16102c39487d30f4e024c18989829e971b0436387690ad61cbc2c28f4a9307298c4c14f4b942a182434688cb1e8a1214243924112ed361624284832979249624284870d0204bc2bd472f8eba1b1c36087690e5e3d145208a15293a19f44bb84510ca23dda397c6c70d821da47a28a41142a1cbc3ae8487090624946c289651272114490186550cc63d2c4838585296e207c2ab949f017e50244cd4d858d821ae424284830b26144c2889475090e120c4b58759068125ae24384832656198c2ab492594822854a398d851227281c36386c10ed23d143ae94b10cda3d2c34583f508a223344898925253e25aa503c91f0b16281aa39c72f13f93ddea398f76a97b52f428954bf81923492a41d483123d52f636086b9090a120c28880a70e555216a428485090637646f484c51bed52ee363802308320c8c16054b98caa1084a1854b7923e16344fe54b589a633527c2cf8508cd20a6313872e8d0f20a434354b383ca199478554b18caa194c49f54af9e023682a56c45b034e4432a54d17b234252a29ecc4850cfe06a492d93d8a7df19649e4c7851e11333e9e481f2904f157441385c09997332c9f78ccea957207c99354a98eb64762638c44518e1526e214949a9cd310d41bf4ccb9996134c26f8e68a94f131c6574c71883a2a0463854a58fc2001aa51c335079a06e250ac6cb0d721b043638a14a9430d040a98f32a93f121c241875901da3ccaa4ec1e50cce3c2a752cea50a7234daa4dc33d07be0dfaa4cc33d07be114c1dd549798aa3c2aa4ac383039a0df2a49c4451909524665b82711b85523e7048dcb06ae3692a46d3572859522e2c5868aa9132334342547d9eea1a12520d47d0d821ae45208728a90f19742ca8f8c9483521c33c8485003a121c01185990af62904a44830b02615226363859914821b047a28768a90f51f436086b9090a120c394872b0b46029428949dd849e2772a3ec72f28d6521c4f08445090a121ca3e81e70c8a07944b28939084211a4920887ca8fb197ca3e5487890a120c2cc8510a8d71f7ca35548392ee04244de54798b9e36229dfc6770bfd451622b91448e5f186c39793bf055651e4701547b8c720802a3cd479098a120c6ed5479890a37aa397c4851bd612fc36086b90e5e120c70184c51bb54efe2418485277e521c9d7d3af09a2139c26e8e96a8df130c2678cd8a77f1ae436084bf28de120c24293bf0e5233caa37c6b90d8212fc2429479098651baa3cc483090a12fc36086b919a6335c267872919b138de24284891c6d51de26d8ce2a8df136c3948ce2a8d7197c8c74d858d721b04242848328f5290633c8a40930f19e43264695890a120ca358695130e30fc260946e8d2b51dc24384890d2a361434986990c99361624294871b091a5624384890d2a1a6c3265477a8d612146f99483098651bc706546ba8d612142418de71bae30f426494771bb5179e2f394789def3bdc88a5487897e5202a42c485090652146eb84cb1bb9521626084d71bd9)) (q (ReplayFast.packedGroup 6 0x519c8fd86ed24c91cbe91b8b03085a11e433a845517160c9418f8a5916ce330c5d5872f017e032c79b8bda8e5f108c159938d1baa1cbc4278b30998748dc5818a5902122d9c9398be11986356c5ed5273885a198492292d71aa54996132872b1971491633c85950d4948de4ed9237248a2f8291bc42d0cc23e2c91b8200a4bb19ac4055245a2fa2f7c922860b249f19ac466880aa48b22bc8be8bdf0c1619448be8bdf0b5248bc8bc8bab02da17063c285c0836716c40d98600a46f0dc480d9264a42719bc97b51ff81ea2f6a8edc0f516ce194420f89db0c323fe45819179074a3cb40be80df1d91222622b8888a3af12bc9fd4127856e037409391fea39f162c33986530d16471e46591b19dc2507a667c421199d46162309388a29f3d145c550bd96864612413c65902ee209a85dc4d912c942e6018827100ba4b0412b509985560a12840d2b30b9940ce04f8099005140ae01984d900ba49ca80dc0b100960012048c4dd01213fc632f867b087608047c5926120563e0c05880049fb31c4c3e9873b15c93f4e39d87150d9d3f166ff8d51027232d27ddc15d07161fac40c819a9f6b19d42288ee51dc24aac3ee81030eba40e23c0c6df08f630a411c87810e913e3e38b8305214e09923d2c6d70df614e4797414982921e927bfc04f181a1284777c6f30fa900160028eee830300140c04f69800a4b227b3c00526693d4e00292fe9e9f00149704f4b800a491278dc00524253c3600292e29e1700149d44ec9800a3f4a763c00521713b0e00293768f0700143c14765800a1d92752c00526d939e600293389ca700148404e3d800a3fc271bc00523ad048e0028122822300140884da1800a3f126c2c0051f1d34de00291b09a67001492e4d1d800a453a06cc00501b1318600291c6986300147a94ba9800a3f62572c0051efd1b3e00286ce805300140144a4189b24e5250ac6ff00ba09ec0188a1504ae023c36c8e3d0ff9285602e827b00624012508c2e72885281e26f8f4e93fb0174409895c93eb04e47da49e580a23c6a4f0c2871ca5277614e944c8fc71c2403587e328c1273e0348fac8227044c1df8262937b00c402d808e87430a041d0496f8dfe23b24b2d01b1f7651024aec05d255d21a6139805d006221a495788a3129b0bb40998f6691530c0c956482985ea018c61846958f0a08e2254c70d0f391226359879c890f110c2108655090b4bac0fa40e7882610241bd40db800a036c07340a5800a038c8194027981a2ce43ea40059152285430c8027000a22a450a8485090e19f4a1992411195009e0028695088a22a450a848509121944642878d014a06bc4a6401587c6428a002c015115212a4002882912c900164ae91890206009c00288a90c262852002c8a9142a1a5433691cd121a227c002848528ba1a324aec791004f22a400a882913e900560138014814b12a43c9895c802b22a450a8619115225bc00a80a492df22a450a866d12de161434588cb1dc2188c5088695115228544d6c66d239d25be34a8445115228542548d850c12188c64289ad20761e444b749ad800a121478649918baa37aa4b5c88712c310849db493988b6069c1f1910c8953079c0028485090e1a042bc84a9142a51b452044a9800a121c24286810af2161477e93d90ca219b434a868b11963b8425491cc91431e448cf48239162228234ac015127225842288695142a194400a8005090a18649388e2d190a040c0c6878d0f22208a49cc01527b2279434a8a150ca2182c7cd88cb1dc224e234ac0151482189434a89e0927340fc98f89ce9047427c4f246cb90fa49a2363c7e118e91b0621093c48d7309ec5d440a58fc2383200ac0a5064600521a4d30d26f9009e45486511429008e229896a803b0f7c7b44015814a0c5401180270d82007413386c70d721cac3c689910d9612a400a8477069100564c886c10d720074133872b0f1a00549aa80a90c4638da365c45307ce0f041de90bd26aa071420a89390e651b1e3c6917d104612a2013c31f0149008e36380a5062a0294013801d002a008c18f90ba8d8f26b436386c10d9645f43ce46c7814a0c544d686c10d8e1b2c35c8ae5000a121424393ff0f3926b60528315135a26f24dbcdc11c3e0bd46a849ad814a0c7c4c889ad104627746e049ad814a0c5436386c10d721b2c57294831aa1267e30c8ede933719b4a454977a8fa47224b5c3df2219253633e8606927f054c79649398d721b2c2299088923f4c44138827f1ccd245ea488dae92274e9c466482387ce069c1e045e79a3e36a41668e16814b02942f343498d821b1c36586b915ca520c6a940a5885a0d24052801500463cb4333922f01f615346d087d48bcf0d2405285851152285432885e7123d1cbe0f08451272d179e4a6866d0d16233440f924f1359120e3378f3a86930c9400e8027002a008c18e90bb014a055435c82470d821cac4c880270d9632e463083e707da0d2491b40a58bce02940518483090a1b0435c89130a2902962f380a5000a1b1c36086b9090a1b2c241896b0cca10b41008d85039614543958319213215f22f3c0a50bce1cbc4cd8917104625aca5988a9142a52dc6fa867d2809208e05f88a9142a121c24191df1272195421381f510460d0442a874523b60c744db49178e5e266c05285e7017e149c4548a150c1224fc217948112ee) (ReplayFast.packedGroup 6 0x34346878d11191a1b841ab8031047220cc41c8ef5100240c48218d151a4641f4495c4bf24f5080e0998013004203dc0f2843b040624aa4bed16d12fa032c09986bb002608a43668021134203dc60a908893430794114822b087610624bec133002600840658d2101ee080c626843b1257295478c48c392aa04244d742ff87d2094e06582290456230c1298c1505fe2604229842f08310bfe06582ff04a6344460a88c302661b0c35d86cd045611841938459022210d41eb897c91870bfc0658133002600841f280f703ca36ec19843e5844e08946868d0f04de344217fc0cb0266094c60a8ecb0661094e0998013004203dc21d81330026008407b820303ca1b0c35d86cd04560c9c22c8110840707946dd40cb8266230c12980cb1342080c73f9099085a0c9a101c9a1026630e41038a8b04a6031c06582ff017e0f946a28135021232944dc820312550f964d083e5273530e612980c7019602fc63b8c389a8f04d465b4c77880a116c4908c7712cd30e612980c7017e351c0f38e8b2736268612980c705fe230c05f84591e8a30e418c89a11a8f3cb449049a188b2089c1148f2d126611444d04c39819602fc11382291cfe26244a78f3708a226044d0d0250efe21f2365ce2908d5094e17f88c312f2094c1f083e5132a266420e8c3913423d144a886cb044e08a43bf49a185fe230c4bc825307ca26641f08995083a264c220846310fa3b946a3925b18e226826a3c9931686254261cc45b08b225444c98109254d094e17f813304a6264c61c845b12a22a2c0848d449873094c17f8c3902663c6419684751ba9094e11282ff1b3a00dc1138db11872230c4bc86c30d761b34115838705da11648228111077a094c41e8f59046e3e746e786e10f963742129d03104a609446e386ff1a8e41f46e684fb19493a2e2178f18993f118419642ff878e04cc113822b05fe3a2c1de42ff85fe0f1c36186cd0f3a1e34113822b18fe25440d78fed193e264a8b6c1331d15426605f8e7f18ee2622745c45314ab116419642ff85fe031c4a44203844e08ac3328a55040606f449dc4050775230e05f893b1e5a230a6ddc453085a3c6249dc26d12763a2c6dd4ecb88a611cc78c4e8b82660f9c1984dbb817e3cb4745493b844e08ac63f845b03ce09b40998f1908e64fa2461c93b125203244ce826d0266004c00d8225044e4d5c05480bf1d9609b40998013003608941139357015202fc137827d118636e249dc0cb018e24ec13681330026006c112822726ae02a405f8dbb1d97366c13b8da7118738ac6c0850d118615626ddc26d0026006c112822726ae02a405f826f04fa0b346dc8dbb1c56360428688c3a132230a745c26d017e04cc113801300360894010823d285a38ac6c080a91b8a14349528dc9026214cc18588c3263939fe4bc80c7124d1ea67658e7f0f523a2a765c7ab0f623b2a8a7c07500fa42aa85ec10114cd3b9e0808a36998751bc6694c6b802e003407c4c2d8cfa12bc6164b8ba54608324a6c33d23a11cbe00b800d0e5d217e19e83e306fd20b632d80c921251f766e98dcb0f5a373231ac53d0c6a16fa2c9c4431dce4bda09fc44308423b72071c0e31e5903ae2cb90a481d3047c86740e381c62c0c8a78cc317c203ac5ed86530b262f4422080e3160604fc52c80e916ce107c33693a11f123e1c43e85850b0e3b845ea87dd23b6047c3ae857c827f03ac5ed8cc317c2162c329859317a211048c2866d27c62d9a075c2ed0b2603ac07a832c81c702fc6618be10b2619bc5c580e314b2042497b882d101e04fc4a6858b23fe2d9a071c59317a2330c5f080e916ce03ac5ed8b8b0cce194c20f843b01c6110c05f94311ff2217c2c285870c121d145ea87d523b63f7c0a785129717199c5c590bd18d629645b38cc317c203ac5ed86530cde45b42c2858717aa04848d286890c12476c77191cea3b7330c5f084af239f182c5ef51a58b262f4422188d5110e4e828b6ccc317c203ac5ed86530b262f4420f943098d7164c5e88b67083e330c5f0866f088611a4442889f22da2f6c2c58c6aa2db330c5f0859323b62f4285eccc317c203d45ed865322da29642c5859317a250c420e8f011755330e2c98bd124462eac20e89db07ae330c581917924c205f47788bdf03523b0a661c59317a20f5c20e8cc30cc249a443f88af2842521c8bc8bd517b605b43c2861b091a195c2e34ee3a63215f40c6875d1dc5330e2c98bd1244618845d58c7117bd2c2630d848d1bb5214e3c291c48e5f19ec76381190425164e3978853246e2c0c228859314b2477c5ed86570cea10b44ed86190cce45e4796922f1efe46840b6817d17562d9c0528785012a47145ef81ad1612478c4668861115e0d8c2e38b33091a46943118bd4961316142c3933317a9164e397859310a71f7c5f04593a46e2c0c33a8593109f18644054593a46e2c0c33a8451085a232c4678ee51dc2203c97b92ab041a42f483a92031716040c0c68b670f1a1d7418c8b33109e2f6c6ad851f0b262eac5ee8585027208bc93e81971941213e06591cf24ee2f7c9e38bd48b272ccc5b3842d1ab63cdc5d58bdd017e08bc0438da30b262f52397c72f085a0fb41f88bab16661e14712925923b245e49308b090dda07246d7872b196e09fc70a472fa2b23cb4216872f10a6477c599847908aa038c0a791d9243e))) (q (q (ReplayFast.packedGroup 6 0x32c4a283eb134210f421d825302664e8443e8ee51282080c7748307061228344b9844913b525161f589a104a603e4099845d247a3ba21f5c9451e8a0fac4a449598452089471443eb93120fac4ac848712e525664c483eb0452089405f80c9018e262c4ac896693171084221866f297211a409b92e69313094c4f6495992a210e47144945928a25241f582531b9e27b44aac65527d925160998253128231d4196494181f2094c3f043eb81f2094c08089c3128a279c1eb846b10fe207c080855d1385094e1f589a108aa094a101cf2d02661b2435d820322b24adc3ad43eb84a60c5418c81330026008407b842f08aa3c6436186bb044e089461a8c151cfe1cac962425387d625cc1f58253137604cc545810908e2354a129c3eb02662a2c2178f1904a6307249acc37183a0bd4625492f884250aa101d1d9040524b62c587f484a7094c4b94707888a2fba1ccc42518dd03e6497846101f22684099892d0732117498d832c873324bc07c892d07322684230845f2636032a1ccc0f91342116449780f9244626cc1cc89bf12aa19d43c98ef323990e6649780f924461b3421d892d0cbe1f543a291791e5a02fc01389a1087a1e1420e922313661b34361879f02da089c1128dd11bc6388c6d58dbf08ce07240df86e30e0e21fc6598d8d0732474c85c492f925e1f7c4f6492f81f2487c496c6bb0d9a488c3c54921886a1e2a21fc3db21510e467e0864c830311140c040f987221f7c07c865f0452089421f8921019610e41758759140627b42228bef1291248636186cd0f3e24bc4968921126a521c50149358d76004c31290651062280a490c6c30d76004c00d892101921a7431290650e5212f449a492d926624b46388940926b089c1128d0f1a1a344c68d8d151a2e09cc26b87e29243149c36186bb00265084394849d124231dc0648988925f1b34361879f0d76004c3109421290e1ca424e8a03124224d44ac80c90f2624ba4accd191a26136c68d493593be24d44ac8bee9243348c6f28e131c16032426d8934887f0e443ef80f90cbe1b0c35d86cd086a262c4ff879f087e3d144908621232650843948a030d76004c7af86cd0d861e7c4e9892f126a1e4c2468de493a7032496a49899a321eb468d4921803600940dd892113a626224ffc4350456089463e94870f8652524e9c227002608a400d80210192343c60a8d231a163c6c1cc843d17de2732490c92f12824d64490498993a6259c9ac89fe887f03e41c887df1312521c4a489ed087e3a2a4c5c435045208ac11280cb07c637341754989886a1f7c099822904560894a4a87c305d60cb23d1c621232606a492a85690c050e4632f86790d46188492286c301f21b344c481c5039e30e43d18227072224bca5f89d293131b0c33c865f0d4a16643518621248a1aec3948227044a0b4c4c483eb1d96483c4c54989844a089c36186bb0cf2197c35285990e520b4c4c482af131d262611282270d861aec33c865f0d4a166439482d30026491424e813300361a8c31084bd0d9a00942d981c7193a26248128c03187a30dc61f8a63188a440ca1d5025844e08a411584190c9a10e42b1856506220cb24c4c3c70cbe491435d86cd080a10f43e8878b07de2604493882d13113b2e36486bb23ee0c7c3ad43eb83ce0faa745c42108d221fc40f9313140503e60998013004203dc07c87590d76004c00d80250d9a19e428f94870b2a0d04832861f09d616cc84085449c531d641754a0d9c5219f45064e298b0a416c6e7c58b14051fd690981090fe923962028229044a0c8447282eb029e1b0c35d872b044e0894169898e9b9b1f0c1be4dbb844e08946de8da904e6383a472cdcd064211c447285850b3a05548d08dbb1302253c49394b91319239617388e50d921b0c7e784710d8615f40ab8bbf0036028c25e91930fc1373617388e506421b243618fcf1b9a05546dd898e9b9b433c361801b02ae15f40d480a3097923961908471087a10140a581470452089417591a10206047c47289271b771b0c11382251b75239647289ec9b7743ec16948e588421b0c35d8227044a1cac23482d310fa23944a74d7987b63bc26b8c51f004a1b344188679290e0fec2bc85e10b653516218837a8fef116c3fb4959887a494c4ac49b387ae0f444df443f888610fc2208953231626ca663c59d1ee5325e0ef887d10fe21c440f82c528110e461c88e26991b45ec3ad4959888610fc4ac4995883a107c4ca4c77925e1e544a04c698caa3b7a52ac66703fd1efe8d587be904b20948bb49af84da25f636186bb0e55230e26b8f2e87d7115c74542ff8cba4912169d43507d636e41388da684a7246c08489ba8417082c1298d7909b235c2129c4c7099a35ca105cc97192a130464c42038026008407b8c7505a5060620e8cc6827b1fcc89b40cb8266004c00d80210196094c17f897d0ef6080c09e818101ee344415587b51a3504f617f8c6914aa080c0418253019604cc4ca813d03ce082c78c842f0659082e12982ff14aa31a40658203010626547a2813d845625544338955045626bc46182b3089a04f4105880c98d32954101808312fa1dec17f80cb044a116c22c93e512aa230c4d78c69168530e636182270d9a1e741e04a558f0a25f2101c2ff044e08ac10183bb1fda114c9cd4203844a094c11382ff12fa09b406583870406) (ReplayFast.packedGroup 6 0x49ec0458dd302663bec87144ed89da44a22b9c5072251127e6b3849f1ee237022b6cc0d1c31127e1858cb504e215b46f884ed11e615d42b485c91c3e37fc381849f028e348c29b8e19221e0aa46e9857311da138c4478d8e8adb0c2c65a8271007608743748c5108fa1c2460e8dff118e13fc691856f1c3e30e42688e0b2576374c61f8e190dba0b3411b8737217220cc46b838f0ed6363c2b6856509323f047b14c3f89fe15247b24c3984e240a260ec709061632d4138849f099a454a598c30b196a09c401886e9001a01d403c8d8f1be230648aa8e0a893f078c709830b196a09c424f82a91ba62cc425f84cd09c637c470588f30aea40bc2f685c91c3e359c8588d8e9663078c709830b196a00c402e8271011e1fec8208a5da1de37c22b9c30b196a00c4138805d011e1ff47ac91151c461fec7d08ef50dd231442e48fcd1be213b489085750ae6359c70f83550e06126411c90db0dba363c70c85f307f5127e0f18e13061632d4138803114ba017424f87fb011d127e0f18e13061632d424f84ed1be22974877449f83c6384c1858cb504e229743748a330276127c6914ab798b6388a52ec6e9099a138c6f890f51c150c2e036814b055636020f1c30b1a46013c0a381e3196a01b452e84bf09c202a470582a7202e2f646e94a5d80da051c02782730dfe1b6439288df11ba3d6477a90ef1be213bc05482a71ba620ec86d8ab683c70c2c69181470162078c70c827300ba00c4272922d20262382185c103189e0c2c65a805d09ca04ec4fed12d13f90c2e13986d900da052c5988df100d63eb470f830b183a141470580a70f72374c52e8e26983b012405482a71ba61ee47058c13a02e2f663da8e22966301240a5806d04e615d42778e1f015214dc1538e191ba61bbc7d789de956f359c545c1bd1b1d298e2b48df0941b15d46a849ff8ace37fa4f3c5671c3d239e62b8e18911f17b4705474f8df609b426b90c911be3d0436b88c3222e00cc6d6829d196916061408cb4800314c439b86fb0dae1d2c000858111291d2e39b8375911e239c3a5436994ca387c6e9829104fa36b4023854f1c32277c282850b1bca37fc29887b51c4644fc865837506d2359c9e1803d0586394479e874e93bf1ee470549db9c161ee46e98de51c1616dc0e48d6693a7052c4e687b90f66389c6e98e2308ee0a84198832f1b5a0b0c1818c291b82183c4198fa11f99273615389c38f72374a4dfc07500f2173a3a6c43b27bd0e4e0ac8393033514de29b86dd046e4b343a6410f85ea043c806915c936b3c2c93149b388423e1a223c447233926560bb93ee93131344a3749738502512a3a7c6d30e9d259e26b937292b310e44ac41b38cfe06ca4afc9a11fe10076229801c92230aaca3448578996514a41bc0e3156d204e02e8812900f079c5ec45e7807a4a6a2a9c42f23f1100696c92ce867f105419f43f785c24f6a1c1c01327a90c1e1fb8b3085f31b0c71b42ef84f6304a11fc3ef047d0b2e28f859724f90b262c68b40858b3e14344421b8c4246620adce2105ea354a0a6c661290e0e1484d40cb8d921b0c7e780cb04da25f46dd40cb81f23884472814d1962053c68f81551bf60b140a58d4f015a08946d4803712be018c4b982cb1892032c21e8405043608ac17782f90f86387418382c912ce11a4438887f13120d4440f88371072201c069865903e605b40ad838312221fb2183c03713290be611285e713510b1636486bb060d053671082251b5225cc07c88e512be032c20286c90d861aec009802104e205342a98967017e3cb407c895f044a36a471088e5029a09c417782cb189210f4162414d844a36a4018895f04e238844b980f911ca032c36486bb1a9e05340a38dfb1a3e0be405783078a4e14dc3ad8e1685f303e46a781471e5a0c1c16588571c4223946248253087a0be44da82c5880224a443840af858a02bc4cacf931f3910064af8e210596215c07c88e5087a101420089951a9e0be418389ba932b08946d482711c4225cc07c80cb0d921b0c35d8013004226542a9cd1f02a637ec2a9875b01fe385c33391790faa318c6f085312055154e0a98dfb006209c44b985270cc6154c81587d51c2e37844d98e0f09ca518c82c922c9367446482084bf207a37ba4cace21044a36a44ca89738dba1b844b98e1685df0b1417789790636264a4cac2251b5200c413880631c42262441c880128c9262611b82391c2e0d444b9c7c31c39259e12989ec8aa7149c0a7855319623784138902a859703e471088e504a610f4202887d12ce08946d4825301f21b2435d89731332109c1658933191a385a4b9c0f90d921aec1158225125211ac20f89951e5a45e48bd83c706fa054c631875b133a37ec6f085311c2d259e23489ec92bf1b2436182271f9e36f2494c41f084224a2496c4bd0af9246e371902a87d7196c849425384a611c436182530d760fac136872b085e089c114822b044a106423b92cb18890fae1f580f884a710bc114822b04a6315420c425381f20c7422989bb13b6094c12783eb864a263a129c2271b85080e07c86c90d7652a207cc91b01970fac79680bf1342094c07c820313ce259c22d845912be26d406580f5125a278a4b3c2530406273407c89e7128b18649a3420381f2080c12994a492833c446e04309a39621f2101c3eb040625048ac42039352)) (q (ReplayFast.packedGroup 6 0x5ec6f8802f1ba603dc0448e131ace405c65a912909a6513c41a8dac873b05ec6f8802f1ba603dc0448e131ace12fc2828cb50502017c255417b81ee13ac0bd8237a25236b20bdc0f7005e374c0448e1302f6304c65a417b82f600bc6e980891c2608dc6e0839d142908de0178dd31ace020c0448e13107620e4400827d01ee13ac6289131268223e46c785e124fe468c24f81331f8a159c2b094390a8e16920bdc02f1ba603dc0448e131ace314437e86ff0df637c46e08e1f09d6278489888f914ca0c146d68d8f0b9232d47a1883b00b605641c38c0e805f0224709802f00771bf43558df0805f03dc0448e131ace31440bd8dc1051e073c65a803b005e36b402a86f721da27848788e47048e37c403b8d2305aa134c6a88f8f026a0f7201dc0f702f6370414781cf196a022470986d904fe08dc69183ad1e4a387c2a8803b09d613f46f88dff00be3eb22a8c0891c2603dc0e78cb504fe359c36a84e5103237fc7ac854b18b64a5c711403b82f6370414780f7039e32d41d68f251c3e0224709827f046e348c2a88e190e6e1b646b3803b043a2614a3088df1eb2236462d82390ed6388c1a58b38875b0224709827f1ace00ec07b807700fe01ec6a88df11b1e134c11a89bd1bfe1ff427e8f591df22ada11bc17b1b820a3c07b83ad1c46405c65a855f046e26f48438d8f1aa234f4454455f8112384c6b386d509ca20646ff8f590abd0eb60bd8dc101ee02247098d6718b620cc40b83ad0ada1b5625f828f09a637c484a906911f249bc6c743ad9ace316c41c88010dba452465a417b8112384c6b3817b1b5a09cc36a86dd196a01741d6804f1a46223c7118c5b106620e44009441210e37fc6a890ef14c5223e1d6804f1a4605ec6d680891c2609cc36a86dd196a03dc11b89bd038e363a11bc7fd1eb208dc40ace1910271f0c71343ad82f636b40448e1304e61b5436e8cb500ba359c01d80f7189e205469183ad1c461bcc83284eb09fa37c46ff9111046a204ca2043ad80ba022470982731ace03dc62d883310722004a208dff09fa0eb452e481582f636b40448e1304e61b5436e8cb50db2359c40a8e2318b63d6446f8724902b022470982731ace00ec07b86f3094241942a584eb1bfe37c43f7c1e3046a354236ec1cf01ed1b560bd8dad01ee0e742b6c1cf19690e7625f80891c2609cc126805d09a613946f88dff075a013c2b38d230abe20cc77a839d04a9157e07b823711cd0eb66028e19075a0b346178d22875b022470982731ace00ec12688a310663bd412a8567073b15a44db417ba87a1bdc07b80891c2605ec13c8faf196905ee02a86f70536391c691912f1c4603dc0448e1302f632d42828b4082f71b54471914881ef02247098e0b0ada374c1d680891c2605ec6f8856d1ba61aac70580f7196a359c62786d904fe1fbc6e0805d0abe1b741ce47ef81ee05ec6f8856d1ba642540e946ab8dfe1bec6e08e1f00fe17461478f248adb02244ef8e1282f7359c70580f7196a022470984e700be05ec6e982810957224ca27417b8112384c6b38e0b01ee32d40bd83ad9b5a0154897856c82f70f1c02f86fd0946139c0178c4f0db209fc04787fd0ff6389c7ac8fa108ee08e425588470696173c1ce8dc1051e0eb41f940f79c1602247098d6700921fbc6d686d9111e1aac6f886fd0f72374c71382a7118e11dc44a8899102a3d6440d89bf118200ec10e815900d2174480f8e45070e02ac1f980a3069608ec0bd82c3018207b407b8d22937f382c0448e130f6650fc71148c78112384c37e88471183070c6c746ab9c1602243558e12911f01240448e13097e133c2708df11bfe01cc0aa89cd01511fbe0448e131c16270c150856c8e5b3f446e046aba15e15b63d98e22893f13942b48dfe821f15b46914089893e1ba46b387ef0a06043c0448cb50c0a4342044cd67093e1fbc0878dff1aa2022435590d522010f761ee8e1e8d571ba487a4089827200bc02c826d05520a7c1498dd31b5a37041aa80890ffa042c7ac8d8f047240243558df1046b13344fa410f8a06354446392bb1a46374c01a8911196a043c136829f052636b41aa8234821f231c69186e922261cb482687111c3e37c46e08275021d1fbe24f8d510dd2359c705888f196a18140248507055623046f88e1f08fa019438089bf118e317c0aa8d231b8202a401a80ad043e01bc6c785cf02b21fba4dfc6050dd2141c868488f9c16127c6b38083005e223c4df82a903b508d66e08d5100b2231c69194650ffa1fec7ac8ef5046a08e411b82c30d56386412a928b136d26fe6a886e9137e231c27f872d209a348c70f8df109a2437a4dfcd51010637fc7e284e311da41346f848ed80b2022c3fd8fa11fa20f746e090231c3d223e6b38e0b005e127c6a88059010600344478d8f00fa01ec6f88dc109a21c2447689bf1f8a411a4dfc6e9118e13fc3968d2321be387a476c4d1005e016413682a9053e420c4fa8dd31b5a1ff46ff8f59118e30848928d23059a3862447c0830dbb06340e945739aa20164041871100fe444c6f885cf1f8a1344838449f9ace127c006806d00f201dc65a8df11b8200bc5988dad053e3edc4f594591c1626fc26886dd1f663f3224fc49f1b5a15cca2c8e0a8ae7314424f8dad09da37c48918dc100aa359c2b98cb5005e134414f8fb713d6440c36ec05d18a2) (q (ReplayFast.packedGroup 6 0x44544198ef504a2159c4db402d852600146f2802d1ace022465a808b1b5a3dc46a880590122374c88486b88117022c0448cb51ee24b6c6a881351a45022e0698089196a00146f2802d1ace00f43888f711aa2016404587fd1eb2043c6e9813922ae36b209cc27b1821022e884808a81a700b46b380051bca022465a8dff09b204e40488dd305de36b401e8f7125b635446918059015a14cc04587fd1e82201424880d30d5a179a09ccf711f8902460028de5005a359c2dd8090811304e40028de5005a359c2db8e0b039e00b46b3871103aa0224287900f1c4504e60028de5005a359c0e280d58b6e382a044c0050b763792017ca651c3d00b601685c9005e32d40e590d71c1606f42e7402f811237fc0028de518a2020c01984d901aa363c02d802f1b5a279489f80771c463f1436f808b0ffa3d0424885310a6638646138d22805f022401740d5811237fc388822718a205846d9807b25de374c4f282ed02be36b406a80051bca13640198059027242ec0478d230ff6012c40490770051022638880051bca1cc42848e0b0b6a3dbc711402d805a0224087c0051bca43dc087417b8b6a388a044c0051bca00b40448cb50396043e70585b501234a547114089805a44746d6802f81aa37fc09c80051bca136401785311b2e4e52016c731005a32d46e98c51011237c427b84f300fe439470589e502be36b47b880051bca16d47118cb51bfe3f1404887fd1e82290440a4089897e00146f2802d196a00cc388805f01125064977810f1f8a41c2087c50903b102267b88dd3005a32d40af84bf021e02220afcc5104f636b40288fb713d60c041b38f02821f00b465a805f097e374c0028de50a12382c253889d100616d493a8e23227e36b2044ccb500be00146f280331f8a41ac046402d837a01c49368711264a116462882a51b5a363c85183bf005a12fc28684fb1bfe37c4034808881ab3dc46a84089800a379425388951e824e54017c8ab1c3100b6022822700e21c4499283430052104c936845918a2409c68e91bc800b001465a80891c2600b48258dc0805b00bc0448e13205e382c0028cb5005a37c4126806b0e1206f46c785cf0616517c4db81c9095a374c44e838f04b102ae1558cb48113001465a802f037a001465a817b0a0200b404480ab1c963702055c005196a363c055889d108a00bc82e81c91ba502260448dad005a37c40028cb502f614046ff86d9005e078c6e081bd14ca07246c78e1f06d2273a055c005196a05ec2828e0b097e00b46f886fd005e211c545408982f6001465a802f0112388c053913e811305ec0028cb50a0a03da016c005196a1814277817b1c2500160448e13021e36b400284ed1be1001601780891c26043c6d6911d1ba6314402982151b1e0a346e0827500ba087c8178e0b044a05b4627847d09a208d46a8901b000a348c055802d22921f9c37a91650ffa1fec2e588051dea40c41c6838902be44a489c84ff0a4e37fc09d80d301aa109c1598402846b043c6d680891c2631440178053042a363c1468dc10e1240bc70584d1223a374c13a88c91c3e1c2c14f92db2226348c6ff802d0469085601780891c2640bc0878dad223a020c0c681d8837f1edc711410f805e022470986e900a6043c88f8df0821f00c401780891c2640bc705808309a2043c136827104f637046e98f710e2236cc6a891131f8a15cc476410f805e0224709902f1c16134402f84a30062043c2e79446821f06fc6e0802f0112384c8178e0b09a200c40418db300f6374c0878e23224213fc7b88d511f8a23b20dfc02f0112384c3748053037e37fc27f9064837f00c401780891c2640bc7058c190e12363c11a8d5100ea3072087c6e1006249d41ab827b228d0226017817b0112318c711810f09fa03da087c0891bfe09ac89c8dac811302246e082151be205ec25f8083005e124c11b8dff04d636b408781bf00ee374c6a88fc510ae3ecc958426b8112370410a8df10dfa09fc01882351aa201dc087423782f612fc2a585491a46386411b8dad04fe477211bc17b09fa124c0448dc1010600bc08781bf00f60762044c17b0112124c11b802f051209ac6d642898512200447082790dfe05ec25f9460811309e40bd802f18c6388c3d98e0b09d613f489c8df11bfe02246d6428980ba09e40bd84bf051236b4018808e851308dc01786f704d70a6c88d423782f612fc0178dd3142a36b413582371a460b7c92f8bd884d700bc3fd8ef520ba1ed46c78e2302c2318c92f80f5251108de016892a842b01fc11b41bf8512446a087c02f00a63144087828104fe374c8788dac821f08dc6f886fd044e05ec25f802f18a2043c70f8717060a3c942e882871ba636b43dc80311c1613f46ff82351aa206fc099813b1a46406c10a826b1fcd06fe0189266821f08dc6f886fd02f612fc017805318a2043c70587b91ba643c46d681bf1b1e211c7d989bc837f06fc017439da0ae3542087c05f02f613f46ff8fad22221b4c0874237844e05ec25f802f18a213a46ff82371c3e1bec4f08dad04fe00c4a3088e11002518c6a8830321ca0a3c6e9927f2292363c80d8d22846f08dc2e88dd2846f05ec27589de82f700bc8908e230f6a374c01791211c46073407bc7b31c15022637f80310fdd00be0448e13005e374c1ce80f704fa08da07bc02f1ba602247098bd9073a) (ReplayFast.packedGroup 6 0xe465a803301123d0460485271eb206fc0f18d2303f6442c86f8d5083f700b470980051bca0b0c1708dad04fe30a20f1c28f02a60b9c2d2946706624f4c82783df0aa506fe0028de501123d0470c87370db6348c0168e13007232d40028de501121b5c23d8b4113f209fc46c8dad0efa0bf4711417b851e00e465a805f005a384c0028de5006602247a08c090a4e3d646288717114e174418282651aa2005c00683a30752421444e880302f637fc0df8e190db6348c0a982e301f506fe0028de5006600b470986d718a21cec8fd88ef1b5a388c13f869482f700146f28033005a384c2998e5128c604ee6918e19021f09fc4408dac8123054c6914089807232d40168e13000a379444a88eb011209b4140827904fe1c846e98dc11b5a024462890e521e60bb418282dd06da387c8f787630e6e386202dc05d00b6370484a8d8e812349e46f8403b805a00ec709408991be1ff40028de5005a384c36b87250dfa1bec6f88e1f000a379401c8cb5006600b470985751aa2518c4ff4039821e00b470980891b8200146f28a652796387c69180390f4a38640488e0b0f66034a048c0051bca00b470980891b82299470f810f2796348c01c87a51c32072c0488d66821f00b4709813b1b5a09f46e980d5005a384c09d8dad04fa374c0e4810e827704ec6f880891b820a2c02380051bca4f2c46281551a463544a2b8dfe827702246e088f9268201c411380051bca0a449e590e5275a03dc70581e3008a06f401481650c0103de9e5829121ca4eb41809069070e1c748598d5111f217240388227005a384c0e585ed1ace363c0ac8061039e374c9358343033600a440c80471eb220ec6d640d5839e382a044c0891b5a00b470980d504ee374c1508e23039e03da06ac0891b5a0354085c54f1c3103560448dad005a384c37f80051bca1b5c39288df1e821b6c69180d51be20a740a78e5681ab00146f2802d1c261bfc8744089805a384c37f80051bca09cc04488df2191034e4098e22811302246f88073000a379401f802d1c2609cc6288f411eb2302445185270586035446e8ef502163864a3384bd01a637fc8608d230086053c07d80fd015202d48bc81fb139a179470540d3849a159c2b48d5100c6034a085c02d1c2609cc0028de50dae00fc7ac823911463d0460486ff043e020c23d8e510e9214e43c08dff0b560cdc3b681551022050c53440d5805a384c37f800521923792055c0051bca00b470982730dfe439a044c0051bca00fc0168e1304e61b5c04482a71ba602ac44a889d1eb2211411c83cd206102ae0168e1300d64212044c06b000a37940168e13011237fc0aa9085007e09cc44a889d1eb22114451915d05860bb41954089800a37940168e1304e61f8a016c089196a03546b381c901aa359c09d8dad0216022465a802d1b82374c0df8e0b015613ec6f8889b151502ae09d8dad005a37046e9826f01aa359c08580ab011232d40de817a837f04ec6d6802d1b82374c1378089196a042c055850f038a05ee87f8d8e81ab00146f280d50156022465a850f0e61057e2978e1e8277022465a813b1c16143c05587308277057c6b3911d0275057e00285b71bc904ee6e980ab227e06fa085c0ab011232d40028de50216382c2618df109aa37fc387815520f638ac37380451abd02ae04480aa821712fc0448cb5000a37940858df1098224446ff410b800a37940448cb50e1e072c8078d670b76388a044c0051bca02246e9810b09ba136470592bb1bfd042e08580051bca04ec373817a827700146f2810b02f602246e9813b05520dcc35f872a8277042c087c00503c63792085c0891ba600b46e0805d000a37940198e0b021636b413882a9257637fc4b28d23021e387c87c8d51028e04ec87a8df1183622341768e1905ce0caa09dc0051bca1b8c3728e19148214c43a5410f9c1602246e9802d1b82042c6d692bb1bfe0aa40028de5050a38643988a4109ee2974445410b8112374c70586eb054643d46f880891ba600b46e0805d000a379496d92bb1a4637fc09d871e8123389c2dd808b8f86388a044c02d1b8201740028de5006609d40449005011502260448dad000a379425f84c71be21c3c961408b805a370413a805d000a3794019808b01222242045c08b1be202246d6802d1b8209d402e80051bca00cc041810f1aa2034c2b38dff1f8a02340af8d8f117e042c2488d670a620a7c6058e1882bf00146f2808b1be202246d690091c1616d4711815f03c716dc6b3415f853e44fa087c08b1be202246d6802d1b8209d40028de50aea387c38190db1b1e0a7c96d90091a46382c36d85b71c32302c6b3408b805a370413a805d000a3794019808b113a0246401808e811700b43964089805a370413a805d000a379401986e301121ae46b3808b0ffa1fec7a08f591f4230a411c911505860d341a980911bfe043c2b481399fa237c2087ce230dce0b0c0028de5222e149c7d08ef5005a3704371821f08f6313c6a880d30126386416387470ace37c4384915d1f9a235c17985a910f21db2069cdc11c3e26dc8824091800a379488b8527005a370402e803312ca29046918e19009641bc5088e1f21f23542045c02d1b8201740028de5011209d489a4089805a370413a805d000a379401984bf098e137426c8df11c1637fc38790090ad2363c88c838f1c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165c08792c682bf03b44ac413b84a604ea0a6c9ed01aa252478789a88277042c0af813b021e05ec3a6898f0d861b244d08fcf087603e435d82270d9a089401087e10b3a3e2c0a69179028e0dcc2be82af09ee44620bdc10b02be27b449489ed12921114234887f103e26a486e8a0282bf04ec07c86c90d86089c114822b044a239418b832116e610e44bd82eb028e1da449a413b81f21b2435d875b02230c844c7410f81f2042c050898e8217094c09d80f9021e052c0aa826d044e0894085863f0c8a102c32592cb1f2e15fc3ea90671889042e136810b01f2043c09d814f0d861aec366822b02be0ca4796817b02221f243e380eb0e56089c11283e5047a0f6c06941bf8aaa24946ef417b81f2052c0aa86c90d863f3c3f0857d177e1b0c00d8f7309f2464c25e415f81f208a411588e516e504ee085847701f2043c3f0865f039e0e1209ccfcf0af9043e1138225135e0b4a085c26d044e08944be8daf01f738541398dc281ef264c78789b881ab1104221895281a7266449980d113c502ae48f93111c5e09e472a40918f260002045c791000102267378e8509ae39ea02fc18d2731016e3129420807b11745b9403b9aa6351c69240398cc61f52017c61f200100b61da83b10831001603080ad0fd100060028de5005a384c00084bf098a135c26f84db1be237fc65a8e0b005e03dc4ee8940805f00b470980051bca000426f8cb509ae37fc2628df1005e27746d6402f805e374c00084bf000a37940168e1309ae37fc2628df1021e136c70584df196a07140e58d8f1ace20ec4198ef521b603dc6e0402f805a384c0028de50002137c65a84db01a900060028de5005a384c0178cb500be37fc01d8dd300021ff47a094491c32389c3e18bd8800300ec6e9802d000a00bc01c805f0a2a37fc6f28cb50066000470986d728c625cc6a88d8f00b601746e082270e3a0c0c977803d050e387c6d686fb0e9e14cc3928d2311be406c7ac883b1acd016e002802f196a37940198001011d00ee0168039000a00bc02f8515196a000401d88e11002016a01dc02d000a00ec6f280012192384a02fc02f196a000401c80051bca00b4709859900be1fec77a8fa128a237c427885670ad212bc7058e1f1aa243346e087b90c32183c6e9828f168d017e0178cb5000200b470980051bca017c2b48d5100b250ea02fc0051bca00bc65a8001005a384c6f8805f21d501fea3d8f82807b0164506402f800200146f2802d1c261b5c03f8e19011237fc298802f1186212401e803f1a46359c6d682df24be388c2da81cb1c1500be0168e130dfe1bec0178dc0811300e40168e13000a142c4ed407f8a9e36b403f8e1f14ca3704055802d1c2600e44098e230f66382c27c813880ff00146f2854f1b5a00fc0008039005a384c36b86fb1e5e1c9429388df11ba3d647d088e918520b0c03f8dff1092348c021814f14da4f4c07d8d510042415c4148df11b8213e438e8291264a382c13384590f6616dc1768e231ace1d8c37681c9037a1cd43678773077d01fe0008039005a384c0028de50a1613d47058df113a60e72000c0011c32022403f8cb48113022c6e0826d005a384c628828104fe374c0448dac80ff00b47098005012236b413e807e81230004085408b805a384c13c8273196a153c6d64001800a00b470980011b8209e413b8cb500ff374c0e789da800300e40028de5005a384c03f8dad04fe32d44ed8a6509f2142c70f8df1000237fa03fc039011609b40028de5005a384c36b8c5100fe3c9470f873721e2013469186db0a720dd2045c02d1c26374c1b4858080ff09b40168e13000a37946288017001a01dc038807f1aa232d46f882811ba643b404582df05aa348c7c7815f0db5022e8768243048e0d9435986b51ea2099416090a681131bc417091fb048a003c006836d06ca09a47a886bd0582429c131405b800a37940168e1300b650ea01cc039196a00146f2802d1c261b5c0448f41012237c4045810f0276388c0698e190db6348c0bd872511c220040df8dd30f7225cc7058e271b1e1a748da41bf812237c4045810f000a37940168e130dae00e465a813b1c4602247a080d31c321b6c691817b0e4a238440088dd1dea2d040198c090a4e3d640df8dad185208e4161834b02a60a3c2d28dc10aa621a20dfc0051bca00e465a813b1c4602247a080d31c321b6c691817b05362d020bdc02d1c2609b4140827f1ba60bf46d640d381a604ee0168e13000a37942da87b50b76382c6e981cd1acd043e0168e130df6279a045ce27007232d40028de5005a384c01980891e8230246ff85331a46394470c810f0a4e1b5c09d8e1f0df61c94470880128c6354404594451b59022e7ac80051bca00b470986d704721e14045410f805a384c136810e827700146f28039196a00cc0448f41005a384c6ff8e511c3202446f886d718a215d43e18d511f8a388c02c87b50b761e146e98d67177600ec3e3836f225643cc1694091805a384c0028de5007232d437e80911b8209e4864805f11c22004a1d4091805a384c0028de5007232d401980891e823024293813b1ba60e843da8e0b1c46389c3e18e19289237fc34e86db0122169209dc039196a017c0168e13000a379401980891e82302436b828f02f6387c0df8dff1f5a14cc728813a837f05ec70f828f005a384c37e80051bca) (ReplayFast.packedGroup 6 0x11261df867109e219640ef8301105613ac40e84ab05160ea427484490aba27448f589c089d313c41df865903be183427444f189560bfc27983bf0ce213c414583a908f6120423f91f70e8a4b6427a860d13e230ec31b44f58516508c3bd91f70e8a19c423d848108fa11fc2de88ad116622dc27588770bb2078429d818d06e225a2279c3bf09560a2c23d847d0c9e195c27982ff127a4314a11816d0ef60bce1a088ad116e0bca279c65709560ea4304860d0d4e24dc90e89f0877f0efc50744f1895613c21ffc60f071b13a41ff838c89e316144eb44ed92460784274438f88961e5c1c744eb890211fc338885c8923120423e849089d3120423e847f0ce21e4445d43738ce20dca205c48108fe102a255c7df0515127e29e88230b7d0efe31083be89274a1c94b87cc877f0e84145c28b13dd0e8633b836f8cbe1f7c351428b86de0a2c22283bf141d0dce240847d06e50dbe1b78621290d0dbe1b78a0485170ea414586090c420e844f9428b87520dbc249412f8a3e19740f3867924c604bc81c828b0ece3d749fc4493a90e27c21dfc61507190dbe1d489fb0926127c33d83bf0cbe3f741d08a0f24aa06a47bd84ab12960dbc2ce891c89573cb493080b10469124e249849f8752186c4fd4493877e149c1d4847b090211fc4ba865703c219d442e881d115a16f43bd84931296157486e89cb135610046ed449388f6195c240847f03c22174456932f0b7d1246180913c86df16241b7441b831a03a2205c67510b90efe1df840a811b0e1c04644118f420002205c6090c42102c33d8efd0f4200041d0879313a9102e1d0896c87cb126c24c800d27d50f760488836877f19d40f084450c1211ec240847f077e198432b885d10fa22b42df816d0402106c23443bf8cae19d40f0848108fe2174180887d115a241c83a860908f612041d08621128616f43d586c0876b05f411a43ad8cbe00ba1d4c6250cbe50821d0c44507190e763c28826811b1e84046438d890211f41c6438fa74a46a21c6c791235219c49d243898c764fea1bac84d26110dce18088b90bb10dbe23d847f2626196c8b8436d890211f43cb85de86a70d4c081820f231220bc3c6890d27561664257904926c90da6772882f10fa243493487b123990d9632e859e86bb028c0ab4353895e3b8a1a8cfb510f90d362148fc68683170c31585c6827b1114159841f02790cde7448cfb04ea399a185c33d1cd10c0623f848110990bf62ca890085e718ac31487910bad0bbe4888cac854b01e447941bf8cbe1f5200dc1bf00350a8e0be80a4854309bc7ea429b8092141c8694291885a2222147c65313350a3621d937a851716547fb4289a17a2ee2143c2bd017909fe2068f1c84d705542be42698cf2165484b4003800626d2133c0030e5d0966001903284ab000c7e9425380063f62052c0030149036e00180da848f000c7b3424380063d3a11cc0031e9508de0018f0c846b000c764422b80063b1a114c0031d85089e0018782844b000c3b2421580063a92101c0031cf107f6001880683f7000c72941e3800638f2091c003024507760018d3682f7000c69940d9800603620afc00318c105360018d848277000c618411180062292087c00315c9042e00186ce8053000c014406780ce40da07cd0510fa103de117835c81a707f40ff8405019718e47c140af92421f32046c795000100963ad874c804315dc3e8401b924a344a009ceab0e0a3b1426f8cf08007000c085822704520894129802105fe31d400d8013130226341948979124e24a432a8f451b5e11144a7846910fa325c7728ee10efe0e5c22c897e8027000c07c86c90d86089c18d8dc3002600946a94013800603e401085971c02314c1128daf044e370c331810b0266040c0a58147196e03ac6928f9100ba004c6ea82a91c2a13944fe4013844e32dc1128daf078e0abc00987d11c4a10d41ab89c88027315435d80130f963c640659111223e37ca012d34505ea26ea010c2270006370c62a8253021603e400d80251e3210f40658021023e11746a989ed12920bd407b832112f5008607c811118aa3c64065801b044a36bc36486c30d76004c36680210eb603fc70d87d31a4a193c32f80d3059a14dc4d1892928622542012c003003608946d78253021603e436486bb00260084202843919121d6c07f8e1b1a4a263c166831b029a267200dc43b0405000e129813b0a3e03e42cb8527021e042c09986c90d86089c00d80af028e00947e78ccd097e032c0f1800319463244381806305ea09540af883e800712fc2938227044a000c6cd8d43006201640bd808c800712fc0ee8d4121f2000c80341dd897e149c0ee41e3844e08946d18cab1a9236d44ae80630e060bd47e14025827603e405781470a3e165c087810b02661aec00981e31e321f1c1a09065004a1b3461685b31f9615120f1c5270d76089c0098225186e30d46208c0303c6246c8328c3c83c712fc1138225186e30d46208c0303bb25740bdc7ff02bf21cc2c840d58c3249c2057c9ed0d861b240578fcf082203e409d866301d6165c6b887e0815f03e40bd831b0276198c07587c30f8e165c7c8815f0a4e043c08589a11e3224a40f38c0301aa006c60b81dd01f204cc35d8227002608942348c15189a30dc61a887d0dc202bc4388351047220e4400928312b905ee07c813b02be)) (q (ReplayFast.packedGroup 6 0x10bc32786671e023cd43ef82e30d72114c1f3846d06324984174917902fa02fc33381e50d861b340788029016602d47b685b30c9a19a42798bc3168e3c8c5bb46cd835647445f5825f08260d143c68fb9262a0c42279c5450ca21a2c467880f0286020c5a4948d1ffa098427946c395ae2b8c7918af888db081c35c83e708a6199c79a92611e020b8c17487df22f205f405f864f14de0cac36180f108d91b0e04b81ab04ba0eec1e082af09530d14254446d8d863002171c20722f205f493086671e6a3c040f280dd00521ae422983e7063e06ac98d82e705c60b7c92c846d0ee6308c3ce84eb078201c47fe8b4885ef108c17b46c38a8a2c4c3fa8b9c8a8b151460046bba2d2232a327c667040e115c862926103f90ba691882e90e9907f6340910703f9176e2ed886286734874353420797e2081c58984430d86193c7da887d152e2f149118b6d1599081e3278bf10d8629bc1038b790d760ce4566420783ce19ec32f851f0c9a165478a875910de218c379805b040d1b2630d87850f811b0e5f88a6f17fa1114366864f0d921b3c5898bf10d8611ac953887d02063b9477093cf20ea480c0c6878d0c521d7478f920104be053419846d59ea23c7a367c45d12bd1b265f8864f14de2ff45ce84410d921b365f78acc8d931b0c23586bb10fa4e3458946c387ae488c5e246bb92be116c35cc7a10c52000235ac01909791ab62b68842890b10842424695a3922e9a327c64f0d2903be07780288c9f29bc3278bf1159a1ab44aa86c70a89193e3278bf109e22de2327ca6f17e248bc3274533a2f2060c2998f2c8a17142c23446b18336002e40d800a8d5b2de456684450caa3b52355c6550ca62b1a34ad4a514dd042e3ab87530215193e222864f178a19b420e8f890ca603d45fe464f81ea151231bc86b12c118ae3c98bcc8c531e4c5ef460d866a0f3459446058f262cba2f3c3b70eee4ec2091c45d056e10dc2e8807f0422048c11593791dd901fe0cf817d00fd13c622284f083eb10940fa45e18caa108433686191f0d177e02481da8b571e842d580008bb318941b240f787b203da2e8c4371711172e0788f368b8f1e4c5b145c58cde484c77288cb109d170e5ce8b130b77113408480d48b6b0a049dd42dd85aa0b7420c45ab8f262e1a2cfc09117ad164633787f92425163e0c180ef286d16060b580288a630d4423442078a624192002c207000915de10387e68ae7081c358400b840e002a2b6c2070fd9157e10387e48ab7093c682455598fa46e4418401b803615522a8d13b1efa40622a5cde70a931a746ed454782464ee22a2c58b17f9121e4c584868a7b3b8483a878d1dca4f3c0c683c104be45a41a180f08a77186479d42f788a207845a18109056646243c682f68a6f0f4c1278e592412098c03d90c281974dbc78091fd030a18ec06e822b019610340b582348a6703741da4531802216ca1a4c67b08ae10bc3ef834906dd0a4622b868105220a34776450f8aba207c287452f82ee24ba287c8cd109d142e442889f109d141e20e8480872f11440f08ee51dc20e5c43844ff867a0f8443344f988a213c69d084ab910a227ca1944818c323fe223fc82b120e41d49e7878d031a008a23ec6230c0511ee4b588d48817198c2ad439f8de612621c6c77b0615081e255866d040e1954240847f03be18642c7435f817e1d14075428b88822fba103c28b073e13e44b88947040e183c5049179245e0d7c0b6817d138a13b43c2838d08150d7e1cf828b040e186c4fb860f141213e44b884510cea251c3048f2d22f248bc0b6817d138a1e14205838d01ea03c427889a5096a07642118603078e1e343ed890710c211ec1af8799066a276223dc28b073e27143c282070c3627dc4a3843b0cce182423d847d004e145c74c84eb0f15102e23d84810816171227cc39f0516251c103860f141245e40d4818302fa08a2205c1e1081513d638684f389d61caa180c54b06e50bce21d83011fae0bcc52a44ed835a13b2278c09909db03c479641dd83ca199c28f864d0b6216bc21d84af096e12e40ee8fd701e2295479981850dda1e2a078c0df01e200a2052c0a51e5913ae37386e50e9913a625c93fa873f1864103438f8162074c987804300510c06029912123721d32103c4ab040e45e4336816d08f6120418042f3981a1d32103c28b128e194414589470cda120423f839f040e250c14589471246496c76f8930840f0bcc1038923071e4c7c498420785e613a410384ec89d30bcc1458651128d0bce17984ab8516285a179c2f3095645e4335847b090211f40b6818302fa0e342df88ad116e17640c6848108fe08a44b481e110b912ae329847b090245e40b685bf115e493a1c7c671090211f41c74491834206ac05243ffa2f23cb406b926107690e3614586510cae280208cc119022a00a2101c4570405084622e812304210bce3328f0122f205b41c682f28603194418085be85e70a2c23d847d138a1e1417983fe889345e4796926101be0ed21c6c65107190efe08c9250873f07842c743738876199c7bf8a5500a6318c25086ef0e990dc603990c686db093c1cf4301915e3e92145c28b08f612041df867109e2077c32c84eb115a1124180860d06e612442df85bd031a1e5c0b681770ef60dc44ad949b12ad0c06338830111720a2c1d4896306e206341b6918b13a1) (ReplayFast.packedGroup 6 0x31ac79280b6806f1a5418f8feb1f5600dc22b845308de1e0434a831f003e37541878d531c2a370c69284af04ee04dc2e240378d2a3fac18f801f085600dc23c8c551aa634948718249026a011c65b40378d2a0c7c7f58fab203a00dc21582eb1b421a5405bd145016d03ee76f8b3281ab007c8ac40b78d2a0c7c00f8daf061e03ec257876d0b8901963c090e507660ec43b1403785aa0b6416b82bb0d2a0c7c00f9349016e0d2c7f587691f561c4c00e8e1b006e1b4c70a4037858617246928daf061e00dc25f84af047637cc4198fa100c902de16c82bb0d2a007c215876924b21f3a02cc3571ad9007e34a83150d2a45f4177801f25e6035408180590c4616143f6842b08ee11c40cc9293016e3f9c20c87c11e5a19449ad88cf101e050404181d903b606bc0c583670f025232177c059095e188c34a842b08ee11c417781af25a207643b586cd26e2011404c86470b622ea43bf818a85df1fb406a85850d2a45f402c84af0b8a11dc311878105dd171632885c48ec71e0484f910d1e4a3fac8a146cd8cfa180c2ff86dd07661c6c32492fa85df18646e58db70f6609d417745c58cda1a2c4658ee51dc22b6ca1493cf24061e3436644b389661c3430145238a32144c3748faa81ab148c3e5806d0fda1d8c02c84af0cfa1a5423b80d522fa027c7f380b90f9217147f58759264517162c5877d0b8a2c423e4c7c922a236d45808dc881ab1a5429187ed020645f45928adb0ca2113406a47cb8fda148c02c869508ee12bc33e917d0c46146499881990dd23eac05c47638cfa482492d87468a47016425786230a451d1e87288a700ee02e22c8c6b71e4d03868e48b2c80b31fb434a80e100b2102e8be935e80b3016407081030d061a542d2851f0b0a11dc21587591e2a0b9c8be92f30816405430487631e650386341869500b2169428f85850cfa11c423b87ed0856038404187591e2a0b9c24b80a921c240543a3807324563ccc80e8feb017e1e2c371937f0c123c8430140e18d2a19f434180590b4a147c3f6873108ee3c5433182e70e5e3ff424b80e1202a12e439a8b40892f1d640798497030e4a32205c7590cfa07640ed8747030e125a173c6630eb24bb202cc7ed0d2a1cc423b805902060b9c9af92f30b2237246fb8cab0f72492c05f87cb0a3e1d6420545918e6216423e5c7311bee3724140849b1bb2281c6fc87c3257916463e5942685cf45f434a408f8f5e000202cc67d0fda1a5439884770b924e2c02c82e7011e07140e58d871ac216445328cc08b2337dc6e48db50f9225ba047cdf7011e3722173c67d0e621634a1382c9161a2e5c7fb810907ee43946a6408f8f7237d202cc73108ee0b0c68182df05ce3ff41648d491bee37e46558da30da60164a0a8f9d107220040478d650ca2164459247ed863e1a523f4c5af0f3d0ae615c80bc8fcf12d4040473f8cfa1f942be908d0c0e1e6c39f47e5895e42aa291c67d0afa15ec824852323c91f8e25b870b26c508f611e87e304ee4d323f1cda704de36e23e6c0491fbd16d613b8dc2866f0cdc2da8cd104f2396a3e5c58505920fdc7fe47c99bee372413b8db48f8f451434a47c18ca22b6c22887208f67380c13b8db68f4b07a47aa47839e863f9430147819e8648248d68263242e4c82343c66f0d0e484a2b1c5630c991de63bc84188eff00a407780bc805b4d547fe90e505aa00b4303477d8b162e6a3bbc42b05aa452a0dac1b5175200b23b6c58b16891dae31191d68ecb139c26d8cd48e031c0470a4763817e492a3adc24f166d1ae65e5848d17911a5647e8c750d2a1ae23a9c3e30fed100624c86f308011d3e210856a8e9b18bc427474b88421d7a3a4c70f0c051cee2ae8a7a8e0313146f944a78cda466a01ec2b7007912964669432861f1a0c39d4065894e3f4425280651b861c046a9830f1c411d1e0d181ad0b862ea456c473ba84e4e1239ac7350e761314a53473b9bda137c65447359bae37742698ca6892f03cc28f84390eb23c543318f33266e125c175878b082e21ba34ac6230c121a0ca1387e10d291cbe0f493a28dc3012402981d28d731a0c35c40e18dc20384014472da25246e41754725888641e2102c437005203bc0c1820485eb0bd46db47218cde31ca38fd08d0c0d15de6d1821d00b250542bb4705835a068c382471da84e372238bc75322661d3234ace0d0d2a3802382c0ef1e591b360c686cc878b0cf41e246e18dc200a237fc79b0f32308a2dac5b5066d1bee91c8967296a3a4a37bc445089e504a37ac1e30b6241fc9fd46e38d1a49240a146e19752148236fc10b0e991b767f493fa8db706bc00a46d98b5e400a0f7c41d03dd170e0d685c281df037407746d786862dca35cc7e10d711b363ae909e8d87428486446b98c323832355c623260d1a5631185a48c9f06bc01145c3834600a22a2c78509e747243c983cd23050ed6311802904b2489211ad253081a49540d48125046a0ed490a42e985c60e6463a820714de0ba418a86ab0d061514336868b11963b94589921317390ba6103845714de1a0c1cc8c750a8a0b8c355842f159a2ff49058d9905d24d6a1ccc2070fbe30041cc82e314de2b345bc866d0a7511b6336924c8733081c18a82070fbe29bc1718c010d722b3432a931f0b850ba646588cd1dc2207c1cc869485c70b8c103842f1b321ae2171ca6f040e))) (q (q (ReplayFast.packedGroup 6 0x35a428a40258d8a0092001c11d270e000c5f083d116f6000c5f0841f17f5000e08e877f17fe198c001811d08b211145bd841f162a06c419e83e322d213fc43e8465169506c63bf8bff178e4884567813da60a2a5a08ec77f17fe198c23081b1036e2c549108acf03be047409e41b783622f845bd8b9f0566107c29f939083632dec5cf844127422dec3bf8bff24422b3c159841f0cc621fc40f885105a208b40d8843507c64ca414a41b1903e15745e3411d86be047c340859720b602e47fb4003823a3d8434092630a3e165c2bf81b703623fdc06d90c7275a3e4424a800286bf10d49c142d185a20d7c16747b38a3e1eca1d3c995236e0e9a3e3c4450f8d1f2613090728f671cbc165c67d0b2e0b2c7fb80b909721eca3e3ca8127411f060b886b08f67036c852477f88c2149c1f5404d8876199c8f0804c8253028c09447798f22460c9a947778f4227a400045ef83a217bc0ed4115822a02843a381d08edb045c3a3476383c23b8443890750f1e3eea257c3e30ec50fae5ff8bf3095e1ddc5a5876d07b60faa3b6c77723421db456743eba3422b3c2108b9f07d61de458a43eb94260faa06ccc8901d2103c0cf81a5045603648de477796962dec3bb877f159d0ac622282b08eff111421f477d8f8628620dcc335079206e23bccd9117c20f447788fe118011dde917859b8fc2166a257c31b095d121632d8484895f0c84257413d973e2dec5e3813d17c112be3f0873f095d1db65a58445087e0c5c5bd44af96f612bc567436d8f2a0f4c0c9939310da0db21d3c42524190dae21283a70f0a0daa088d063022239b23b5c09500511d8e19e93c08e8f05fc0c380288e7f199c780859ba3b2453490f435d8b360d7217ac62305e90e061c087c325191aa62d4860f0739088e110822310e112be5cf924317e500be2cc84af0d5200ba120c24100511c86074811f229e2efc86390aa88cb0f6c232471fa03a16ca369d1a912061b4a389c0ff02ad1c2632b837488fb195c42942a5854a15fa231c67503c211f48b04447888e21f422083cf08c50fae32d844507d6033c06186c1199e21f47728ee10d9b4d4c36646d788120af484d43758b520dd209ec3c9066a04f2369c60f25bd1b369e792ab20ea056408687930d611a56947931a875b16641d646378b32187c99845fd8f2618da2eec65f1f19173621c87570dce1f522e2ce9f1d82137467545b5856e116436b456fa77a4ebc661453f872e21f20fec45703f914962468d748a47051c79643f587ea31ba288c4a30bb9039e16a80e689db0af41d941fd8cce49840fe9178897f1e5c64244b39b222f42256c7a1011512863c8941686130c249db449792261a3223ec5a710b911be20f841d1475102e3e18dfc8773096c15743b388b23f1a1d8c41f14e90d36329889f10f614fa19bc619026d094e257844d041e0834081818d0afa1f941298254861f113c60f430d895e017a17ac59b27650bbe6a582f51c0d0bae2e482e9864609e202fcee11dca19f492093cf20ea191c02f40b9a03a02e2173c60b24b90a4664382908347068c27642bb88a60d32046c5c901190a16330805a84f3007c174427789de436213ac443171509ce32a84210589095633e871e82f710d40bd87d0849719543298aa0849312bc2cd85cd0e7d0506159814082b70f448e48edb083e3e9a0a0c42703be0cd441241378cda25da098c01f065901361258051009a295207cc67d230d02e67f58254803f1a5418a801e80cb1c3c2fe402d82b6370a00fc6510d2a10ac0168d99003e186405c402d8fda1a54016862300ca10ac3c0845301f10196016801f0ca201943f686951472188c23b861925e100b633e87ed003e1a543988a39026204dc3c083e7005a0b9c24b90e0826f007c3f68a390e621a5423b82e7047904c634194270b4a29a43918df681f306bc3c090e50d9a4d8430140658c4612bc33e87ed1ad201943b585fd035e4d42032c4af0d2a45f400f86471fd24d940818585145a114407c402d8f02496c33e847108ee10ac7fe82e105aa4b743bb83b7069a019401692f30c76432c3ea40f98e4228b205ccedf14b102ae2758728803f1a5418a801e806f476433380f8803f00dc00f8c74808f1fa430140378d2a0c7c01b801f085619f405581030282102c03684af22fa3ef409880b903d614340238d99241204dc70a85b51ba906d66db82731b49050634a81b501563dc48be92f30206007c0a041b58d2a45f40558103003e0c7c2158683026e06d41f392091c2a32dc13c8dc2836b4bcc33e8337241201dc1dc874721ca0c340da847d0b4908ee259872a82830c7c62a8cb71b8604dc13a89171baa0b544f5846f197904de3b687c081571a5401b801f0cfa0c7c21586831c9e191c31e80ab0e6212bc2be85090bfa418c3e840ab806e1a0c72785250c8e02ac09b85a5013e04d62e1876a81571a5401b86831c9e192c323801f063e10ac3e381350b0a15842e2803b05be0b5c33e80ab0f02429c1db802c826f00dc09ac01f0afa12bc18740f981f2042a06ac709095900de01b85750ade1a54215831f22fa4bcc06a840b00da3ef47f381351f560a1463c41358c4614447f584a0808f0f9c1f6846f0386011a06ac695063e00dc2b7857501aa188c29140d5803e0c3a05bc107020a15b2023c7790ed500de34a831f1fd63eac06a803705be) (ReplayFast.packedGroup 6 0x12021efc58d0d0d0ec67c383df0761100608d876c826348bc22d813117e22b3430c865526050bd608b857a8263116c098922f05ea186433786510d122354443930327222a64980832115190bd622d8115026248bc56086190caa113433786831c5a49c4344818d0206233440f84a117da0bd486e8be716de123420087e11bcd128633e86630f65116e0658115245e116c22085e11505116e0658b0a826304c410343f5909e232c4668ee5103e3b7c9e792ab00c203021cac6550717471ca0e4115822a2e0a125c16d07e90456065824b15e218641c583ed0b56114c19e8114871748bc3288395154e0c8c3378689119a207c4658ee50b92114476f8c8525564f3c3c68061031a008c1c543f587da10a4106820f031a040c0e881f7012a026c20985211ea50e56328866f0d12233440f88cb1dca172400f84511dbe321495593cf0f1a01840c68023153a0e2e4d880c1169d0d768d8832791960b9a060c427281203040f980350f810ac68e38f788497032c57886190cde48bc5ca8aa708860f7a08ac66f0d76202a065c24b022a032c6438b948197045412580cb05622df2065c0cb056345f40c2d31f0b55032e3368a4505622e3c2c58653030a007c10386130d0a232c4668ee1103e032c8d483f5153d06163368a4505622e3c2c58b51249a061454f42b18562115c8be83ed064e4d3c2d543278cc645f421486810406147c19f823e856329146ad8a9f0caa079c33686191e763b7c5a88b851e2a116c19e83e3127231fc3c487870e363da208ac2b1190e04541258bb485630ac413c801f263e12b2158c11514a20c9c8be8291085e0cac1f8937d073204541588aae866f03240638b58864f0454125866d0d020c9c5d786530b163bf419b8ba0864f112430c8b571e762aa2114c6510d89084e7db948c822b092c1098c87022a1a0c3f08fe10f420854336844f0fb6243444f89091e7203a40c68c89080a10340d28fe1023e1a0c30c86511d9a1a1431381c1038e07142c2835d06f644e496d8bf10a22145210ac7910c55084e12584a10426115c905917d05620e62109c4a10caa113c109801f0a7d084e10a844f0cda128432a81df147e109c1598229040e1e443099353120e242448687f31e72227c34285850d023bf43d08a53064e0fbc34085a923aa0dd42eb818d07160e5428e84a304264d0c72c4229947e0acc22790110352494c92a925b04521034202810314a608fc8e48a3123da242a10ac4a1089e08542558278842b113c2508215040e12ae32a84b0842b12842278655202206a419383ef0956116c92b94ad042a090c3c6809d23d23212255c66d0956186463444ab8a762d82250c4ab08ae482c8be84a1073112ae56080cb030b061494086391dfa12ac2568206895710cc9298235081a08fc19344a1889e19b48d489091e721a043278f828563184c32a84a08497092c2558b82849712ac12582b107fe2aba158c24b0956069415846c58c261282158cd911fc210845e08bc51756490c1588b5f0c530c84595422d9912103c0748f07237a08b2255c24b022a3f843d083bf893a000208ac45b067a495c1f181a726960efc08a449d8f2218a224ac837207e2b320d2cfe1023e1a04074819f034a165c7fb80db20b60d74863424b893a092c22284ab27422d3413c86130f22524c32a8653153603d45bf424b893a327c13c922f08c21a0c1af824b283a1254465464f831a475224ecc9f04f20b9c220849c86bf198c3ac835e8b03010c7f9453f840e12c6a0e849d91a6232a24acee113590f3e3cb903f117a3202158c3cf056111963cb8c8287d740fc54843df8caa26ca1e5c09b039216021dbc45922d109ee15d827a86fb101c85f42d1880e05aa166c011001a06ea15dc2bb0eca171215dc4d509c2138c66c427d99d64b942678cde84f7503c674426f80a61272135c1130775092633e85c30c0d000e001832300061b1c1f540ed91f61b22075c0ed0eb203aa116c09b045507de0e880a1278506c62d4860f0bad05760ae84510cea507c3ed819b0f1e1fac40c4153880e24ea068c86b0d81000e068800317e6054c168831d07da2f845a583d3173e093c3bb87811b6103465bd8153245e2b3c213800317e60c745cf844f05660fb42178453064a0cf46cc934f16961df458a86590492241c40f8851036207dc16780bf01a203ac5ff41f7864a0954213831d07da08b413e826f04f60a5415d816d0eba07dc166826a8363000c5f98153063a2e7c227842f1b32114c19283ed269e2c54124890710a20cf43be825516f648bc5678427056606c41168e4d059e0b2c0688bfe849341d48d4878d0c9e30020d8d22f159e196419e8b9f089e0a541be816d02fe1dec3e291c5180206bc9bf81b1022643949c08c63012a332c1248bf882a72f1c1688b4b07b21cf40018bf302a636741f38be10eee45f41e58b1482a72d2c5e38b7b009a054c56742d180060c945f942cb8a3e5282135ce6519ee43940a5826a85770cf422983ed045a0b2c468934914ca1d0460382ba85973a0c767827b059a33e40a78d3a81d7198c075425587be0cf49ae872b253a1c3400e41b781423bfa0d8c0eb028e0b2a0a9c78502ee15747988362823b07948bc8f2d0a4612441518153029e047425c923504aa020451a83b6823b45e479683730a4612441518153029e076431384b10afa)) (q (ReplayFast.packedGroup 6 0x2d5a069c01103060e3c06940db81b6069c00a86830522166a0dbc44f10a501fe1d2807f033e151c115407f88ba08447c1817d00fe190416841a78892036a08cc8af279103fe2ae881f119a18643a6839c81b703fc336850f01b503fe98f81a701fe45f44a28ab081ff1a040d38f450196194408c866d036e115c30c8f830d12063446588cd1dc222dc07f91d507322a8c5598c53061d06de3288ab1040e1bdc30584be834f19b47a280cb088a1074285415b87d2489a0a0d03f1db607ba08cc6511e8a032c0ad855d084a207440f8ee110fe23340d2814105ce032c3288119088a08842338efd034e0f1c1ea86690d12182430b81b68233494c21e81a924aa119c1e3866d239a3e6c3c686090366076404d8118836f06dc0ec80a3167d08860f7939116c5056e6438f451fc236441108abd15462a540ad8ab28283321c00a823904aa3d146448fe11b2210f45f48b6b172205045e6425581964bf45d8423983be19ac30585a901b605dc6c880e9031a0f3c5e58b6122ee2074410881f10ba22c4466862d0d09088606d80e9031a08e443e83cf1522108c41b8ac104422a9a11cc5c91dc21252110c3c91f4d064e3f087d10fa61bb407c4189866a0f341d340ff87d62a5207dc2cd28063d1c07f40db9e8a032a066c193079d03062288375283e1b4c48685290a5a0d3200ac34b002a036a02ac10926e900761f78433067a0d6423f92a9031200a200ad22f1e8a00745738619002a00743288451190a12c402a878d0db62a5200ac01d086a0304210866f0caa1a2446a888724d20f1c466881f1da64f4401a903b015a232c7728ed102b205b40c68061090e110c176834b08f603ec2e48015019903ee0cd88190abe08843b140cd932e09ca060c66f0caa1a24465801d018208e412a93f48183007432a80c104aa5002060c435067a0f8c22c8213019a1b6c9e185ee803b3d140608651003a095453d86191e8a03ea00ec619003a3d14060817b8ca203ea00ec6190182194412d866d1e761a2446588cd116e207c86e8f450cda11641f1833d086a1a0c00e831d0fc22c147c086630ea205ec13083bb26fe06348ea8b06803b3d1400e8a2884b703047a286510cda3cec5138edf063a2bfa00ac33d08b2217c00a87c90775030627c86510182095430c8451190a3b7c716878d1562063400a4255863a007618c801c8183186432a84511dbe12c40604239867a0f8c1db40c18cde195434488cd103e109c0f092711c5a0184a3f80c082bb507c53740fb8cda03ea066c25b26fd0076917861904aa007421a82391e8a19445138651086a08e450f8435047219bc3448a3d119a207c4658ee502ba50240668edf05da24540b88273a79e001495542558c3248bc12a866f04e610d440588cb1dc2007411c91c90cde3cec41b4273886a007411c8273086a007411c8655085109ce9a38a9084ab007421a82391e8a194412a866d090109567a28ade84730cf41f18213278502de05b82b481f711141d8401d8c3200741f6922f04aa194407d83e30cde08e212ac0fb003a0f1c1f683e3245e186433784430ca209cc34482c511aa107c44383c51e7e2a4207dd22f003a0fb41e38f450c3203ea11ccedf197503ee33686510d122354443846b15c24e7c514407b809e46ba00ecf45003a07640ed817f030e03ec21a821300f606b41cb904f0d661c444d38ffc81f700740ed84350426186407d4213867a4aa423f874680f706ec236807b042500767a28609003a03ec198845504aa061c11c82fb1f6e523418287310a1213dc2be42fb9ffa4d541bc836720d20c149b593d684ab1a0c0e882550c4617a42f6873126aa0c1418182fb0afa4da42d24255859a11b49da8fb7206a523207dc65101f50076304868308b20cf4954843508fe1d1c1858295273a39340e8818d035e189c198825508f21df41cc8383003a1e3483987190a2a161434688cb116e32021c1c435067a09841828f5105f64cfc1c1447f83d613b2236cffd26aa01ec0dd904f002241b21bbc37721690f1658d8b1912c22a12138c0011b0e17546f4425184c20f1202ec05d04e24ad412844299dbe2d9a1cbc21326a90bae9de856f275e2624a3b42e9899a3aea125c50d0ab108a62e484ac82bb109c32a81f2808f011c2ff410d8ca612c206dc02304520452011c13105d20454065813100462c4c06d922f16f22b34159842721ba207440f839708fe2f7a06dc0cb022a04c40118b1317fa2de406d844d0cde2b3432a810d02ba213a086c6550b7629ba06dd1df05c501564cf8a908047045406d813100aa0bac2268653021a092c86e86191c5a505c76f818d0f1a008c5b3424b8cde194c40f88cd28e1043622686191c5a505c76f818d0f1a008c41b40db82620154065922f01b60c8c5418ae721ba207c25240db803e2a0c5168ae70b1611b202ac13101b60454086844d00aa194430c8e2d031a505c76f878d00462f6a0aec8cd103e232c7728427281207cc05f824a821b036c08a922f0ca2007c226866f03c210a42dd8a430c32213c15984271dbe49c471688cb10e20434770815c885318648a08a2281b704c406580da882b026c3b540db8a422c4402ac3ed0852165c28f90110cc6128408d811701b600a43a38557013601540e881db06f610542f145219622007c6ad85118c3219b45168ae709033cec541445b883e) (ReplayFast.packedGroup 6 0x54333917902da290c5af86190f0a213c8a088cb119a2d544578451238a3b7c18c85c105c62d9c58f85a70cfa017c18683e707b245840ee91270e39021e04380c102f6477c0428651008245e4796816d017e2dd42288785032647145b8814916f1021e02080868183010404380ff1531021e00a8b5e810b036c0208ae680af19f4023404180821944060817b01b600540428087009a45e49308f2d02da05f405f80e10846015c0f0866f0c321e1442788cd113e214445793c905c6188c7068da51c121f0c70282c708ee372c1da83cd060e02c407184031a9606bc1048d8880af108c05f86510c321e1433684f301c60f9c076858b162203c406f8057076a0b8c2d493c90f22471445688b3116a22bc1fe8ee1116e215443288f5059e1f5c2eb80f70f7608cc7d640ed8f0a03b48f182e3119a188c0d7885110c2076407b80a715b503863288afd0c3219bc22886890962232c18682e2810f021402080db002a021c070866f01fe213c4658ee1283e0c3456640e181fe2a0a043caaf15fa1864241408582f6010432880c101b60054042804d22f205b45168a510c321e1404383f1014e0c64524844d09e6471452c8a6f0c46414a043ca510f0a1864211917902da194451c822f07b20d842288a59238a0f9c53786231c6502160608087008219bc42788cb1dc202140ae40878182036c00a811c810b0c34465404181b6021c042817b0082030400a804d1e5a45e40b686510c322c343379141109e232c4668861115e2eec3c2817306c6038408282c881c34504070810586322e5a070cee11dca02fc3418b2101c2115495583e70a7a1b8c08285a50aed03b6328866b0231021e042817b00820054076858d0ca2185c3378685119e203c46688af11963b941ef81e122f205b479680bf010e108c3c28f0902e60d042478451026e4aac9e7822304e5021e2c68087022a0c6459540ed82f601048bc816d002a0134042858d0c2e194406080db15fa19b434288cd01da22bc9e482e281db194430b917902da3cb405f819301da041c588411982325222083d17902fa3cb42c680f1034604dc56d83f1012e038c12e82af07821c3405540858182021453440c589720922042c17b0082030406d801522f205b479680bf032605f417986670c3219445168a51010a1614a13886301e21d543a880ed0f0a0b442798a3914de038c1f881a304ba1bfc1e040858c3219bc8bc816d1e5a02fc0c9817d0ca21a1446588cd1dc222bc07693c914de29ac51c80f1034641d409b83f10f1a48cc07140418c32010400a8bbb01fe2b12020c1290ca2163424b817b01b6005415a81e10cde0f7c34288cb119a233c77288af05f6108c18285c908a24aac9e7947f020a041c5538173026e066c40c83190abe2a341188179010a123c0628040860b1634328866f0d0a232c7708497283e2b3217dc58d092e2aba15ac6510b1a125c541412981820054328866d0d12233440f8a510aba288a08eca2501fe286a066c2cd03a1030630c817b0182005406691df009a45e4796816d054602fc04a8149023a0c9439881290f0a064c2798bd516820f9c7fe4129a3be2d140768bf4823b477c5e081931775033606680ff018205ec00a878509e620dc1f381af064a04a45468ac50e6208bc1ec87231c6a45bc74240cd819a03042e480150cde194455789c707e903360bd80c101b603348ef91791e5a05b405f81491622064c58640cd81b605ec060801515fa03341f381af064a04a45418adb161a05dc07640cd802a036c57e854501fe29e2060c17b085e033429380db002a1a0c15a91791e5a19b40b680bf05f60304182878509e604745ef4305a2f205b432983048183078432980c117890bee8bc816d0ca62bf45898785279222d4432832506c62b6a066c17b056a45e40b6842d23be036c34180cd05f60c2c3c284f3023a2f5a185c651060b4f248d888ac85f7477c3288b0f0f0a4714227831d15d9033600a817b085a477c06d8683019a047619283e7063a0472168c5a90cd61e14228941f0f2247144838909121a05e44578f39113e16f48ea85d723c6064424540cd974a2bdc0668bbc856b0ad407f82d106ba2b32168c2b502f6036c1688325063a2c4c3c28177132a22b445a8ee110ca0d8c56842d194fe1e14192831d14e629dc162c3d90ef10ad606d801515fa2abc00a86550cde1a244658ee1283e2f1214bc161037509ce08281070d6105ce3c285ad02e643f2076c78507b21c8c076836284c306bc77f4149a2f23cb4151809524c2035c2e1817d06e6188c35583b5096a144c28b814909ea0a5c3f341938ca6161c24686170326233434286310c5e127a0c9c875115e18d20bdc19302f60054341859a832719b44278193119605ec34187e123b21d5490f801504e619940f291b104c10a461f483b88327036c58581932865098610381a78a3e03e20c9c4f101b6232c46a888704c23b84278827302f619940f2843b002a1a0c28f8193040e1c940d3426191aa221c1304273a44205ea130c015152e2b7212dc61d176d09560d08028847311441118272844319543298a7c82f705ec06d86190ca20054110866f0d12233440f8015158215745da417b82f609543288239002a116c5af42558ca2141c00a8aae8473110c297417b81b618640bd422194f603fc57a4211831607a484741a7935a)))) (q (q (q (ReplayFast.packedGroup 6 0x79421d917924c2487c8ec817d0dda1e2c1a28f6d056e0af436b8029067207349544037806e007c01180dfa2fe11543ef91f72846479c18a914d039a0ce201bcc71006e1e44011801f0d9e05e406f8afe82f3528c071403798e200dc7968023009a049e19880f1803e17241ac83e9024e03c404b92a917d612a41484127803e0d6421d84590cc217240f286d721363db405a85b3130d00de011918b0cc210dc07a820102da00dc5854023802a008c5e340df879a1e1430786712319008e01185c9002a1dda011c015003e008c1138b148047008c8bc817d07ce10b400f85c903ca049c2e592a917d60d147dc812d01bd049e8bc816d002a470c5ff40558f221ef2020c4452435008e00a8671294a010200fc1272446007ca11920f251e022a00fc179003e049c91180551e5a45e40be8b7d0cc2079457481e1088a19c42e4879100021dd433c802322be2dfc28e870880ab01540bcc5c9024e462c256405582f2049c911801f00aa2bf20bcc1272446007c5284131802a2f1a093c015003e049c0828101148d049e0988015024d04c600f922f002a293c02a8afa82030054080410d802a0404515935914ad007e00f810d026104de1e682f08263005400f81278b924c7c3bb410da31608a2083c0152949010609b8a5e803f31c4020801f020e1994862817d1e6e17240f28022820f00545cf8015162a015406dc01514e1007e02080db06961f7c00f40db802a45e40b680db1732470c57740db802a2ffc227917902da11f2020c5c900820e9433281e501960a142aa8b5d0045032e00a8bf2808345e40b680408187456c9fe4041806e2c145758657036d00de228847d17d9008e28f86790b2a193438f8c6c803f45642a9401581863d1401b801f002a030c18a868301960d7c00f801501860c5401180db0caa08c40208107026207743cb84a6820f008c5164041803e08c4011801501860c540208a28819700dc1ca8230806f007c1188023002a030c18a80370d06041c53d8a1b01960d7c22282210411041e1189359106e036e00f80150186032e08381a2803f007c3058230803f007c06586550cda1a244658ee1046240fc5d580c325d20ac457e40cb803e00dc557401f8c32007a01ecee50471007e011823118e208c401e801f095900f606d80370ca219b434488cd103e232c77080c325d2507c39d4037807a032c01b40ff83ca0eca01bc037088a07fa020cb05280e3dd414740378326030c02081230ca208c43358131006e1a2c4658ee1062a501a065c651071608c201bc0c300820adc341845901961acc4c180368197049c33382b7086e079422c81071eda2dcc102822504be04b413f403d804600f406d81e5018601041188123064e030c7728ee101963c14a0f8a24807b008c01e80db80820c54061403d8696199c0f286830fc2487c8ec86ed007a09e453781a70b3500f690f91d90dda0d2c3c5877324b20b9c4658ee51dc20104061803d056e00dc22c80cb935a07a2061c10d0186321c06d8279045e04342e481848187066c061813302f208bc08680cb01fe2a9a061c22f021a032c11880c303e908c60118178845f113c0ffc02303fe01020cdc19b021b008c086420994fa29e42c5846483eb31c4522410d83ea2bc4227810d0a2207fe32884b104f104360c981f5003e2bc42278b13021a2c420fac35d02f107a691d8a2883bb20dc5818a59090e2f420d1c43107c611fc094833d052a4aa4120419b8a6601020c9c0f50081007e00f804082f73c4c000417984f2010206fc0df04fd05ce33e86dd0ece011a0b7c0b511b5057638883c082932a4c5b440d3a4aa08d40d480d282831e4499e41318b162c4208acffb22d607fa07fc5a90c260e7207bd22123421cfa072c1a11b2503863ac902081873644114402380820c5c01140b7976a17f45d5402380820c8c011814100821a0c3f080b701ca045406180f7176a1954210866f1ff250c40708585178a10e412940c388a2030a05bc04101ca045405b8131089e030a05bc0b715f9039607f814081b30364072822c818712ac0a0402380820c5c020832300463cac34187e1028219540208149096203dc5f38bbb018631d45fa4149804605045868be708420c246c88bd48047010418b802306460102011c66d00821a0c3f08c7502821954099861d02e61a2446588cd1dc2207c01184511c5a49c4a0f80f7029205745da41499dc23b9432a81df084a07d4a0d8223015a00d40b78148804719b434488d5110e232c7708b0b152e26b40118afc82e7187433681410caa010405b86891dbe23544438a970965030e2fe86550962108433681df07ae2a5c8498ccf04ea45d443e80c3019e05bc030901f0446002a0aec655084250c47fc85870c2203dc12d41498d9a00120a0c0410646050209ac5b10269050602091a11582050454181490082141c32980eb159505060a48d911fc220dc0a08acc829305742218aaf008203ac5658653029212c407b415d808202dc5414149862e010209bc60f114104a61f1821280bb00c402e4037886e00da08ec67123a9046630482ba820f07a42da403d83ce00f2082c115170103de1a5802281db079c37a40e18cea0da201bc1e5006d037e20985e6818313f424940b7862e032a043c7a91c31021677281e108a24aac05b88708083021c0bd80c103ca021433786510082) (ReplayFast.packedGroup 6 0x6de00a8a5e835b005455a41a7802a2f3a0d1c0151801066e00a8b14833300545274193802a2eca0c2c01516f505ee00a8b2282f3005455f4173802a2ab20adc0151695053600a8a36828700545cc413f802a2a92096c015173d049e00a8bfe824700545674119802a2f82088c01514cd043e00a810f178a2f1c046920f1755043e00a8bc7021b19dc310836e81ff00545e3866101fe2f1400e80f9232d03fe00a8bc70cc219dc31086a306de00da07cc015178e0ffc57e87df006d02de00a8bc71e8a521c5c1828b178100de01b8bc5016e03d600a8bb508a219d45e38a51004e2abc21086590b263b545c18b5f06262cac1ed9301105a21f47da8bc0816f00545e3865f2326188433b91c10b462f045dd861b091a02dc55783731bb502de00a8bc70c4219dc8e08bc10b462eec246861b016e06bc2a4805b8dc2126a01bc4512352016c5da8037027e2aba02dc015176a11448d48907115e183c2d485c9178e197c0599221087608045e0816d0cae16fc246805b1775037e2c88f2881bb19d41a940d982f60372058c0b1028a0d3a062cc6b2571030e3308f01004d02fe03984bc816701dc5e283d7016501de3e38076816b173c4c8800080070054001407780ee02d400a800300fe2abc5e28afd0f2203441ed8628816b0f5c63880b383022b32048c015000601fe2ce80d880ef01dc5ad8a8f002a077c00184450f2219c48d48909121a3ce441785a90c1e196408e885b0bae063428e84a301d219e42ce87a715b901de6388b78804f00741719261046a004c00e82e30c42521c0099179016a07240de807708763cb4330801d05c6079433b9193004649842a0864d0b5e009c310828d213602cc05f80c3018a05cc2fb81ed012201fc07183d10f263a0473884db1d0d02460488837176a1e4c1e6861b1d0103160538330817f008c00e82e3002619dc8bc80b5037a0a3479693d324c2198414280a92326020c0f28541017e1614062878d0bee160c3ae80df01f2111407a87d881f303d483a8b0a81eb242c407814281bf008c00e82e3002645e405a81bd051a3cb49e992610cc20a1405491930a8200741718a61088a008c23786610cee0794062878d0bee160c3ae8edd0fb103160ad832c816b007417181e5002619dc330919300463cb493085410c9a16bc21d80b509d61e2c0df854d28ce0a1405540b580263cb4330843b00460074171919301be06fc2a6867728ce02d40f292610a8219342d781ed0189037670480dd1c21037e00980b51e5a198400e82e303ca19dc8c9802324c2150432685af03da4964062c0c50f3e0f72048c091179103161f48330816b004c21d8f2d0cc2007417181e50cee464c01192610a8219342d780270c42076405a81af0bea17cc175807f97461f7203bc01d05c645e40e581bd09d601dc06240138026037c3f0921f24b202aa009d179003a0b8c3f0921f23b21bb400981cb037a01fa009c0230fc2037c00a82f30e7e001c90e801281df43841e040df8876199c00e82e30c461f8490f91d924b244cc376810f0db21e2a06ec7ad000102d6796926122f205f41da80b50c46199c0f281d90bf2146418085168027004c53340c581563ca43a4409384f6046404985c509b23a9a049c4e527b901fe3c585af0ede427203bc0a70475017e00a8a4f07ae297a011c023062a0074171805f0c420e84011405f80ee017c011858f003a0b8c38291791e5a1c5c0be80dd00521a541f3879b03b206643b480730db901de98d8015004603d438b8f2d003a0b8c02f917902fa03bc0e581cd0c4601fc39885a50b1e17ac92c90cb0ed215f403b8cb9169501fe18f802280bf007417180231e5a45e40be80ef0d5603d42d280dd0cce163c0f2867d0972031432385791fd603e498d4023803e05342e88019004607ec0118123056e007c00e82e30cc2188476c80bf029a06b48c98585086e08040f28717050a464425c81730f361e6412f8fef062602ac36f8081227e020c03f805f015610dc15b81e51fde1e3438b8123012603fc06f83db07ae2caa07fcd650e462cac33a861b233d017e0a1823d101a017c56a4093886e0adc0f28fef01263e8c06f80f196760f645da4093847a2cd203fca6101263e6403f80df9cfa04442618e74812708f4519407f87ae0f6c5174023803a0b8c00f814d035a10dc33082011db218840f287170a66464427485af0046030c94782db037d008e00e82e30c4205340d68ed909d2191c8c881e50dfe3fac91583ab0331007e08380da803b007c7a28023244601fc00f810d003a12ba03fc023244610cc00f82b7024603fc0864023803e008c06f8037824e008c04980f5003e01fc01b8f2d009a04b456e841f1de20f441ed8af301e22b4a096c09301ea049c02680231e5a00dc2e48791283e000448787a1110e03c444b9301162d049e01b801f012601fc57a802301ea3cb4026879120ea242479c9393024e2e82049c185025a008c33085c903ca10ec8bc8f2d051a426c0be93d3016a19e432692a10b663fa435b8771012606fa096c185006e008c00f85c9025a064c0bc84ac825b008c33c801f0cc21724350812d0959064e0a680190ba2198421b82011db2037434e81cb039a0be4055831305be3ff45954185850a008a096c67908b219840f28437056e05347b684190032097c09685b30ac609fa0bcc4590cc2)) (q (ReplayFast.packedGroup 6 0x191415c84151ea608dc91f81a1021e0dea08ec0030296053c0aa81cf023a058c15c401b8006197c19081550296053c04a83230272006c1f981cf02f6058c32082b9082a0d0c07c413983960e12078c15502723f7200dc4390006055432f91930296053c191801b038a04ec0b187d50572496420a90730342038610a80008037026c05184390112000c0aa865f2326049c0af81d50c12006a044d1b90936405401c401b864603c421c81550296053c190831701c2006c3bd81bf0a9e065c398808881e32ae45f286a91759022659d803706b63e8c1ec8d6e80371cc400d87c301122e3459a8be5058a2eb2044c0f10111039e21c814f02aa039c1c0872d0a9e0fdc00dc01b0081059e31e890482c718f46ca413b85ca0b640a5814f01360c5c19181630c7a18fc15c8415045604ea0b1c2e505b2000c0a5814f02aa0c5c1918fdd0d42190c32282b9082a04ee0d0816727f9049e00181550d4e07140e5814b029e197c21c86a50fa61f4432086430eae0b6405e841502d648fc1a3878a823b026c04a8f5302aa03e40e7863b0c821a8400140db8c420236560806915990106093808d00822fb432f8162811b049c0b78127011a04345fe404181b62ff45f68127023a00dc9118acb0842111433891a90f22243c020888707b64e842b58b4516ea0c4c5cd40db806a049c08e803724462b2c5f684210c4204ec588918b25fa49545ed8b9b02060f443c98001088e19645a28ccf0b220fbc06d413b824e047401b9223159610842fe867517b6164c0d7833d07c62e6c85190450f1a2d141ed8040823b0d2c08e812717da04340938bed027605be9078bda82772ff4a518b1103fa0624565411d806e049c09d811d159619840b1c06924522ff209dc12708c2030c09e8aca823b07b409380b301d7188482a40db82da372c0ed85b71f923712034c06901b601a422184211dba46a2034c069088a03aa06fc5a300ef18940bd406981be000c2e48077150616a430781df0cb2108422286710f2246a41ba89090a3a197c21a8f390bae128c034877b0cf216742bd833f0236045c3a38d7906fe0fbc56d4069888a46a44848f39023a183c33885a90f22175c03487f1120e22bc8e287bd0b7a1eec1e883db032a1bf426286c281d746a44848f390836047206fc003244631c401b40db8006197c1c280030b3a18240018673088631c401b9223086a18942d4879123522b144838909115e3ce49c9811d0bae20dc0c684a307c60cf433c80db159603ac7fb840103ed036e2d48657091a1b4c2de816d071900d606f8035003a288a01ac0df01b600d4516834914c2108409d8ef081bf29bc01a8a2d24b6036c32f8621232606a492a9487284203b43d1856914d629a437080df0c3612341758ea7013a3e6209dc035145a036c1e8918b14b100d606d813b006a288c00e8162806b04ec01a80db0c1a483c52c413b806a298409d813d144504ee01a834b004d00d606d803514c204ec52c935902c70434537413b806a298490780da806b114401b89190276288c2fe8a5902c628e41ed88f701a221f43c687911dca3b8453792ab0cb2424c66786db006a02b43668a4882c7058c52180370276288c2fe8a5908420f848df816d0ec24c9a0b1c13b144617f452c803701b605bc51c84ff14924e44921816282df04ec511845101b610fc9d0816386a229aa09dc0db244600da03fc07f000504e604a809b038a072c0a7814b0275047e0278e3880ff3f840d2807f04ce45cc33d81e70b3a322408f80e902de0ffc1168721081a10140e081c702c604e43ea94671fea24b209cd259226612f409c417b8cbe1a820b7c59d0e420e120b1ca0b02de0dfa0a1c2132375044e3c9921881bb187c2cc80dc8043044c0b1812d02b6062c0bd8143000e11d401083d9029a00da0bdc14300420c540bd418b8286008418a811907a605ee08081fb1b39058e0b18112829b04a414a4143863a11dc00380da80430c7418a8455028611dc2398c43000e05340bd8009284a47bc3788cbd057e00820bdc74503fd050e18a81431ff6459c8b58e3f02f6001c23a8bdd02b606140918037018e05dc6848d070502322a0bdc315028647bc18e81fe82c70c7406d4143863a0672089c00303d2001c0f48101025a11dc0f2813f02f6041408983d902ee3572089c12d08ee05ec089800d008a0144a46926d1ff9044e082812d02f60f64096847703ca04fc11281dd08ea11c40f4817b031600643d2816302c20b5416c82d70226344411e948d01923e7c6c0824b0285062e0c581e5844a077423881e51e5a45e498d82d706ee008a112c12d05860caa096c319044a04b205cc51f0b2a19e405c422586321f7c217867906de216431085aa81730bf405c857e8443165432e85db18f9086e9fb90c705f9082632e886283ff47dc06d405f833a041c02f419d8202036a098c19d1685043e22f82dc81ff1cc40ff8e1481f3070c1e540f78b22419207ac4590f36094201bc131006e2bf405b8349176902de23080b7155e009c07c80f6816f00dc57e80f5178a02dc7f08a50816f00dc57e8131016e03d6098803715fa462c0468baa816f2f1431080b6806f043c01b80ff021e03d207fc10f176a03fc098821b0165005600a8288840b005477341ff802a516a0fdc0150e79001e00a800683eb005452b41e9802a291a0eec01516a5) (ReplayFast.packedGroup 6 0x120b5c4cd000905a6265800482cb1324002415b898e00120acc4c500090536261800482931304002414589ce00120a1c4e5000904fe2708004827b1c8c002412782aa049a09bc3e3029904d62818f6482630f8c0a140ff8a1a03fa076c1450b01018e03180ec825f0404123412b82024f9a092c67106e902e605c82ca82471ba4137411989aa0012083c32900360cba057c0af0fa502d605a947881e703cc0834111950e05dc593410582ca05a40e940938126146c00240f181e20012067c005019e23cc10541018cbe007a07fc2ad0e61039e00287011bcd03463778fae81971e4453740bb8a32041400240b78a2a039c002409b85d60012003c48d000b0014003810d000e483c05d4007804e026c00381108137009c19280fe804f1f7c00f4005800a2f9a00ac40b1bf10016002842101962b12002c09b016e2c3400a802708c2030c00240b78136032c5628027002a29a458686750bfa164c5ea8b971f6a21f49808a97168213fc05b40cb804e005423080c28137009c00a84610186026c562802714d21c1c020409b958a005432f80270b2a04bc0418a69172e3b5c5b840858b2a0884852821b2071020e3ac843901964292030c4450a61009e00a859d002a197c8c9809a802b000c23081110202009c5628003027a0052005d1f30005001656285fd0cea10840ef844508c2196409e800b0d82424c0688ccf04ea2e4c43e80830f221e3c0ba81711dca3b841118207255619dc310846300c202b439c856d0d9a001419d808480172b14210844508d2196433a842103be111443e887f1dca3b84111881f25564f3c8d491cd27a207cc056806102b205d40058392820f28747a68aaa81e70cdc52640cf82d6033c6b984e51aed033e26f84d91af9032e43180f3011102ee208879117a5012e9178022807b09d466780cf10fa056401e40218176106200fc003006a001c00f84770095007e00f8119020e068c0018035207e243c44381230042007c08c80cb020207bc01b4123820e068c001801d003e046481f890f110e0494091874f0195049617681070346000c00e8125003e046481f890702461e5c21787a102560c7c29b815a82570bb40ef801f0232112c0c2832b0566109c18787f3006e0ccc11f8202824b007c08c93590335041e00181070026066c01a801f0232112c09283f90042032c234810110fa00dc01393cd0302048a092c19b006a049401080ca824b078400f81190896040401b8335083a3ea40f74107820e000c01a81090026066a083c0130336007c9b38118803f000c01a80070fc2000c229931f0336007c01b8107006a04ac0918023024a0082095c035263e066c00f80370262008200fc101003d041e00f83e7020d049617b818481f3025407c4105832e06840ce81a519c103de35b8488818f197428f898681070b0c0418a21018e2b0a076c7032115034e7a68149018e2aea041cf4d1441017e24c92d91ddd012e083801f800600d2009d17d1fc2004c310801e808f48bc0134013802606a408280ed0106027402f925502da012c8c59253087a034c07b867f02f615a430180470e1a0bac562865903b9020e00992550352020a02fc0ed24a6103492a81a903a6485402f4105875a004a076cfe125fa45f4197404ba5fa06a4009918b24aa04ac3c1812524a61034069948701ee3f848be804b03a6485405881e304b2027409f8105026a03b430d8db681db2c240764135966a296c5c68c7b049e34a42db8d2a820b041459a8a5b171a31ec2ad41058c3635ac29280ed8eb62e3a025c1a90026462c92a80d3290e03dc7f0917d0cfe090c076863703b20f1c08281e3009604fc09a8aa914962eb45d780c9091a04da09fcbcb17921ae45588a53019204de30d8d2e826b0cd431b94870bba15a430180470e1a0bac5f18a5b157203241b54105802649540d48011010503b6009925503520114041c65f01d9017e04e81e2802745f47f080830026017c92d813480bf020c97e805f02f2041409e805fa2fa3f84041801300be4bf40b98445027e1074233887d026e496c0d6417988821084041917d1fc2017c233887f103e041c2ae81988107020c0d492550486074a041d255010640447f092fd024a078c12c809d22fa0d2c02f8101002a08140db81e926021c8c441884b05060934127875303e903de0d486e101ed04d60c981790c1a069a07bd255024a078c09a925b01ee06ca0ebcf7d093601240eb41dd88424bac0f941a58342132c67941a1832e067427084c919c5067627284e305d1065e13e92e509ce134475a41958c763e520c5c405262d062632f85cc81cf039c37d89671eed05be903800282d7325464c84d71935057e3d0813b800204e63c88604824f052c8558371177d043e2f292a081e31cc404940df8b3a000a048c0030cf2037a00dc00320aa0c5c190801b0006189439891a70646036c04880f117ce2cec3108bf1172a2c2c1b6810f17a10476894940c821f1aa408783e3006d03c631287310c42026c0348b490e461674078410fa6aa3ff487291290e6903c66578df7099a13646f68ddd21ca44a416940e78df6039c26c84c119c5039e66c84cd1d2d026e0348bf68037000c0aa865f2326057c04d80b30035026e09380a30136047407881cb01cd03c608e80030cbe03c421c81550296053c04d8095062e0c8c0bd81630c82))) (q (q (ReplayFast.packedGroup 6 0x1ca488c80f700a306fc203905e802f002c03b80030c4a18845858609002e114402880550f0a00da02acbf10f2246a48c087ba80a31ed40208bf1235216a432b80071f61005e0058077161611445f886730c1200dc3c28054801f000c00b800f0c42014403a87a10016038203ac0030c42189430483c7003602cc1f787a1088a01d4055807d0b3d02ae54c8a89028204f203ec0012152171a03ac01b03be0f1c7784051802e003c0e69178801f000c007867701be05ea007c017000602442ce800f01420aa404983e50175003e00580770056003c24d80f0801f003c00682cd03a61d1c1f94021a0aa000a00bc00300ee006c07180a101d600842d186250d1e07640b082cd0376005c03a91f50e25008607580e30142000c010807d00a2488c8f8801b014223e4001807d00ee014406691790cc21a7434981ef02ae0a8c25d804d01560aba066c2cd0306074203ec07703b2076c03e829680a301dc00180a1019a23e400d865f02de1a74349808111e612f415786bf01ae01440f780f48103003408d80f4804303ac0718115010205bc001865f00ee0284066800b0636006c34e8693016e117c3d0829f252204946238e19042a02cc21a812b0f0e446435e80fb03a205fc63383770b66008416040fb80ee006c07d412580061a7403b80cd00160494059801b00ee10d40be816d03a203ee07d930b02ae046c0dd41258f421bdc585821503c20644020852b0a6a04945f8417d8036077c3d0875f000221fca55814082bf32dc6f380a582b637ca040c0030b3a45e408a80e3014201dc07580cd016e0a4c0e0817d014a148c040411581d6038c050800300ee07640ed8161037601d406f88f08043008432640e381d6038c0aa80a30e62025400d8e4902be072447c84bd047a1acc8b140e381d6000c0f2862501c61cc403b81150005048635f86b328ce02ba08ac0cd0b3a02da071c0030b3a002c08380eb03e631640058107000603ac0f286250036038c33c812123e203d2071c0eb03ca002c08380030c4a23e400d86930242038c07ac15701ea502a071c0eb03ca000c34c86250e6201dc005801b2446045465c80e3006e2b6c59d81b9169107ce03b801b03a204840ab917901f507be03c81170ae21d1c014817d0421033624d8f7d019907a66d19415007e33520c7c18f1d3205ac66d418f830a063a0f2c1d901d601dc0ed8161037601f40f281e90e6224fc05d41e98006168c1b9851283cb000c0ec807703b605840dd8075003603ec2ce815681d703ac00141398f4200041698138827b04f49d083db0f7d078e0ba8caa80ef037c03b41df8842107c54c41c382ce32aa085ccaf038632b203fc1b50d36042c03f41c98392077c6ee81491bd9077e0c081691bad07761f1833d03a207dc050840504d507266f48dd902b237da0e1c199194d06de654814d194d068e0008f171ba21ec470441a180021f743d887af1c05007600e82e283233a8c75c815b19dd059e6fb819b1bb104be0978166831f33940a48cec82cf329c6578159195104de33c8133218e4242099c6791fee39047df4131a15a049a029c1b300a6177a097c12f1bba056c6f6412f82ea066c6eb4129843a1c0c0318737107a21142b98e30824f23e41e0407f9bba06dc7014077800619ec03b807e81eb1c542ba84bd011b500c0ab403d8cc200748ca82e28013002402080030636006c21a865d0b420cf41f18131025204dc3578e4d0aae15643e1816680130c747a2831b05da006c099803d011a2cec5608b0b0cea114421a833d21ba20747728ee1041a083c83a941f24060634081878d17e21d74004408d8266006c176831b1e8a0c7401e8435088a107c19e831d1e8a0c6c7878a8d011a2a0c9d083db0cea21f4770907524061e343ae86cb04ea040c0c6800981ea1b5420b864b00121d143a1812e807b2c7c5b78ae715320784221865b0842121456483db0cea00f207cc71527f1035e0e881db016e03ec7e08c3320fe055a062c42b1b3102b631080b2805700ac033c01f039e51aa015c1a3035a019c01581cf039203e46b18e0301f216e42db8e11287e3772033c01f0386073c39880a309f614340ca93bf040e02d407b9060805706b4015801f039e521c724402b818a06b406b801f039e019c0d9802b00e6431c6328679290e058c058857e80cf06b4398402b818a06b400f81c3039e00ac0938384805706cc1e18001040e06a408585690056174c0cc8d82805701cc054802b0786000447c8d891a9636dc0d08d19031e0644056821f0d5a019a0d9c1b31bda380c0a68ddc818b03140ef410b821606040cc8df48217376c09f8dd8818b04cc0e481cf035a1cc400f94871c92309433b80d70cbe3e3406281dd036612dc72b85610c9a16bc198843902164a120efc01f039e197c1c2803483bb358c70185b71bb906de08c8df6836b38346f381991c2906ce0d981710332375a0d9cdeb02b2376a0d6c3a9003d06a670185d31b15069ea1085990fc9069633c82f482a3431c08b8cc681f304f456d40d7803e030c0e486610402101c80c81cf02a2035c0ca80f88347070c00f867b1f06117408341a191f2395c0da419d81ee23fa002c4dd0009066e26f80048333136c00241978b1200120c9c61b0009061626c80048303135c002417989c600120bbc615000905d6269800482e713440024171899e) (ReplayFast.packedGroup 6 0x1884a43802307d2075c0d940878ac217dc923942e80ef007c004802300a202741f481af01dd01c603b801f00e2008c0d78621290e0fa40eb87b91b8901de00f8071035e1884a43802307d2075c6ed4071803e1884a4380070081008e00f8621001206bc01183e3267607649088071129a52640834023803e1884a438009035e01dc0ec92d11f3e484433080c3004610b49f84077803e1884a4380090cfa06bc1f3802b03a63df403b806b0136159c2b48331020e0adc22c8311075e0e8c300864916e501de00f8621290e06bc01581d31efa03c2035c73107d2000c02e815d0e51018e0bc81650232334a030c3e90055017639880031e5101660248088807f1e84065800080671f7c0614023a446008a018c73100063d22017c1a7108200ba00bc1970081000e02c801700060aa437586e90dce1c9c13682ab052600cc66e8eaf1cbe390c018911510663bd47d090431d6200fc74d85690ace41f402e8eac807f1acc35b9031205a01da019c6e70dd61ba401980b90156018c65f8ce7007e4454035806080c7028400f406190663bd47d082a1206201dc68083870b924b4a019c6e70dd61ba42b48567012200cc0028e210ad21b9c37586b300c601846e140639ab235547ab808680c3018c0308dae8123324c0518cc8810f018402e8dc280c320f47ac91151c490176381806321b634fa02cc727002e000c15486eb0dd21b9437386d104da3a4471d8e731d1a00fc155829319a2396c0ad8e770ad2159c6ab81291d1d005e00180171c01000e00f80030dce508a001c0030552005c37286e70fc206fc20384051bf21a7404380f70b2201440d782990775000e15480170dd61ba437286e70e4e01740018da3003e082409584eb03120164048806106ae00da030ce6b019a34b202cc12b01fa00dc02c835706aa01846bf405981fa04ac73d806100b1024675080cd1a6901e60df801e80071a743f0842f0005017637286e7012a007c067812b09d606fc0c487df05561654048859d01e60a4c07e86eb065a0bb405e86d10f6e1eac6478d271a5634e403c805c817b03f43738d2081231024202859d05521bac37486e70e4e0aac149832d017a02442b48c2a817b0d5c05e8ca0819f177400f40cd8a72010204ac72705521ba41558094817b523c0028d9e814b01546ec403980723312050c0a1014a152a055c0ab19fd02e6731815b199102ce0568cad0a96056c6f540ad836e00140b98dd6812b372c65280051b89024604a809081573abc0ad8ebe8147334467e8cff19ba32fc031803f1ded02860508173000a3a6a050cce7029a337204ac09519b60534672409582e6001474c40919d523af40ad8cf480fb085c0df4079870e164203bc06b01a901a60348e9d19aa05cc749406980d200140ad8eb280d3337c0a68ce8807339740ad8e608007000c01c85a480c3006c0fc81be80ab32ac0ad8de8802f1c9c00b804d8082065c012c00900690086653816b1bad005e374801f0dca1614104400f83921a740d9400b8386002c6538181195d002e0a18ddd030a059a004c00900d2006c004801703be000c007865d0b42464c03b80611625002600792210006003c32e85a1232601dc005802117e22c2ca0f89091e724e4c5e88009020e19e40124021809a000c007865d0b42464c0058bf10006008400580db283e241c4578995006d013603b800b161500961f7831b001e000c21a80210c4a19742d091930a3e0cfc08e8831028e02e200bd221001f008406f800f002e01e4012816f0006188402680b3038e07040d580550c4a002c00d873100fa02dc06788f927f204443598245197101f602a80030c4a126489d92d90de6055c00186990c42002c3ea80f7080e1014083830307790096007801700f201540018625004a05bc34c8731016e126489d92d90de6055c001862100161f5407b810706060df203ac18f1d6e33b40ad8ea0804b01d400186210c4a23e400d9179039a0f0438c907301ee00943ce40758006189431088f900aa006c03a84bd0e3249641be9467037d015600186210c4a00ac04a81c51c92015403e81c9011b0f0c093407da4da06741e04055829e01541a193ad0829015600186250c42052c0e2802b00aa392c7f64079802e003c001801b067a0f8c03c81550146025403e8621038a072c72481dd00aa020639881c880fb02540aa814f0296000c00d819502c601f420a874701c901f61f1833d017a0a1c2078409278606f49c74079801e000c911801700fa0f8c00181d90356076c3a381af00f2168c7ad81510e62026a03cc3e3000607640d581db0e8e058c0d283e303b2076c0c381af012201e203ec00f07c6000c00b86250c423d6c19e800b0e62041c097805588b223e49028fec802f003c001801b01420fa4028801724460cf401086251eb6015406f80b705260a7c948843502560dec59e81c1078101560018625014201441f488f900aa3bac2ce807991f2000c00d8075097a19e407a8719022e09541e0407580f2023202ac01b000623cc2ce8679010101463108260809b07042489018802f003c1f480a10006006c00b80550c4a1884056855100a201d434e80b7009a23e415740758006003c02a801723e202b2028c003001e0154312862107d2006c0284055802e0284001826123ea02ca00bc01700410146149929100aa1c3492c805080ab)) (q (ReplayFast.packedGroup 6 0x3e0c2028219219e007c0068027016200e40d6800503160a74083403981b60864006832c804f028402592d6803f00b406b802d01aa00e400f80270036039a013c05b0369007e013801f005a00e447c80bf00e6431c2b4827f13ba00ec72481b480771acc35f802d0396073c05181210872051c6a2878a80732444016c009022200b200fc009001a007c083402d819a037c00b8e00803f007c013c0e3005604a42518388803f029c01383e9011a009c053806b003e0fa40ea81b322421cca013c01f019a00341038097014e16ac3d08001016a23e42b38f6b0ad206a43d682ee803f003410380a7003e0f0c045401f814e007c488808f01cd007e053802700c6007a013c097014e23cc040400d821a052c06f809f0012009c01c800d004207145b2802d055602040e4402d80421cc49af81c9017e1c54034400d8072009c0a580df00762444073800d004e052c01d81c5013e037c08688f90ace15a4098802d0b5500ee05b800d0296037c0868039025e23e49aa80270012027c01d832b018a317409d403b8296037c01c80b7025e159c0138111021a15a447c800d0012029418f812d01fa24d40148077007600fa05bc14b0072009c06f80710e1e057a01cc14b01be00e494380f6811f035400d40398296037c01381110071019e05c8dc921ae0f0c0478df68043008409e800a807304d400d8039009d0036004809f0296037c08683f107ce019c398800d065603dc1708138801b1cc4872826504c61acc0069065025d02ce0708010814b0434004801c813f115401383152416044407940998012081a049cfdb026500be017811f017502260048c6b097a23cc35993f3012602c4021813680a7038c0498053094600aa027c04f0111008601080a4812b038c10381c504e101be018811a80c7044400d404f80c605ac0a18dec8023026c02783fb237201bc008800d021d02266f481e31bed01d607c80748103380470a81810286379c13b8cb680ff147c07082a5023501de0a9885880eb44c480583e5186603ec7e0809b20fd01be2a192d880d32efc0434063995e05a46544021804205240c28ca8808b0114038405581c21584326405181aa0f92027c089018e013c83286b70d661ad42d9403981c60f92014c0a301ca402c2b0839080371414724401581c202f2002c009000a02e400a8017038a4b640e18dd92012015200ad2d9002a001405c801b00c6072200dc015000a02e400d92910391006e00a80050172020417082c304da006c00280150172007e15581c88037001405c8017002a03ac05b86e51e5200c40388711032215e437c8c9d00721f0c32380750c0e006c1cc88331dea1e5412b401b83d218cc6d14015803e006c3878017000a02e43a292d91bee02e400a81c3039e4bd200fc0050172002400b807101c602fc96c81c2800b4b640028071003e1c3c0284005a5b206cc01492d9000a033a014d2d90f86128c01483c301b1007e038870f250e02e403480ff003d01a605c87c30dca3ca40d1400580d2001408540698172042c0a2819b00ed001670180051bb9018e00d807080a70464059402f80d2018c034802f19ae05246704051812a053a022c70b02822444385811b00a242dc09181db05521cc2017c06902d6061474a402b805200ac053809d01c6024424d4029808a00bc0158053054e038c0538097013a00a405681b480531584077872f005207ac2fb81a080af038c0484053808a00ac05380e303650116155802a805f00ac07180a701de030c155807e8057038c077802f005604aa017c11501c601bc03980990046015c0d9402b81c600ac017804503aa027c02985fb034204f6387807080a7027c398802b013e038c029402f822a038c00480a90a1a00ba08ac115001204fc0158dc6822b0a6c004813f1bda1ee414d80e3001204fc0248ebb022a35ec0de93fb027a140480a814c822b03bc0718009027e0a6c75d8049005605b41cd81150f9a05363da8ebc827f012403984ef0151015e301870d00ad046608c813f02a104660a6816502323a5a0a6ce9f029a3ad20a8c0b302e20664749406580ca01c432387e280cb03bc038805d00c9053e6ed8deb029237d2059c0b31d3a3a540b48ea6816702cc75981591d8102ce0a481811d75007e059801e806700cc00f407d80fa007a007c00f003d01fe03f801e807b00f400f4137826e007a099c133003d052ea35801e810b021400f4147a366007a0a0cfe3003d031e063801e81bb037400f410d821a007a09ec195003d04ae0bd801e8253465400f41278bb2007a092c54b003d04762aa801e823709a400f411785fa007a08ac365003d044617f801e81f740e400f40f7a3ee007a07ad18f003d03ce2a9801e81e320c400f40ef8cee007a075c693003d0396348801e81c7188400f40e18cf2007a06fc625003d036e33d801e81af166400f40d58b2a007a066c6a7003d032e351801e81871a8400f40bd8d3e007a05cc69d003d02b634d801e81571a6400f40a38d2e007a050c661003d026e32e801e812b02546f4814d1bb102560b281191bad006e00d94668123521c00f408998fa007a017c02f003d021e7ff801e80ef152400f40718e62000c3944051815a32b46f5815b1bb5005e00b80348047007c310867d02f601dc011801f00a202741f481af00d60224043869b00e23852044c01f035e) (q (ReplayFast.packedGroup 5 0x2a0c210874b10fe207c01080090081001e5858005800a003400c80070132002c553801f26e9002e006800701320064560941f26b231c44878837006e221c27f93011519001e0058007106d002e00c800d1582110c1e886750225001e0088022800b00140d680010122001a004c0010121001e00681ed0012005c00080410cb6002c0078907121a207c41781f1279e05b4003400fa83e41d404c879300462d82005c42700422074770941f20ea02643c9802317a100260058040800f063400d4005804a06b40c98439035a040400080f5000a01e4020801d0012346403d80070249002608081ed0002010400a801d000a01e40048065073e014a004c04d001205dc6988089001e00ba012c1110cea00e400880270f22507c9ba890902063ce408b84a30361002e222802480130024005402780120e62012cbef004900866378024803f0424012401d81920092007c0090086024a001c0e10002030c00785650ac24a6400e80450005003e070800103ce193400f85b3033e003c082401f81c2000406580050186079c35b86bf10de1264038807d0ad2000a00ec10100bd006e00781d280330024019803c802f002406980348023114406e400b801a081a001c1b30003000400d80df01c6000c00580b9004201d4027400b8202021c06a80030002040406f801b018204bc00e80288007040406f873100e2000c09e86bf002202bc00b92870015005e016801181be04f405c801100de3d92008c0df00360082005c01b01be057a000c0df000200c409e811b1eca006c01080b902bd000606f801b0016004400b801d01c6028c02a80190002127406f80e30022002c051801b002e007402a80190ace15a447c800d1e3e0f041f48106803b300c622819b1879005e06f80e300a1004600580b90036037c00e8cb68017005c06f801b01c6013c00583e501c2004462081431805005e06f801b01c637dc0048017188a013c059800a8037071400d40198be200643ba401d9c2a05d46f9400f835a003c251802b11f20f0c1df80610781003e007805d0012006c0068603016a081a007c01f0036024402d800e803700240068047003e02ac06f80e3003a00ec013801b009209dc0688117023a021497c806d06263f9a01dc0b901be038c006803121ae017403f80170129009e06f801f001e037c0718009003e01cc8638027013a00ec00b803e8077003402380ab01d602e407d8f9100763fca01fc01f039e037c0718066804f01cc06f80e30012007c0e780a9008603c400b8066803b03a486780db1f0610140138057024e007401f80ed00b203c201fc02701b600ee093803981360354041402781b6) (ReplayFast.packedGroup 1 0x80130009000600080050012033c00380ad035a000a003c00d000e1e8458e8098800f4c7c002c005001a001a002c019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30759 : (runProg 6 (evenMask 217) (s30759,get4 s30759 0) p30759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h76 h80 h88 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4603,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2238,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z139,Z3616,Z139,Z139⟩,⟨Z1009,Z5068,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6642,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7716,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z299,Z3875,Z299,Z299⟩,⟨(R u88 Z1179 88),Z5253,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1857,(R Z6883 u64 64),Z1857,Z1857⟩,(R u49 Z2587 49)⟩,⟨⟨Z491,Z4270,Z491,Z491⟩,⟨Z1357,Z5516,Z1357,Z1357⟩,⟨(R u103 Z2028 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u42 Z2956 42)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4758,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z6126,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u76 Z2275 76),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩⟩,⟨⟨(R u76 Z184 76),Z3674,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1029,Z5106,Z1029,Z1029⟩,⟨(R Z1763 u106 106),(R (R Z6779 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2483 u80 80),Z7745,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u103 Z336 103),Z4122,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1239 88),Z5330,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z1906 109),(R (R Z6943 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2637 60)⟩,⟨⟨(R u76 Z541 76),Z4346,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1385,Z5587,Z1385,Z1385⟩,⟨Z2071,(R (R Z7402 u16 16) u80 80),Z2071,Z2071⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨Z61,Z3503,Z61,Z61⟩,⟨Z926,Z4803,Z926,Z926⟩,⟨(R u29 Z1555 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z7525,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z255,Z3735,Z255,Z255⟩,⟨Z1091,(R (R Z5144 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1819,Z6807,Z1819,Z1819⟩,⟨(R u113 Z2513 113),Z7797,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4166,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,(R (R Z7068 u16 16) u80 80),Z1954,Z1954⟩,(R u113 Z2720 113)⟩,⟨⟨(R u76 Z595 76),Z4431,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1410,(R (R Z5621 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u42 Z2159 42),(R (R Z7421 u16 16) u80 80),(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,(R (R Z4855 u56 56) u120 120),Z980,Z980⟩,⟨Z1606,Z6406,Z1606,Z1606⟩,⟨(R u109 Z2359 109),Z7597,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨(R u88 Z1134 88),Z5211,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1835,Z6849,Z1835,Z1835⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z434 65),Z4212,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1332,Z5443,Z1332,Z1332⟩,⟨(R u103 Z2004 103),(R (R Z7194 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u63 Z2805 63)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4516,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,(R (R Z5698 u56 56) u120 120),Z1441,Z1441⟩,⟨Z2217,(R (R Z7449 u16 16) u80 80),Z2217,Z2217⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z741,Z4675,Z741,Z741⟩,⟨(R u93 Z1486 93),Z5986,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R (R Z7471 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨(R Z162 u12 12),Z3620,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1017,Z5082,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6694,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7722 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,⟨(R u88 Z1183 88),Z5263,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1861,Z6911,Z1861,Z1861⟩,(R u49 Z2591 49)⟩,⟨⟨Z502,Z4278,Z502,Z502⟩,⟨Z1362,Z5527,Z1362,Z1362⟩,⟨Z2043,(R (R Z7300 u16 16) u80 80),Z2043,Z2043⟩,(R u126 Z2990 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4773,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z6206,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2297 45),Z7490,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z190,Z3690,Z190,Z190⟩,⟨(R u88 Z1033 88),Z5116,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1788 u39 39),(R (R Z6784 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2487 u80 80),Z7751,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z343,Z4130,Z343,Z343⟩,⟨(R (R u88 Z1249 88) u120 120),Z5347,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1925,Z6961,Z1925,Z1925⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u76 Z545 76),(R (R Z4354 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1391,Z5593,Z1391,Z1391⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7407 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,(R (R Z4822 u56 56) u120 120),Z933,Z933⟩,⟨(R u29 Z1565 29),(R (R Z6333 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),Z7536,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,⟨Z1112,Z5160,Z1112,Z1112⟩,⟨Z1823,(R Z6817 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2517 113),(R Z7811 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z383,(R (R Z4174 u56 56) u120 120),Z383,Z383⟩,⟨Z1304,(R (R Z5404 u56 56) u120 120),Z1304,Z1304⟩,⟨Z1962,(R (R Z7074 u16 16) u80 80),Z1962,Z1962⟩,Z2753⟩,⟨⟨(R u76 Z605 76),(R (R Z4454 u56 56) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1414,Z5653,Z1414,Z1414⟩,⟨Z2189,(R (R Z7436 u16 16) u80 80),Z2189,Z2189⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,(R (R Z4864 u56 56) u120 120),Z986,Z986⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6494,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2382,Z7688,Z2382,Z2382⟩⟩,⟨⟨Z287,Z3818,Z287,Z287⟩,⟨Z1140,Z5222,Z1140,Z1140⟩,⟨Z1845,Z6856,Z1845,Z1845⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z447 65),Z4219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,Z5455,Z1342,Z1342⟩,⟨(R u103 Z2010 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u76 Z1447 76),Z5719,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2222,(R (R Z7453 u16 16) u80 80),Z2222,Z2222⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),(R (R Z4680 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z6022,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2247,(R (R Z7476 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨(R Z166 u12 12),Z3641,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1021 88),Z5090,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1735,(R (R Z6733 u16 16) u80 80),Z1735,Z1735⟩,⟨Z2466,(R Z7731 u64 64),Z2466,Z2466⟩⟩,⟨⟨(R Z324 u39 39),Z3923,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1200,(R (R Z5281 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1865,(R (R Z6935 u16 16) u80 80),Z1865,Z1865⟩,(R u113 Z2605 113)⟩,⟨⟨Z530,(R (R Z4300 u56 56) u120 120),Z530,Z530⟩,⟨Z1369,Z5536,Z1369,Z1369⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z900,Z4788,Z900,Z900⟩,⟨(R u93 Z1531 93),Z6238,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),Z7513,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,Z5127,Z1042,Z1042⟩,⟨(R u103 Z1798 103),(R (R Z6789 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2505 49),(R Z7768 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z347,Z4143,Z347,Z347⟩,⟨(R (R u88 Z1253 88) u120 120),Z5358,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z1936,Z7009,Z1936,Z1936⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z550,Z4373,Z550,Z550⟩,⟨Z1400,Z5602,Z1400,Z1400⟩,⟨(R u109 Z2122 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z957,(R (R Z4834 u56 56) u120 120),Z957,Z957⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6342 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z7549,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨(R Z1117 u24 24),Z5194,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1827,(R Z6838 u64 64),Z1827,Z1827⟩,Z2522⟩,⟨⟨Z392,Z4194,Z392,Z392⟩,⟨Z1316,Z5420,Z1316,Z1316⟩,⟨Z1968,(R (R Z7080 u16 16) u80 80),Z1968,Z1968⟩,(R u126 Z2768 126)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4475,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z5659 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2198,(R (R Z7441 u16 16) u80 80),Z2198,Z2198⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z4894 u56 56) u120 120),Z992,Z992⟩,⟨(R u88 Z1641 88),(R Z6529 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7695,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨Z1161,(R (R Z5231 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1849,(R Z6862 u64 64),Z1849,Z1849⟩,(R u113 Z2555 113)⟩,⟨⟨(R u42 Z466 42),Z4235,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1348,(R (R Z5469 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u103 Z2016 103),Z7248,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z693 u16 16),Z4555,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u76 Z1456 76),(R (R Z5739 u56 56) u120 120),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2229,(R (R Z7459 u16 16) u80 80),Z2229,Z2229⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z776,(R (R Z4696 u56 56) u120 120),Z776,Z776⟩,⟨(R (R u93 Z1499 93) u125 125),Z6062,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z7481 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨(R u76 Z176 76),Z3647,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1025,(R (R Z5098 u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z1759 u106 106),Z6756,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2473,Z7738,Z2473,Z2473⟩⟩,⟨⟨Z331,(R (R Z4033 u56 56) u120 120),Z331,Z331⟩,⟨(R u88 Z1232 88),Z5315,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1869,(R (R Z6939 u16 16) u80 80),Z1869,Z1869⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z535 u12 12),Z4326,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1380,Z5554,Z1380,Z1380⟩,⟨(R u103 Z2061 103),Z7323,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,(R (R Z4795 u56 56) u120 120),Z907,Z907⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z6306 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2313 109),Z7520,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z5138,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),Z6793,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2509 113),Z7774,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z4152,Z360,Z360⟩,⟨(R u29 Z1267 29),Z5368,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1943,Z7020,Z1943,Z1943⟩,(R u49 Z2693 49)⟩,⟨⟨Z557,Z4386,Z557,Z557⟩,⟨Z1406,Z5612,Z1406,Z1406⟩,⟨(R u42 Z2152 42),(R (R Z7417 u16 16) u80 80),(R u42 Z2152 42),(R u42 Z2152 42)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,(R (R Z4845 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1590 93),Z6358,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z7586,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨Z276,Z3767,Z276,Z276⟩,⟨(R u88 Z1125 88),Z5203,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1831,Z6842,Z1831,Z1831⟩,(R u49 Z2526 49)⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,Z5434,Z1323,Z1323⟩,⟨Z1973,(R Z7157 u64 64),Z1973,Z1973⟩,(R u126 Z2780 126)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4495,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u60 Z1428 60),Z5675,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2211,(R (R Z7445 u16 16) u80 80),Z2211,Z2211⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨(R Z1655 u80 80),Z6578,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7707,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R Z1172 u24 24),Z5241,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1853,Z6870,Z1853,Z1853⟩,Z2575⟩,⟨⟨(R u42 Z479 42),Z4254,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1353,(R (R Z5495 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u103 Z2024 103),Z7257,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z714,(R (R Z4573 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1470 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2233,(R (R Z7463 u16 16) u80 80),Z2233,Z2233⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z721 u80 80),(R (R Z4606 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5970 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2239,(R (R Z7468 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z141,Z3617,Z141,Z141⟩,⟨(R Z1014 u24 24),(R (R Z5069 u56 56) u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6658,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z7719,Z2435,Z2435⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R u88 Z1180 88),(R (R Z5254 u56 56) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1858,(R (R Z6886 u16 16) u80 80),Z1858,Z1858⟩,(R u49 Z2588 49)⟩,⟨⟨(R u76 Z496 76),Z4274,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1358,(R (R Z5517 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u103 Z2029 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z2961 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4764 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),Z6146,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u76 Z2277 76),(R (R Z7486 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩⟩,⟨⟨(R u76 Z185 76),Z3675,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1030,Z5109,Z1030,Z1030⟩,⟨Z1765,(R (R Z6780 u16 16) u80 80),Z1765,Z1765⟩,⟨(R Z2484 u80 80),Z7746,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z340,Z4123,Z340,Z340⟩,⟨(R u88 Z1241 88),Z5335,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2648 60)⟩,⟨⟨(R u76 Z542 76),Z4350,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1388,Z5588,Z1388,Z1388⟩,⟨Z2074,(R (R Z7403 u16 16) u80 80),Z2074,Z2074⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,(R (R Z4809 u56 56) u120 120),Z930,Z930⟩,⟨(R u29 Z1556 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),(R Z7530 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z256,Z3737,Z256,Z256⟩,⟨Z1095,Z5148,Z1095,Z1095⟩,⟨Z1820,Z6809,Z1820,Z1820⟩,⟨(R u113 Z2514 113),Z7803,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4167,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z5385,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,(R (R Z7069 u16 16) u80 80),Z1956,Z1956⟩,(R Z2731 u125 125)⟩,⟨⟨(R u76 Z599 76),Z4450,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1411,Z5638,Z1411,Z1411⟩,⟨(R u42 Z2160 42),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z983,Z4859,Z983,Z983⟩,⟨(R (R Z1627 u16 16) u24 24),Z6426,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7604 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z284,Z3800,Z284,Z284⟩,⟨(R u88 Z1135 88),Z5216,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1836,Z6850,Z1836,Z1836⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z440 65),Z4215,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5448,Z1333,Z1333⟩,⟨(R u103 Z2006 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4518,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u76 Z1442 76),Z5708,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2219,(R (R Z7450 u16 16) u80 80),Z2219,Z2219⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z745 u16 16),Z4676,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),Z6002,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u42 Z2243 42),(R (R Z7472 u16 16) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨(R Z163 u12 12),Z3632,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1018,Z5083,Z1018,Z1018⟩,⟨Z1712,Z6714,Z1712,Z1712⟩,⟨(R (R Z2459 u16 16) u64 64),Z7724,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z314,Z3884,Z314,Z314⟩,⟨(R u88 Z1184 88),(R (R Z5264 u56 56) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1862,(R (R Z6917 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z510 u106 106),Z4290,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1363,(R (R Z5528 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2045,(R (R Z7301 u16 16) u80 80),Z2045,Z2045⟩,(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨⟨Z35,Z3462,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),Z4779,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z6210,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2298 45),Z7494,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z194,Z3691,Z194,Z194⟩,⟨(R u88 Z1034 88),Z5118,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1789,(R (R Z6785 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2490 49),(R Z7758 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4134,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5348 u56 56) u120 120),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z1927,Z6964,Z1927,Z1927⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u76 Z546 76),(R (R Z4355 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1393,(R (R Z5594 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z7408 u16 16) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z4827,Z934,Z934⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6334 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2326 109),Z7537,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨Z1113,(R (R Z5161 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1824,Z6829,Z1824,Z1824⟩,⟨(R u113 Z2518 113),Z7824,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4175 u56 56) u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1307,(R (R Z5408 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1963,(R (R Z7075 u16 16) u80 80),Z1963,Z1963⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨(R u76 Z606 76),(R (R Z4455 u56 56) u120 120),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1415,Z5654,Z1415,Z1415⟩,⟨Z2191,(R (R Z7437 u16 16) u80 80),Z2191,Z2191⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R (R Z4872 u56 56) u120 120),Z988,Z988⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6506,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z7689,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z288,Z3820,Z288,Z288⟩,⟨Z1146,Z5224,Z1146,Z1146⟩,⟨Z1846,Z6857,Z1846,Z1846⟩,(R u113 Z2552 113)⟩,⟨⟨Z455,Z4220,Z455,Z455⟩,⟨Z1343,Z5458,Z1343,Z1343⟩,⟨(R u103 Z2011 103),Z7220,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2893⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,Z5720,Z1450,Z1450⟩,⟨Z2223,(R (R Z7454 u16 16) u80 80),Z2223,Z2223⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3408,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z772 u80 80),(R (R Z4693 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6026 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2248 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R Z167 u12 12),Z3642,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1022 88),Z5091,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1750,(R Z6747 u64 64),Z1750,Z1750⟩,⟨Z2467,Z7733,Z2467,Z2467⟩⟩,⟨⟨(R Z325 u39 39),Z3984,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1228 88),(R (R Z5299 u56 56) u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1866,(R (R Z6936 u16 16) u80 80),Z1866,Z1866⟩,(R u113 Z2612 113)⟩,⟨⟨Z531,Z4314,Z531,Z531⟩,⟨Z1370,Z5537,Z1370,Z1370⟩,⟨(R u103 Z2057 103),Z7309,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z4789,Z901,Z901⟩,⟨(R u93 Z1532 93),Z6270,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),Z7515,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),Z5132,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,(R (R Z6790 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2506 113),Z7769,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨Z1254,(R (R Z5359 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1937,Z7010,Z1937,Z1937⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z551,Z4374,Z551,Z551⟩,⟨Z1401,Z5603,Z1401,Z1401⟩,⟨(R Z2133 u106 106),(R (R Z7414 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3530,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,Z4838,Z958,Z958⟩,⟨(R u93 Z1580 93),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),Z7550,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z269,Z3763,Z269,Z269⟩,⟨(R Z1119 u24 24),Z5195,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1828,Z6839,Z1828,Z1828⟩,(R u49 Z2523 49)⟩,⟨⟨(R u88 Z395 88),Z4198,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1318,Z5426,Z1318,Z1318⟩,⟨Z1969,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1969,Z1969⟩,(R u126 Z2769 126)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4478,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u60 Z1422 60),Z5666,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2199,(R (R Z7442 u16 16) u80 80),Z2199,Z2199⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5057,Z993,Z993⟩,⟨(R u88 Z1643 88),Z6542,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2395 45),(R Z7696 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨Z1165,Z5235,Z1165,Z1165⟩,⟨Z1850,Z6863,Z1850,Z1850⟩,(R u113 Z2556 113)⟩,⟨⟨(R u42 Z469 42),(R (R Z4238 u56 56) u120 120),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1349,Z5476,Z1349,Z1349⟩,⟨(R u103 Z2021 103),Z7249,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z694 u16 16),Z4567,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1461 u124 124),(R (R Z5743 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2230,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2230,Z2230⟩,Z3334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z830,Z4751,Z830,Z830⟩,⟨Z1500,Z6078,Z1500,Z1500⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨(R u76 Z178 76),Z3649,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1026 88),Z5102,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1760 u106 106),Z6758,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2475,(R Z7740 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4034 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1233 88),Z5316,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1870,(R (R Z6940 u16 16) u80 80),Z1870,Z1870⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z536 u12 12),Z4332,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1382,(R (R Z5555 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u103 Z2063 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z4800,Z908,Z908⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6309 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2314 109),(R Z7521 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1077 93),Z5139,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1810 103),Z6795,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2510 113),Z7776,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,Z4154,Z366,Z366⟩,⟨Z1278,(R (R Z5369 u56 56) u120 120),Z1278,Z1278⟩,⟨Z1945,Z7023,Z1945,Z1945⟩,(R u113 Z2708 113)⟩,⟨⟨Z564,(R (R Z4406 u56 56) u120 120),Z564,Z564⟩,⟨Z1407,(R (R Z5613 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u42 Z2156 42),(R (R Z7418 u16 16) u80 80),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3555,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z967,Z4849,Z967,Z967⟩,⟨(R u93 Z1591 93),Z6378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2338 45),(R Z7587 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z277,Z3774,Z277,Z277⟩,⟨Z1131,(R (R Z5204 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1832,Z6845,Z1832,Z1832⟩,(R u49 Z2528 49)⟩,⟨⟨(R u1 Z414 1),Z4207,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5437,Z1327,Z1327⟩,⟨Z1974,(R (R Z7188 u16 16) u80 80),Z1974,Z1974⟩,(R Z2783 u120 120)⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z4498 u56 56) u120 120),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u60 Z1431 60),(R (R Z5676 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2212,(R (R Z7446 u16 16) u80 80),Z2212,Z2212⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z5062,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6606,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2412 109),Z7709,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R u88 Z1175 88),Z5242,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1854,(R Z6873 u64 64),Z1854,Z1854⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z480 u12 12),Z4258,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1354,(R (R Z5499 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u103 Z2025 103),Z7258,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2946⟩,⟨⟨Z715,(R (R Z4575 u56 56) u120 120),Z715,Z715⟩,⟨(R u29 Z1473 29),Z5802,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,(R (R Z7464 u16 16) u80 80),Z2235,Z2235⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z722,(R (R Z4607 u56 56) u120 120),Z722,Z722⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2240,(R (R Z7469 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z153,Z3618,Z153,Z153⟩,⟨(R Z1015 u24 24),Z5073,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6666,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),Z7720,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨(R u88 Z1181 88),Z5259,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1859,Z6904,Z1859,Z1859⟩,(R u49 Z2589 49)⟩,⟨⟨(R u76 Z497 76),Z4275,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1359,Z5521,Z1359,Z1359⟩,⟨Z2030,(R (R Z7298 u16 16) u80 80),Z2030,Z2030⟩,(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4771,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u76 Z2286 76),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨Z186,Z3677,Z186,Z186⟩,⟨Z1031,Z5110,Z1031,Z1031⟩,⟨(R Z1786 u39 39),(R (R Z6782 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2485 u80 80),(R Z7747 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z341 103),Z4124,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1244 88),(R (R Z5336 u56 56) u120 120),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2651 u56 56)⟩,⟨⟨(R u76 Z543 76),Z4351,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1389,Z5589,Z1389,Z1389⟩,⟨(R Z2082 u120 120),(R (R Z7404 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z931,Z4815,Z931,Z931⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6326 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2321 109),Z7532,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z259,Z3738,Z259,Z259⟩,⟨Z1101,(R (R Z5153 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1821,Z6810,Z1821,Z1821⟩,⟨(R u113 Z2515 113),(R Z7807 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z380,Z4170,Z380,Z380⟩,⟨(R u93 Z1293 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,(R (R Z7071 u16 16) u80 80),Z1957,Z1957⟩,Z2734⟩,⟨⟨(R u76 Z600 76),Z4451,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1412,(R (R Z5639 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u42 Z2161 42),(R (R Z7434 u16 16) u80 80),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z984,Z4862,Z984,Z984⟩,⟨(R (R Z1628 u24 24) u64 64),Z6434,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2364 109),Z7618,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨(R u88 Z1136 88),Z5217,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1837,Z6853,Z1837,Z1837⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z441 65),Z4216,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5449,Z1335,Z1335⟩,⟨(R u103 Z2007 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4532,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,Z5711,Z1444,Z1444⟩,⟨Z2220,(R (R Z7451 u16 16) u80 80),Z2220,Z2220⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R (R Z4678 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),Z6006,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 Z2244 42),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z164,Z3633,Z164,Z164⟩,⟨Z1019,(R (R Z5084 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u42 Z1723 42),(R (R Z6716 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7726 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z317,Z3885,Z317,Z317⟩,⟨Z1186,(R (R Z5273 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1863,(R (R Z6932 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2603 113)⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨Z1365,Z5532,Z1365,Z1365⟩,⟨Z2048,(R (R Z7304 u16 16) u80 80),Z2048,Z2048⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R (R Z4780 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1529 93),Z6226,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2299 45),Z7495,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1035,Z5122,Z1035,Z1035⟩,⟨(R Z1791 u39 39),(R (R Z6786 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2494 49),(R Z7765 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4138,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R u88 Z1251 88) u120 120),Z5353,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z1930,Z6984,Z1930,Z1930⟩,(R Z2677 u120 120)⟩,⟨⟨(R u76 Z547 76),(R (R Z4356 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1394,Z5598,Z1394,Z1394⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z7409 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4829,Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7546,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z264,Z3759,Z264,Z264⟩,⟨Z1114,(R (R Z5179 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1825,Z6830,Z1825,Z1825⟩,⟨(R u113 Z2519 113),(R Z7832 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4176 u56 56) u120 120),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1309,Z5418,Z1309,Z1309⟩,⟨Z1966,(R (R Z7076 u16 16) u80 80),Z1966,Z1966⟩,(R Z2757 u56 56)⟩,⟨⟨(R u76 Z607 76),Z4470,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u60 Z1417 60),Z5657,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2194,(R (R Z7438 u16 16) u80 80),Z2194,Z2194⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4889,Z989,Z989⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6510,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7691,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,⟨Z1148,Z5226,Z1148,Z1148⟩,⟨Z1847,Z6860,Z1847,Z1847⟩,(R u113 Z2553 113)⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1344,Z5459,Z1344,Z1344⟩,⟨(R u103 Z2012 103),Z7240,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R Z2916 u61 61)⟩,⟨⟨Z671,(R (R Z4538 u56 56) u120 120),Z671,Z671⟩,⟨(R u76 Z1451 76),(R (R Z5721 u56 56) u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2224,(R (R Z7455 u16 16) u80 80),Z2224,Z2224⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R (R Z4694 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2250 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u76 Z172 76),Z3644,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1023,Z5096,Z1023,Z1023⟩,⟨Z1751,Z6754,Z1751,Z1751⟩,⟨Z2469,Z7734,Z2469,Z2469⟩⟩,⟨⟨Z328,Z4001,Z328,Z328⟩,⟨(R u88 Z1229 88),(R (R Z5303 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1867,(R (R Z6937 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z533 u12 12),Z4318,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1374,(R (R Z5538 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u103 Z2058 103),Z7314,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z904,Z4793,Z904,Z904⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6294 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2306 45),Z7516,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1065,Z5133,Z1065,Z1065⟩,⟨Z1800,(R (R Z6791 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2507 113),Z7770,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z354,Z4150,Z354,Z354⟩,⟨(R u29 Z1255 29),Z5363,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1938,Z7013,Z1938,Z1938⟩,Z2681⟩,⟨⟨Z554,Z4378,Z554,Z554⟩,⟨Z1403,(R (R Z5604 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u42 Z2150 42),(R (R Z7415 u16 16) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z959,Z4839,Z959,Z959⟩,⟨(R u93 Z1581 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),(R Z7556 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z270,Z3764,Z270,Z270⟩,⟨(R u88 Z1122 88),Z5198,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1829,Z6840,Z1829,Z1829⟩,(R u49 Z2524 49)⟩,⟨⟨(R u88 Z398 88),Z4202,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1321,(R (R Z5427 u56 56) u120 120),Z1321,Z1321⟩,⟨Z1971,(R Z7094 u64 64),Z1971,Z1971⟩,(R u126 Z2777 126)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4491,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1424,(R (R Z5668 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2209,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2209,Z2209⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z5058,Z997,Z997⟩,⟨(R u88 Z1647 88),Z6546,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7699,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨Z1851,Z6866,Z1851,Z1851⟩,(R u113 Z2557 113)⟩,⟨⟨(R u42 Z477 42),(R (R Z4239 u56 56) u120 120),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1351,(R (R Z5477 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u103 Z2022 103),Z7250,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z695 u16 16),Z4568,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,(R (R Z7461 u16 16) u80 80),Z2231,Z2231⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4755,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2259 60),(R (R Z7483 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u76 Z181 76),Z3651,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1027 88),Z5103,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1761,Z6766,Z1761,Z1761⟩,⟨Z2478,Z7741,Z2478,Z2478⟩⟩,⟨⟨Z334,(R (R Z4035 u56 56) u120 120),Z334,Z334⟩,⟨(R u88 Z1235 88),Z5322,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1871,(R (R Z6941 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z537 u12 12),Z4334,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1383,(R (R Z5573 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u103 Z2065 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z920,Z4801,Z920,Z920⟩,⟨Z1553,(R (R Z6310 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z7522,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨(R u93 Z1082 93),Z5142,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z6800,Z1815,Z1815⟩,⟨(R u113 Z2511 113),Z7779,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4155,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5373,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,(R (R Z7053 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2714 113)⟩,⟨⟨(R u76 Z593 76),(R (R Z4408 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1408,Z5619,Z1408,Z1408⟩,⟨(R u42 Z2157 42),(R (R Z7419 u16 16) u80 80),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,Z4853,Z970,Z970⟩,⟨(R u93 Z1593 93),Z6386,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z7589,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z281,Z3793,Z281,Z281⟩,⟨(R u88 Z1132 88),Z5209,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1833,(R Z6847 u64 64),Z1833,Z1833⟩,(R u49 Z2529 49)⟩,⟨⟨(R u1 Z420 1),Z4208,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1329,Z5438,Z1329,Z1329⟩,⟨Z1975,(R (R Z7191 u16 16) u80 80),Z1975,Z1975⟩,Z2787⟩,⟨⟨Z618,(R (R Z4500 u56 56) u120 120),Z618,Z618⟩,⟨(R Z1434 u12 12),Z5693,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2214,(R (R Z7447 u16 16) u80 80),Z2214,Z2214⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z5064,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6630,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7712,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨(R u88 Z1177 88),(R (R Z5243 u56 56) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1855,(R Z6880 u64 64),Z1855,Z1855⟩,(R u49 Z2578 49)⟩,⟨⟨(R u76 Z486 76),Z4262,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1355,Z5510,Z1355,Z1355⟩,⟨(R u103 Z2026 103),Z7266,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u60 (R u42 Z2949 42) 60)⟩,⟨⟨(R Z718 u80 80),(R (R Z4576 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2236,(R (R Z7465 u16 16) u80 80),Z2236,Z2236⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z724,(R (R Z4608 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1485 93),Z5978,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2241,(R (R Z7470 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z160,Z3619,Z160,Z160⟩,⟨(R u88 Z1016 88),Z5077,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6690,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),Z7721,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z305,Z3882,Z305,Z305⟩,⟨(R u88 Z1182 88),Z5262,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1860,Z6906,Z1860,Z1860⟩,(R u49 Z2590 49)⟩,⟨⟨(R u76 Z499 76),Z4276,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨Z2041,(R (R Z7299 u16 16) u80 80),Z2041,Z2041⟩,(R u126 Z2979 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4772,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),Z6190,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z187 76),Z3689,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u88 Z1032 88),(R (R Z5111 u56 56) u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1787 u39 39),(R (R Z6783 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2486 u80 80),Z7748,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z4126,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1248 88),Z5341,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1924,Z6952,Z1924,Z1924⟩,Z2670⟩,⟨⟨(R u76 Z544 76),Z4352,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1390,Z5592,Z1390,Z1390⟩,⟨Z2083,(R (R Z7405 u16 16) u80 80),Z2083,Z2083⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3508,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4821,Z932,Z932⟩,⟨(R u29 Z1564 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z7533,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z261,Z3739,Z261,Z261⟩,⟨Z1102,Z5159,Z1102,Z1102⟩,⟨Z1822,Z6812,Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z7809,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4171,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1299 93),Z5403,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1961,(R (R Z7073 u16 16) u80 80),Z1961,Z1961⟩,Z2744⟩,⟨⟨(R u76 Z601 76),(R (R Z4453 u56 56) u120 120),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1413,(R (R Z5643 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u42 Z2162 42),(R (R Z7435 u16 16) u80 80),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u126 Z3199 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3572,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,Z4863,Z985,Z985⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6446 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7622 u64 64),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z286,Z3813,Z286,Z286⟩,⟨(R u88 Z1137 88),(R (R Z5218 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1838,(R Z6855 u64 64),Z1838,Z1838⟩,(R u113 Z2550 113)⟩,⟨⟨(R u65 Z446 65),Z4218,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5450 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u103 Z2009 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4534,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1445 76),(R (R Z5713 u56 56) u120 120),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2221,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2221,Z2221⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R Z4679 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),Z6018,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z7475 u16 16) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨(R Z165 u12 12),Z3635,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1020 88),Z5089,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u42 Z1727 42),Z6724,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7729 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z3886,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z5279,Z1193,Z1193⟩,⟨Z1864,(R (R Z6933 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2604 113)⟩,⟨⟨Z525,(R (R Z4298 u56 56) u120 120),Z525,Z525⟩,⟨Z1368,Z5533,Z1368,Z1368⟩,⟨(R Z2052 u39 39),(R (R Z7305 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,Z4786,Z894,Z894⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6237,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2302 45),(R Z7500 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1039,(R (R Z5123 u56 56) u120 120),Z1039,Z1039⟩,⟨(R u103 Z1796 103),(R (R Z6787 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2497 49),(R Z7767 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4142,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R u88 Z1252 88) u120 120),Z5357,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z1935,Z6994,Z1935,Z1935⟩,(R Z2678 u124 124)⟩,⟨⟨(R u76 Z548 76),Z4370,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1395,Z5599,Z1395,Z1395⟩,⟨(R u109 Z2121 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z941,Z4833,Z941,Z941⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6341 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2329,Z7548,Z2329,Z2329⟩⟩,⟨⟨Z265,Z3761,Z265,Z265⟩,⟨(R Z1116 u24 24),(R (R Z5183 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1826,Z6833,Z1826,Z1826⟩,⟨(R u113 Z2521 113),Z7833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4190,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1315,Z5419,Z1315,Z1315⟩,⟨Z1967,(R (R Z7078 u16 16) u80 80),Z1967,Z1967⟩,(R Z2759 u62 62)⟩,⟨⟨(R u76 Z611 76),Z4472,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1418,Z5658,Z1418,Z1418⟩,⟨Z2197,(R (R Z7439 u16 16) u80 80),Z2197,Z2197⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,(R (R Z4890 u56 56) u120 120),Z991,Z991⟩,⟨(R u88 Z1637 88),Z6518,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2386 45),Z7694,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨Z1160,Z5230,Z1160,Z1160⟩,⟨Z1848,Z6861,Z1848,Z1848⟩,(R u113 Z2554 113)⟩,⟨⟨Z465,Z4232,Z465,Z465⟩,⟨Z1347,(R (R Z5460 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u103 Z2013 103),Z7242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z692 u16 16),(R (R Z4539 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u76 Z1453 76),Z5738,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2225,(R (R Z7457 u16 16) u80 80),Z2225,Z2225⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z774 u80 80),(R (R Z4695 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1496 93),Z6046,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u42 Z2253 42),(R (R Z7479 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨(R u76 Z175 76),Z3645,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1024,Z5097,Z1024,Z1024⟩,⟨Z1757,Z6755,Z1757,Z1757⟩,⟨Z2472,Z7735,Z2472,Z2472⟩⟩,⟨⟨(R u103 Z330 103),Z4012,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1230 88),Z5314,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1868,(R (R Z6938 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z534 u12 12),Z4321,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1376,(R (R Z5547 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u103 Z2060 103),Z7318,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u63 Z3018 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z4794,Z906,Z906⟩,⟨(R u93 Z1534 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7519,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2508 113),Z7773,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z357,Z4151,Z357,Z357⟩,⟨(R u29 Z1261 29),Z5364,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1940,(R Z7015 u64 64),Z1940,Z1940⟩,(R u49 Z2682 49)⟩,⟨⟨Z555,Z4384,Z555,Z555⟩,⟨Z1404,Z5608,Z1404,Z1404⟩,⟨(R u42 Z2151 42),(R (R Z7416 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨Z960,Z4844,Z960,Z960⟩,⟨(R u93 Z1582 93),Z6350,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7582,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨Z275,Z3765,Z275,Z275⟩,⟨(R u88 Z1124 88),Z5202,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1830,Z6841,Z1830,Z1830⟩,(R u49 Z2525 49)⟩,⟨⟨(R Z401 u80 80),Z4203,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨Z1972,(R Z7127 u64 64),Z1972,Z1972⟩,(R u126 Z2778 126)⟩,⟨⟨(R u76 Z615 76),Z4492,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u60 Z1426 60),Z5674,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2210,(R (R Z7444 u16 16) u80 80),Z2210,Z2210⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z5059,Z998,Z998⟩,⟨(R u88 Z1650 88),Z6558,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2409 109),(R Z7704 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z294,Z3860,Z294,Z294⟩,⟨(R Z1169 u24 24),Z5238,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1852,Z6869,Z1852,Z1852⟩,(R u113 Z2558 113)⟩,⟨⟨(R u42 Z478 42),(R (R Z4240 u56 56) u120 120),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1352,Z5494,Z1352,Z1352⟩,⟨(R u103 Z2023 103),Z7251,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z696,Z4571,Z696,Z696⟩,⟨(R u29 Z1469 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2232,(R (R Z7462 u16 16) u80 80),Z2232,Z2232⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4756,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z6114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,(R (R Z7484 u16 16) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R u76 Z182 76),Z3672,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1028 88),Z5104,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1762 u106 106),Z6770,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2482,Z7742,Z2482,Z2482⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4036 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1238 88),(R (R Z5323 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6942 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2628⟩,⟨⟨(R u76 Z539 76),Z4336,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1384,(R (R Z5577 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2067,(R (R Z7401 u16 16) u80 80),Z2067,Z2067⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z923,Z4802,Z923,Z923⟩,⟨(R u29 Z1554 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z7524,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u93 Z1083 93),Z5143,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,(R Z6805 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2512 113),(R Z7795 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4156,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z5376,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,(R Z7067 u64 64),Z1948,Z1948⟩,(R u113 Z2719 113)⟩,⟨⟨(R u76 Z594 76),Z4422,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1409,Z5620,Z1409,Z1409⟩,⟨(R u42 Z2158 42),(R (R Z7420 u16 16) u80 80),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z4854,Z979,Z979⟩,⟨(R Z1604 u127 127),(R Z6398 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7596 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z282,Z3794,Z282,Z282⟩,⟨(R u88 Z1133 88),Z5210,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1834,Z6848,Z1834,Z1834⟩,(R u49 Z2530 49)⟩,⟨⟨Z429,Z4210,Z429,Z429⟩,⟨Z1330,(R (R Z5439 u56 56) u120 120),Z1330,Z1330⟩,⟨Z1976,(R (R Z7192 u16 16) u80 80),Z1976,Z1976⟩,(R u63 Z2802 63)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4514,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,(R (R Z5694 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2215,(R (R Z7448 u16 16) u80 80),Z2215,Z2215⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z5067,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2421 109),Z7713,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨(R u88 Z1178 88),Z5247,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1856,(R Z6882 u64 64),Z1856,Z1856⟩,(R u49 Z2579 49)⟩,⟨⟨(R u76 Z488 76),Z4266,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1356,Z5512,Z1356,Z1356⟩,⟨(R u103 Z2027 103),Z7269,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u60 Z2950 60)⟩,⟨⟨(R Z719 u80 80),Z4598,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2237,(R (R Z7466 u16 16) u80 80),Z2237,Z2237⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30759 ok30759)
