import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 6346436645261274316816) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926090784102505085681668) (lf 7896107283534492270646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510223393) (lf 140753998102536) (lf 6510223393) (lf 6510223393))) (node (node (lf 9740205152083120300038) (lf 3227975) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468587) (lf 954858788715397166) (lf 11745468587) (lf 11745468587)) (node (lf 614411) (lf 1130493675953225742) (lf 614411) (lf 614411)) (node (lf 16577847527) (lf 1153055654958497812) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973577) (lf 3408255) (lf 1140973577) (lf 1140973577)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 1130534360702631992) (lf 6510223377) (lf 6510223377)) (node (lf 7449976913) (lf 1108019656671526944) (lf 7449976913) (lf 7449976913))) (node (node (lf 10268893331) (lf 12214362166) (lf 10268893331) (lf 10268893331)) (node (lf 171527639564328) (lf 138550008840236) (lf 171527639564328) (lf 171527639564328)) (node (lf 9076798001593970114710) (lf 140747554865160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 8707755016679445807160) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597575) (lf 3162391) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7822203192758487072784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1153022669072302092) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3211609) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 963880281621315656) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 140754333892628) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638012073) (lf 9076843001849941131286) (lf 15638012073) (lf 15638012073))) (node (node (lf 13959831694) (lf 963877532305375248) (lf 13959831694) (lf 13959831694)) (node (lf 99517816152213) (lf 95668786282536) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130537660177088582) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 8560172045895129923620) (lf 16309182643) (lf 16309182643))) (node (node (lf 101165338640532) (lf 14362632278) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1098968476816801800) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 8781587035567761784900) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 9298077826646756917264) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 9298167931624653324364) (lf 4899528773) (lf 4899528773)) (node (lf 7852597349) (lf 1107963581577822222) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3228003) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 7379454319987958022172) (lf 7449468967) (lf 7449468967)) (node (lf 6376005703) (lf 138004682096672) (lf 6376005703) (lf 6376005703)) (node (lf 68726792233005) (lf 1044926379994693664) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 783718698635870248) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 139649252048936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 140754334580840) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549861) (lf 1153051257985663012) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506572181645) (lf 1135017070347386952) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107757) (lf 9298122879135705120814) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1062950674377408520) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 1153049061244076102) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3309881) (lf 4764852231) (lf 4764852231)) (node (lf 3825541129) (lf 11275534376) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874249) (lf 138004682096648) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 8707601874500905631764) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154255887) (lf 3252619) (lf 3154255887) (lf 3154255887)) (node (lf 3154485265) (lf 98966515908636) (lf 3154485265) (lf 3154485265)) (node (lf 5436448841) (lf 1130504672680280102) (lf 5436448841) (lf 5436448841)) (node (lf 909415) (lf 1071965570347876384) (lf 909415) (lf 909415))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 7895990184446622285868) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667543) (lf 882782497342062600) (lf 7986667543) (lf 7986667543)) (node (lf 17114783987) (lf 8707755006783841157158) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 9371846808334429126708) (lf 1564847) (lf 1564847)) (node (lf 9298167940976408625308) (lf 1098987168514752520) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304291885280) (lf 1153056758496673872) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 155655) (lf 3522827) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 8264898028930557345808) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 112163608428616) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 882782497342226444) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 80396297311661228071944203) (lf 3375437) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772016811) (lf 963869286505037876) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 140754333843470) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 140747554947094) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 3539327) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 9371900838335818137628) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 1130512371275055172) (lf 123709085524113) (lf 123709085524113)) (node (lf 909393) (lf 7674593222366639472676) (lf 909393) (lf 909393))) (node (node (lf 12282175639) (lf 13422362659) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 7896125292435443646508) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510256201) (lf 107756703186952) (lf 6510256201) (lf 6510256201)) (node (lf 17248886969) (lf 1153051259327840312) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1335443) (lf 3391773) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 100065222246416) (lf 127005338443943) (lf 127005338443943)) (node (lf 5839052807) (lf 138552827412566) (lf 5839052807) (lf 5839052807)) (node (lf 1925351) (lf 8707800028486463782924) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3391835) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 1008918476918358092) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 1130511268676403222) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1153055655092715542) (lf 15906726091) (lf 15906726091))) (node (node (lf 82814444134824463330082835) (lf 1335448) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 7379508369780556333096) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 1130531063778312272) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300533) (lf 8707755005684329529380) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12349284502) (lf 15033172035) (lf 12349284502) (lf 12349284502)) (node (lf 1564851) (lf 116559910174766) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 891803990382395400) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 1153049061109858372) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 13221601413) (lf 13221601413)) (node (lf 3825541159) (lf 9298167898639304491024) (lf 3825541159) (lf 3825541159)) (node (lf 44535120453641) (lf 137998641561608) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 1153029266276384782) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3260777) (lf 95118293049477) (lf 95118293049477)) (node (lf 96218744414351) (lf 94568469331996) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449698375) (lf 17181925408) (lf 7449698375) (lf 7449698375)) (node (lf 139104127590605) (lf 1044936275599491104) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516071190675) (lf 13087604776) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 9298059825442386935848) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 1108015258960576620) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 7674674288259443916838) (lf 16443547829) (lf 16443547829))) (node (node (lf 120958896808076) (lf 1008918477656555596) (lf 120958896808076) (lf 120958896808076)) (node (lf 16980091061) (lf 7379517383576880857140) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 140749836845064) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388959) (lf 1153051260267364422) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 963862689435271208) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 1130484879725854732) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 1153022669609173012) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956875) (lf 3449251) (lf 9731956875) (lf 9731956875)) (node (lf 385041) (lf 7896026204447548293148) (lf 385041) (lf 385041)) (node (lf 6510223433) (lf 1130531060959739942) (lf 6510223433) (lf 6510223433)) (node (lf 8523735147) (lf 1062963868517138464) (lf 8523735147) (lf 8523735147))) (node (node (lf 7822122132367603810436) (lf 11678277678) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 8264952087519248678956) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1062926485121237000) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783959) (lf 1153035864956862502) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368227) (lf 756688309945958416) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8265096207105371308084) (lf 565315) (lf 565315)) (node (lf 8523620447) (lf 140751447654408) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 1153052362060709992) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 94567664025616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 138551887888456) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668560) (lf 1107962482066194444) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 11476787339) (lf 3539277) (lf 11476787339) (lf 11476787339)) (node (lf 3020251149) (lf 13423018056) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939109294114947140) (lf 1130511268542185492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047258153) (lf 1153022669743390742) (lf 7047258153) (lf 7047258153))) (node (node (lf 2214731785) (lf 774698305241579536) (lf 2214731785) (lf 2214731785)) (node (lf 64325255864341) (lf 6641602578033813061672) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734800) (lf 1130534361507938372) (lf 123159329734800) (lf 123159329734800)) (node (lf 860241) (lf 1153012775078117412) (lf 860241) (lf 860241))) (node (node (lf 118209782161559) (lf 13691543628) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622761) (lf 9371900847131911159852) (lf 12416622761) (lf 12416622761)) (node (lf 189121772027976) (lf 129749620097032) (lf 189121772027976) (lf 189121772027976)) (node (lf 135256306679992) (lf 8560181070686570725444) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (node (lf 127005338427527) (lf 116557896908816) (lf 127005338427527) (lf 127005338427527)) (node (lf 118210990497927) (lf 139654889193596) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 1153049057351761932) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720907) (lf 3318163) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 1144030863786229844) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 1130538756467507222) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 936838887815544864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 116561320018004) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 7527091329569755938856) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933397) (lf 1130537660848177232) (lf 5704933397) (lf 5704933397)) (node (lf 13724904574675183108148) (lf 8781587017975575740452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 221195) (lf 16913031292) (lf 221195) (lf 221195)) (node (lf 2056371) (lf 139649654702126) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 1071947978161569800) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 1153052359644790852) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 882795696851353733) (lf 3457325) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 57728185999399) (lf 900805697582202908) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436416069) (lf 137999849668616) (lf 5436416069) (lf 5436416069)) (node (lf 15906709733) (lf 1153052356020912142) (lf 15906709733) (lf 15906709733))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7895981168451274506268) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449665551) (lf 1130512369127571492) (lf 7449665551) (lf 7449665551)) (node (lf 1135037413930598604) (lf 936856480001851424) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136283283) (lf 918841537642201128) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 9298077839840896450600) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 1130538762373087342) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664330421) (lf 9002839861568947552294) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12751913102) (lf 963886881576763476) (lf 12751913102) (lf 12751913102)) (node (lf 1135011022027194524) (lf 112162266251316) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 16980386013) (lf 1062957271447273480) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106302) (lf 8707908152260916215888) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513444) (lf 810742501127651372) (lf 101166412513444) (lf 101166412513444)) (node (lf 1044949476249747652) (lf 1130511268005314572) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927719) (lf 8781587009179482718228) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 1130538757541249062) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452463) (lf 140751447654432) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957885309060) (lf 1144021519413788718) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 7822239236948668891180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 140747017928712) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 9076861025044543668262) (lf 16577650871) (lf 16577650871))) (node (node (lf 29140078370853) (lf 10201726992) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 9371954894725486215220) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 140753058463752) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 1153052362329145452) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3490067) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 123158993305676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 1153011673955860492) (lf 827427) (lf 827427))) (node (node (lf 15944059559947) (lf 3424597) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315234829) (lf 15033630816) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082885) (lf 1130533258775068692) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257833) (lf 8707754997987748134934) (lf 15638257833) (lf 15638257833))) (node (node (lf 114908697059469) (lf 13087408144) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025196665124454420) (lf 7527046293573482151976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1130517868967493702) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 8707691955289546227748) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 14228414548) (lf 14429642887) (lf 14429642887)) (node (lf 499739) (lf 98967723868206) (lf 499739) (lf 499739)) (node (lf 761931) (lf 828752495148040200) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 9076689904751377694788) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 139647641436176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 8265096220299510841420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1153052355886694412) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3514795) (lf 112710479093899) (lf 112710479093899)) (node (lf 3154468903) (lf 1144037460855996512) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132620) (lf 138001863180320) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 140748494503968) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 900827138327379996) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 116559507521576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704818709) (lf 1130533264412213352) (lf 5704818709) (lf 5704818709)) (node (lf 16443662517) (lf 8707908128071660404772) (lf 16443662517) (lf 16443662517))) (node (node (lf 85837127663781805736280084) (lf 918844288233209928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094074925) (lf 7896125293534955274286) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 882806686598234120) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 1153035867104346182) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 1134992878205894684) (lf 7046766629) (lf 7046766629)) (node (lf 4899512329) (lf 138002668584968) (lf 4899512329) (lf 4899512329)) (node (lf 16443613413) (lf 1107966880112705556) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980775231620) (lf 3195253) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071952929991475342) (lf 7379481341585722294300) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879407054862) (lf 1130534359360454692) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298226494919463764140) (lf 1107993268392067104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190661) (lf 783720904101576748) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 9371909852132142661672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839151175) (lf 140754334679156) (lf 5839151175) (lf 5839151175)) (node (lf 69826975260727) (lf 8560172046994641551398) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 122058542596238) (lf 1008923977362178134) (lf 122058542596238) (lf 122058542596238)) (node (lf 8523341871) (lf 138550545711156) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 936857579513495560) (lf 14832803997) (lf 14832803997)) (node (lf 17249067261) (lf 9076861048134287851600) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 9740061023700435124228) (lf 3293509) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127555698237606) (lf 1008900884732313644) (lf 127555698237606) (lf 127555698237606)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 9076861015148939018260) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 138548935098396) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 1130512370469748792) (lf 53331750395921) (lf 53331750395921)) (node (lf 139654017663150) (lf 1108015258624950304) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1252047976952643590) (lf 900818892459933748) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1515577) (lf 112161729380396) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 1098959680723648520) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577896681) (lf 1153052357631524902) (lf 16577896681) (lf 16577896681))) (node (node (lf 88255274414894044026257412) (lf 963853892805378064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 140753326931976) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 1153055660998295662) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 90117) (lf 90117)) (node (lf 125906229469349) (lf 6715371526736136437776) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600452128) (lf 639588115048153100) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 9740205152083120300036) (lf 3260743) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11611234443) (lf 12080840756) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1130511268139532302) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 891795194289324054) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3441023) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308920467) (lf 9298077833243826683932) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556937) (lf 1130537659237564472) (lf 123709085556937) (lf 123709085556937)) (node (lf 909421) (lf 140753863868448) (lf 909421) (lf 909421))) (node (node (lf 100615582834835) (lf 13087719478) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974313) (lf 139649520484396) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510272597) (lf 90162369658888) (lf 6510272597) (lf 6510272597)) (node (lf 17248985321) (lf 1153030368606601272) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1204363) (lf 3277079) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 98965710602256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8707745985290935238668) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932933) (lf 3277145) (lf 42333143932933) (lf 42333143932933)) (node (lf 130303739125901) (lf 1135017067461705800) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 1130493676490096662) (lf 130305886871693) (lf 130305886871693)) (node (lf 1049465172316979368) (lf 1153049058022850582) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13959831692) (lf 1008913528579162128) (lf 13959831692) (lf 13959831692)) (node (lf 134702322573477) (lf 7379481348182792060968) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130538759688732742) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 8707745998485074772004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268885140) (lf 14362001475) (lf 10268885140) (lf 10268885140)) (node (lf 1548467) (lf 9371765740242601426990) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 140748494503944) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 1153035866970128452) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 9371864802941729341456) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 9372081013107238862932) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 140747018076174) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (node (lf 25841409253391) (lf 7527028272577902870556) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449747527) (lf 135247849324571) (lf 7449747527) (lf 7449747527)) (node (lf 139104127639757) (lf 1107976775717404704) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182836931262867980292) (lf 878297596123529256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424645268) (lf 7527172394363048755240) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1130534364192292972) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 1153052357497307172) (lf 16980549845) (lf 16980549845))) (node (node (lf 103364630315148) (lf 1144024269602144328) (lf 103364630315148) (lf 103364630315148)) (node (lf 8389107741) (lf 9371909855430677545006) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1071957873766367240) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 8781713137456840015942) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 7046897705) (lf 900812294651969576) (lf 7046897705) (lf 7046897705)) (node (lf 7047028745) (lf 138005084798984) (lf 7047028745) (lf 7047028745)) (node (lf 15369543845) (lf 6789149498030877360148) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3277175) (lf 3154239499) (lf 3154239499)) (node (lf 385069) (lf 100066027552796) (lf 385069) (lf 385069)) (node (lf 6510223437) (lf 1130511269750145062) (lf 6510223437) (lf 6510223437)) (node (lf 1040495) (lf 1107994367903711264) (lf 1040495) (lf 1040495))) (node (node (lf 117110136348821) (lf 954870334929666092) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 98967589650476) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 891789696731021320) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 1153030367398641702) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 7822338320538517733428) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 140750776483848) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8781713156148537688168) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 9297915697060171284496) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 116561655005256) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095056) (lf 936825693675978764) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 12215058486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 1130493676355878932) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 7674584207470803320854) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 116561319460899) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 9371909845535072895004) (lf 64324987412501) (lf 64324987412501)) (node (lf 123159329734856) (lf 1130517868833275972) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315726417) (lf 8560036937906308562980) (lf 7315726417) (lf 7315726417))) (node (node (lf 14429659287) (lf 13423108168) (lf 14429659287) (lf 14429659287)) (node (lf 12416639145) (lf 8265060173910305767468) (lf 12416639145) (lf 12416639145)) (node (lf 1549291054145634376) (lf 108856349032456) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140753999134952) (lf 1153052358839484472) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1597587) (lf 3440925) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 7822239221555506102288) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912794631) (lf 139652339056726) (lf 6912794631) (lf 6912794631)) (node (lf 1990887) (lf 8781587004781436207116) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 1135019266484961356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323533) (lf 1130531059885998102) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1153056754604359702) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 1245251) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 7527082322370501181480) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1130533262801600592) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1153030367264423972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12349284500) (lf 15033983072) (lf 12349284500) (lf 12349284500)) (node (lf 1564843) (lf 117659421818926) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 936839987327189000) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 9003074065242245660740) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 756690509506084892) (lf 2751782921) (lf 2751782921)) (node (lf 7047028807) (lf 137998775795720) (lf 7047028807) (lf 7047028807)) (node (lf 7852564549) (lf 1153035863346249742) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3309929) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384971431) (lf 7379472334386467536924) (lf 131403384971431) (lf 131403384971431)) (node (lf 5033746447) (lf 1130494776941264932) (lf 5033746447) (lf 5033746447)) (node (lf 139104127590573) (lf 1107986671322202144) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108257235091) (lf 900812295390167080) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 9371846801737359360040) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 1130538762238869612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443416757) (lf 8560118003799113007142) (lf 16443416757) (lf 16443416757))) (node (node (lf 990895282651824268) (lf 1008918479804039244) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 7822239241346715402292) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 891820483057057800) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388927) (lf 1153052359779008582) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 1008898685709058088) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 1130493675819008012) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1153029266679037972) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 3187075) (lf 96216999387275) (lf 96216999387275)) (node (lf 368681) (lf 9297978754052024352796) (lf 368681) (lf 368681)) (node (lf 663625) (lf 1130533259983028262) (lf 663625) (lf 663625)) (node (lf 8523735143) (lf 1071971067906097184) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822230220957885309074) (lf 11677491246) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 9371756731943835041836) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1107962482066030600) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 8707908129171172032550) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 774702708455473168) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 9298113875234985246772) (lf 581699) (lf 581699)) (node (lf 778327) (lf 1062977062656868360) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 1153055660595642472) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 7527046280379342618640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 139651399532616) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589652176) (lf 140746883858444) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 4094009381) (lf 13691453516) (lf 4094009381) (lf 4094009381)) (node (lf 100344237589254090412032012) (lf 1130512368053829652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 8707745990788493377558) (lf 7047028777) (lf 7047028777))) (node (node (lf 44532435656713) (lf 878296495001272336) (lf 44532435656713) (lf 44532435656713)) (node (lf 64324987297813) (lf 6715389554328785485864) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329702032) (lf 1130537660042870852) (lf 123159329702032) (lf 123159329702032)) (node (lf 1657385143260479568) (lf 7231952429390097743908) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12282159251) (lf 13690830915) (lf 12282159251) (lf 12282159251)) (node (lf 12416622745) (lf 9371909854331165917228) (lf 12416622745) (lf 12416622745)) (node (lf 189122443133000) (lf 135247849324552) (lf 189122443133000) (lf 189122443133000)) (node (lf 140753999036600) (lf 8707755023276515573828) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1409359877) (lf 3211553) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298439) (lf 117657408552976) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023044231) (lf 7896161336625625464904) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 9076861010750892507148) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3375457) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 1008923974476496982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 140754333909014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1044925280483049504) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 8264961092519480180776) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 1130538760359821392) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101521842143284) (lf 9002947946860493013028) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 7896107279136445759534) (lf 2056363) (lf 2056363)) (node (lf 2056395) (lf 1098969576328445960) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 1153055658179723332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 918820096091717660) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 138001057775624) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 882786895388737556) (lf 16443580645) (lf 16443580645))) (node (node (lf 7526974222789667537028) (lf 3408241) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458745999) (lf 9371720694350722990108) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879407054918) (lf 1130517866685792292) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1135037413930598572) (lf 1044942872669356064) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321931657349) (lf 954870334661230632) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 9371864816135868874792) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 140754334629998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 9076626837863919976486) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14899396750) (lf 1008922877850550356) (lf 14899396750) (lf 14899396750)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1071964470836232200) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099733975230) (lf 8781695128555888640080) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468516) (lf 11543969836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127556839325892) (lf 1130512367516958732) (lf 127556839325892) (lf 127556839325892)) (node (lf 7986798663) (lf 1153035863748902932) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 3691421747) (lf 116558702215196) (lf 3691421747) (lf 3691421747)) (node (lf 663569) (lf 140748628738075) (lf 663569) (lf 663569)) (node (lf 139654017663206) (lf 1108013059601661984) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7896026213243641315372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 747678904554258440) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310192311) (lf 1153051258119880742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88253503491431971867082756) (lf 900803498022076432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 1071986461069115400) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 9076897092324469669996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3522835) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 95667175669776) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 138552156323916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 8560036924712169029644) (lf 942183) (lf 942183))) (node (node (lf 42333143932939) (lf 3408215) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 16912679036) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 1130534358286712852) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608430249) (lf 1153030366324899862) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731948684) (lf 900827137522073616) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740197) (lf 7895981175048344272936) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1130531063107223622) (lf 5704933395) (lf 5704933395)) (node (lf 16443662515) (lf 1153022670682914852) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 14227767363) (lf 14429905047) (lf 14429905047)) (node (lf 1007677) (lf 100067235512366) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 936838887815544840) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 1153030369411907652) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 7527172381168909221904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 9298113888429124780108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 1153055654421626892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3539297) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154468879) (lf 1144052854018785404) (lf 3154468879) (lf 3154468879)) (node (lf 8707854107422429315212) (lf 138001997414432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501005) (lf 828753594659684384) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004465171) (lf 918820090991370268) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 117659019165736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433429) (lf 1130534363923857512) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 8781695104366632828964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280076) (lf 954873085252239432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074909) (lf 7896161322331974303790) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 891813885987192840) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 8707908146763358076998) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3178809) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 1144000077460652060) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 138004279394312) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 140747420729364) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980976582788) (lf 3277173) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071961176664260750) (lf 7527055294175667142684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879407022094) (lf 1130537657895387172) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1135037413527748780) (lf 140750642249760) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108257235077) (lf 11544059948) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730988573316399126) (lf 6715398563727063498796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6376054855) (lf 140754334695542) (lf 6376054855) (lf 6376054855)) (node (lf 69826975031351) (lf 8707745999584586399782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 53328528777233) (lf 1135024766928781398) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819292335) (lf 139650057355316) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1044943972181000200) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002337) (lf 1153051260938453072) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555698237604) (lf 1135001674298916908) (lf 127555698237604) (lf 127555698237604)) (node (lf 630859) (lf 1130537656284774412) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 9003083046053221351444) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3539325) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 139648446742556) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 1130517868027969592) (lf 5436448785) (lf 5436448785)) (node (lf 139654017630382) (lf 140753326932000) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1252047979033059346) (lf 954870335466537012) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 31339772813353) (lf 116559775957036) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 140747420631048) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896633) (lf 7305793459875714990136) (lf 16577896633) (lf 16577896633))) (node (node (lf 99517413531813) (lf 1143997877900525584) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 123157516910646) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 1099009158747635720) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 1153056760509939822) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 92368640737296) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 9298113876334496874550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490641) (lf 1153003977374351372) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1138699) (lf 3293511) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 900818891721736244) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130531059349127182) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 936831191234117654) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214731791) (lf 3473791) (lf 2214731791) (lf 2214731791)) (node (lf 8929043885775664726162) (lf 9371864809538799108124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 1130538758749208632) (lf 114912724066449) (lf 114912724066449)) (node (lf 7449944145) (lf 140753998102560) (lf 7449944145) (lf 7449944145))) (node (node (lf 118207768879251) (lf 900819991971561526) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 7527172396562072010796) (lf 101717107974297) (lf 101717107974297)) (node (lf 5839167561) (lf 91262015504392) (lf 5839167561) (lf 5839167561)) (node (lf 17248985273) (lf 1153035866164822072) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335435) (lf 3326231) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 7822230214356251344912) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839069255) (lf 139652204838996) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 8707754992490189996044) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3342681) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 1144024266716463176) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 1130494776001740822) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 9076861016248450646038) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 6715425583125804515368) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 140750776918086) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 1153029267752779812) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 14362894422) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 109962840309806) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 828753594659684360) (lf 1810635) (lf 1810635)) (node (lf 14020088513050675347548) (lf 8707908145663846449220) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 9298113855443775946768) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 137998104625160) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 7674584203072756809742) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479126669) (lf 3178857) (lf 112710479126669) (lf 112710479126669)) (node (lf 34637770711055) (lf 9297915703657241051164) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436399631) (lf 135248185573408) (lf 5436399631) (lf 5436399631)) (node (lf 139104127639725) (lf 140748628738080) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645083369476) (lf 810740295393411107) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1130537662727225452) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 7231952430489609371686) (lf 16980549813) (lf 16980549813))) (node (node (lf 120956816359564) (lf 954875284275494988) (lf 120956816359564) (lf 120956816359564)) (node (lf 12685058221) (lf 9371954891426951331886) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1098979471933243400) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953199) (lf 9003074066341757288518) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 7046766601) (lf 918826693161484328) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614661) (lf 138005219033096) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 9002758786880050085908) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154239495) (lf 3309943) (lf 3154239495) (lf 3154239495)) (node (lf 3154452497) (lf 7527091322972686172188) (lf 3154452497) (lf 3154452497)) (node (lf 663629) (lf 1130512369261789222) (lf 663629) (lf 663629)) (node (lf 8523735087) (lf 140750776483872) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136283269) (lf 1008900885470511148) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 7379508371979579588652) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 936825693675814920) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880247) (lf 8560226090190170095654) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 1144052856904466556) (lf 352291) (lf 352291)) (node (lf 2089151) (lf 8265060178308352278580) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 1044949469739221000) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 9003074085033454960744) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 9371702673355143708688) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 117661166649416) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668572) (lf 1062926485121400844) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 11476770955) (lf 3457357) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 963870386016665654) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1130494775867523092) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 1153011674626949142) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 878287698908119056) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 9372080982320913285148) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1130531062973005892) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 893033) (lf 8707610890496253411364) (lf 893033) (lf 893033))) (node (node (lf 100615582834823) (lf 13422362691) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 9371864818334892130348) (lf 12416639129) (lf 12416639129)) (node (lf 1549291054145634376) (lf 114354578259976) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1153056760913526968) (lf 1153055657374416952) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 109960827043856) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 138553498501216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 9076734909961325903884) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136398098442) (lf 3490139) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062952877763674276) (lf 1144026465739718732) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 1130533258909286422) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 747687700647411744) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 1597592) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 100066832859176) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933445) (lf 1071971067906097179) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101522781798452) (lf 8560226089090658467876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 237595) (lf 16912769148) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 123156980039726) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 1044926379994693640) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 9076861041537218084932) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 774704908015599644) (lf 7046766631) (lf 7046766631)) (node (lf 4899528713) (lf 16844587016) (lf 4899528713) (lf 4899528713)) (node (lf 7852564517) (lf 1153049057485979662) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3342697) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 7527046286976412385308) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449862215) (lf 1130504672546062372) (lf 7449862215) (lf 7449862215)) (node (lf 130307497500845) (lf 140749836845088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626131) (lf 900827139132686376) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 7822338313941447966760) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 140754334613612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 8707691956389057855526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12819030159) (lf 1135019269370642508) (lf 12819030159) (lf 12819030159)) (node (lf 16980091053) (lf 8264961099116549947444) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 936856480001851400) (lf 15101305045) (lf 15101305045)) (node (lf 140203773386943) (lf 1153055658313941062) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 1134999475275661352) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044949476249747652) (lf 1130494775330652172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274535) (lf 8707754996888236507156) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 368657) (lf 9371765730346996776988) (lf 368657) (lf 368657)) (node (lf 5436416017) (lf 1130534359494672422) (lf 5436416017) (lf 5436416017)) (node (lf 8523735087) (lf 1098992666072973344) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230218758660702340) (lf 13087653934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 140746883694600) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 8781695105466144456742) (lf 16577781975) (lf 16577781975))) (node (node (lf 1466531) (lf 783709907710230544) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 9371900851529957670964) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 1071984262045827080) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 1153056760107286632) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 7822194185559232315408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 7674584201973245181964) (lf 843877) (lf 843877))) (node (node (lf 909820592747806859) (lf 3408207) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3020201997) (lf 14228324436) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 1130517865612050452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 1153029266813255702) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957257) (lf 10939924496) (lf 5435957257) (lf 5435957257)) (node (lf 93089501971846011145191444) (lf 94569274638376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1008921229187940496) (lf 1130538759554515012) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913395) (lf 7674674287159932289060) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 13691805772) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 9298167914032467279916) (lf 12416524441) (lf 12416524441)) (node (lf 189122443116616) (lf 17180131336) (lf 189122443116616) (lf 189122443116616)) (node (lf 140753864818872) (lf 8781541999571487998020) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 2483101701) (lf 3244321) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 123154966773776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575462789314) (lf 9298122893429356281928) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1153051256375050252) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3408225) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763625100) (lf 1135024764043100246) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 137999715434528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501035) (lf 1062939679260966944) (lf 8389501035) (lf 8389501035))) (node (node (lf 14161436819) (lf 10469531676) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460757) (lf 109962437656616) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241820741) (lf 140751447654427) (lf 6241820741) (lf 6241820741)) (node (lf 16980549875) (lf 9076734923155465437220) (lf 16980549875) (lf 16980549875))) (node (node (lf 18143888187405) (lf 17046683715) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004373065187498) (lf 9371846805035894243374) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1126021967398977738) (lf 1107976775717404680) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445872513900345000124) (lf 8560226107782356140102) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 3825541157) (lf 954848893110747164) (lf 3825541157) (lf 3825541157)) (node (lf 44535120437257) (lf 138001863180296) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 936830091722489876) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 855780147877691534) (lf 6715398554930970476572) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322848423588385046542) (lf 1130531060825522212) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1067481769849749676) (lf 1062957271447273504) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339658901) (lf 963877533915988008) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 8265096200508301541416) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 1130538762775740532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 1153022670817132582) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14899724438) (lf 1135023667417153620) (lf 14899724438) (lf 14899724438)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1098986069003108360) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 1153049061915164752) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40133315338247) (lf 3195205) (lf 40133315338247) (lf 40133315338247)) (node (lf 127554691580068) (lf 918828892184739884) (lf 127554691580068) (lf 127554691580068)) (node (lf 127557309112518) (lf 1130531059214909452) (lf 127557309112518) (lf 127557309112518)) (node (lf 7986798631) (lf 8707908119275567382548) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 3441021) (lf 11745222791) (lf 11745222791)) (node (lf 3691405331) (lf 117658213859356) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 140754334040102) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 140753058463776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832446984211) (lf 12080144436) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 9371765739143089799212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 828743699054886920) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 9003083055948826001446) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274378863047984037892) (lf 918817896531591184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 112162400469046) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 1099008059235991560) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 1153055660864077932) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 7379481334988652527632) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 139651667968076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 8707610877302113878028) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3424599) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238057828838834188) (lf 17046896766) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1130537656821645332) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 1153035863883120662) (lf 15638241481) (lf 15638241481))) (node (node (lf 114358941237388) (lf 918841536031588368) (lf 114358941237388) (lf 114358941237388)) (node (lf 101716973740181) (lf 9297933724652820332584) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1130533262130511942) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 7305793448880598712356) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026202252887867526) (lf 14228676692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516123) (lf 7379517380278345973806) (lf 516123) (lf 516123)) (node (lf 680011) (lf 1044925280483049480) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 8560226106682844512324) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9371846788543219826704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 9371900864724097204300) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 1153003977508569102) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3162467) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243495) (lf 6346436651858344083484) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 138004279394336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389500973) (lf 882796790993436704) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190509587) (lf 918841536836894748) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 123156577386536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1130537662458789992) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1153049058962374692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 963880284506996808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107765) (lf 9298113871936450363438) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 936849882931986440) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 8781695123058330501190) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999397) (lf 774711505085366312) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047094345) (lf 138004547862536) (lf 7047094345) (lf 7047094345)) (node (lf 15906676901) (lf 7231862348601457147924) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 7822203199355556839452) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879004368910) (lf 1130538757407031332) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1957999) (lf 936857579513495584) (lf 1957999) (lf 1957999))) (node (node (lf 117110136316053) (lf 11543273516) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091751) (lf 95669054717996) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667591) (lf 76967961526280) (lf 7986667591) (lf 7986667591)) (node (lf 13798732086116386390102) (lf 8781532975879558823974) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 158331889221648) (lf 1144031966183538774) (lf 158331889221648) (lf 158331889221648)) (node (lf 1564855) (lf 7896107282434980642868) (lf 1564855) (lf 1564855)) (node (lf 14832738461) (lf 1062958370958917640) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 1153052360450097232) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485291) (lf 1144008873553674284) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 1130538755796418572) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 1153052356423565332) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973581) (lf 3359103) (lf 1140973581) (lf 1140973581)) (node (lf 16308936883) (lf 9371846795140289593372) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 1130531062167699512) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 1108016358136594464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256777044238822162438) (lf 1008913530995081268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1405154423445291048) (lf 117659287601196) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1108003719927611542) (lf 1044917583901540360) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001705) (lf 1153029269094957112) (lf 17249001705) (lf 17249001705))) (node (node (lf 95119098552453) (lf 85771570872336) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 138550679928886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 140753461166088) (lf 1843297) (lf 1843297)) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3457291) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 7379454313390888255504) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 8265105215404137693238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474257) (lf 738667307118886924) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 954862087250280500) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 1130534357884059662) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 1107967979624333334) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143082815497) (lf 3506559) (lf 18143082815497) (lf 18143082815497)) (node (lf 1482805) (lf 9298113862040845713436) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 140754334187576) (lf 123709085556881) (lf 123709085556881)) (node (lf 909417) (lf 6789149506826970382372) (lf 909417) (lf 909417))) (node (node (lf 10268893319) (lf 900827140072210486) (lf 10268893319) (lf 10268893319)) (node (lf 12416639157) (lf 7896107278036934131756) (lf 12416639157) (lf 12416639157)) (node (lf 6510272585) (lf 101158828113928) (lf 6510272585) (lf 6510272585)) (node (lf 16443580601) (lf 9076861034940148318264) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597579) (lf 3375389) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 8264952072126085890064) (lf 96218610196615) (lf 96218610196615)) (node (lf 6912925767) (lf 123159664394326) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 1153030365653811212) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 954875281389813836) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1130504671606538262) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1153051257046138902) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 1144021517400522768) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 98967321215016) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 140754334302278) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 7674737337554715590692) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101165338640532) (lf 15033720928) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 112161863598126) (lf 2056381) (lf 2056381)) (node (lf 2056413) (lf 882796790993436680) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675216444) (lf 8781695121958818873412) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 9371900831738748370960) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416071) (lf 137998238859272) (lf 5436416071) (lf 5436416071)) (node (lf 7315693637) (lf 1153022669206519822) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552868493) (lf 3211625) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 6715389547731715719196) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449747471) (lf 138005219033120) (lf 7449747471) (lf 7449747471)) (node (lf 130307900154029) (lf 936849882931986464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321931657363) (lf 11275624488) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 7896107275837910876200) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1108015258624950299) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 7305739406784581795878) (lf 16443547861) (lf 16443547861))) (node (node (lf 120958896808084) (lf 963882483530252364) (lf 120958896808084) (lf 120958896808084)) (node (lf 12685058205) (lf 100067638165556) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1107986671322202120) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 9076861042636729712710) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 954855490180513832) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 17181925384) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 7231952420594004721684) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3342711) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385065) (lf 7822239228152575868956) (lf 385065) (lf 385065)) (node (lf 5436448785) (lf 1130517866820010022) (lf 5436448785) (lf 5436448785)) (node (lf 909359) (lf 1044949469739221024) (lf 909359) (lf 909359))) (node (node (lf 6641530511650192507012) (lf 1008913530458210348) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 7822230229749414133804) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 1044912086343319560) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 8781587019075087368230) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 702645114417414160) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 7896161325630509187124) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 1062963868517138440) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 9076861061328427384936) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 6420241635954756255760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 123158724870216) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 1098955282677235724) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13624254603) (lf 3490125) (lf 13624254603) (lf 13624254603)) (node (lf 3020251173) (lf 1008906382290452534) (lf 3020251173) (lf 3020251173)) (node (lf 59928551661581) (lf 1130504671472320532) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1153012774138593302) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 878294295977984016) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864357) (lf 6420241649148895789096) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912656949392) (lf 1130533261996294212) (lf 114912656949392) (lf 114912656949392)) (node (lf 893009) (lf 8781397866791225835556) (lf 893009) (lf 893009))) (node (node (lf 118207768879239) (lf 13423370312) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973658265) (lf 9298113870836938735660) (lf 101716973658265) (lf 101716973658265)) (node (lf 189122443133012) (lf 127550328406024) (lf 189122443133012) (lf 189122443133012)) (node (lf 140753999134904) (lf 7674737355146901635140) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 112159850332176) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 139653010145376) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 1153035863212032012) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017453136398098436) (lf 3539291) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062944631225090188) (lf 1135023664531472468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 1130534358420930582) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 828752495148040224) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 109964250251336) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 7379517376979811090472) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433491) (lf 1130534362313244752) (lf 7852433491) (lf 7852433491)) (node (lf 13724936101522781667380) (lf 8707800041680603316260) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 221203) (lf 16912449603) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 138550143057966) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1062940778772611080) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 1153051260133146692) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174537) (lf 10470227996) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 137999715434504) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 9076861011850404134926) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458746023) (lf 7822194192156302082076) (lf 131404458746023) (lf 131404458746023)) (node (lf 6375923727) (lf 1130511269615927332) (lf 6375923727) (lf 6375923727)) (node (lf 139104127393965) (lf 891820483057057824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670547) (lf 918826688060915747) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 7896125290236420390952) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 1130537662861443182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461493) (lf 8781478932684030279718) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14966513807) (lf 1144026468625399884) (lf 14966513807) (lf 14966513807)) (node (lf 16980091037) (lf 109963242962996) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1044942872669356040) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 1153056757825585222) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 1144006674530418728) (lf 128105521160357) (lf 128105521160357)) (node (lf 114362699792580) (lf 1130504670935449612) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449927751) (lf 1153030366190682132) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 335889) (lf 109961632350236) (lf 335889) (lf 335889)) (node (lf 794705) (lf 1130537658029604902) (lf 794705) (lf 794705)) (node (lf 140203773485231) (lf 1107999865461932064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 900827139535339566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 78067473170440) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 1153049059096592422) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351717) (lf 810731505474502672) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 9371909858729212428340) (lf 680003) (lf 680003)) (node (lf 1040479) (lf 1108013059601661960) (lf 1040479) (lf 1040479)) (node (lf 3318163) (lf 9076870070726705397868) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3424531) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9297933711458680799248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 117661435084876) (lf 125907840311429) (lf 125907840311429)) (node (lf 942181) (lf 8707601870102859120652) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 14362542166) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939107644646129676) (lf 1130531059751780372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 8560181045397803286550) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436088337) (lf 9664225296) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 7379472340983537303592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 140754334285892) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 8560118002699601379364) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 14227767331) (lf 12282159239) (lf 12282159239)) (node (lf 516157) (lf 9372080991117006307372) (lf 516157) (lf 516157)) (node (lf 778333) (lf 747687700647411720) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 9002902928456405270596) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 138548129792016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963880284776317062) (lf 9371909869724328706120) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 9003083041655174840332) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3490145) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 1144031963297857622) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 137999849668640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 1107975676205760544) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 13087506460) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 112161460944936) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433477) (lf 140754334384208) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 1153035864822644772) (lf 16443662549) (lf 16443662549))) (node (node (lf 85837127537679366701088780) (lf 17047249022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 7822338317239982850094) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 140748628738056) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8707800060372300988486) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 1008892088639291420) (lf 2751766537) (lf 2751766537)) (node (lf 7047028805) (lf 138001997414408) (lf 7047028805) (lf 7047028805)) (node (lf 15638241445) (lf 1098959680723746836) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1071961176664260774) (lf 95667980976156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920481182422974478) (lf 1130533259848810532) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1135037413930401964) (lf 1098986069003108384) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108525703317) (lf 1008898686447255592) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 9298113868637915480104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 140753863868443) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7305793449980110340134) (lf 2023543) (lf 2023543))) (node (node (lf 14899724430) (lf 1144030866671910996) (lf 14899724430) (lf 14899724430)) (node (lf 8523341879) (lf 123157382692916) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 140750642249736) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 8781713142954398154832) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 40134926016521) (lf 3260741) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044936279962468516) (lf 954857689203769388) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127557309112516) (lf 1130533258238197772) (lf 127557309112516) (lf 127557309112516)) (node (lf 6912794663) (lf 1153049057888632852) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 3473789) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7717969971) (lf 123155772080156) (lf 7717969971) (lf 7717969971)) (node (lf 6510223437) (lf 1130511270958104632) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877742) (lf 1071986461069115424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1252030384766599174) (lf 900818886352863267) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653868811560468630) (lf 109962706092076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 1062930883167813640) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001717) (lf 9076870032243798425638) (lf 17249001717) (lf 17249001717))) (node (node (lf 88255274414891845003001860) (lf 954846693550620688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 1108015258624950280) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 1153056760375722092) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 7527055287578597376016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 117661971955796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1153012773467504652) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3178841) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 954873082366558280) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 1130538756333289492) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241449) (lf 8707908120375079010326) (lf 15638241449) (lf 15638241449))) (node (node (lf 114358941237388) (lf 954870333050617872) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025331) (lf 9371720700947792756776) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 1130534361642156102) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 7674728330355460833316) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 14362001443) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 7527091332868290822190) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1062939679260966920) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 8707800059272789360708) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 7822338300747308433424) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9371909871923351961676) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 936826793187606542) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3195235) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154436111) (lf 92369446043676) (lf 3154436111) (lf 3154436111)) (node (lf 5436432455) (lf 138004547862560) (lf 5436432455) (lf 5436432455)) (node (lf 7315497005) (lf 936839987327189024) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465157) (lf 1135014318951071772) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 138549740404776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 1130538761970434152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706483601589) (lf 9076861023945032040484) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 103914386137229) (lf 1008916280780783688) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 9371900848231422787630) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1044936275599491080) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 9076843028238220197958) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 783718704340123688) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416009) (lf 130849265901576) (lf 5436416009) (lf 5436416009)) (node (lf 16443547845) (lf 7674584206371291693076) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973575) (lf 3162487) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 140754334023716) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1044943972181000224) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 7379481350381815316524) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839052823) (lf 747674506507681800) (lf 5839052823) (lf 5839052823)) (node (lf 13798700558169410289718) (lf 1153029267886997542) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 158336117121040) (lf 1135030262339436640) (lf 158336117121040) (lf 158336117121040)) (node (lf 17114325175) (lf 9298059832039456702516) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 1071965570347876360) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 1153055658985029712) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 90068884478223274941366282) (lf 11678187566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 876619) (lf 140754333827084) (lf 876619) (lf 876619)) (node (lf 15638257831) (lf 9076897043945958047764) (lf 15638257831) (lf 15638257831))) (node (node (lf 18143082831881) (lf 3383707) (lf 18143082831881) (lf 18143082831881)) (node (lf 12282388627) (lf 7822338307344378200092) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1130533261190987832) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449976937) (lf 140753461166112) (lf 7449976937) (lf 7449976937))) (node (node (lf 1252047979033059334) (lf 12215148598) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 171527639580712) (lf 123156845821996) (lf 171527639580712) (lf 171527639580712)) (node (lf 1108007568553853078) (lf 1062931982679457800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249001657) (lf 8560181064089500958776) (lf 17249001657) (lf 17249001657))) (node (node (lf 125905692598437) (lf 7822122127965194256400) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412128261) (lf 139650191573046) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338081) (lf 140753863868424) (lf 6510338081) (lf 6510338081)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p38569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10b40bc9195110546ae3398565085946a68c1805b1196469e03f83759162200a1b9c37307520dd28d2c05d02f144260f0910891cb078c8cf469191ca212c0f186170d221d7411087bb23470adc37c481591c220528d0c1e3049e0884898807ea33f19b40318222a33b0fcc21a519b83c6049c1a58223233305f48cbc849232b233c411519380da10e21a1c20102ca0cfe1a183a3067d46462e6918f8be2182a833c07320cd46360c585f90af5462e0ab85d90a9d43363b590cca313079c023820ea30f04ac0b350198b9a182a36dc0230172406236bc6db0c421b5a428c8f711ae21428c2c1c5025640628c1c66b0d29460679b87771e6545fe3318216a2fb150c2da517b874245e62fa81d6847b0f741f0823ca2ef174c8a5517587b60db28b9c88b11e622528b8c79d0df145be43788cc83eb078401d829b03e945b6095816ca2d7058c19e516994fe459e1708a72a2cb022c06a516383ae4586095915f811600b28aec5ad076940be81785b4a2b707a48acc6890479455e07b828301160aca309c3f10b9a173c21046118c2616843085155921221b61cf887110d9454e2fc8576a2a30d648a7c90310b323a442c514d9532076c527514b8bea182a8a4c08b01a5451e28f8722a28b21fc46cc8ed11b1450e3e286f2a28307ac141802ca27f0d34111513d856e1bda89dc01f0c7544b601a912ca2730fac033842ca26f20f446dc8cf11b544d60f486850c7544ce11191318df61fea897c10f022a35aa896c1e10892091402c81f5225701f441cc839225323b43fe51278df62312892c07d224721f4890c8eb0ff53276681830d193922664748898a23f18ec3cf871d0b694476026841e8f4b16f43d2511b87d2100a88cc837222f23ac43e4eb3a22e3b041208eb2a22f09641268eac800f001c0555115869a2cba889c1e103e91e963cb87a4a2171e7c885511187d2190c2298402a21f203c41d510d8dee0a041da510b8e3216d2884c30d0c8a00fc0fb51078c86115c34a510586fa210c475885aa2071d443da5101825605a287fc1d507ca0f8437c50fd88f616ec24950fb8bf2076206dc5fb07ca1f5206bc0d70026036a809c3dd202543e62ea840909691dce3ce85f70ee61f4a87bc74d0e7618ea87ac3c10d821ea2879c79b0bae1d0c3dc50f18b42075a877c1ad0a7606e23dbc5db0f6d43b627786e31fb905c63cd87b50f6e1c5c32c863a82d705ac00a8170a1d70f2c0e150e9809a106a3f4c7fd0fcf003c3f487e6a1cf1ab424350e180e24382872c79d0ec21f4c2d48722a1c7180c3e0909b91fa22ca005c00b0002426a870c3f30aea1a1c21e50df87c61f5a86ec6550831436e32b826b0d4543660f4835f04da08ea86bc08321ab164484c8800a1a719140fa4a6f94be1bb453750d185a241c434590cf87e6066c21e50cd87be1f42865c5410a8a16d23f5c67f04751f9642d885f0fca1fac46f88c921931d7c30b8694a13b002c000909ca18f0c041da50c58e961e42861c3f308d219f421d50c185f20dba85fc04d02d942f6026854902d942ee853885c91471fac4518590a17304ac0ce47d78f3a1f5a85bc8cf10bd42d61f881e7009e00b2859c51d0b6942c61918333076942be099819ca0b7119c85048dd8012000482d481d91da20723f7c7ef11b942b6331804f083942ae4588878a0b7051482d8590a1532284853c8ed107142962ab8590a14711a4850c67d212d2a7e29c8a9ea13f04b41da484180960cdc0b647f38fe6210284ec6430d2a415c202509b8b2241742025099919e228a21bc3f3086d425e1f98438a12b1a0c34582d6a1170fcc84550938cba1b52806c5e90f321b8c26d87c1112f403444b50918d4e1bca847c89311dd42363ce823d0d0a1a243eb508b8d1610e2844c6890475421e0f4823ca10b140c30550838ba620ba840c3cb1ffd41fe0b0814f005941f60a5815b005941ee14082da9fff17647ff50798baa153283bc3f30879227644e8602a0eb0fcc839c68b087941c60f4868b047941be3ee87d9185941b628e8552901f2384407489391fe224a40fc8cf103d416e82d881ca0d71e6c3db506991da21d2833c68b0475419641488b48fef1fdc44b489d91e222d23fac7f51139418e43c88b1107d41863508476a0bf164482ec87520b723b445050058bba401282cc85311d220aa82ac5df20a91f463ce87d0a0af21d447688c6a0ab0f3c0e450538d4e1b4a828c85311d223d2827c28105ad413614086cd03fe0ab2825c62b0c621bca824c61f0c421bca823c7f911f141160b284150aa923563fb88d4a04b0efc812504391fa23ba820c7990bde1b8c3de503f8196072281ec1eb03da0ed281dc281056140e606e81d6a06f12142da50358f360f3436787b8a02f1e5c80b482991e620a2819c1fb078a0aaa818c0f503ad40be09981d4a05b0fd41fb85b4a057033410382b2a05304e4392854ea04f01c421c50258b961af43d4502385f2408614083c50769407e0d685cb037140761e3901b82aa071a80cc1c9038a0f1c0b650178b961e9a80ac15d0355404e0c481d4a023197c20f500f906e1bee47588428df31be431486fa917b1f9445e861ca01b235c482500b825600b2804c51d0a9d23c647988f091fb23fc47e5007878a0ab2802c0cf105f0f2c0e447f98ff220ba801c4ef2003179c3014fff82ae071a7fec4830965) (ReplayFast.packedGroup 6 0x234227826510fa10e647587fb2381107e201807e811b484c046843f1e5a19f41f990271b36107c79687811e6a10e41aa867503c6018c3c38f330e2a15843af88e3119e2124111823f242619f4046843f08b23c7c32a86a2a43b44c403c48758ade21d28cdc43f212d409e8138e8a99a70fcc0388575087510e679692130cfa0fcc046843f08723c2221ac5d50a9d107e90e8f091e2a484c1f9808d087e3cb46cd8059049e487c00880711d160d2c21a8f350cea158422c91e923363c7c7998e5f0caa152420f4435a43e007c0088d9b1e5a484c33e83f3011a10fc66984591e3e195420f841d0baa10d42b4856f0ec616d4241863a886b484c1f98f2d011a10fc21a51e9849e016433a91e8a43f484c046843f21423cb290ecf2d242619f41f9808d087e10e290dc3f3087301cc21c52198cf21a8a90bc3112331484e9098f26a42b435c89f5213811a11346cd52118c9614f43985199849e0d34882913e902723ac409513380b6049c1aa85652332478286bc84311d6216c1bf4177801a05da431c8ff10c60e7a1a7c85f119e2002046cf2d011a014c1a7807300e23c2474590d70f021e1c79a8f3306aa19d42b087150ebe239c437882502fd435e0398f0903c601b47228d9b00e23a2c0298f15049e0d2c86b821f108623ac3fd91330101435e03880731e12366c78a805300da391474590d70cea3cd43388f31056e1be43e487cb03b110d633e8434a41f1a7c31d50d7849e44cc8ee434f9e5a023486b834ea3b71abc37b51d383c6092c8ed51c1847602021a7cf151e4e014c6cd834f1e12093c4118e8b00d2391489980691e4e19dc6cd83eb00a60204402880310de22c4443884b085a47842ab8345237f47048df48238abe208a1a7cf151b3601bc0358e8b1c8a44cc7938d9b069e474a906c6510105220631886f690470fac1278880869f0d3c41148818cee2204905c34b23c102360468d9aa413157c2165207824e05da902c1e920cd47a689f87150fd71d7c8f4884c8aab07a43f545518aa2168c2aa51fd80ce47f28e2c3f1083d22068e2842c902b205444052038bb20712900c6210ded47fe2d785ab0aed20864758820811b08ec04646198c3218541a58222a23b0fc4024911c86530ca418e83b4a3fb47448e2913f83c644fa8f7c34d069647bc79a51ed811603e407b51d5824e05f28e7c2b701ed46ae1f58355235647848e2d1c5110944ce07f8eb0a23b12c420e44af895e12842da48758ad216d211dc1111d610236796808d10ea186430a91cf1e6a08ec78491ed00b20d348994e15908623ac3fd80808477473c11d8f1504da385211dd1d51e4e0204402880310de22c445288610cfe07a431e837f068a08ec350911d23f947ee3b0863aa3af016c8e8408d9e5a21d404650d988ce1a8a70ac7871e663cd40f4867f047643641a28e8b10463c9c1f98e1500ae475a411c673104547a643788e6917f23b445f861c90f307a411d47ef8fde21e246fc8eb11bd475e01b91b5080601ea43ac26123d9208e02d83eb0abe10b443e888311d6233c3fd882300f600140be457f80460362046cf2d011a475c8f6865101021ff4402880311da21bc4588875114a212c8f48f0903c601642bf8f330ef244fc79a457f8cfa44742338f1f07d200dc2bf511d87e610ec88e90a4a3d30204402886f114a19f41f9865103d247ec11d86a10876155c8f48590a3fb3ccc3c18f36a23b14ac88e51fb8102200c458886123f30d141bf51f783c6016489fc675227d020e35386d4810302040008082a3eb0d8411d51f387d200dc20251f18d4e1bda8f3c5570abe3a2c85cc19f2171023679691d7011a3c248f680590cfa0fcc04087fd100623b44588875109647c41a5834d1d163cd42ba91e6a3e3078c111867523a547be2ba8e8a811b02348f6cf1521af1e2479b408d83d23cbc33e83f3011a419c34f86a10876155c86b8001005e00dc0408f1f100a107c437852b114a164286bd0d723d314ac79b87831e66447629b853b1e3e447472f512985120ed2046c1e90cfa0fcc1a291e91d160d941b4808d1c2b3c7c2338438811b00dc0468083080744a443a408d99a60fa401b8405080614e4041852b091e397c4018e15025622c40228861005a0df40468307076a47ae0df816ea3d30d1402b80810ffa1fec47688eb10ea20848f48f350ac205fa8f4c67d07e61dc48f3c77908763ccc2338f1f23cb00dc8da51e383c619d41aa8222a3af475c79651e183c619dc11151df8cfe43628eec1e3069644ce8998080a3b70afc11051d9871a29a28ebcf2723ab016c040880510de221c8e891d3a39e3cd28e8c3eb0ce6157421651cf8efa3cda8e6c04d034d472e1f291c98bf607528e3c8cb0d294716458884aa38718fc34a51bf83c619dc22683eb1c8a3ac40eb80ff0bf60204402880310de22c4443884b085a0884268855d056e46fa8e0c06f1e1201c479386771b3611341f580691c8a066402983e107ca3ac407f8081100a21bc443842d09a215748dfcf311e6a46f634087750c621bf28ddd117118946e60e683b4a36f0b0411051b587d2192c2bfc537080915f62be85a90afd422e039908aa36714742bd47178e2e197c31d51b18a7210128d7c463235d40461f89010a35f237c41086690ac21d7c30b8695119622c440191ad80ae05f4002807e91cb0d54472417987d6)) (q (ReplayFast.packedGroup 6 0x13bc80648f383d24232476c3f1224123ae225921e91d3015491348e3869a47a2470c059242d235e02c91d28c33018c30c471787e21c5a467c0672355230e033920a9183078486948b98f2e43d245bc79b220522c627190fc915f175482241b9835a06e2456c5dd207d1eae3cb87aa83f307840fc41f383c207ca0fbc1e103ed06ee0d681ba837b06b40de41b7835a06da200c3e90801101e1f48406843f078c10f442d87d610b2110c1e3044122ae1f090308f871e643e147bf8f321efa3dec7990f7922a63cb90248f4f1e5c3d347a98f2e1ea23e0c7990f8121c622b90c8825321c4094408990e20222418c8711061219645c8864901322e4404488f917222da437c8b9111d1fc643787f0900b21bc40247ed91621fb2442c8b11109204645888108fc7235c3f1488d91ae2232403c8e9100d214e4748852909f23cc427481791e6205a445c8f31115219e47f886690ab23fc42a48a7919e238a13fc8e104fd20d64708834901b23b4406400f91d6003a30ec8c30c3921ae460861c8b3f22bc2cf48699156167a433c8a70b3d2196456859e909f22a42cf439f90d60e7a40dc867073d2066434839e902f21941cf427f909e09fa094c81b0251202640c8128900f205c0944089901202223f1c8070111003e3f1800e8fdb1fb400747f18fe2003a8cbc6310da5464e341919ca303019c8f0517f889a475a8bec3f3232508f60f4823ca2bf079c8bf51478f3e451a0fac64903e9439e1fa90e68f6f1e6c3db510984ba4422874c3f121d143761f890dca1b719fc86d47238f3e1c8a145c1eb05151f3e3ce87ce8fa71e743e947d58f3a1f5211cc1e9047108de0f48236890f0fd4243421783ce085a10ac1e7042908460f382108427079c109423583d208d220dc3f1083510861f884208d631e8435847b58f361ed23d9c79b0f651ec63cd87b088770fcc21d430583da0c12294c3f70a51083e0f3820e8f731e6c3dc50178786405a20ec3f1083910661f884189d6301bc7584cd38d0e334a8acc06f23bd1dce1ef877281b71e7406d507180e641c2856c3f1215940d62ed9034a24312a420e511d830200b2871c0e900593c9e22b8f269e131d0c3f042238cda078c7848222856b0c941da42af855e0e9415a50738b3e0e7c83988aca1bf018c0f191d5232e467a466c4571199432602088cca17b1a0c84b50898d4e1b4283ac65b2239408e1ed9022a0e722e443550678d0a1bca813c30702d92136437884c9e6f168c2bb4f3587c2075a799c02301ed3cc62fb90de9e5f232442fc8cf10be0e02793c041220e415c4664f1f8bd2438a78ac251227e3c2689386949d6307a41b590889d1707a41b08689046d1b6e2ee86da9cbf07a48fa4d9b860e0512466c3e90c8646c243ec3eb2411210e0399074904b04bc2da48038a8e45f23f2c659204d1a4629e840587d2101221ec1e3044510e607d807c847701bc0f4836b22b102366cd84390476210c4128e8b011a09942318557087a3c9c91587e51e1215d479a91c1011a19b41328805100621bc45888cd0d2a1c1c3488f30904b02341328557087a3c9c3f28f092456118c8e0808d0cda099440188b1109648bc4728f2f1e691f96046846303d2419c72283450fca3a2c4378805104a46b2421c23b1b3610e4046868f04ea02342318265238202342318265100a21bc46688431e6a19a434a86411e6d210e2ab843d1e4e1a2c79747e591ce2334046834506c23cd433490c88477366c21c8557087a3c9c046846304ca1a3c78a827b04763a2c2ba8f350fca481478491ef10851f960468557087a3c9c78a823b1d1615d479a866908c609941a287e4908719a43f2c7e506fd08ee046846304ca015c421823b1e11210e2ab843d1e4e0234231826503d2419c8e08345011a099440188b110c20dfa21ec08d08c60fac335805b10fa10b221cc08d1b36118c1328eb1224241cc91584391d163914784866d087a2134421886f11d623343fd91431cbe067c09591070d2a3c7c3208f33065e42f2722c1e9245110e6915808d08c609948af8f09087a10e4421443d811a19b41f982651c8a48bc21e515f83d2419c1b08f350ac24762839ceb107e60234347827500e641ca8a1c03300fd3cde79987851e6d4486758808d1b361a3c78a827b2242457c7455121811a118c13291bf1e1207a48339181068a3cd48a19121235d46fe02b808d08c6099411dc66d047647728c0c68707e648b28a1d1430119457e03883f3011a1c1c798868308793ac60468d9b08c609943478f2708ea19ac02d8eb122be3c2413a81e3168e157479a91811cbe00cc03f88031162212c11082c11e621a047975181811a09942318b470aba3cd42af8e8b06c6457c784805b23ce01a48df515f80b60234231887d23a2484c79a4eb19b363c9c046868f08ea118c132827b168e157c2ae8e8b1e6a3ac472f8033235219048c04eb19b3602341328463129625340958eb10222281c090812300d201148af522f8d161a0c7848f31236f078c8db4e45811a01cc0368f09244e3912915c059245607a4784522d80e610f2915c05900ae3c24745922986be419a913c66d23a5489604785b4a44701b483b5221821201f290fc641230547d634491f4a4271a24797514384ca4702797c08d0e1a1c1c7978f371e621a9c8a1516f8d5216d2813c7ad0da13cb68b7880490fb) (q (ReplayFast.packedGroup 6 0xde413d8ff725de14ac2a285410b2a17f497885110236439c2da87c71e114bc625484090236144a977cdf7020201549738489095238cc018808701560b8c07345718ae241da976c23f25d702046fb52e98c8a4a3a973c663009e1082873c08f21cd0a2e357828aa3cf479c40052919bee10fc22292910d45486e21f844f24363f1a972c03700fd1dce26490770dee1be42ab86310c421dcc2c8852b0fb21d52971c375119637dc970c44f23054b7e8e384398062015421c52dd82560cac0b652db809e471296cd0a7251d495692a81f6a4d7481c04044c9899249aa8e3c375238d4a4e9498df6a5931194266529f8a9223ac7f944c99bee1324903c1111df1430e327911b2226122414691649fdf195423584cc899337dc9648fc7089a3fbc9648fc70cde37dc02d90c309923eb432a92071ee20b0426182211fb2212c2358375099a01f40188e32a40f13247d68fef25923f1c6fb805b253e430c6a5806b25ae481c2618fd8a5af013c93452078caa11ac2668e331bee3cfc01a807d0ffa429c1578295251e07cc58b864d04da3fcc7c3830d1cf223b602691c0899b012447644c99fde4b247e3866f1bee016c94f90c31a8e352401b807d0992133426187fd0ff6200483490a70df6445c41090b7236e10b47b892071e7e193c94784052236170428c92d5892a2234434520780d619fc6fb805b1a9649a4135804b10f239e41a292d5240e3a9296ac67f00d609ac43c834522b24b4e1bf8f86a5a3193494752cfa0b63eb2966c45f1bed49a61359268a597195494d51b78ce246da964cfef253e4a843848fd8a53f4a7c72752c788b23eb2962d2c10caa013495e841d1e7e1224961c29501554b066fb802f006a00cc79f8e79257b09bc32b92b78656085294fcdf70202430c7f792b71c664a7c0178035006e3cfc7d68657257a1fec040843f08be23b47ec52bd9bee1bec95e84d11ee23f1c95fc07320b54a7e94f8feea57b19c446b52af861e4aba95dc7831fed4ade6fb8fef00624a7e26384d1256e4a7c7ec52b980f237da95bcdf7020201548618fef09a23f1c850807300f23dc43fd8671256b1bec46b52b380e24282958c64f22354a8633e92a0a55f19340fb51af8c9e46ba956cff70f063fca955c46b0d454aa624186b0a54f0be41b852a590e621ec8e7880501f201f285dd0bb06f94a7e2348fc6a4ab49540a2526f9bee49bc22280491f594a5e32692a4a527044c77c52918caa3eb291ad1310441430e7f78df725224a5c7f39235218638cc0239292a46b4a7c91a8faca53f08fc32a929ea46b11646fb50c3a52e3f9c0178011047e37dc125826104ae04247b88f871e7e19fc8ac804f009621e47528fad1cf20d1402b812700f61ff43fd9069104205f42ab92351fb2430c2af8fc6a46b130c91a8fc6a54b1e1c7f952a3820e3be2950c46922f948d68518fd9091a48d2348c6911fe54a7e21f8df7089a3f1c33e86a2a53b01bc934529b88ce107294cc7891fed4a5e1328df6a52b1a2c11c40ff81fe3be2937cdf7087e1124222926ea52337dc948929384ae3cfa948cdf72522092c7b85291847e3fbc6fb8d4b04ca3f9c934807300d63f1c2688e4ea51f00ec14a9112a51b010418681f6a517018c1a5843ca513198410a527b8086110c93d81f6a50f0be41ed8370a50b16842bd52838c3e425a940c3c5207549fe0c28136a4fb195c1095127849a47bc8939106a4f7429c4639182a4f3180477c417780ba204c410817701cd49de43d87f303ed49d629c8404a4e71d2c2a852718a5605b21c0d0bb070149be7ec8fad0caa23b292dc70724b549b62af8447085949ae7f387071fdd49a633f865710f208e410a90230425499e3318214a4cb0eac15852638cc6084a930c6010b2905e62af8178a4bf21f42af88a39146220a92cd2591f8d49761a59206a4b742f47f75259898a3f6292bc3dd0769495640f883ca4a705541e385dd038d49463888fd8a04f010c20281f70a56409a927c66d04a6088242bc7fd0ff6429c37d81f72226088421e83b9061209f41ea881710ae0d6225ec05904a6450a25bc4b70b4a12f2909c6fb239e46040119212a46b010491a51cf8cee019c37d91cf0441421e1688685210d438e09590e2a08b0b4482245278eea149c38f8136a223231c83484e7222121f6032887ca49b1cd431d524b8e2a46d43af88a710ed49261809146a48f41a488d5245851218ea921c5610ebd49062a48420a47f18a4368523d849247f291dc74b0a9548e633c91f0a46f204c07352358a721002919d04b0ee948c62e887b0a45f0e940e4522d8d0641da915c3e5245317ec0eb52278c861a5290bd069118e441a909c3450339482e0a88136a413190434a519f807a467a8fac64b080947be15f8220a3d3195420e51e7a132164a8f0c2fb026d477e17f8136a3bb093478351d98bba07128ebc54d0b5e12d28e9c5f503a547062a49010a37f17ec0ec51b1890a0252668ccd10b6946be246911aa357194435151a9811e128487351a180be0afc3368220a33f123488851998cb61072890c6790d461f748245103816200b287ec90111e222a287ac7dd0c2143be1a28774a1a7174c0e250c98b52153a846c2491e154116342823888771a2c21d503f8b7e43ba0bcc06502f140c602c91a0a04b113c8d44f158cda3c52806c0592331208e033882291ff) (ReplayFast.packedGroup 6 0x3dc46fb8245049e094c79f8f87257a3f9a07fc2c31c66393c6fb80ff1fce3fbc7ec8103259a0b1207fcdf71c9e118c07f82c5a5d605dc7b88df71c9e1fec37d82c511d23f9a162c80121320b0c7198821009a393c26486790caa3fbc7ec92cd098a3f1c23391c50a5642948ce42c3904201340bb8f711c9e37dc1618fe704a619b416291c11fe6190423192de887344f411042c5887e0b1217ac62b11010b160bb8f711bee393c1618fe70cda094c21c92b50ff50b0e7279259104237dc2a38fc7089a05dc7b8867707d6195426486791c9e03ec0438031009a04e40f180551a8e352420e84890d4608fc21c87fd0ff620343f386fb222e02ac0548221230221f421683bf05860b1417a8559100e206a2a3c6551042132433c804d08ce47142a185470b5642848ce80710af5151e4108655009a119c8e285472536132433c8e4f1bee03ec0438031012e01546a584b910061a8c8ce823f0bee1be415b80790ffa1fec40686fb258a4bcc7c3482182ee3dc46fb8e4f00aa39e401992ef1f0e093c97880f900f21ff441090691d4a47e430a86770cda3f1c7f38071259e4bd6019845924e947e67278df700aa05dc7b88e7900664bbc7c3824f23f14976023821290431fec410925ca5e339e46fb92ef1f0e05dc7b8824f0066393c02a92f10c2a47e68fc8fd9020601e43fd86fb23dd07ce18681f2a5e34bc48fc8fd8a5e705dc7b88df7049e393c02a92f3044147e673c8df725de3e1c0bb8f71049e00cc727805502020afc8fc80791fce1fec37d91ef25e7087c33b834b1f8e3a9423492b2a5e337dc73c803302ee3dc49778f87049e393c02a810300f21fec37d87fd20d24bc47f391ef0cee3f1c22f92751f5a119c51652f19bee39e401981771ee24bbc7c3824f1c9e0154081807906ea232c33684610d294bbe73c929923f23f9a3e3c7c71c9d4b6e33192daa3f305dc7b88df704a600cc727894580aa040490e91a08f8f03fc6fb423986ea01f20bbcdf71c9e015408081771fce25147c392c122b21e1c7528ff3047239e48738f3f21b610fc03d87fd100214ec83490990b2246d42af87c6a1cf095c326831321cd297e41c81f6847305dc7f389451f0e09b48ac823909921a146fb92b91e7e095c52f91f91f594ae602592bca3f31954351846725d9297e0bb8fe7128a3e1c9608df71c9e040402a8a5f107e0dd422c807c94bf05dc7f389451f0e1e1c7f9864d2582444c0bb8fe7128a3e1c136823909920b8c52f82cf02ee3f9c4a28f8722b20742813c64f204d25168fc8f3f1c9e05dc4a28fe6a3f337dc130823902ee3f9c727810109921a1402a90db04d64bbc7d680372572200485b92f100de47e443c52f182ee3f9c13590db1bee098411c8e4f0202352c4f492ed00e611a49348047023d4bbe1358d4b25ae119c03792ed9f8e15f4752855f14d108e60bb8fe71c9e08e47d692ed1f0e251479f925921b54bb632a84c90d0a09b4351925988ce11ac92c423982ee3f9c6fb8e4f02020154264803704723fcc9768f8725de3cfc12b80790ffa41a422c91b4a5df09b43428657071a0e4c43c801104294bb66fb803704c24ae43fe9069214e4abc79f90db087e46d211cc23902ee3f9c3c381a8847305dc7f38e4f09921a1403791591f0e08e443c826b128a3cfa969c71b0609469602283f10a9200b421080b902dd25166fb8261006a040402a807906d31ff485392af255908e66fb81771fce45647c3826100de393c08080551a960d1411c89451e7e49a40178368928b37dc02a803506d301e440090b706f908e61b2836909921a146a58239076a0b2c8ed47c79f5a119c7e3423983060d146fb81771fce45647c382611c9e040402a82391f5a00dc03c8801216e37dc8ac8f8704c20dfa11cc3a5060e05dc7f391591f0e01bc0f48d4b07e2195496b8f3f061e0c347f98e79009a15248f5802d236210820bbcdf71c9e0404264868504ca1f1c8d280810ff6200485b8945047221e415b834502ee3a9490d92d2a3d701148f54945a34a37dc1328e4f020202043fd911700e601bc7e38ea50cd621f209ec239204621e2053d0691bee00c4348880d04220854146804f014e3eb41f48643080a050409e89450fcd1a4631e86630cc21a447d6521b80de0d7c43c51e786561e428d2c4c90d0a486c6fb50e783ee3fde41f837500f121060258661066e08523e3cdf704ca393c08084c90d0a01543e38fc700e6466c8738fad006e01f43fe87fb20d2429c41090770aae23348da8e791fe63fdc42081250256469475248418c8637dc01b84050a5609944208f3f25d2409c0228e329fef393c6fb810104ca1f1c7e3807309921a148cd805521ce3eb401b807d0c861ff4834925120ee155c4668e79236a3fcc88d848907e61a3c0f491e70bfa14447fb8ea5030a067c13d811b0096198419b802d0166085a7fbc1730352439c7d684c90d0a1f1c7e38073233637dc01b8e4f00aa0994080807d0ffa41a47fb91b50f0a3fca8f3cdf700aa099408091e700f9439e3e390e71f8d496e024841aa1cf01cc409d25b0e2211947ec47c78cd637dc22782651c9e0404976837511961f1c8838fac8f8f37dc2278e4f02024bb41ba88cb04ca1f1c7c382691e7e19148c147c79bee09947278101089e4bb41ba88cb11d63fcc3fd84c51fb2200484c88130ffa203434784c91a96)))) (q (q (ReplayFast.packedGroup 6 0x3f9c2338fac814f0b4c0bc8df7099203fc1618f7100b205dc0068f3f006a206c03e880121321304036868320ee155c04580f70232029c7ec42d382f237dc26480ff05863dc402c8177001a3cfc01a881b00fa1fec37d87fd214e41a426090a500da0fcc6a582b705a60b3492782211fce18549478467222607dc7198fad051a0c1c04592f52236101473c84890a56011406c80d5037e427c2a3481b899203fc26090a502f237dc0068f3f006a0b0c7b8805902ee03e49498fd9254211947f38fad119a39e440d82b7249e21140849069214e38cc02290c2903703fc26080f900da37dc07b808b254638ca260cfc721aa132407f82c31ee219dc0bc8df7001a3cfc01a805902ee351c6a484c101f201f43fe87fb06ea429c37d91171196444c0fb9181044221f41dc82f307aa09f440d885906b24abc34a8ff325763f9a260cfc721aa132407f82c31ee205e46fb800d1e7e00d402c8177098241cc7f3912d00fa0dd44659182a0e7132407f90d5216205e46fb800d1e7e0b0c7b881771a8e35242358fad20e644b69038df6a0e719dc01a805900fa1ff43fd9069214e1bec88b911b080a444c0fb9181044210b423d85190a6a0ee417983d504fa17ac83944c19f8e435426480ff05863dc433b81791bee003479f803500b205dc6a38d491fb24a4c03e912d098212fc3fe87fb214e1bec88b81f7230208842168ef907720bcc1ea827d0ab218041cf8a0910ca16dc8a550d5801a3cfc3228fe70c9a4ab2858d0d51fce42c47ec84c90cf203fc1618f7102f237dc0068f3f006a01640bb86a30c7a19547d684f300fa139492387fca163132433c80ff0d4618f4310904921621bdc07c82d30a2644848dcc5f30fa54356928800d1e7e19146fb803502ee42c486a8837233f0bb488950d59bee132407f82c31ee2016437d82e9249d42c60bc8df7001a3cfc01a84c901fe0b0c7b8805902ee281c03e81190ffa4b64719417981fe13246fb843f214a3f1c22781791fcd429603690bc82f3132433c9290801b13246fb8179001a10fc85e8fc7089e3f9c474c6790287195c351400d828639e44208ff31bee132407f82c31ee201640068fc702f242f44748fe70c8219b402581770d2a231c83491e51f5a198c8f3821491d305dc6fb84671f5a107e01b841f2369050e0bc800d1f8e132434180ff20ee155c6fb82c31ee201640bb803302863eb403f853921a923360199143080623320a1c179001a3f1c264868301fe41dc2ab90bd1bee0b0c7b8805902ee11947ec914310024264053d2790b2500360bc84c901fe0b0c7b88df71a9600347f38657014e39e4019814311d24294752919f06360cb41938ff32162084c8e083331f5a0fc48a091b8a38337dc019805902ee107a858cdf7006601640bb80ff0026013c8588faca33f050c6fb80a71cf200cc0068fe70cae05e426480ff05863dc402c8177042a004c0278fad0f0e3fcc858d2a5066542966fb80a71cf200cc26480ff058642947b848e9828637dc0538e79006600347f38657099219e407f82c31ee219dc0f3805902ee352c00a821506360cb419388e9208a3a92474c02b02661c8c31d86af2371050e6fb80a71cf200cc0068fe70cae132407f82c31ee201640bb8d4b11d201fc3fe881d216200540928131042a084c0e68307078a050a858c4c901fe0b0c7b886771bee01640538e79006605dc03f87fb222e10b42ab86fb23020d1447481790d2306ac0ce43338a7a47d2053c00d1fce195c264867902f237dc07f82c31ee201640bb804b257a08544748321066204ac05387fb253201fa053c4c901fe0b0c7b886771bee01640bb8d4b0df6088415b81cd23b60ed2006cdf702ee0ccc0068e79009621041958ff3042a190492c400d8666132407f82c31ee219dc1f58df700b205dc019807f0ffa1fec37d9117044210b415b800d065a3fcc3209024801b17ac6fb803320d21a440bc84c901fe0b0c7b8805902ee037436e8d471a920854009804f008e03dc7d68e3301f2190c202919f014e146400691c08667132407f82c31ee219dc0bc8df700b205dc6a588e9253639e4019807f0ffa0dd4834881d11961a449048ff3256a190c7d6804f042a084c183832306664b140e690b0a58b37dc01980ff1a9642d40e6812502873be41da8143053e06d471952b582ee37dc474929b1cf200cc81250b1802602448588214a53705e40bb80ff1bee21040958ff30c82409494cc03700623eb4719808b216949663318fad23f300dc81251c1a0d201640f180370c861f9c202911b0902170489ec4d910431fdc4344179899203fc1618f7100da3f1c33b8df700d23a944108fe7089e44f40028178a27b37dc22790a58cee01640bb904580fe1fec88b887c9c9f221443e48e9899203fc1618f711d4a37dc4118f869043132407f82c31ee201b47e380691d4a00440bb8657042a0c1c4108f8711860d2c88248218022195c10a80ff00d201b40bb839325d905de07f84c9047e0b0c0bb8f70858701ac82241779bee093c1298f8725323f9a07fcdf702ee3dc441080ff048a0b0c0258f3e900f0dd446587c78cda1a52162d1a3044103fe0bb8f7101fe3eb41628df71c9e015401b87c700fa0dd446588071fce22063fe9069236a4ab2403c66d220d151e02291eb02de40f488142c59bee4b1c07fc821009a03fc161c82102ee) (q (ReplayFast.packedGroup 6 0x3dc28f3c47b09b1476e0ae833ca38301ac01651ad85460ed418287738c461dca8d2c0c70561466e3409232a25b17d48094fad8f321d6c1798fac9d4b0f8475251238d0e467286cc89709a543462f7847b20bd433e04b86b3056142ee37687c0a0a3414418b505f8f82225c26c5045875e0ab2805c09703793fce0b181c690df21bc4834fe78e8a1ed27ecc865120d3f1e3a187b49f5b45543e14f878eb61efa7b8c5f10c19352e6a584929e7f0ee42e080a51df305040de4ea581e245e273cc5cd0c1938ce07882da9bef412490c4d4b911a20b26a4c86f11f1351e1fc84909107030c0e4488185560a1436848578a96206602691988ee718c43684547844a0b52264c5d303911306038843689030164226867700fe448c21643698c9e4a3a1a9c25501fd0d4629c804120be1012169c65521b10a4e957830f2175077e32986551f55070602a810100f105de9468839010103fe02192af20c646d2029c04502de07042da400d899203fc00682d30ee642947e380530cee3dc413683690a8d014e77c84c103be3f9c26480ff0ee642947e3805305a600340bb80dd1bee351c6a483691d4a0d742a3826d1ee205d603f81e107d61ff43fd90a70df6445c8899181085a0a4c147835306a205d440c87e709021f8a2a3c0ff03be07bc00684c90a8e09c21b4c4c901fe1dcc42b87fd214e41a41b48e7902563be426081df03de3f9c02982d3001a05dc6fb8d4b06ba38cc02281cf11023eb4813819f0312421c1384881808a19548d4888290af1304896436983be3f9c26480ff0ee642947e3805305a600340bb8df71a8e352426083691f0e09b47b8867711023be442b807e9df30da47c381df252e0b4a440c4c901fe1dcc8528fc7001a0b4c1b48f8704da3dc433b84c11fce014c0bb90451bed0da626081df1fce014c16981771bee0da403f44c1899203fc3b990a51f8e11346fb41df899203fc3b990a51f8e37dc22682d3001a3cfc1378f871bee220473c84c901fe1dcc8528fc704d63dc47f3805302ee13043fd87ff0df620d44618ea500d23be408881dd03be06d4719808b239e04642778fd89103132407f8773214a3f1c1698fe700a637dc7f98fad088a22042604ff38096132407f8773214a3f1c169800d04d63dc41378f870cae37dc6a591c5089a208c7528069025642d404981cf10053f9e26480ff0ee642947e382d3001a37dc0178035006e00cc01892c11e7e3eb473c8e331f0e079c13583f1011649bc7b888231d4a2336034900a9107200c8e24861825e00b240dc1150101204e33b82208ee70b4c350800c8a8f0b4484386f907be47221aed28f021244aa029c4c905a619e407f8df700a6015c02c805b1d4a3dc41ae8fc685a703fc2648df705a6014c02b805900b63a947b890d11f8d0d7616890cf20e10b4e2a38fc71fce132434180ff00da466c6fb82d31cf205dc40988cc85a7151c7e384c90d0603fc036919b1bee0b4c719803106ba0dd440d435d9fce220c7d686431bee151c7e382d31c6600c4264868301fe01b48cd835d1e7e00340bb88cb10c21a543368f7105a209a48388f87068a206c1be8801060e42643b987909107151c7e38fe701fe01b440942d39fce03fc03682d310263eb2169c35d1e7e012c0f383f301fe01b4045802d02563a942648fe70d06466c6fb80370c860b4c3fe880106ea41a484c88cb110647947f94e4f825a0c12441c35d1e7e0cdc7f384c90d0603fc036919b02ee1a543368f7105a21dcc838454786ba3cfc7f38df70846151c0178037006600c47d68e791c66198c44191a5238a4b9c254847491073f9c3358df7089e151c0188e3311060adc07f808b02ee232c1ba808101f203dc0348e4f1d4946960bb929ea25b05dc9358df6910703fc6fb8547006238cc04580371f5a0fc40198e79005e3f9c227866b06ba3cfc0f38177099244b42168883110e46544268805249e3dc40359087005a0d1409591ad1d4944b607f8df70a8e00c4719808b06ba3cfc01b8fad07e200cc73c802f03ce4694016812b2259469607f8069225b157c75245479bee3f9c227866b09821fec88b887d0a8d421e03590868a8f3be407f8fe70cd637dc227835d1e7e13043fd9117085a155c75281770df644b47b89181068a01a43ff8835234a3e1c85c8e79238238cc2a3808b216a23364668fac8a8f38cc752817701fe01a40118547239d47060da8df7022207728d2c00d06f209e2896c0ff00d237dc7f3844f09821ffc41a84c9210e0b448968e7903260d7479f8df71fce113c07f80690846079c77c8111234a38cc023808b01ee42d40168119031211c449751a5836a0772896c35d1e7e05dc6fb8fe7089e19ac1ba88cb24123fcc33080ff00d2079c025833702564b8c10b86431f5a0fc48d2854922820ac41e5816ea16304bc0b3435d801a03fc0f7835d00d609d21aecdf71fce0d747e3844f00b605dc8588e3321ab00d4084912b25d142c60f78fe7001a03fc264808b04ea0b4407b8547823249421aec1ef001a03fc264868300da41dc13d8275210e151c1ae90738bf2075240dc0ff00da132434190771bee0b4c75284c100b23dc42a3c19b210d13060bb807f1bed0b4e0bb8df702f3015c03f40a782120202006c1791bee132407f82c31ee201640bb800d1e7e00d440d807d0ffa429c26090a5014e38cc94792e90c9e) (ReplayFast.packedGroup 6 0x7ce01f81f2a3df195495551af80ca49b2404c03b235d1f8e0209274835f017c8f74129835e04a20d8c1af101102260d8808884ff06c43f141e583ca09fa9b7c3bf26dd3e1e1eb8f86a8030f24a0053fd87864ff2958c0432561204e0338812a6e319849b841df8ca2077a96cc5c325b1479622c91e48667010419945718d0615c2979c3c125e5220e1e588829fe717647f952978ba24a5a8d0c24d2341085e32e8216a7db0c949f652418cbe4902931c04f24c54cce2ef9332887701cc21d515f809e457aa0fc3e30de208a4827541d8b7613dc301536f8b924dbaa0dc5f50c1950660e4936501a9505e0e381c9011641faa0ac161039548ce1e185cb105223c40dc9233202d504e11291749f0f17b47c354118be60f7c3e953f58b924fd2a07c74b0a9d4a4e1e59292a3830bec8e0540d81864c4aa05c0c5265d50261f281d6a59b17ec1f287d7071a062496691bea137426c3df454787b6151aa03c5fb07ca1f4aa02c47b0b82167a94cc5a10b521d2c94c540383120f741b654018e8a1eca9ffc3af074607ec15651c185ae0b6c04591c0a08b0f14822833aa7fb172c0dd53fb80d6456a9fcc5dd03914fde36787b6a7eb027c0dd51fb8ece47ea8dfc3e5237d4fce3768bb2842f011c1538216895b127c25685b4a7e319649c853ef806e190c812423d8d1641dc2fc823d03a90e661cd839910d147ae01a86452049051629d8313028915fe02281bf0afe47aa9f6c12d25a5493e02c924ea04f41a48539026a483013492053eb8086193c20253e98d4e4f9e34186f2a7cb0c4c0fb53e38022425a9f0c40908ed4f7e379876922454f761a58222a7b7129c36853d38c9e4f4a93bc64f008649da9ecc0c70da14f4e02193d2a4ef0ccc1899276887319dc03386fb08714f5e021864f22254f561359210a277008489d53d3a236418c889538988d64e228d3d28d234e20fa0bbc64f02ed4a36327928ca7a321ec4028080a79f040403e53cd856e08829e5c6432235235e33b88d6a79311949c453c788ca4f1244ec89d0f514f1625390aca7871a0c37b5211808e4f0a3f7c7ef24214f0e32e82a704254f0634086f6a4ab1934189925485a719f416953bf84960afc1a581c12262087a807d00f22254ef63278043225744ac88953bb80da11d29dcc24500f94ede2e583c30f514a560399294a76b1a0c8f853b3a15a4ec625382b0a75f1da42bb4823889a208a9d6c55f09014ea6021864f27520da29d5cb2305d62d7a9d4d06322354e9e3b88370a74b1f643da53a3861e2c42200c40308014e8639a87b4a73f1cd4391521d80b248748db539d94360b8c508510fa21e02aa9afc04b26bd449602d912522fd4e6e33c86f2a73344949c940838cb6020a9cbc1b5157d4ba612c92e8a72b01348c34083894e020a9c9c05b08594e463539134a713196c9c4538f8c521b529c6c6690d294e2e10382aaa713129c20e538780b64e1612d807ea707093c03f5381869a2c929bfc55d09014df63a1854ea6ef4ddc0fa537b80ae01e29bcc08701fa02aa9bbc83f06ea029a9bad11b080601f29b9c059236d475602b91d4916f175c1e488b69147157445191d0a6e30cb4108536f814a06ea9b6c3f707e615e29b5c65b0cb2152a9b4c5f90ee2066c2bd53678f421ab42da527382ca49ca9b2d055008a4c6a9b1c195033200b29b0c5e90f3206b42df884ea6bf0cdc99a535d850e0b6a9adc3f107ea12ca3a7c5bb25c51cf639e874f0c754d661ee85f9033607529abc5e50bd230aa9aac47708de19f483b53538b7e076c99e535187ba06240e8534f8bf2062c0e9534d8bf2062c0ea534b87ba065c0e8534989e2179c9a3c5bf03b64d1699e9343a0ca180a9a0c0cb03954cfe2d785ab0af54cf61df809d03754cee49981db12294ce622a84531be111867d18dd708c23ea299bc5d90fbe1d0c999c3cf0f694bc62ef92f0a637177c98d4f39872a4cca077c3a50742089c0774f0d9b3e3ce41298f0ca66b198410b53218bbe4c82999c22704e14cc61f182dd8ed217dc3e942d985ba0eac16c532f82ae480a989c3c726254cb61128372a657055c2a652d58b824b52994c47b1fb14c9e0c781a8a64b17cc3ee83e30fa94c8e2e9901ca643055498d531f818a415298ec5d10be61f6c307531b879e071a98cc0c5038908de3448236862f1cac18b531780d608d298ac5f30c194c4e0aa81c2a62319741095233827248ca987c5c70f514c368a787c2a617197410853098ed61f4a983c30903794c162e68f70a60722a4980c8ef25ff23f497ec3d724dd4bee1d283a10746089416b87c506dd4be61eb87bea5ef16ec35f84f725c54bce36085c70f554bc61e7906aa5df17cc3ee860c9173171c45c52ed879e3ffa975c77f0af94b8e23d8494a5bf08b48ba526f8bde49ba96cc3bd0e561e9a967c5070b9e182a963c0bf258d4b361618372a58f02cc01652c58b5612e2960c65b23894af643288f8a5770bcc94d52b58d7611ec3d492ad9a921242952d14f0f7d4a8e0638122a53f11ec248529b8e56414294cc15d0a9d4a4e2e99292a52f17cc3ed860ca527420c0e38045016e051c0165051877a41443d3526b879649aa948c5f30c1549e6290813681df03bc16a526f8dc61f02935c5d3110549660fd833aa4a314742bc524781864152919c72506790d5e10d8356a40f030c0e151f58ba2))) (q (ReplayFast.packedGroup 6 0xf1407c82b329021ee282fc5ef20bd54c617c83db076954be3a2813caa5b063496f552b875e0c8c15655298f36501c06d85fb0d02537aa88c42125ce012415554f9878a081ca7c54ef8c5a18cc37954ad8bf206640ec41b7813e06da09ec13d07c252b2a70c5ab016e0252a6cc3c327e95326130826504963d2aa62c2491b4d52b609e83e529de30baa45c3c3203d515629187630e721c8a09ed4b528aa04f4a56948b2a0552b609e8387027a5154a5a8281295a1a14a25d44b0de552b661794b505020b6c5fd83d7298904f661694b528aa53643ce89a7135604f48108227295a532457b54d9934e26aca5a9429296a0a046178bfb07ae531416d9455185a514c34289a713560a041e281fb2992089c1568af70d4e52b4a6194d8a98b52d461686e309e65312a2ad45529c1540e06d877f288d5386a5a828105aa413c4d389ab078a03d407995030f3a5384a5d820929260ab415580450cb25442a81c9ab134e52d4827828105aa13cc36e8c2d185e4124a6283d717f60be41b786812a0553162f780dd134e26ac1e2926f20be240423d94c518322bdca3e815f029a524aa93c6e31dfd512e3d0944aaa4b37c412c8da2a8971a9ca255503a0461e7c3d0863aa9b3540c89a413d85021e74a6c9023027a51b403791beaa4736dc1268df0a98b0f0ca6254ad875e0beca56550b812e542aa90c8fb0f55547e0ea806903ad54761e2815f0192070aa8dc8ef11fa3e1aa8cc5a903a9545e1608efcaa2b314c1318c5aa99307ec1e283c32992496419c87250272405c823901ea993172c1e183af27fe40cc35994c8aa2719ec3eb5511878a0cfc19e8207290d53dea7b8db6a9c7538c7104ead8eae1e3a6c1cd8304b6093c7564d839b0a090c6c1550faa1e09441278d8eaa1f3b041338d8486430c841da550d9eaa36dc12d8f10aa171fe49fe550985f21dac1b754ef975a1b943f094eea19f0f0c867550784124112a82c0150339529e2fd94a6aa071e7ca4154ada06602dca565501887e1a52a7fd4990c761dbc115836ea9c30f8ca7054fd8a6e3df2a7dc3e1204153e606482aaa88b1dc40cd8370846f1764a224235846e41c411a806f0af953de6d182471be150a617c94c320461e7ca1454f5a26e1cc2479c5fb07ca23caa79c2fb02560ce2a40c5a1290153c62f693e4a9df1be477f542985f2408c1ed87a1285153b62888f84a9d7062c0d254e98e96539e0ae833ea9cb1a043ba54e381f63722a3fd47f1059538637886ef2905537e8168170a9bb080419f54db8d921ee2a6cc3e30de20b5ca6bc689288d42ee2f790baa9ab0f942fd94b0a9a701a40d154d18d421e528e0c3a9075e4702a67c5a30b5e12eaa66c15d05f652faa65c1ed290d406e1e283e12626406c05b80c90b42169c45594bb0059532604b87a9298f411c9fe54c591e220a42e593fd0f52025c3599280a58b168496250cf91e220a41e285cb24664ff43d483af219d52663d09498a9870f141048749067544760c3911ca8fb033ca3e543787ca50daa60c2090e920cfaa5fc18124f1462e28e918aa97b172c3d454bb85f64082a59c5cb078652cc0dc54b98d3a1d243c8549381ea524aa5bc20702b20cfaa5ac2e91759510645c8d4928814d060af9340a967411c80b54b1a9564c4aa57c207229152b6064802ca957075c0459460a95317ec80954a7876a075ca52c09128c1528e0a6815f0059528604f947ea8a31754a28516b878e45aaa20c5c70d825102a4fc277047606a2a4ec5d5205923ce479806b2451480630f9200a937025c9fe5499850a0ed2205c6cd0815525e1d783a5248952561d783a50675524e079802ca9230524016548f88ea129c239548d83aa40bc0ce472385fa1c8aa45c2d124511fbe3f7833292cf0cec19e804b042525964b289670c752e2e35e8b8aa9130bf439c90e49e631da4798548785f600b2a42c7490f19520e1e29021207a0bf431d5481a292075aa18c5d5081250c42a5547f911a50faa3ec5dd039551ee9088340a8f30574a155477844e03d416c5475829a00b2a39c2d728da0b6aa38c04908ed51ae0e3946b0391491681e9245076951be0368472a8db01ac43c546b808a0352a34c1c9038e01148b25467a27618ec01380f6a8cb0f8c83d546385fa0ed2a12d4250681512e1e2944aa8c307540eb806901ed4eee9dd9156a8bf0124210545d80460672a2dc2ed16fd516638e863aa8af144477854558722514e1778b3ca8a31024259544fa80e4f0406d544d89e63bc2a25c2ad28930c6c1da54478bf60f943eb544582c6072aa21c6f10c75505e2ec9416a8830284a1fc4e725c550f614292a8a877405c09c87250aa150e61e580cf056150de06e9228a86b1bbc95454338ed6501a7f9c3c71fe550c62d784b2a61f1aec987542f82ba1542a16c20304f5102e2058664a85710242a8533d9152172c823933ca85318ec3b7822f06dd509e101863aa84b0ebc159476f8eca1dbc31d5423878e071aa10c1fb04f50d7612b835ca1cf00fc87351278cda449a78fc7991e3d051601f8144953f116454f521d849648729dfc059277d4e0e02c9382a70f11349c35125889a449286ac25921a949ee327927aa53b09ac94e46db80261b6a9f2c3d9217508f6039823ca6f719049c652ab8c9a4f9293ac51d26551d3e271874ea4db00cc9bd5259878a496225ec4630979) (q (ReplayFast.packedGroup 6 0xed4ae286cb0d8a1b3c81e80f901e6524c243851109e6572c09a81310c7608a434c904f27d21a047f087af0b6a17e475f8edd1d0a3bbc2b28355180d3f862738fe11ed23a747ea8fb92a22233c2218fa29c970f8414082250a8e0bfcae0904e97d304f41f082811c962fa483d82d5045241cc36286f2a0e70a041f0879b076a41cc87887b8a0e7574c9694be981f2392c1f082810f360ed409e8be9209e412c1828015026204b48a493f7206a1e140d28a9897d304f41f082810f360ed4ae2903d01f208a483995330d9e1b14365851109e6452431d95bb011a0124022872129fe1ebc2a98e551dda2fa476854ff89ce3f7c7d18e7317d314f41898be89c970f843cd903d05020ed4112838b0a8e0bfc82795c92b8138be4d58e4b28b652d4140903b07c238bc83d82d50d4e46b611486f29c5f1f84a2d94b505020aac81d80f9235a14442798e2f021237a28d6c28107c2079c0fe94932b961f840ff95cd0d8e413cae7863b026204b4ae84e4ba8b652d4a7f8e4aa0e703d407983e1050207fc0fe80d3005a572cae64e4b934e26ac3f094b528b604f407c9073235a14442798e4b020237a28d6c3e101f2452428884f3002a07f469b91ad2a6541cea5a83e128b60a0482680cd017641cc83d82d52096089cab5802d2252574e09881d0a0e752d4a2d8281019a41343f083e12926572cae6904f2b9e04c409690730d4e4fa425886f30d321a0477a8f051d8a3a247728edb0886233a839d4b507c2516c82780f50fc254ccae8907304de44ce77a870d1df541ce3f0907301f241dc3ba87930d42144c2798de91ce63da47f08fb922663a72ae8c6810d063b147728f051b2a396c8998e88ab9f0f8466483b4ab9b0a0411482d10c761b1c95455cb8f3e56fe18183b4a9ff0f8414082250a8e413c07989ab29fe40ec15586a703ce07fc0fe838b2b7d53fe140854701ea03cc1f08225209e0e2c07c95c922924134a77904b2b8e53faae4c1fd04e1571e31786350de553fe1c5802d05fe53faae2c63700560c12ae1c023002a034aae0d4ef292556fe3b79547265956f609881d4ab771c6c969956b002a45229f0c6a127c155362f6954c82ff0244158417b82fe00240bd55b98e8640d2aced01f202e04e4ace55b7877a4c3aadad583208e4b62ad9c5f9236556c60fe827a9f8f079c0f4827289cf175c7e344d988f6139c26c4bc58dc61b9c5e255af83fa033415755ad8c3e1bd2ad5c4f309a556a61c5836eab4f1ec48fd5031889a19dc818524d895a152a3d8c5db0d921d043d847b78bb61edc3da86c30d924932ad2c67d0c75568e3a187b0ab431f64a1954f987ba53e2acfc6a104f1566eacd8546ab3b1c94804559b875e504aac6c3c32b195666290851f06090a2e1da82cd05153eb61ea86e50bda3eb28a8c3d70eb645447c347f1827604fc3f852cd8ed64b32a50d4a111ed565e17f83b4ab2b195c10a55938e6e451aac8c82b055d563eaab85af21f1563641488f1203e0c4480b558b8826199218bc141062d56263a387372885561e1899016ab0b1d1c3ca5583877617140a081b8ab031d848fd8305082604b42a8529b8b96050494d557fa9b2411c987557d8ece1a8aabdc181060955e633d87749057013c93343159056214c18a557785c22da2abacbfb06f62f5aab9c7470c75520e2e583c329064ff2ab4c2b1055a011c9444fe787ee0fc42a5473387923f9a397c7450bb655c230bc7330c2e1cbaa21c6ef28855416ab4950501a955c61e4952f0f7155be8808850aadb0cf4025833aaad70b5416d94ef226955a600d801101a9559e1e487510bae1ee2ab2c41502ca41e2ab1c5d5097616bc2a955618dc6278a77bc6e31ded49760aa925d262504f609e945aaabf16a40ec555d898a391aaadc287017246c2aacc51d2aaf102483c52df832e4b7aaaad4411831554e06d8777288d554632c86d2841b083419f554f80de0b62a9cc1eb03d20b5a428c3392a72084a14ec851053955363ad87c2a2531e84894554b8a3a1754204854aaa9318a43695547832e064c0165545aa8201bc16a54638f3e518aaa1c045008e0cfaaa0c2db05aa1a1443c53a58bb60f243a293a4a1671754859553f87ca52aaa9ec01101ed0a2e048828aaa77177c97895290d4e036aa3ac7450fb24cca9a0c5dd078e4d02456cff3078e177492988ad0db651d4a11544587ba51124e4c9c9139600b2a9ac74b0bb254d292ed53924ba0ce2984c3df261154e619c8661067954de038819ca4af0be492b54278eae1e328b5c16322d60cfc17e9426aa6b058c804552f867619744b345978b2e1ea2a6ec15929b954861708b7eaa27122c958550f8baa12ca2cbc5970f8153e62fc819b03b11fa63f4807ea90720c4a9051c19b4a365c12e8dac9d9316c42d3854c94af543c6c38ebb04a63b2209ed45307220f14a5a9453027a1e6c52b85df2a5e1ee436286cb24b226ac1d481ed050253e41e281fb055609ec8e08679290552062fd902ca8ff19e4a894a57a8fe520452b547f827a54d4359952f206a514c0fd8c190b92027ca3f81b702720e4419f5535827a54bca409453078a1ee42eb839103f60f1492c833f292a0bec159804502d154ce14082aca9032bdca29838f03f604f43a2903524b252dc19f9495183204e42e4809f036e20b444694810d6650faa40c3a9027a1d1481a945303f6) (ReplayFast.packedGroup 6 0x2bec60e809f147157d654a8583152d576e557858315692bfe2df85bb0b722bfaa95c04f2bb553261e2952a9b1b0f2439e87b89acb363408b8d649b7f53246df824d04c636926dfd4c91b5a09246df55f38bb612caaf8c393035557be1e394cb067a0cec0f394a2a11b079c84655ed883a005c31d55eb818200b2905c2fb241549fe17d927eabd3498c2a955e78ea60cea581c5bd0b7e16ec5815147974e2b5c9fa8a1a8e7f1cfc8a355e5945a076c57755e3940a076c55f55e1a88e0f94a48ccd303a9517e2de85bf0b722c1aa24c3a10fad47761d48136a3830114a48508d83d209c27a5c65b08313c5e32d945e970b123c5c24d5d820203f46ae4327864e5122128cf1704a24774123825f2381094678b826704a2470278bcf171e96090c12d91c09e973d2c1228dbe9e2f423478b55df8bfa57768a689f0abb70f14024804d28493636aed8e0b02123632aedc10f022a3572aecc18b0af1575e2de85bb1835521e81e948707694fe606293f8a43b042490e55d58b7a16ec2dc8c3aab83168c09b545d80365172addc5d91105569e00e801102dd55ce39b9572ab47175cad152bda57a0762a5ed07d035544ce1e1882911e24ff4a5e80972265562e9f29575a0864c3aaa9c2f32b5110e621c87faa4eb176493a51a7806e469aa5ac07f1072444aa2dc5d90391514e3308754a57b0d9c1da42338466514a181d575167908ce11983e50bf6075491583032a76036ca03879d296a516c37782cd0796401481e83b506ce04c4a8e93ff257a1894368553b87ca1e741e7903d2a752aa6064815303850d9e1b38aa8a9c7538c7234303a8a60c0c4d389ab229a08cc2fd901301b648ac84383e5280e516c07c83950ec209c413c81ff0d42510c28984f329563596088810d1ac935e639581411af10c0e181823f28a554f6009953ca8b340b4a2c85b4aa9b1b2c3a087b2a83f11cc28952bda9264f02914c3e528da48a28a7c6c32b4d2aa6098871f8e3e0c12119c233185d0d5e2f780e12b1508ce554945b257a08ccaa942a387ae1d6caa6914f06ad08cea2d92bd1552415405b89a713564d9498d82a3028e00b497886c5266619642ef818d071a4e843b7863b04660dca151d45b15524af4978905505460f343cd93332636507c9f683b507c252d2a0fc79b07ba0ed417f82f909ce519295ecaa928b6159460c84fb079a1e64a0f914d15ee06b404f85c9257a2fec1eb94b507c24d342f786e308f6309caa689011116213c24a85190d6630842eb906a9c970eec72553f7872a06a295ed351202603742d085e320d61acc371943f22e6136277cd31b028e57049a84e4b8b8a3be269ac5d70a952aa661694b50f3203e42f784f31c962aa469a945a9553392c27986e301f2516c55490051881392ea0f8e4b257a4532554d45b200a2aa295ec39528a5392e7258c2c9d0b19643aa4e4ba96a3a142f7945b0f3203e42798d351c96514a69ac3e1269a309c4d389ab200a420480d8c190a2230845eb85c708f634d428c92bd27ed392ea5a945b283e13cc4d38e8507c24d342f78af7020a5754add82252b92392aaeac6e3184e2fec97e8901120a23c43fb901709b61c9421294d1181d57162ee81532b893a16a0f8e852299574e3a591daaba309f47d6547d879651f2a0fd41f28a550562ec83cb01925052ae7c3d72a99507e11f941eab9b012c15555c581960712ae0d365292556b63b185230aed447e343911eab5309f41dc8816ab171bb426c47ab877a1eaaa09c38b2825513637c868ca83f0c0ca0f945b289a554e99983cf0bbe1e6ca5a83e105020ed49f681c6a8cb4c6c9b2816ca89b0c0ca0f945b25e24ccc32c85df0d8a269c4d593a107161dbc31d86990f25507e7428302a7ef0f2c1de930f25b23064610815728f94bee478930ea113414c35395ac9d0b516c6168c2f01f21b8c27990051832310628886bb1fba2e567ed904921112e2e885875493bf277c62086bf1729277e35d8b8a8acb0f349fb4303a8a6277c2b2906f0aca52d4a2d89df027a2f5c57b90f12b6a306461089a71356507c140922b1d0a1bbc3e2958925f618ec8a383a30606524ca19c1fd20e54bee0ff869f0d9a562a742c9ab134e2a641ca8e850bf6511ca32955328ee1df4079944d2b6241f4a5f802c9d0b0f8c1128e850ed60e2cad492fb06024134a2153a1879a4e824efd4b528b6159409e95c10f3a0f8c4ef80db0dde501c14094332b8a48ac8fd82d103fe1a7c13a49dfa07a0f344ef55c593c25714ae5c3cd076957062b294b501b61bbca03945b027a03e45eb8af71356269c27995b521e2308460c8ef123f6562428981ff0d3e102aaddc2250712500aac3c4350b5e4c32ac0c0932619407eac3901ea61b175425d930d097155fe32e86d0a35b0f943ce903d235a41aaab5c023003a03daa94c41500a154463b491b2a9ff1dac3eb544d8baa1e74acc9581090616d2986c4090a2546b63629528a2671acc15750f1878655fa839c0cd055515962b28b3c9fc30c041b74e85844a0f6c8274e2f87ae4c341ad4c078a9a153c3a3841c8f5f144c7784565a8b615941e687e10f5e384c0848d948f5f0f3415487ae97d30f8431786350de654e23d7c7e101f244cc350851328991596a5a83e128b60a04717879b076a40f45f4903b05561b140fe8e4b0aca41ec8d682d48acb04f41f082810f36))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2a78dce17110e201489c41138efa1e046c38fef1f0a044c76644a18efa1e046c3867b08ce12845048fef1f0a040c8be8e4694133884a71810b25423e12250c77d0f02361c3bc87cb1d22119c50492cb0912015c0f884a11f0a4b249e492a11c423e247238031010e01ec3fe880d1cd30a6405544a18efa19ec3bc878103e2361c3e5846714124b2c26f8e69238a341c78d84a11e86200a78dcd8703e2119c3be87790f021f2c50491c50cf64b2c73485430baa341c78d84ad1e8715bc8ce4f1b83e219ec25c91232142120c3b1913a9cd328248e285d5150b40248ce4a099f1a0134027833f034e39a478d83131509255e295853b238a013473447cb9b0e1e043be87cb1f06119c66947cb9b0e0fc43c087790efa3e340f8805b1e863d543e5852b0a7639a402691c508d61a844ab8f851c42042c76686110c02092c0918a0892af3e140958ecd0c2218042628e4700d2022c016824b12ad1f2e3be878100b63d0c7aa8d870f9622944028ecd1d7638847f78f85022644e612580808f971df43c0805b1e861f2c7aa4f439b0e1e043bc877d1f1a3ac4350826b1e36193401a835d1c423fbc83a8f850e1e3e223e5cd870f021df47a187fd0ff6429c37d91170f9638847f78f8524c23b323e5ce170aae19dc02d8d8707e21e043be8d0703e2092c0d791b72302204c7238f8b068a0adc0349239237a3e243e587c903ea3b3478d81e70b2a47ec30086ad1f0a11ac96d90ad100612940d5948c9e87016c7a18ecc9efb00c412592209ef700d49dc4f438b2a18047c28fef1c423aee018810700f5361e3c0877d1b92361c0888ecc9d5f157c2c84d878efa1e047be87791f1a37248f2887b100a00dc6c38e611eaa01ec02d80571f063a4466986a11d61398602c824b00f9385e33b91388c2f1cc430d928a880f0a5c9eb41f19c2e07c434f86550ca2195c34e863d0f021de43be84071cc23abc6ff8da31b92010c29b830f0c2e4aba757c77d0ef21e0431e869d0cae195434f81f11c2e19442038dd71cc3113422c8f251f663df401a830f03ee0a4c41b883d068a1bec46d872d0c363e6c66992051ebe4a2c74a4407880e37e422c8fae880f101c22684591efa3e6c7d98f2519a600d474a8293068a0d2c9028f5e880f1af435d8da31bfe375c29b93d70086101a70bc1f10d3e195432b869d0f0219ec3be8e172cae1164220965b1b461dc4121950d1bc601cc43c4e1783e219546c3c7810efa59847be49899d5e3aec1228d868aff3dec22c8dba843b010c0fc41f18d3e194432b869d0ef21df410e8c11166a4bc4a0095a32a9a1ecc3d88aef179e302c5bb8c09028207c405286bf1cc215fc70b421d8d3e195432886570d3a1e043bc867b0efa59a4311863d179e08743b586210c7a262460990490dc63d0c1878ff89313304c4c689891efa3e347c48f1b0e4e1aec35a92b110e622f436f86f31f1508764c68b35179e26245f9837b1efa3e347c48f1b29fa1c9c35d86b51816302495885d510e6152c45e851d043a1dd49148f54acd32a44a628c0b1fea1af48228b76accf20a4b32c8b52005598e2e792eea9fb53f47c6566188b23722b2fc5cd0a95597609c8550acaf595c6eb565bacb6368c1218dc8acb754346eb843b0882378ab29c5af0b4a152a7fad6531fe958862f49620acb317542a556579e4a096c7be4a3b89fa140451d565588761dc49025063818e0aba203d063080d594e29b8faeaca31734b2851378d7e2c7230bd1370c2d59462a585a90c19593e2e69008a84b0f140fd9424ac9b004c00894bca2df4dac36887a122dd476e17c838523b5592e1f085fb245607540c09492ac471d14b1156498b7e27f28a7c7d92b46453ca0347d187c61f42b23c67d2339591634b846ca5531b0c954474d8d921d343dc51558f3209f48aa93e4ac870eec0dc5509870e54220dbc5c9036d53461ca94d0a657176499551eb84be47aa9c3c035270d55361e6954ca9bb0e3ca6e54bf829652faa1ac289286942ee1ec90baa55700fc955457180e215c2909c0692425430e02190c280bb017491b50e380d2438a44ec5bd113959061e394a329960d02b1fca910b122a52b1ec3d7173558ee12c82411ec9541e3299506ac731dc42bb48618e963f9c939923b10c21542b1bcb350b0e2ceab1aca670b12298ab19c8ed067158c61e087a6ac5f304c2c38c2aac1f0efcb0754e9a4fe26f42c189baa98b0e4ca74527f8b0e16244e84f45829249fa6dcd4c51e8a092c6dc54c584c25312b16c65f084158ae45a8602ac53302c2c18c0cac4f1a2c31d4e038b062eaa6b7cc230b0630a26aecd5d1ade04247014f1789623c5a4fcc9f913e55816b0289f2aa5754ac20d56258b5e16942a7562387921ee2b10d09b0c05587e2c38c1eac3b304c2c48c24ac370ea41d0833aac33008c00a80d482d304bc0b4560b83ce582aa57c3c5055a52bc15856178bbe1ee2b0ad5432291584e2de85bb16a1024604883b4ac230ebc17c9472ac1f0f0c5c04851802a0bec0a88850846f0f1c11b520b8a42482a39fc2fd0e7d5456a8a826104ca33f2b06d4a3038d582e0f582acac1316ec2dc8c14ac0f4b6c25b56058b1227da4fcc58713f149fe292927eac072b241708ad6a833177c82a808b283158063298657067557fe32a91c4abfb16f42dc8c22abf70f5c952d2a506b557e60ed8a28abef) (q (ReplayFast.packedGroup 6 0xeb43ce81e70cae25c434d867905ae34041608bb58dc62ed24b8cce10f420ecc3cf83ad0f3a18ec86b82d71a020b043718970a1af1e74a77503f87660eb436e82c105ae1a844b74fdf8f421e7c0f383f31f6633f432b95a49f671a3c13c4f8d891e446a7c4c7a10f3a4f9a7c2c6f318c13e0e22d92e49ed3345c2228c669ebf3d5462a844d1a113d56220845918ad017e02f91269ce733846808e73236d3d0e3838d2e9e4b1db42bb4f1b8e0e354a740c7031a7139ce67c806719c1392667380671a31391e3838cec9c7716b41d681d69c431a0c37e4e1f8f421e7c0f38dc90c76343433083331a79386634086fc9b931e843cf81e707e2198c31d4a4187e61e843cf81e7148218ec3338683244e35c63838d109a6f1c1c6a14a418cba1984520866d150b1c346754a418e1a48246a24a098e22339a4acc7071a3d22963888d2e913f217c3838c8690bf1bec8d08ced09a2339242ecd1b1a1a111462d485b8c8619046894847a5b6140c973483b852e444a41cc65f2c9d207ea2e94608f97384c0888d6c8f9313dc35d889c8d231afc35e8a408c37190c22191828ae714dc32587308adf1b9478f44a187821af444e4381905223c481f901685bf00dc3238404858f00fc32681f882fb0a5c12b94b48227497c2af861b0b221cc446c88a080130f1481094990ded001e08987cb1bc500166e4877d0ef2017421f8007000a044c250817d047e11642b78dff1b46010c004417d847e3ecc7af8dd71f36436c9508f251c9200d40e08839255d00163be805d1b92001c16f82c71f4608fc21f83811c92017c15f81131bae3e6c6698e9506964efc10f8005109246540be855722450e0695081131f350b7e3be843f08b2110416f8cd31bc50b7e3be805d1b92001c2208459047e12846c08de325420d2c0318d71057e435c10f42c789be1282003c77d000e0b1c16f838112ad15be1358db68703117c95f8db685bf3da495f8956858f001c3be89570efa1de400382c70d220b7c21f8cd30ae6372411f805d03e219ec2b7845f011a079c96d90ad0a56185c1888e73233a0fc41c0456f858e1df43bc80070d220b7c21f8cd30ae60fc46e4823f00ba07c433d8da303ce4b6c856852b0c2e0c446bd919d07031d8c2b783810c75185e1a5837d10b6185c37d86188d233f7c22f8dfe85bf01743be8007087e334c2b9834b1b9208fc0f8830f0c9a0b7c8e2852b06fa185e42e885b11b21bec30b45739d3a117c6c043818906200a16fc02f05250b1e003877d1a6e117c633400787e210fc0f8867b0efa3fbc00392a10ae60e041d683a70f3e0ecc3d08c8927be18ecaf68d5303ce07a425382b319be33d416f8d4d05360b1c4ac4381887e001c1c08007087e19ec9f14573800e3fbc3be8573257e387a2b9cfef0efa017421f800719a638143bc8e3b18fe372411f834b070200bc02782931c310e060a281f10ef219ec8e2841d094a12644018a84828b15bc8914009861e0e0495740078efa1de40f8805d1b92001c7f7823f00121a4402c883b006205144258375103d0516004877d1fde20ec3bc81f100ba372411f80070d2201642b98145068a1dac8c0843d043e19c415b86f91f9515ce018869100b2388421f92db114a4abc41f837500f2041c2268ee4828b00243be8fef107600c43bc81f100ba372411f80070d22051424c867b108e113402c8d271412200c3e4904b0eea1be42b982b71d360d2c10f48478efa1de47108dc900ba211c0188059047e113442f8079020e3b9242fc311047e217c4004847889a39ba41dc44d1c4d0516710843f083a42b401788a5255e20fc1ba81448d2311347b14145805e016403c80f90a1d00263be87791c4207c402e8dc9000e3fbc3c08de31b6e19dc6b6823f087e09c49e292db215a37e424484a509320a640a28d81001235ec21a900900720c44290817b068a203c6b880690d21203e0d79379101e211a0bdd105230100266338009100505162af88c3069621248ca817a801315cc0e78d6d1b2a043408d84251465001e7f7823f087e436c4528e210012013420e93890912051401a92af107620fc4078375089a001a40fc10900f1001e01a8e2702120a540038078828b35b46fc81f5052a00ec41d8293101e0d149bc8d71210e1c0c6fe4009913e00246bd83812555002601a92af107e0dd441e881f270e39bc7138145021200248734e219bfe11347e64dc9887e361e0f8867b0d4528267b18e27243a3f2a4abc957089a117c7dc49579bd2111c6f148a59b461134795489f861a0c3c74047cb88b23e6a250c4a11bae11446f444a188be11647d14113888211346eb405d83e219ec089843f0d46044c6c387810efa07c411f843f1b92117c2268f851f064b249508cd3257e38845048e471d223d540188055010e01e43fd82bf00b9044e3c0877d1b92361c3be87810cf61f2c74880570226388401884a100f6029c085823f23de3e12250c77d0f021f2c74884a11f06157c6c387791f1a07c43fd8801222e426470b887d0b223d5433789571f1611ac3508f8505865572089c77d0f0212847c18d871fde3e14aae81130efa1e046c38fef1f0a1f2c74884a11f06157c3bc8f8d03e23c6c4ab8eaf113e229488b88051c2e46bc0408f550cde08fc1618f8a9e37044c3be87811b0e3fbc7c287cb1d2212847c1855f0d423c6c7aa82c30e12) (ReplayFast.packedGroup 6 0x9ac740897091cb1e843ce9066897b081411f87a10f3e19ac22784bd07e2198c89a88e512df1e843cd91c30e221c1c69793db1a85239610284bd1b921a2411f844f118a445c465837522fe02040888cc6897b08fc9f784bc913f0cdc10b44bd897a344c33082050f3e1e743868d0f0e0e3444a77939086d71e7c3ce868906d61dd225ec44f0cd608fc25e920911960dd40408111197112f611f844f00b6487c162c8cb06ea3e0a102c23f12de08141628c51097a338c44f93ef19c9229602592dc913f0fcc3d085b30b5a169c0f3889f19e2447c32e8a84913f116c32180370f3e1e6c334938d1e4e231c6469069065623948da852b28a633ba25ec2c5040a12f46728dc90d06391a25ec2c5040a2824162823f12de0814628844f08463724333804f07e20ecc2d683ad03ce12f4018803318da3234254924119de23ac4629117272645fc43e855719e232943408363033e0b5c44f945d21c6518225ec2c518a212f40888cb6897b0b1411f820518a237248928cf10d02391a162c4bd047e0b1446286fb114a315c03391b718c232bc40948a5897a081416288c50df619b411f87a10f3e079c1f988a519061a0c7108dc90c760adc62a866104424274654c53718c5320e25e8c610e0e0812452c4bd12de08141c8843f07660e9c22b845d18aa316433192c92766457a2a4c7a10f361c443868c5927b63172162c4bd058a315433182050cda08fc3d0879b0a92470c62e87110da2129c62c4549897a0b1462a8205087e1522442c45d18b11526388870d18b24f1462e42c5897a0814336823f0c86186c34a8c57087e1c1c1628c60897b08144b78885108a41a425e8ca9040a12f442d8205110a1bec462823f25c2229225ec96f040a221442583750df62314452844f097a016411f8f7d0e1a23ac63d9139042e351225ec6630f3e1e6c19687550a921e1425e48a5910a1bec462884520d208144b7823f114a320c70c44bd897a3282641cc831b9122964528e199952216c23187c699531e7c3cd832d0cc21d5429587851a2e2396321845b23e5229626f8ca911ca2292654cca911cb1e144724ca98cda32a4a8093c4995332a4232870d1a3932a633183b3074e169c2d892db099a153c1588e1e99071c4468c86831e85221610284631109239678d8f891a4d229631f86411a8a34c49e38d20910b08144b7823f110a23943c28d17006e2292472c205110a3ecc8b08059047e25bc102888511960dd47be88c5222e46dc8d0866d087a0d1492782b71a22320c638808b1c32239465480691c42342470b91cf0aae03e485c807d00663242710c7a10f3a388270ccd110f421e7470c8d14a2c308144428fb311960dd4927803720af0ba47304fb390b608fc3e348a58c861e7c3cd832d0cc21d54295840520ae1f1a442c059040a08fc8db88851f66229289cc6630f421e6c19681fb1a8a31ec25886d89f673ecc1024885847e081433691a100b246dc44288c511960dd47be8c871f67493c657c2b722e1321e88b8663190e31e496481190116347c8e7887d00d232ba442c23f00b246dc6e4866307e208144b7826f0f4216cc2d685a703ce2214340911f1a3e23ac3bd8d4e910b1c3402c91b71b923ecc34188849f67372434693c71a8522166e4924f056e1e74a2646fd99d2016469d91b710960dd47be8c75008e221433881e707e2198c9648d1b09a221f46428cab0dfa3eca70fc32b22bd1bf60348031006631d48b08c96858b1e841d983ad0f3a1a0c85282d50df908164b7826f19d2316c1c8820519560b1442e8d0d22be26f4467c44d1a35217622c8c5a858b0e441378c5b00b208fc3d0879f03ce3a041628d0d006e01f43fe87fb20d21bec8db8d3b275a346c1f986830c7618f433091f30a6e34f2162d15f137a346c4678f551a7d08164b7838b07220e541378ce918b608fc1628d0d006e217422c82051d023982102c3f318b6016411f87a10f3e079c3fe87fb20d21bec8db8d3b0d0618ec70f863d040a325c8f9812b24e1217662d8d0d006e33a468d885d1f6619dc01b80590f3a3a0473087fb0df6445c1108e17056e155c8de903fa2fe34fa7d9cce900b20ecc1d682d71a7646dc268884b190a0dd40348f7d00fa47b463a42c5a2be0b147aac77f1a813a060888cbc858b33a44de8d1b1b9234fc34682c518ea00c40849124858b26f468d8dc90cce198c02783f100b2079c16284cd095210fc973852b11450b1602c879d1a52045422484c5190a01a4045802d0256325c019807d058a1fea4decdc90d0634ec4de8c75054e3a024decdc90d0634ec1d983a7012e0ac49e387091a5125be4b7827892e3346c11f844d00f925be34c81e70cae449c7aa89710f421e7c6e4863b12de342401b8f5f047e26f43be8d26937b339469191f7130f212c1ba938292df16b41d6879d076216c47d98445207e0dbc4b786a11386261c3ad8577137925be67883b3075a1a8486b82d71aa20b044b7503f9f6611142d385b10efa1de4350854b137614dc6ac4fb39f6634543be8d169f67338c11f91f7109622148bf4f559f66079c62d86570d32372462a91270f421e7c7aa863a9f0b31943be8c669eab31443d0879d1eaa40fc7c251278f421e7c1f995a4a20b19f413c497192e233dc6e48fb30d3233f27efc031021601f2162c6fb058925c613c8c531fbe33e42228ce10766))) (q (ReplayFast.packedGroup 6 0x232c8888238869f08149088cff1a720d3c62e49558226108c236485b840a210408984230e0a1e6c1a8832b0cba216c6a249439a0608144a887a10f3e0eb41d881e70cae18ec33f867b06de33bc6aa834d166121de1028113195e25443828b4308461e843cf81e708da195c70f4861822632bc2118705040a3254430846f16852186102848b091a32649088c6890b711b4490437dac8a18ea089c705040a1e7c3cd887713ae19ac089866110823b243aa832d06fa190c7938c8f10b6327c3bb8ca090b7108c3d0879f0b5a1e742d887570aba21842bb895516b2323489a86e319350df608986610f3e1e6c10288411d921d5419683a70e0a21dc6488cf7060e275c33585a7038e0df46878f2f23850df665c820524224e5c638411393ae19ac43b811308461c14102879f0b4e1e6c3ce85b103ce152c42d8ac11a261a5446288c9222e42dc54f853b192211cc62a892122fe4e4c183832b1a2a155c67b894306fa187c8774a9f8b62169c2a58a9e9583275c43b93ef195216c42d3854b10ee044c2118a9f8e0a081454f49d790ee044c2118705040a169c2d88d0d13ae152c69e8537153f11cc5a249d782261c14102879f0f3619844208ec90eaa0c1c4eb48778226108c38282050f3e1e6c2398ac11a1a316c02d88770cc221047648c970eaa2a7c29c832d034e228c67e8d3f049e3ac4674487782262b046868c5b006e1c141028d3d0a6e4794439887710f6445c84c880522fe3abc69f8cab1d6233a49c18f5519f92b06560826518a92b0608982050f3e1e6ca8a8ac10cc221041968ec90ea92b06089842308e61c143cf85a70b62152c560865d04ca318c29b824d137631449c88cb78e0e3182560c70d1413099462e49dd8dc6350a4ebcd0d192e14e450488dd8aba237445149d5849a098c670400b8aba002c45149bd80b6450a4a1c6fb0f421e7c3ce894d169618ec344868119c63444376881292432d245a2872b1651243e1b7824f222921860338f1486a3012c95b434f84ce47e2089c65706a226f40898505150a1a5c0f3879f0f42195c31d80272276169c10280192b2a21843ce86f3069e243c49086e313ad24863cd8d111a8614dc4e286bb13a9243e487877d0ef23562487cd550f06356a1a7c4230b5a1e742d887570aba15dc56086e313b9044e4de81130cae08143d0879f03ce1a5c31d85ad084616c43ab85770aba25541778920822726f41a886570e0a08143d0879f03ce1a5c31d913b003256540898d150f02243c67b4113860e00dc1a787790f02044c7588949121e092c67041138226243e13089488227340c653864b0a6e044a1a7c30700b6243c43c8345070e3414130837d069e01fa487c3b3075a33c4125890f21ae0ba416b8942988f093c8fb4ac18e0a08146888d431aa200dc323917f10fe41a48da87e3147b353c4208c9a943b249435d891c93af08143cd879d139e27944eb86bb1a1e14e429b8c99108235124dec9bd1582081432b92190e0a0ecc1d6879d21b60b5c6238a3d05de287251ec79d0dca0bbc51e4c4796961b945914ac186a2081432b9219137a1c140f38cc10f421e7c0888a071236092c31d867f19d926f6102865724320d4402d84230e0a0e9c2d38e3b023207244de867f0cf6311c6768d5118f233041258f7d15821fec0da86fb193644fc95c8e72988f38ec382879d13a31b9c0788bb486a3195c1a88a85040a48443d0879d18aa31144e88505273600f432b8705040a1e841d9879f075a079c630866f09a2311c34b946728e60d14633877d0f063194631855d2495274632b8705040a0ecc1d6921921b6318462882d705822c8c1248cb686a3317462a864706a23e146318c550cae108c38287a10f3e16b42d385b103ce1d5c2a585770a6e157461989d11c3f1a5c31d4cb798a61e24633435198aa1c14102884118921de4632855d06a12a163d0879b0da126f610281428e0b26f465b8dc90cf619fc102882b060e10fc96d87050b5a0eb41d885b1150a4ae40ae836f0aee387c710844d18c938862268c5318a215741a68a8c9c3f315c6918ce5201a33e265bc7051ebd32be10285b30b4e12d490884b2994b329462b845f1a313296226844718b12a162d385b1281d26f64de8705119f233c62d49bd8e0a118c42ec44b18ad1c16382885d097a118c6868959897a08144de92628e0b217462a8dc90d06318421f84bd18b61c1462c820524c6198c1d983a7278e239626682b090bb115c42e84bd83ce195c8934205840a239421f908b11ca12f4102826b18ae118c68d48e5840a09ac25e8a851a3623944ac4a85950a081413581e70d16320c32e8ca51d021e843ce8cb6994b08fc102826b150a079c641865d0cc232943458cae9c331c346954caf8f421e746578cb78e1a1c1c3798d42995f00dc69e93d12369329665284bd040a09ac0f38d091a1a320c32e870d1a1d329625e820504d61e843cf81e707e2198c89a8c831a3e1c1c68d4c838f421e7c1f9962698db1e7437944bd897a2a16102826b18b61e843ce870720ce31824b8cc2b0dda2eaa25ec44d040a09ac25e805b084608fc5428dc90d1234fc6368887100a25c40188c7511460204295811525ce12a46944c6d897a08141358a851b921a2481f4a858846016c25e820504d6343401b89710ff6445c3fe906923ca45fc69e8a099a7e1ddc6a04971840a) (q (ReplayFast.packedGroup 6 0x79c3cf87a1040a1c1401e83f10cc620ac6e48307022615241a78cfb097a34a437e91351e851bf61f887a10b6616b42d38ce70dfa447c62c900d1a651bf667382631a3247f43838d330d0234ba25ec549022600f41a78cfb1b921c1425e867b0cfe3464699923d19cd0d3e0898549040a00f441583071b92198c382832d06a234c464a853b0dfa34a43208f430d061a143408d191c920d3c69946fd840a00f4415832d0cc60d442d385b10a9e4b6c34b8dc88a93081401e926307660e9c37e8205007a20ac3a58205007a20ac93185490cc60d442d385b10a9e211c96d92e70a0a51f43cd879d0fc20e4caee8cc88a9300f4102926307660e9c2a486fda5ce12a49d846618d121e422a4c03d1b92198434486810a9211ac38295150e021bf462d4701807a152423595151b921984344868108ca081441583a707620cf40ae86670cc61c1465b896f118a1bec3808ce526e6347a380c3b3075a0b5c01e8dc90cce1c14462805b11960dd4102885f0e0233b47be8c868e031e745374661807a15242358205218a20aa2a4c205007a0e9c331926307664f144724471885e15da1ffcd1f0aba35421a7c71523a2451439842398e1234ea089c113007a372438889591a3619e43848d1e82271e8401e83f10f3e198c11c91351b9219fc3888112847300f46e48663047215243848c5b0cf2318211cc70f007a372410281150e221c241ff8d3b1a8608e433d9211069e3544018912487ff00f46e486670e0a08143ce86791a7233a49088c750062468c4384239849633b2089c4c31a7500f601e84df022612f411c8477211508e61ff8113097a08e401e87050e16343467480370c8e122c08a895522350ffe3308113097a34e4388803c822708e401e84df195e044c38282051a120ffc68d847110b634749088c73091a1c0242dc1131a120ffc68d803d09be08e42388caf0e0a0814245870184ca2d0a1ffc1131a1200f426f8caf0e0a1e843cf81e70cae198468e848b0e02347c33c863b08de26e211cc113047212f401e84df195e1c3c42d8d1c847300f408982391a3619843858d1c847308e41ff8c5a8cc300f426f8caf10b508e61f9803d09be32bc3d0879f0b4e16c40f38239129a343469d848b0d0618ec3308d3d0a9614dc26f85ad0b4e32f4305860118712536385803c84731c0401ec11312a200f462d84bd18ad00f64a882390226275c68d803d0f12349a01ec113129a1a5c089803d0f421e7438186f31a3d253667c86570e0a08143d0879f03ce243c31d82611299243e67c83ad076219ec33f8d23121e33924ebc4bd12a23e2469d82390e0600f24a8c2390e1a00f24a1c2c1249d00f608989431a12347462b8205242231cc01e89511a361c143d0879d02121c1c68f885b20ce122467293cb12ab100c7304951840a4844639865d0e0a1e843cf879d03ce2a1462b810912a2339433f90db0c761414a7789270dc6347a4a8c1090f421e7412580591cc21fec37d91b72736347a4a1c705040a1e843cf81e707e612f41ff8d0d1a72484432e8c75190618ec01e8ce90cce1a0c69d82c118b621c6125810900b248d473043ff8f421e749f383fe90c3485c8da43ff83ce0ffc3ac8c830cba28223acc24d12850ffe6b8870503ce0ffc69b865d190629021ffc8c720d21c1410287071a86484463c803d10e246d451e42398f421e6c65783ff0226346425e89d68227044c11c875910c234a41328c5890c3044c6578657150a1d640898d2b10c21c0c69748618f4219e463647598f421e743ac939b022632bc42d8861129f1c3c69c48618eb221843d083b3075a1e7437986f90d0a0b52430c239040a0b0c430894384ca3142430c24d04711d662618113195e216c3878d4286fb342c3888d0c8473044c11c8caf0f421e6c1be957f1a1d0df608982391a160df43858d0c86fb195c08982391a161e843cf81e70e02344433c90d70c7508e60898caf0e0a08143d0879f03ce0df43ac86570472122c5608b4284731d6432b837d047204e40898caf0e0a08140f388611d921e7c3cd87550ef20c1c699853911b9218609c87a10f3e169c3cd85b10aa634c454f853d15821aec5ab475986fa08e409c8113195e08142d3879b0b621d64330855310c21c2c698853d12a921866948d3d091614f45a6475986fa191c11c8041022632bc1f58705040a1e843cf879b0f3a079c4308d2909162d444a8894f16a6446c35a863b10e61c0433386fb1a7622f489a868119d234fc3ac918090c31c341bec113195e1e843cd837d07ff55fc695437d847204e408984230e0a08143d0879f03ce3b241ff86610a722d144a9837c87ff08e409c8ec90226108c382820507fe1a3c236853916890ffe11c81391d92044c65784230e0a08144308b310a7a2d14236885b07fd218609c8205074e169c04b848d03962d34561853d028234f45958a650726250a11cc2050b4e16c443088410a9608e2598c2051a8a484463d4ac192a2387a54fc5371689275e3868d28847308e44308113195e216c6958205108234c43cd853712ab2d5c35d8b4c90ef00f47c6485b8f421e6cabf4239840a21844208113195e1e843cd8877091608e432b86d107ff195c10287a10f3e079c6a283ff0c7619e42618d4287ff14dc4a9434f898631e211cc48d09160814382885b12aa2d141fe83ff069e31d4622805b0c36) (ReplayFast.packedGroup 6 0x8fc22c844d07e60fc42c3858911c63d5c1358f1d006a1934957830f29e925f61f883f312a625943c4800692cb113423184591f212566220844b1b9d25563a1896492a725544a983f107e6110422b89591bb525ee4e586bb13c125564a983e70c6618941f989550aae11042c3896318da25944e586d113c21aec6ee496587e20fdc69a495592a60f9c319862507e60fc41fb844112ca258c636854b0bae1b444aa8ddc92cb0fcc4a9844108ae376c6f083f107ee25942a585a1000a15da4b2c9530a6e26724b1d27f13b216144e949598f06001a4aac9c70d76276a4a9c3f107e6372c2258dcf07ce254a215c5f7085505ee1a6817a92a70fdc4d5892d0b0e2694002918c92a310944b8494d88ae376a1f3c3e707e20fcc7af88e5000d24e63ab918c92630fcc1fb96388fe300ac3d186330c4a1fc449885cf0ba61b4449e86bb09ca3ba2498c7f1229524be2618efc92171b8c77547f192161fc401589390ba628f44e186330c5a24bc47286f32a4d24be48587f1005624e42e98a3d1386248e319862d1245242e01586330c5a140c485893d0ba628f454f89cf12471bcc3718cc092171e8c28186330c4a1b4435d8efb197e23961fa83f70c0a181c2da402b80561fc61f987f111ca11646c548e588821fc61f983f11d9e11346c443e787ce0fcc1f886fd1b96111c6e646fd88a211046ec43e788b2239210ac5cb255a4eda06fc8d50e2500ae4978ac101be14f41f389d32b6a25f410a892f0786172c0d981ad0f461e5c31986250056008400c80270a0a27242f086d108f64c3c35d88ef11f232fc3fc902d2916178c29988668dc314248a5453d925e14f41f983f10a1211ba29ec21512b224bc50483e7138a43c448f43e794820f9a247c3e103a90f9e06f83e7091e175400c802b004e00844e489e30f4618cc31294ef0da21aec77b43e781be123c2d083e708562762247c3f107ee2caa1f3c48f01be0f9c491448f87e20fdc83c8a6f18d90f9e1f880df166224bc1e185cb0f4618cc31686250056008400c8637004e0f9c28289c90da211ec98786bb11ee23e444687f9092a522c9b78097027225942a8874b18d24a2415743e781be0f9c2958b310786172c0d687a30f2e18cc31283f31686254423d86d1261e1aec4778fb70ab2219a1f3c0df0bc629042f789e307ce10ae1f983f7275d0f9e2f589d881bf2cc42e59001091e24c410a8b31125e0f9c1f888b3116a224c41488f10a7a522c9fe9017276e04e404b86fd0e4a1acc439887b2ac612dc4858505123e4cf435a80990bce258c06f872712f65094177895281bf192c3f788bd0fe21b8406f842b09b5123e10a894d116a20a447893fd091e4eda4a6cb310b964002498cb310b96253430185e31261253610a83f1116a14f44a689c492630fcc1fb86030bca17a44e393af139d248e01580210032009c4df89c8842b2d4c5988955125e0f0c2e5802b004200641f88027042a24c44a688b520022d644e4892308f64fd404f8d4a926308545428b3112aa2d344e94215950a2cc44aa892f0b960fdc10a901711f21fe4447948b0272555c80089d2842b0fc476d8b3112aa2a143928c6d13a624bc61c85cb200622d4414948b027206cc49882152be225ea636c5d51fcd0856183862d0c4a0fcc010801907e231a410a8c6d071a1dfc43c8ecf1db23af403388a298db0c1c015801907e231b4639830f199e31c472e4c73805600641f88e6719ee31c6a4e816e98db0c441898f1298d30fcc1f886a108e52a165a98b3112aa24bc2e595b5150a1414634897c950b14ac59889550b9606cc3d185e1150a31a62f38603116a20a4478948b0a76405a61ccb310b9616842f18a850c0622d441488f12916405c29d83f507e2178c59885cb0b422a1430188b511e24edc359882927fa025c25d894d169b2d344e24a8596a62cc44aa892f07e20fdc5ac897d2b6a274c5428fe6969b0f0c2e587c9261e1aec2cd92ac92ab2d344aa83f10c0a181c65c902c96b30f0c2e5802b004200640138505256a27225a9cb31169b0fc47684a098a062822598cb31125d2d0e4e98951139528262e78a089663137c560c3f107e611ba4dfd0f1124525f6491813d12f9253641488f12876522a497cac1137e172c49789bb129a22d42f3860309be254427189b896572a142a5453d905223c4a45853d202d24be56089bf09de24ba560cac10b9e26e452089bb0f4618cc31283f10da21aec4ac8ed4958318cc31692ef13861bcc3718cc1153f17d48164a4187e20fdc2e68a41150b1534537c725027252ca520c3f107ee597a51ec79d0be640b2497c52b0b7a2534a7488b5125e180c2f1818b26d928261fa83f126b612d435989d7812e25bea6393b692b314dc29c94b292ab0fc476d495187ea0fc41fb85d50a96543c25a87250d66025ca41494d91e220a41f8901729161c9409c853b0aa226ea472c3f307e2117c2268f8e90ef16bca87417d8c9205f242fc6a70d560b6a42dc61f271d1c2e02b870a8e63016c01a912a8e1700d49c2470587821af42de87a88e0312349d446fd8c8e21da2a4c5491d06158477145498abe157474345458a8a394c29b8e568a8b14ec29c8ed68a83131472041138c92044a25ec4bd1dce112c76e44bd88ba111c76f434f894e196420c85450a821eb48b786050a150816021840482270a5c12a9112807b)))) (q (q (ReplayFast.packedGroup 6 0x212c31d91270cfe349c9bf8cf4909725e46ad8c671a0e212c01e8cdf03d233d41a6900d130a0c3422c8ca111da345a4bcc0191a0e00f466f87a10f3e0e9c1d8867b03e21de4002863b1ab20cec187897890972d0c4258a6b1a4e10ec1d683b1274e334c3c94b43909607a45358d271906341c01e8cdf18ce096c01a86530caa356468b92af107e42ac8f24a6b8032212c0f48d07007a337c3d083b30f3e0e9c1d88a6b1a8219fc31d86530caa1944b008d591ed23534156830f052e2d92535c03d19be47ac633484b868a341c01e8cdf18ce096c1d683b119ea0dbc1b68cd31a4e46044258375270d299e340879f0f3a1dd42ab842d089600146a049cd875a0ec43ab836f2229271601e8cdf04ae319a4d5cd171a9a00f466f83b30b660e9c2d38c7f056612ec14d8b84934b04bc81783a1038d2676278900092db14742a5495f809e498c940926692ab07c43514949803202d4af54937803202f4881492d94ce29ac2c18a68923357d454c4401803219749c843f7806e100403e43f387e2363c1258ec087e309941268d84804f0e149434019938a31a44a48019004e0bac173895f165625b2015c0f126a10066015892d07e20fdc00c89ab265626741f98583134900ae49b802b12322732015c019135600ac49683f3134a160c4aa899c805700ac49b4b3191fa42ea595c0f107c241ea560c3e11c652a7e2fc89c28f9f17cc3e74a8584b6469a520c5e927c928f61ec856e9477030c15544398bd210e250eca1d1e3209846cf4a1d84aa095c6e04a09a9ee091412f8f6e8f971f2c75c49e587b245524f1cfd70e0e3f424f0c3d90dda038482f49dd852e35324ddc3b31375276e82188b893b3095c12082591b59274e01e82aa939f3c1c1258d98939b00644d549cb81e253e24e4cf3d049a3c424e3c3d71e3d27066eb89c11bc5270e0788f349383110c6f849bfa00a144248cc1db123126ee01e82ac8c674ce42304397872e4c3a316c3970f51009e319862d004e1bca4dcc0f1245524361c5932c804f009c48643f587ea036a4dbc5e50f9126c627b8a3a932b1094269498f8b42154a16ec3e505b900ae01589b093130f740c492a693071d2ca174931a7f2491c498490d8f3a52021f9c3f307ee24321f3d22b07ce036a145c3050515258627292e2927f0fec768493d8bba03140e549318daa4bc2493c3cf039524961f2934c9247177498c491f8e8a24761e4833c92270f94a30490d8bf25762472d3ff24b11fc61c881fb067d1f2e6ca82451d891e966c189888c6f23c496c462587be5422215c393085514f63f0878e887313e4301442b82aa53aa1f3c0f10ded009e00c89ab004e26c42eb899d0b420fcc1fb8583125a57644d24027803226ac2d086330c4a0fc41fb87a3004e265436886bb085626942c1899d125a4cac49b93b711de404c47e89831f0e26dc21c83e6885700642d089ab004e265435d86330c4a1e8c36883f307e20fdc215857712621f844db875713063ebc2f483d70f7e240447887a5276e14dc49b85d913390f9e1f98fc9003226ac1f3898f07e20fdc2159309134a260c2c1855f0aba26744968ea7001a4cac6348eb1126e25247b9802b0436076c4b6922b01e2246221cc01913560f9c4c786330c5a0fcc1f883f7085626942c1899d125a4cac49b802b03b648ac48c80f108e61bdc1fac77d288d009e00c89ab07ce263c1f983f10bba24dc01581db12320086282846e8033272c1fa90f507ea598c00c8509138900661f383f50c661894368853d147a173400c87f1004e034c3ce88e50f96247c48e890d24560f9c010802701ee036c16886371226029421c8d688c6f189431b83f125021d547fa44398c6618b41f983f11c4a388c70e80371cc2092c21c47cb8f96246e088810d1ad11f2e70681091b2114f600c83f50fe2009c069879d07ce287447287cb1c26246c29e89cc92371aec48d47cb943a006401380d30f96043450e453d8a7a24f248dc09f127d1fc62e98a3c87eb18cc31686f307ce27241fa89c113ca142437189250fe2246c0888923138d246e63088e48fe33bfc0888dfc87eb1fc4319862513761b444e4862d0de60f9c1fa8019004e174c303891b0dc63fc435d89b90a1237f450e80d3020e38e248dc6071386273c28486bb1bf2044449343f58bea1fc4319862513761b444e4862d0de60f9c1fa83f70c1a16d44df89611386273c28486bb18ba044448d4961807a0ecc3718d43055a25824ddc9c90c6618b437989bb07ce18941fa83f107ee173c28186a3138608fc37185f50c1a16d43c18789007a34446a78d0101fe33624e4c3f307e211bc4e2491b923618cc31686f3124e28744ee49bb87ce263c4e486330c4a0fcc00c83f1004e11b428189cb0da224644ca89b10d76274c3ce8a3d11ca174c06989bb126d274e319862d0de626dc3718ff11a8623924e5c5d10f362a7a4e4c3f307e22714284846c938f239477f49c587ce263a4b0c6bb0d7a25824dfc3a711c926ee04f8e349237140c283891a923f26ec284891e92fb17d42e9860c9077192441d497ba79a1bd24b1c2d101ed254e3bb80da91c70f849a6457f8b42071a1f3c3f107e6254c4b283e7087e18cc3168625089a1164351897d0afe001c00287831f323e5c47189bf12c6255463686d112f63e4a4dfc6330c5a0fcc1f8842b2ac21bcc7ca48e38e2a) (q (ReplayFast.packedGroup 6 0xb5c1bb879f0f4211fc9d5890f0dce088a1b0c3b3075a486416b8783007a1e747af83611a0233646a783531a2111fe00c908d08fd1a9667b845918a5199601e83a707621e0c19d4653807a194c6668cdb0622322a329cc9d061e0c4c64745398ca21b4a23fc699241d100e01e8cdd061a327a149c23900ca0a4c01e8cd504f633f412a88cf16690a4e62d83ad0762100c845829306dd100e01e827b18b633f4902829319d234fc1a68c5b00b200f466a8cfd04aa4852149cce9007a335401a8cfd04b6334c655834b0eee0a4c69e42c19012100c7ef4239847214e40328c5b05821dfc69f908b1a3600f466a8257006a3a0489242c199d21e143bf8d3d1a7e1c5433a82c108fe32f2160c03d19aa1934674805904ea095c0f083b3075a0b5c69d82c1236e2c8c4a0884508b2429c45f8d0d25a21a9463a90751a7111fe088803d04ea335412b85ad075a1e747c48d1b089a194a11cc47f08c608e401e853904ea1d6459a465383ae281c07886f88b0301647bd447f88fe3e2465b447f90ba08e429c80650efe31942d885ad0aee00f413a865318ae15745a342398472137c032803d0efe194c8458581189e319462b81e10c8a19a41f5885d0f0a460c63188c7118a1c542ae911711be22fc3af875d085a0f5c03086e908fe417a2c0d08b08c61604032877f0cca16b42d883950aee2a82332c3ad0b5a19940ea835f03ae421c088858100ca1dfc3ce839507fe27444f9473188f60852332c0650ca61dfc01e8cb5198e32ec322917f23764e322c0c0650472194c3bf908b0b02313423185ad0b6215dc5a38cbb00b600f49f7855d0abe337468a8cb121aa486c63e861f099916062d683ad0b020d7c0ea45818ca616b41d685810222118c0eb8a0701e24c5a2c0d2050ca6315c22592050efe16b41d685b103ae4c5c07885770b01194e01e825904ca313a2c0c79d165e2d2c5a38a070eb60444632453588c622121fbc03d189e0a5c62e42398a7208e41fb8535129e34a229ac3f70e223862229c03d08a614d466b4453852e0a5463b43f786fa1e843cd865b0da50df601e83b3074e0aac83a89ba847314e401e845319aa34a4686864f04720a3462d8455022a095c9de873100b2346c8458ce8847314e42298d0d1a52114429c8453047200f466a825718b508e629c84531a1a34a41be82391a5200f43d085a70f361e742d8905321121b5caa8936b091234f429b8c5b168a045413a83f705a20154642445386fa019401e8711011a0964685803d011a1e843cd8c5908b6114c14686d72aa2122469892b120d2231c9bd877f1a65114e22d803d011a010c3d0879b27a62304244883f0da242ac32c91e51a610df629c837d0a720194229870d0e1e34a2229c03d1a56335c69c825908a61e1400c8d39007a1e843cf86651a8a1604333866d0c7607a46754581807a335c02188608a731e240324535853231aa1bbcc610e0631721b1c24104ae3142111c03d07660e9c15685b10b5a15dc63083ff044611345c343618dce2ed2111c03d19b20a5c6a14065938a0ddc6938065089a319a032c2231a820ddc693865300ca1e042ae8d5a80cb088c6a083771a4e194c1b083631aa619bc0328887109a14d467a8067236d14d62d685b122b215e2032ce17085a33d4032915919650d8e00c8361044635041bb8d270ca600f466f87a10f3e16b43cd85b10cf20d8c4a58b490f0e18ec6ac863d0caa345c29a887f1c2e33d48ac81f10b0114d60219069214e081439581f686c719e43d0879d04da33d433b80671c2e221c426897a86c3088c6a083771a4e194c01e8cdf168e09b467a8c670cee019c70b8035110e213440290570441088e1bb8d270b5a1e742d8844b0446354c1b08d5b0aee15743718c3686c300f466f836104be319a1b0c2231aa60ddc6938653089619ac01e8cdf0c8a1dec34a8d59118e23148539117255621f42688ca1196632240cf812b06c601a40ce85572726319a111c3771a4e112c3358653007a337c3cf879d044633d4342853506c21dec3ba8c671ab2155c12f9393237623aa29ac0190f3e1e841bb8d27044633d489a868503d2112c347865306f216b43cd85b11ab615dc2ae8c350f161d2439295730cbe2f746198d170a6a14e482882f3138a30041c58b468447112c01e8cdf0c8a091c03382231ab64e348dd91d08447019c01e8cdf048e112c33586450f8e088c4628345222e299a1bbc9c51096356c2d683ad076216c44bc8d17130a32cc2bd8561087633d41bb835518021164633498592f2212c6ad8985256635024c2c03d19be345c32780430ca61e7c3cd866908ae218479391071ab23284463832f0256067c8349027040a01142958e85135525e64bc867d0d063c6c6a049799096356c4bc8d41007a337c3228985271a231c8538c67006a23044e68cf503d2320c32d89dc939b00f466f8d5b1a8219149c6803511960dd402c807e930b25e46a0846318cd25e63d0879f0caa44ec84b484b8b5a0eb4a484653807a337c6838c6704b6194c6a08645109625e46938cd31966118c02b93dd19ea09ecb2a4979807a47ac66f484b807a337c3298d4118ce212c84591eb1a4d212e3298d5b0f1a3504683803d19be319c12d8cf504ee311c4e6884508b6429c68b910911da3282329c9790f1e00644bc8d5b18ce341c01e8cdf04b600d43d0879f0ca6) (ReplayFast.packedGroup 6 0x136a588c289255129ae1f080f103a1244e2fd8912930b0f844c24a678fbe18324eec5f50ca603b40e949d583ae547c20149d18a4a06542bd4401850210024e6c28120f6100616a903b08020aaa4e2c82911e256724ddc54f272a152a4d5c5f5115526162fa9179003207524bdc82911e2522c81487a682e317cc2e887d302e21f524bcc5d3262910f622a82c0854b00d41228059201e10f2150c2a1054a0ed2224c035022a11249cc49778cf61a8c3c082708f6b1ed42d087d3207a0ffa4b1c24b236d201e321805904a6201c7c1494f80d6258a4a5c03708aa01649ba49418116011400c492188b20202487c1d711bf0e840e448cf8ba217d41e781c709924d948bc81d501160062466c3cd2742553483586c5048505c6340906b0d4e05c239dc76b28211b66140904f07420ab21d8c3b10d4e1cec36c48bf80aa4f3a45ec06d086d22b635386830485221688590cb0ea921867778e410206364a42ec5cf0a0e183a0c6d0c91cf1060e0c1818d1291213608c916490971aa404784869037112440d40198032233240cc019229d202600c964a8f6f0064b26476f803258323afc0192bdd1d6600c96408e7b00646c647178032532a35bc01929791a9600c94868d1300648e046678032528a332c0192ae5198600c95468ca7006488e463d80321eda31dc0191df116ce00c94428b630064ac4458b803222b229cc01922d514d600c9492899b0064922447f8032525a229c0192035101600c942888070064a0b43ff803247ea1fbc01927210ec600c93f086ef0064949436d80321dba1b5c01926c50d8600c907c869f006439e4339803241fa186c019258d0bde00c90e284c700648a0425d803243da0b8c01902e1090e00c863a805b0064016423988aa544a115c66d00b2096c01a807f0c8a471a111d0970c52121a102c04b24d105e60bc8d8b088236220bcc459089a3b3a032d11b25aa1012000c001044608e401e826304b23332000c24321160002021c03502f1000600c8043069e090c0f482230d1e08e401e87a10b661e7c2d685a70b620004668866b00ca081411586890c761c5c31e865323060134462911710fa10b46518061047604aca498c80845700642d885b3007a16b42d38cd100ca07a43d0879f0f3a15dc5a38c370f22197c89a863b19b208a49f94205848600042d885b3007a16b42d38cd100ca08e41118043069e1a3c1d383b1040a1d5c2bb8bdd2c661e42102c019048600042d885b3007a16b42d38cd100ca088c33583eb0472010c1a781e904321e843cf83a70f361e741d88cdd0d1218ec38b863d0cb60cec8c18cd712ee2f7c5f08bdd118a17bc2bc877102e608ec5e4953307ae2d9495286b705ee22f2032c03d0aae15742af8cdd06d6328a000c0190472088c1218043069e07a401e87a10f3e0e9c2d6879d076216c432280650cbe23b431d83390cce1a2434a8577118e429c0008b2917c22f740fb822b007e2f243ad8c9e8003006411186450472090c1a7879f0f4207a402180650cbe18ec3338695119242644629117118e429c3cd803d07620e9c47683390eaa14ac2d885ad0d1215dc392879d040a09748e8855d00022d1c61b8c350b16230411485bd2c622ecc149cb3111dd097667c830d192508162018d0480cb006411182390486010c0f4868f0f421e7c032865b0cc218ea032c23904461914121834f0d1e019467f8d1d1a8a19ac8c1830f118e231485391170f2207dc43e8001195a10b42ab836a80cb006411c82230c8a090c021834f03d216b41d680650526194c3359183009a231c46288cb214e445c1ba81f510fa08146378ca700de458a102c30f270e318a032c03d07620e9c11c833b069e01944dd8b6480cb0d3c3cd86bd17bd010e1a78223047201941b0836d0c8a010c67b8d0904ba460c4658375270e3152021c04319f209649f78c528087191412e80ff07ee4fbc6908377008619143cf879b20d2429c10292b127ae07dc29583070eaa196435f8d1c87ef19143cf85ad0f3616c462b8c6324f6460c18388c720d2429c10292b127ae14ac3aa86590eee31742bb8c650d82157461a4377918e4e343bb8d2286db00f42d985ad0b4e16c46678cd1007a333413193ef189d0d868458242869f088c12184630896422c62b424384461a3c11c8065007a0ecc1d383b113aa09dc1b0853506da0ddc1218463189e318c22b8c550cbe23b41a784cd0672312462e8c4505660c3414d8b1086ef118c629436d88c63142121c03d07620e9c392833b0d1e09dc4ea83ad08c6313c187844b0486315c669836d18960d2c592436f894e20621b0c2230d1e08e401e827713aa2cd21a9c04521850a4e690830f19f1090e632803d189e314c1d683b118a20dbc121938084470a4c3cf8065047219943c1803d0f420ecc1d3847f0446195432882ad0b62169c2a5803d0f360d841bb83f706a6336c667845912410fde2d885a70a961e6c68186a512410d4e1fb82971a1e351422c835287ef2c5c588830f08b2344a1bbc361007a314c62783f72746318a1b0c03d0eb2314c12a8c4e84471e7c3d0847f044618bc351422380321e7c3d0847f24321df43cd91270c7619fc1b0837d0a720df41d983ad0cfe0b5c2d885ad0aee1e7c3d0847f0f3a0ddc1118ca51fde114c3ac8b1f161e2c6c37283fe8eb300f412b82611999088e33f83b3075a))) (q (ReplayFast.packedGroup 6 0x19dc03386fb236e08840d78efd056e390437c81190116473c03491ca82eb019c7798645051e364c388803b02ea3bba23ec51910410a3e2258ef282eb3844322867700ce09046618cc51b2600d40f086fb11ae493c72082b70232022c07b806902ea3a1a0f0c0350c8a1fec41b919f00f904be08a884c8113095c01a81e11c82022c04b8cc3198a07a4035802d06722504092812f1e2e3a1c76c805707d21154327807d277a130c3fe828f1dc641a43f391f3256211f40448a170b8215ec2f1852d0b3d21362c0913112b51d9642681190dae4d9406b42c185822a1470889411cb10c063b2830106e126ce0f89584935b171c23d859e895f17dc28e84af24e9269e3c780050f2926861e7961691bf074c0e885a111bd0cb61969288883f116420f4991802a00440ce498b827206f2116c3db05020b54116879b079a262cacb830c93170f343cd83db0502431c4e64983acce560a150c03d0541081601e820492b311344ac497380b23df24b7c03d25ad25b601e929c92d300f493449638b9a312a4adc05912c5251e2eb8b4c926717e44e848cf968e233a452c5cd12d9212e0cf88a48e9b176c3a6421d8c9e0872163c313058d0af61d582bc8e771f7439d44a38946212a498c6c7287924a601e8cca922b00f4627476faa3e5232328c79b29bd18e61dc95d08c6b0eec80f462fa8ba5412313cf4b2a55184e1e3876e880b0ea4b08431787860c5a1aec387080900ee01d835c82ef096c0bb447f8bf657821f3c6512a0d0c9e01e832687670e4cae94309879a46b215ec3b308fd0aa63ec84e684a3055ca3e41ed8aa241d449341718b7a16fc56285b916ae584c0b88a0b281629b20f5d1c905ee48aa0b8c5bd2c2616fc562900505da2c72087d4c524c6260a012c7db02e1007e1e686cf2349005e4ad8017021e00944ad801f12d2311c5f4401f878a25a461b898b003e316448a410f92b607a40f581e703da043c4988933035a005c61989ad076e0f143cb85cb12e609441578097018e26445f086bb11de23e47b98f410ff20ae415e81bd0612218a128c01718660f144d681e703d624c449986b3276e23bc47e801f134e0f9c52089b283db07b4087c2b7021d07b600b8c33078a007c00b8c33056e0944494401783d607b400b80ce84a318d431781e903ce0f341e287e10dee2ed45a29503288e251c309805d04a1043e31c8914819f1e6cae54025804a24a44b482e7179100964ad81eb03ce24a401289311266033c61a80c7135a0aac89985cb078a22d4801801f134d033e06786350c4e07ac0f3810f05560f34368410f83ce07ac4988933019e1acc0f68097055225bc4d6879b1341033e0f381eb126224ccb0582af200e0f3404b80c7135a4ff441888fb17c100960f581e7122a00944d680cf2c16401c1e589332266172c45a801f133a269a067c9150d6600944d686350c4e07a40f581e70da20bbc4a380cf05560e841e582d712661b7489993b711a623e43fc93fd021e1c4c34783951f8d033e04b80cf12de24ca4d0c017076926661f183b492630f2c51d46f58076443c8894017802e00a65e48928802f0e8437a892909ce24c40f681e71332005c3a283930675005e00b802913411bd63ec8c6317be18d431781e70f1230dc37a8c650482093462b8f3a98cb18d431786f503d2319412c8c571ed9319631a862f0dea07a40f38f0f0e0e3c2a631c3a103d207b40f382510f060cec1ee861303d2079c630c9cf0482095c6d243e78c6a18bc1f349a182de2682498cbdf0c6a189c498493f89ea24fa5efc915004b00945ef8b46804b03e40124c5b8e8a40d262cc9a701f24cea62ac5bf268925fe1dd93f48c2725fc4b94025802e009462a8613186a034a62bc9690dca26ca62ac1eb03ce184c1e682aa8adf14042b74c538ba2452a628c0971c95284e1c18a12989b16f44ce4b4583d207b41c69402852f2d147068299052e381a625c5f10c1130de0f481eb07c230da624c5e90f81311e3ce83e52079249e2ef89268c27184c48a4c45a6021c1261cc901217530de07882d4986b1b3c1e6960a9343007c49489a70b06068c0c589a0986718d431381eb03ce582c9ec82aa9803173c283914a803f24a45e482ef003d2f864b995b713212f7e1f0863897932ed44a3498b8c6a189c80283cb0da2582a31cc2e912d1184e176895a803f007c3098395128d184e00f908d128d007e48a862f0c4e005c00f8bdf0c721424308878908ea11dc309918f20ed18e65a589ad12e608fc3178627002e007c31c86a313161a4c5f087dd0be64bbc4bc8e790c262f2449990970eaa26644b28d7897c318d431389b317c2141cae389910da21b8c35d8fe297c3262c4d995c70dc613ac7e94bdf847e18bc31381e903ce06ac12886a30a12452c5e4c01700522f225eec39503552f262e685d302dd2ed61ca908c976717349774b878fba0b725c2c5030c112d963ef941a92ff0dec4bf4b59920e49ba5a9c7df23e92d363a1900896971f7c2e8941a969317dca884b478f360f3c81e4b4585320a5475a4b4389ca479a598c5352455285e33e92229427089486046918d22284c35d8a16965f1444289846b09752ca616d83f705a91bf64b286fd164b25646e5446d848622b433c846c96470b6ca9c853493bb006c00889dc96371b3ca1c485d8bea217258bc3e122f113b62f584ed084a) (q (ReplayFast.packedGroup 6 0x569c7998e40851f07cc1ba88cb04a6049421f803324823c0432087c683e707cc092843f12e63844019822b0656085c093422b824a10fc76582670d1e00cc14a8e1107ee3b0c13c866d045625cc75b837510820a3a1fbc125087e09a4771805b21aa0a7c75b4295824a10fc1fb826905290fde3478ecb1d8609e41158eb72422049a1d8ce871282390214ac29f1d961c1c77e82670d1e09ec1618294853f09941348ee300b619ac0f48125087e00cc66386630e0e3bf414f8e1100620424386807d001a0dd41fb88cb24123c04920935f0e361c6425682a10f9a0b3c37c429f9dc619ac092843f0d1e0a7c74384750952497c29592e6853f09940198941052b39040808ee30cd6049421f868f006611d404084a906ea4904147c8cb24123c0213fc9411c2109a6426812483e704bc75b4125824a0de4347803311da1e42092c125006623b478086411d9607cc75b81e725b605d429582691b263b0c23187c70e0e231446488cb1dfa1bec84c8375234225cc7208e11214a25042a4859083e73b2c0978ec31b2600d40f9803304fe3a1c02b90d502fa160213fc1e9009a04ac0cf806f06be067401685f904fe150c845857684ff013487486db220107ce0e68d93089e09720e6c12f1d850496019823f024a3b2c0ba8eb704be364a0bac66306a104961338d92812315047774083a1163b0a01cc0f7039a0242019c0831c8200e40198ee31de605d409281f282eb211477940339b2600e4779884500723bcc13281751cb200cc01c90251de505d601c8ef302ea3adc3838efd0cc6190431f8f01001a129c35386d10f5a3c120f9c46522f905d60418e41007209fc0068d93025e3b0c77981751dc6113c388805b1dde43543838e111dfa022c08c894e82eb04bc7618ef302ea1a2c16891f08107364c0f9843f01063adc0978ec300723bcc12c8e59007e015445f90d5051e1ff4708800d214e196c2588f1711824aac1468f01076205d2147c03904ff1c3477941f381063adc01c8ef31b260154386800d20ea384486a81f30e0e113c0088efd217a3b8a12ed08b1dc507ce12c864501fa021c14a86f50e1a12248cc800c824f1c3400640839cb2020c0198d928107020c6c941258d0605d2041c0391de60494041884d1dc5020e13289451d86198c06e870d09a213140068efd1dde020c3538685094e0a9c37986d102364a5c288412584ca251476190ad21163b8c38684c5001a129c77740399cb2049472080391dc6119c6c9803302024afc761812f04963adc027905b25b601c42958e87024e4efc9368ecb0ffa09bc40e8d9b2b2900e60928e411cb209747778fef08d6384401c81e1215a364c0f98eb683c307847618fef1c22021c07e846b0caa1224253800d1cd2204441f84d11dfa486411f826b03ea3ada0f0cfef1c2211ac32a8677025e3adc9e290ad001a122414c880f047e078212ec1250a81078690c817f89a23bf2092ce59024a01a4036806b1d0e364c7718ec30066092c9d64125a0b63b8c0f08eb71b2625bc761824b1cb200cc02c86551986331c66293ad0902113474385570ab6156403f87fb0df6256c8c08efd068a07340e781251dde11ac90c90ad04de129424c81ab0edd0496125805900fe1fec37d9181068a204c15b81cf039a48e415c83eb03c6013c06e84df097e05fc13781ab033a484c09281230fd2025c8d4827f0ede16dc434417f8df6204c15b927d2b2a0f1412e91cf295605fa12ec3c5024603a414f86a483c339640f08eef1fde4a847088ee31b2607ce14a803f04ae042402d90e700f23c043fe90a703e61e1c76541e19cb204bc76181e104ba364c12b811508be281c4f9826d0355097672c81e108ce364c7718257022a206c26187fd1dfa429c16182d104da06ac76589ed05c607ca0f0c4df0cfe07a401f865501f2078421f84671b26048c771805b098605f48738efd001a3c043538f170962097436841e19b2603e426f803f04ae117c091808120ea1ff400690a7107506be0939254825f04bc6c941758e0e3bf2097c1af1db211640f08ef3035e3b64327803500b205d47718241007638441478e4125423bbc08a812f12964ef477e848909160a34906800c851f040414741e1835e3b640ba8ee30e1a21c4383800d056e4ed477e41af80b205d47718241035e3bcc0f091b723423bf472090a5109b1194422c7111ddd078601a88450df6429c0f092e9107610fc2c0ce1120ea00320d7c03500b205d4771824108ce06bc2c08e41057e22fc3fe87fb214e1bec41d8221001a185483a928f1c2116060ba8ee325424294777812f1df906be0ba8ee3035e3904950845f1ddd06be0ba8ee308ce19f412081ef04320374080845f1dde3fbc0d78e11023609c414a91ab055e2802147c2bf0482193c147883b27ae0034146858110e22134779487180b2090422d924f0df60782426d20d1dfa11644264581891212ac4a58eee851f20fc1ba8459117d06be0ba8ee3254211a433e86551fde046c85180110f12144c8ce9305238905d60ba844d1b2505d66c981750cee019c01a828f1dde06bc708803b021221c4324884d056e003491c8efc851f00d40ba867700ce090426181151dfa160433c87fd0ff6429c37d883b0442003415b91f0835f00d40ba82411fde3b6432781af0ff620dc43988bf1076444c9588e41001a0a342448764835f) (ReplayFast.packedGroup 6 0x116476c401980763b0c0198ed9006e0064021887a8033010475b803b1d86093c02c80331db200dc00c8ee300f63a1c03890a323ca3bbc780807f0c2a191c1108065001901fe0198ed922361f8c245848d1cb2003444f8e1080f70064771803b1d86093c02c80331db200dc1a5928b0c32087c338911b056e3bf491c800d09163bbc95093bf1c81006601d8ec300663b6401b8019110e010e4029382807301a401c401980763b0c1279181068e204c15b88c300823adc70b80190086003200cc05900663b6401b81e30c8e0b7c88d80190ffa4e0a032c2b7008700ec76192392a2d00662f58e8703ce00cc76c83e9198633141fe87e31cb2010c02587e7010a038c00c8e408087146c09494048083073401dc0331db2364c22c80431cb200cc76c804104d63adc3278d93006e09b4765823f03d20194771805b0076384403f87fd20d2429c958811327ae01ec244800d051a3bbc906892e80ff00cc76c8037117e1c2c1d8407b80663b64020826b1d6e193c6c980651dc6016c01d8e11006e09b4765823f02264f5c006828d095648343b2810280cb00cc76c80411b2600dc1368ecb04d63adc11f807b0ffa429c957806480f7010c72c80331db201046c9803704da3b2c1358eb7047e07a445f870b1c823a1c95089411dde1c04708404380663b640208d93006e09b4765826b1d6e08fc03d883f06ea070472080431dc64a84777809108aa05da021c445137901060538eb7008201fc6c980331db2010c72c810104ae39049508ee3088a016c542927701523b2a053c0411b2604240808e111c82011c035896880f7096c94640419b2600cc76c80431cb201040538e4100aa03fc43d880508b201ea07fc0a71b26010c72c867f00663b64085800d235603fc21f8ecb035605dc13089e91d6e4f5408d410b9b26010c72c80331db2191c97a40a780fe364c0198ed90086396402092a11dc6111402d807b0ffa41a4199806480ff364c0198ed9008639647778455012201fc76581771d6e0984085806b12d2011c09180a682173bbc048807f1d96364c13080430242029e0d589e881233bbc08a8d9280ff364c8ac8e8700ae00cc76c845500863964020807b0ffa41a419980a88087364c0488eef00663b6401b845500863a1c02b807f1d6e0814420806b1e022184325807b0ffa41a488d848b091a00349ea8e1080ff010c74380911dde01fc044c0a71d9501fe0198ed90c9e015c22a803704b61c2c21e87fd1c2241a485382392236444c0068489051a483477e84c700663b6401b864f22260a3422a911b091208e4006920d1dfa011472090c3011603e404480d88087010c2ab867f00de01fc83b8ee280ff01bc1028eb722b23b2c13080331db20244777845503d2108c02d82c11c8211bc03f4091808600cc76c8d93012211a4771854900b645647658261083e0192081c17f1c8102466c980331db2010c2ab843b1dc6111433f91ab001a07a42a4915900de3b2c102809104c23adc720937704fd03fe0198ed90f0e479478040a98f0e3c02021c043014f1e24782407f9dde040c06e80331db211540908a06808701fc72080431b260246765826104ba19fc8d5800d00663b642228037117e1ff4853840709a23adc4748efc80ff010c6c98ecb0cfe00cc76c806b0586081477e82611d6e01fc77792a123563b8c006844500b619bc2039119085901fe1618efd09860972021cd931d9610fc0218ee300e608141308eb700663b6407f80659e021e0c78240439b26016c21f8ecb00663b64130804300d60b0c1028efd1d6e19bc327842d089200ec43f8eef1c2241a4853811906a5010e72080911b2610fc76584df00b600cc76c80371986331426584cf02020984490841f0ffa1fec7809069214e445c42093931d6e18540be93eb06d214b403240339b260494779807f1d0e00cc771807120b500ce01981251de6010c75b92b91d96013403f8e8712da3b0c127805903c6079c09c8cc3198e33141f5844d025e39044a080191c2202140498031014e1fa481884810ffa1fec2ac880d0df646041a483470362073c40192db25ce11ac2448eef021602a405583bf04fa0e7a097c0431d6e04947798033009a01fc743896d1d86113495c8ecb049e235c0808e1480ff00cc0928ef300863adc95c8ecb02e606a403f8ee30afa15244118ec304d60984534407f8066049477980431d6e4ae40b981a91d961954026846720b64afc96588ed238a00747618f010a56093c30b830722be40140b34043824a3bcc0218ee3257e0732021c257024a3bcc226805b008600d40978ec303e63a1c03f87fd0ff6429c88b887d0cde3bf40fa8e41098a078477741f585a248e441d800c83e704bc76181e9006604947798043091200d4026812b22b201bc765802d270e07cc04287fd1e022034476846b1dde15040f489411c2244bc9614043839a00cc0928ef3009a4b2c77192411e0207cc7658655083a11ac77784210a5610fc13691591d0e15f42a4825700862d3c400909909c616320f9c64d006a4e1c187825b14bd04961348ee3024a47ac75b4125824a0a7c7614125824a10fc019866d04a608ac0f987fd0ff6429c88b828f08120a5423284a9094e3b8c708800d10fa07d4743884b1d6d0a56092828f081207cc3fd86fb249e0adc1158033009a04bc75b832b22be401495191a102de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e641f783ed0bda3f647c344c38f320fbc1f685ef098508561f483ed042916360c5918d0efe06a22c5c8292935160617c94448adf49bc44b856e880f102420387252862594c35989d721f115fe04b958e899f139482f4309a17617bc7ec42938612245c28485810612245c28485f52032266c752896b07de0fb40d685c5052626bc2e8931d231e26d44d187990bda3f64a78429383660c2448b85f51d4a25ac2bf89b50996264c14984ce8aff0c2448b85498a1243d227dc7250f521acca1843098612152498e89af0afe24d42f984cb09f6264a2bfc30922ed15262a48309135e26d42bf8581a2ee24d22bfc5ef0f2e06b42e58449112a15be2f783eb07da1b8cad544fb87d20fb427d82148ab717d42e9860e8a93314c184c4df0a060c242a483eb07da26d44c987990bde1b8c26988950fee24142ad85c9126a233c1e9926e8ab7222c1f483ed0892124c0d6809720aa24d22a4c3e907d60fb44d789b51326171c35d86e30bde12448b984d28613140c26f830907d20fac1f689af1326171c35d84911112224c91580dd09aa17ac5c389a2861317cc1f483eb07da17443ed89932a760f9406d8309126a1b744ae85c90d7e124444488932072135a2a0c6e321b114e6495899b25da24d229ac3ef07d61d6c2b344d18b9e2e12267c4c51269132e2e79084898f04e40d544c58d764eda10ac6bb0429130e4328b58897f17e492842a586aa0a92256c21f03b102a60548a7e891b559c3a8947a8917122c7d484451f81122e22d844f1f3507b63a189a1285607b2240c2f9123911b624c8825217d1186054859913c111561248453a0ca25fa21cc5c7087111261f683ef109d10f61e1889c880f1754a599017027223e4a8591d6880717543a196530a96543c28f86c302f90ffe187922f01290ff60a3830e87cf17d412f81d487631a640fd900707ce4114142873902f90dd62538f4a84b706249a881a101d203b40e74255934a16d2124c5bb0871019e1e7941880b740d43f0400b80160ec43c1878906ea1a5c33d867f0cf2019c02d8f511cc63d3c29d87090e063d247a68c0b0aa24f146d282571e0d016e02d82611b66096c6b940678f120dd433d82550762019c00587830f120dd434b867f0cf20924125824123a221fc83489cf1b8637146ba87090e060ccc6de8dc1278a36e2124c24906e9096e29d831111b9002e1ba800b0492096c1d8800b0f061e241ba86970d3219fc33c8067049609046e18dc5139e474438487030e2a0fdc43f8dbd1b820c1c46c93c50ae636e212dc00b0f120dd433d82558492092c6e3400b8f120dd433d867f0016016e7a982611b69002e1d887830f120dd434b867b0cfe19e430f825b00b609846d982550e121c0c6cb8dab1b5e012c9e283fd1b72192c005425b9ea23d3c38487031e923d346d2825722fe3c1c43f93c520d247946dc405b9eee3dd412d8db100b6228c295853725b63d721fec52b0a6e47146d34167805a059c0b680b728b5096e7a78db104b63c3a1fbc04b2b290ec63c483750cfe19f41cf824b04c23d1a1cfcdbb049236a21bbc55d1dc10dd634c869716690db607882d881bf037c47b436b8fba1f3a189c8d111a623f44788596810b0c4c04241f78e2a490a042d4f503ed005e00b808480ff005c03f422d802e08b20f5c01703d50da600b894086c3005c4ee4183802e060a1aec01711590d4e00b846c869f005c4664349802e2612012c01700490d1e00b8b308673005c4ea430f802e24da186c01712910bde00b881885bf005c40442cf802e1eda162c017224d0b0600b8612853f005c3ac4295802e1cf2147c01728b109fe00b86b684db005c344426b802e199a134c0170cc9097e00b866084bb005c329424f802e18f2123c0170c75090e00b85b28473005c2d8422b802e162a110c0170a71087e00b8534840b005c22941f5802e0d720f9c0170ca107a600b840283cf005c1ff41e3802e0db20f0c01706d5073e00b8360839b005c1a741c1802e0ce20d8c017061906be00b837682ff005c17b417d802e090a016c017005905de150821280c7018c8f1412f838607141d085a103a904a612b8db6824f092c6d14029849209546cb401780520bac00b41258a7600fc0d741198ed2511a08ac5050245044e78681131ed609146f5411384be091c6d7410b878e4fe2081c4610c663f5422d8de8820335b414d8df881ff28244e440a987b215ba053c501094102462788ef081130f8406740858cca01fa041c3f30f1236541258ec480ff176419c900880f7176c3dc403b8fbe48c2019c2070e2d006600c8ef300663b6401d845b1b250196b0c9464808715fc0ea403b80323bcc3838efd024e0064019803b08e60194761868500e641dc76c8d93006e010c77986a7276a4fa416882cf0bee39043e988bf0ffa41a48f293cb1e0212243f2406580663b6402180191de6190c3e38d9300663b6400c8ef300b20b14021c0431b2500ee6c9803b008700641328ef28077010c4658375118a1bec01d8ee300663b646c9803700323bcc45f8e41214a45f477e868b12863b0a01dc0331db2364c01b80191de6016c30d88c7119641a41ba93cb00fa122407c91110075010e0198ed900323bcc32191830d2a3b8c00c8ef30cda020a020c6310da900ee2878eee8033364c044803b1d8600cc76c80370082261c00c40418066) (ReplayFast.packedGroup 6 0x12da36fc3cb155118763f3861c8d03097432942f1984e28cc178873d16f90bc66138a330a0216f454b900515ea0bc41c98bd50bce2674ada843d116a307c359882911e24ff4a459017012e04e4392958685e3401457a8c27146614042de86810fc230ac9ab8603116a20a447893fd2916405c04c81390e4a0bc45ea92d9183e50ac4d38c0c85e316f430188b511e2405c45988fd087a1ad435c88bb078606b4146899f056e1e5c0fa83c517f248cc1eb89c705e21efc43686df0e2a0792340d00515ea309c51985010b7a179c4ce843d116a1acc41488f1286a4ff4a459017012e04e4392868117aa4b64ac38c1e8d030a041f083c528c653041218680840b28cc60b8c2721e22bd427c8a970a22179c3fe87c9040a0ef45ea41e583ca1fa2402c1fb04ee1e0c19f47fd8dae1ff477446f78dee511a3fec6bb0d7a2e221a4c5d306911fb685d8b0a81970f14158400f8196003a3f4c0cb10d51876065861c8fcf032c3f647ab8b861cac3d547e58b9e140c94843978d76171ca1f8889111a23f447b839724dd1f8e8028c168ce71bac3de867309a51f6e10f955a8fa752ec811819c8f9b0d5c44b90ba8f8f22d462647b7812e4c323b2d499257a55ac1824759877a1f2239ec5e7014d1c6e278846089f713ec3d3471987c22c5c0ea8181043d0f9e2e984c9038e01141ee83e7011645e238bd31b06d24152385cd490e9d1c1e37684e321a100961e680248d531acc6a3468183ce511a33dc0dd168519de2b28f0920690d961b28671826219ae037819c8ca31a048f894008c031af41e084ef113917fe1408b1a8a6b1754186841523ad137634385fe87d703749a740cb81960fac4da43ef8bce1f221f6c65f08310c263a5954a819719c406585bf06120fbc1f693612cc90c26065867103b6245c06586710b7e06b41f589b509ba0c244b544dd87de0fb433880cb26c2226c2f4892b14d62a7c0158173134614d44c043eb8ce2179c06585bf035a0fbc1f583ed2456037430080db280e1b743b384dd0fee21a416e85ff1a49180633885e70f76032c2df81ad07de0fb433d89af09de1e5c41086768bff41dc870806d237d14e63b6876302f912d63ec82dc895f1aa483544978d961ee20dfc18b169105860df81610e020da40f4806d097d08562fc81e103b1032e10a89a9019624d2249c74b28f1072610f81d6819724ac24987070392124c4d7931b028e4d9482a818b269e022c016806d264e4bac06543e989de58aa065d2f107d20fac82a8f171f3502e605c80cb0059124e29581c90a7226ba1d3c4090a0a594c25a41c9839224aa1ccc47f0aed07261cc81c909260e9c99789b513265714a058650892718042ff870a83d70f940f54399839212bc1cc87170e4a266c2de83e907da420499780970e3223dc446849709261b0427c866a8e334bcc4ae47178732266c7ff918b076e26dc4d144af839214ac1d3439987320e9e383892513690e668408fff265e0e9c4da899312ba12bca0589a3122e179405341c983921c5c4c985bd0bd2138c1cc466ba1023ffc997866b12211c5e4d185830e2e47644cd815712551c5e4d18587125602e4065825d0e0e3ffc0ab898d07425464aab456f924603142ee856e8e1716f41ccc6bb07d20fbc1f68491111a23dc1cc87a88e0f268c2c1899a839324ac0e486b79ffe0e849a641c9925617a44cd818b269a4d3c09783a107a60f84215870700da03dc04581c90b461adc8c647078bd215f435bc7570f7e240447892d912e904be35b812e8e0317e428e85d903a6075c48781e1075a489237ac3cb240d04be0c5934d269e04bc1d483a101da071cae0830e8d2b17e433281d30d2a243a35bc153028e19949a74695816207820a6c525032a05348f046898f3614743a1924d21e519ee3ec89b48cef0fac1f685e709a919c610a89a88cdf3ffc997866b87460e8405e80b1297e199412e81d08ccf199446f456fab8a051c0e483a10cca074448781870ade0972332c0ed01d200b2330c1571ffe571499783a3017252fc12e802d0742534c0e8465387c2087c0e8465181720b7c489464f84ba472a325c64707ba17640e881d7032616ac18783ff0c81191e076934a8c8b130c91546418382480a2cbc7e1046515be2d583fe898703b43204481870e1202224d1cb0527415498d83692455085610a8449052626342c289a2842b08544da8bb313350856261899b126a4cdc4d785f522ee137c4958fff265e08541d0917b0116264c0ea95c504b9130e4cd8449134606b426189af0b96165c4c0912d1255130e2e68b64842b1aec10a84c3126a42044ae454186aa437a224c5f10892174c30584df0c1a19144c9856f122e49ac4ae86bf09861f7c4d744c387d20fb42e392ad117111262248b87136911262f886450c8e11240d6839d0a8224ea224c6e30bde1e641f583ed0892130c44a83d320721372323c9350b92264a322c5f10b9e182c28389170adf4d644c08b87136a0f5c2b7447fa456429423f464181d20704491463f839e00b420a854c8c7b1d4481a463b800216d2319c7df0ac9186e8ce84370c3e004420e4619883a229230bc071212d1856343917c86131e641f783ed06110d261e59083016e071c06483488c27106c20c860f80224a0a2d9c50f22ed16c68c685790eda45f22a0c3eb07da13942f7854124dd16663ee80da8b2f)) (q (ReplayFast.packedGroup 6 0x119e1d082aa87ef0f343a0849686bb0f3434b878310761ee2153c8c1017600b20b3c79d050226620a7c6d1054e053c0b3431d8c3e1082160d53d122211ba0b3c31d02ce0a9c2fb876905825812192c5e71685072e30f81ca863b0a9c3b49447117606541f284490bee1e741e585fd07ee249c49a89bf06ba1a0c85f846700120c9418e879086bb40141ae492782ce58121fbc8bb21d5072e3118621060a44320b3c2a707960fdc2ec94151692053c0ab8873016e072a0a7cb490ed217dc28e857700e21764a9a94150796226c0a7816691370f2c0e343f7854e0d3c2fe83f70fb21594048c51101210fde1fb86d1924a0a9a160c57b0582226a1fbc2a70ed217dca2383f70da222ec0cc90bd124d1b46497857c87ef0a9c1e591cb1176070c1538769288e17dc1f285fd239624d434189bf117624cc3ce83cb200a0d7492090bf009a4b2c3c8831d00110d763b4944708ee1a8434e835d0c62515436883f7055d24d645d8927924e15da1aec4770d3a233c1ae8285056124bea2390a5237d1ab63568093090d218613b92e708e516061c38580854f24bc80282a7269a0bc49a783d301ba2182497c2a713e10b062be892b08620b04417492b8b464a12358c6b102f9249e2d1882e92431b34363817c91832304016491dab2a20ac239491781c22ec2402c3911009244621092e70caa196c9dd490d933a22cc474c8fd2081237e46c88dc864300f419048dd8bd2426c4ce48d987b258f245dc0b71175235e0fe8050919f1a5c34e817c895b0f8425648cd8a4615ea45fd5b3117e43ca465c2230b69122e24589c0918f4d9c49848c58a3a09a429c88c388265962460c263236122fe36586c50a7122ee06481e0915b169404a48a387ae2a2a0c8d08b214a413a013c191004d21ce0c78872852702dc149487d8b7221f244fc2ff019d226e1e585a30a4a20bc0e380c902d91f4628a893e85cb306c60a92d917a10a9e1729005069e17f4280889b02c217e42ef931b20aa4d9405b887f03c207540e986f901ee1f44036806b28aa1d1439996230d961b14153817d2c361db43c4868c91371f84a2b48878756547c131487f8bf20f840eb81d5032a087a172c2f105c921f62dd8c3c90f705f437c893090e70614016484d89c6290a3b9c2630769169e993802c869f17e49ac884d079640141a783e10502075c0ea80f30e2e0784064951d038620bc02585a705660ed43b98e4e90d70f64383434f90d60d3c4f84161879617644178161038d21c605b80950b4a20ba435c34f10d30ba453f42c1816e0b023e6c7cd15250d3e4269005069e4d3c06e934d07a62494430ca1b14721c1c517434f909a0b961a786df269e24942fe82e50efe53ac9938147005a022c82a87e085cb062c17281a8869f1b7c9a7818b0afa24cc8c6806d0b4600b4045882e85cb1b7c9a7935910c24c5c0c585f905ca177c98d9055266643fc1a78147016e1dec3c3868d0cb301b401642e586f24d3c9ac8861262e10ac35b8925200a57541728c31176230745ff8c2516822f6c3cb82f30e564b6410d85e708f641444778cf310d50b961bc886108564d341d586b7200a0f2c9ac886905ca1decab4918d0cb2148c3aa42e5abaa0b9443882f30f9a2e6a172cba705ca2cda438c8710f9a2eba438c5e90f321f345d4847b0e564b646ab905111de21ae298886690d32f443e68b9890c3062c9fb484d8bfa21341f0934d2bb92136aef818b27ee578c42681db05ce2b5a426d5e310970b9c50d412982523c42422c3b500834fb472789a10c4601023f1c22904e91f4600e801102d9093e2ef824e842f4cd410b89a08f631b8c82f4205840a2d2c0bc4439879a139a1cdc67105a908161028c26852703240164205952e05e4519829303b62bd41cd8bab05e208121cdc4490fc630aa149ca330a020a4c21c817914662bd49ab85bf18aa180c5be88b5079a20a41cd8c170d9e40d48798745183e560c5ea439b88722bd4519839b02f110e65198205152e0bc421c47678fb2036ca0387b10e3914ce3ec954d01b61c74a03429394660a4c57a853326922df224ac6bf092914ce149853308710e6e2df899d116622d4414888b073514ce0bc8af50b7e28cc4ce88b3116a20a4445839b182e176c3e8439b8bce16fc0d6809f27ea25fc0db874f116211ec1cd8bd50d66219cab38533183d093e3e883e3079e1e6ca3a87d9049e4ccc97887350e82216c12184cd219a4fb41829619124d093e1e787d926661ec412787350ecd1f463ec954d069e4e843b3c2430ece1f4238ec761048504ce38e81330a5120ee36586c502f90a4e2fd83e502f20a4c0ea48238bce0384410c6e7168505e66148a3302f208161768b7c82f310e41028a9714662c5c2fa83e103aa03cc12e817905de2cea0bcc3952b6206ac3508a17009a01146068179021a04446b084411ac510e64108a32872f076ca6c906508710bc61f0828107961b7c0218653043e0974a7081d6808706040a38042840b28cc1768b7d072e20846138af503b60bc41024397952e28cc41090050dbe144416f85970fc213c4778810d182e0e5c615482185d22eaa40ec3bb0375206e31191969033173c30285030c75204635994ce901f0f0c2e586bb29424c3a404c3a129551f8e17087cd0fc62df23fec15b03491fa632985a9028e477a3f3c189259a1dac486473d881a) (q (ReplayFast.packedGroup 6 0x6ec01c88b7029e0d3c01789fd146e016c45f832280b727f41e183ef145d00be01c805b005d00e60138039266206ec0a7834f0196592451c84ef0dc6271c2c08a28819700bc01c8471037502a61e180ca8073009c0a7834f0072159405489fd143628c451b83c303f228e40658a4083f3009c16e40a98bfa0d3c0a781bb004e00e416e856528be1be449880a90a721ca2048c4f7147900e601384ae805f0d3c01385fd0121009e0138039037617f402d839906b9009e017814f13fa592401c828103760f141a785fd28aa009c62d87e1146e3cc437882432006248410488b50b160aca013c02f007206ec1e2814f069e17f451781f9043a28e43f085e90e8a507401388b325fe28a210ec1bb28aa3cc43b4824329720e4c4f841f9805e28bc51881bb069e17f451686270fa100be10e8039037617f43f087a30f36316c3a2802f1e8a0e4ca5b85f9031612b2017c5fd0a22053c57f850103760d3c7768501060e0a342fc83e129f6075ca8f887f01e600cc017808d0c9a07e441e88db0e5a1c544868a9c843b00e41f1879d0f760a040dd834f051a155ca2a8f310ed2090c1048749043a1a74a5c8019081617f42808511011a3bb477383290e2a19a472a875d058e1fcc473421d837600e4798945504861d241048281078a0d3c2fe84f10a26023410e86cd055908763b48307051a189c00c8eed1da21c5410e883d11b615ca065c381120102a60548a9c80b714340dd40398bfa06ec0658c5b0fc217dc3ce805b0071032e0a7834f019659244fe8a1b145e13dc51e8a390fb228dc1e183ee819706ec0a7834f0bfa140406587e106ba1d1457f85e10a2a1d141c994b70b4e0a0ca2a934f03160c2c3b684608a2b17f428a86271dda3b44b0e8537127517862fe81bb01960d740a78aff069e4d642f0875711be2a722f0c1bb0bfa032c3f08745069e14041ae963f0a223bb42fc945500321c542f0857d061610bc36845e183761d141a785010bfa1444776843f029e2bfc1e283070bc254f488089111caa1fbc76845e19c7e02a448b42c18e8a178448f40cb8f7206ec2fe80cb0ed21e740dd83c5029e17f428882c08f7324940dd85fd019658fa2d3cf450726169a3d7c3c5205511c614083c508e1009e17c877107b60e1c01392a70d5b0cf42f0d56d22010c8e2fe84ef0f5d00e61e2922b07ca472ca23803929560ebc1e282ab05620c6c19192390f210d761ae87e0895f0d3c2fe851109de3bc2065c5f9095e032c3f042c18bf248ac8e59447096a1ab42f085b50ad60b0229cc39300b614e43a481f10f291ca68c68523031615f41c98c5b0fc21e3c3c987490cfa21ea313c4190cbe189a185c92b06151bae3a988c28dd314742bb807123650d76a2a88b72ace215c2eb883b06ba10bc28884748a1b17e43a5851d2a9610d42ea9659115e000440188c712890e661f085f90a3a1e7491594bb043e0e642089272895f515428e956710ae20ec2178f24819717e428e83c50f3a2d243b4922b07ca511c2bb8683007252ac8f883af019511c643f820720e5118641d94ae86170d743c842958bb60a520ddc14f069e14340dd9649144627f44c18a31200622d44149643027255645178a23027228c42f383bb128e1f2451b41e58bce11ec27184d4837714340dd851d095e053c1a784f10bce07942df899d116622d447e8893105225fcb2181392ab22a4c8c6875726d223045fa92f91281079628681bb095e053c1a785e70bfa1ee457c8471189a0ef445a88f10f4e1c94aa587c915e106ee1a7814f095e179c278828d0bfa256c0d685bf0776267445988b5112620a447896432b06250c0dd8139132e2a5404c88c1129e24dc61184610f4e1c943938729061607945fb8771071a14f20f2c79907ae271c43186e90dd607924adc34f029e12bc57985b9133a22cc45a88fd11e24b6457c9359096a2b8c97e8afa895f0d3c0a78ae109e216fc2f386031166224c47e84af17b64d6497e8bc6895f230454141f3895e07ca45fd54b14de55623dcc4b5079a147427388bf03161ee2238c5b70bf2517c581851d2a96231c462847104d1253e0c58565129740d43c281a6918348ac06e818b0ed2511c2be86dd0846136a286c14f069e17f44609649145a288c4fe84e90bce180c45a88292b0628c4b21813911e20eec42b8a370c6a1e9c4e287250baa154428690ad0119215e28e85d7079a1d0c4a390f3206a215a4a4c5bd0b7e2be24a2c48503c224fead988c58eda231249bcc2517b6560c57d4935a5b60aba2d8c18b0bf216c2460c4f10bfa144c2fc814f069e24d44608ef0926b0d3c0a785fd0a2613c449a84b52c7e062c49f88e3126d24fe4a28564926f2bfc49b8589184a24ee51e8ba8926f304c2308ba4926b517c49d8949126a17a430188b50b1220a4478893f18462bcc49b86b308792526492963e81130a040444945a06a1b3c2ed805b267e57cc25c80cd2021250e4bf9643028230524a0cc1d17b625fc57d493f982a308c1cb8af2926f2f4c6118af327fa18d449b493b98162bbc5e795b5182124d66128bdb126a2bea49bc08d012e581a49ad5b5186124be2088472924f073c2a748c1924e06fc0c588c10fc1249e28e83990fc21ee4460c3cd117d0e663b483988f731f8478485d713751b461e6877f0f0a24ac2bd87b90a4620ea02dc7690eee016a24bc04d0345) (ReplayFast.packedGroup 6 0x26d634f81ff04f526be61789b9135b2dfc1718bac93470e4c4d149a994d603c40c081870362046a4d2c9b913330e544cc43df87be53fa4ccd22b239652a447980ed01d206044cc49a386be50824d0c4e5253d266e3be949e909b29ac1f080f10302061c4264999ab9200b24cac393202919063ec83cd0c81264e0a48159005926365bf80a515ed261e2f5913c930b04e4805498187860f0452647b59f62115c7f4476b884a3f22326d51b117100965498a990c9a17d401289f113022a6c407876b149d009654c864d0bea3a949358a7f149e009454e85ef13021ed454d49818ba2299a23ec3c30bda562a012d26b149e17240d68ea514fe17d491583e50fba2e1c06e80251cf22a5c54d8a950bd611ec3cb847c903f17d48e583e50e762e1c40f44cf88f61b8c267464d953226144c087a30c9a2a4a4c2ca991d4a18724c0cb4b153525ee3a188311316153a4bac2e314e513862f5847b09c22652032c5f900c925ce4b0888d11ee4eda4b7c5cd0a9d25ae1e1897a92d355b40b4495d874a0a1ca35489f913e4672067c39b019d187630e8a7292b75324ab449459f3a11646f2489f917a25121edc28107b6227a4aac9651649253e5278a9502822a0a4a2c68321160b62237c4770cfa11ba4a1ca7f12830ba44f8493b85ce298249bc9370142027c526493793ce02944f54807905a22344b0447d88fa20820b3c3cb02cd1dae1a488688c9b201c539461d85c629fa042c64d010910a62808a1e884f109c214861c80131daca2386250d0a0be41ef879d00111aaeab387510d560cec15090928ca342ec5d3464b850e00b2320c53307ca036ca0391cb0ca24f041b3949883d3191c32580e903d219040e083a3017a0c3c12f9278923b1d2c3ca471f8e3e4e720bfc3cb02fd245e1f2839b237d19ae1f2879d050252ec0789023237e19ac16a49118bf60f94a52922a921b14443ec8ef082ff030c8e5922b132205fc0e146cd878a1e743ec87452802553436286cc92170b9c50248e782ca054412f8665237d237e143953091b7087c59448c78cca046a461c3c50502274ca7d4881849222cc45a88fd11262202460ca1126de27f2240c745090122b642d9090910b1be448548818b760e763cc847b0dc6410493784d30ac60e74427487b9f0e42ec56a48718a024d1a42bca7513ea4d1c529484da0f606c41e6904b080120f60508e0a80b720f402d82ed13e120f602d802714e5201e4f8944115351fee2888fda80b717e44e1805a8fe7148c9cf47298e5255c2007c00f0ff51fbe56388b915d514c62988afa8fa30a2437947c988e6142a3dcc86f0e9d1ed61e1958a8f670374435477b91721c2e36080a50e151dce3768eea8ea70f643cc95528e47507437388b311260c92158d0bd0aed08363a981650419098e35d86bf14f5082e0d8883b05620abc1428263041605f211dc23b0aed1b460e68722891b13c43684381879a0e02065c26301950e9e2ea83a688ab076c22a43b1879212321afc39107610cc63cb89ac82ef19740bb423586be08d2126c70f04990c861988320842f011c10b46018bce18023b6c1db21e11d7601382048e5b0a042a3472987b6284a383c65f11091c061e189c48d9b1f643da43538d4e0d4a354c3e1164506362e6818c8d2b13c4426468d89e227d22ecc4e309d2302202dc4ef00b514c69b78b82894716fc2dd8ada88e32ff445c8b6c80cb07840ea405b88e20194346815f00b509ae2ec85f90e0202f4487405b95262a6c02d8a830bce046491583bd0dba0374987908f1685057e2fc814d02be02f4058866502c307840e9415f8bf205340af866703c21994366405ba6b217e45498a7f15162a6c54e83d508f6179c37687c113c21c1c48089f101ba23c40eb81d311720e840ca819914e60c3c0b0805b03862a5413592d9150511c603284a3023248ac36e80dd15262a6c527847107864bec44a44a380ca2a4c53f8a9b153a293c85d8255878655d2032c79b0bf214c42ef905526ca019434680b10d2a078412a8525094626843bb857a80cb41541e785df0e521ccc273802700c914c69ac85f9096a2a4c53f8a8b153a293c2dd83d508f6179c37690bb0e0e240448280dd11164d843fb81d703a6145c26983a907420eac21185770e5a1ddc3bf86f90a62175c87986a90a9514c654a82c10a5e14c40b58e7a8e5b2a4c2dd8a4f09ce2a54296853111624a7c04b80a50d6629cca0082b302d64b9c735415f878e057c0e147298bf21e6c97885df20aa4d9425182550d291a36346802722d11c7e17482ed16b91bc62dd96208da3138c51746cd83ae0eac456890e8d1b009c9ce4669813e2de222dc45b100d189e3bf857a8bc30f0c3e4435fa52a3a2c1af857c8b4f58ec04640918b76024228ac42f0d2e14520a1ca5702861e922b9c4fd147914e638f87728a2b1db434642a58cea0a92286c26504963dba257c26504ae3cf2238c5e723cd1186a679658847708ec2bc440b89520aba1c0c76307010fbe0d5924108e50e063b6877b07010e663b68954870320ec3d9435da56615da1a7c61f247d0c2e02295cc80bf3b9c7688ebf00be38fa16ec9e3049b1c0c3868fd2843b220415742098b7a16ec55541f99ace09346af41bb9b5609346f2414f88e6247478b82ac819700b4149809480b70a0c4384039877a0eec57c402f88c6115c6e64027804e)))) (q (q (ReplayFast.packedGroup 6 0x13fc4788ba909f62e9229ccbb10bd2316c4388b5c81c70e4c50d925315ae076c2df93a5175e14e43ae85e501c514e650d934916b914be0048a7e89434b6ca4a4009894214e4004852f05c62d8c4cc82e7164d14be25080090a720b8c5b180cb0a5e0024250853917b60b8c5b18a41120a1fdc2f486e5018e1be449884ef0b162f542c1858717a62f3c1d38505081211bc134458b8bf2062c9a7893f01ba2f4c26d858908462f3cad68505119e11d229cc009150514be5ed8bd115c2179c28d8bd521761bb423d84e3120224149b087f71281146e3d9934e894300241748a22850b17ec1f2879d03871b7c1e580432026547ca9f88870a72070c1da944705ea393a0aec7210609003e3ce944f050a1d92004c00f0012278c0ae449389ba48b4a23415d8e3e003c00482e9092605743a587f11215124e49282050726032436695fd0bca160c5798a311846076c071c4f1219e58aa004c00f12ea24ec00488f301c50d7e2de8501087a180c35988b50b16533a101c2032bcd0d5e9fe93b7012e2042136d33d14ed039627e84a081c707ec1c8827307ea48e41af40b3940a2c540538b3e801f1f341ab800f0dee30ac4ca80a38b063092007c6f726ae09b4515899509da003c5208901120a1fdc3768492801f09b437b8a2b132a13b40d69357118a13bc50996090df217f43f0874507b21e641c98971133e305c60f90bb1e3e133c23d89070b12038c0728865016614bc28d8dfb1c6e3aec051800e945717f446287e10dee316c4ca8a139416160c1718b7a94170b8c5be48c58df213bc37b899504da13b42df86ed035a4d5c1c988c51416290448089050fee124a505c6ed0f324d5c60b8c1f217611ec4838865035614bc29681591ff258b47d848c58dda282c7ee85051189282e60f8fdd0a0a162460644ed95ea160c57944938b0630542718a0886af1f341ab82e914710d5e38f8027040a0d5c24983930b064054518449383b61c6a1abca0b15f627f4509802707ba2bd45718f87120a1fdc249835715e1124e1ee8ae31f0e24143fb86ed01c2160c2768af309262bba509c2e11591282e0aa94230b420f1c1c980c929620ea45ee925c88e311c45fa48c58b06161c60547cd918a1f345278ff30bfa057c48c47cd918a293c54e89f10f9a27c48029166918b231454e90bb120a1fdc48086ed0bce13bc505805b15262a5c504c47b1411282e62d897494134d844a0c55909a523164a08a9d217624044788a9b0786179c2fe87e10df2562c87688a915261414539963f152224c42c388c5152d28067c38a8a93eb160c55849ed8b0e101c552453581da03a4a5f81cf0a6a19924f3d00512e9278e1f285fb2456547c07489932be127861e283b293bb1414ac749db8a0a101a39ec50501da1994186873c93af064c90547ed90f61fb24e7c283236123162fc874b127e147418488c506ba1e2a4c4c665023d25163a589138a42054421a48f98fda276c580426da03a4c4c05e80b104d91bde4e781590c63062c0d14529a396060491589250bf61e742ee86611226024c2da85290c5618c43b086f68f2b13dc3ad962087bb0f141c983dd05f22624a61949903c50ece1c9874b0766476c3ca878f05fa55e2064c1552626032405b825d0341218e5238f8714551b361f286cc8e67176c39947f9a30e011408d46c1951e2ae43ad8ab287df29ac078812102360604186850b0d420fbc3c8429d8b961e5c1dc80a5053a22e447788f910c61fe4983463f8baa18fa0c1c18305fe0c320fcc1f90496099470d429d8d82029414e88b89107462444144c3a3e2187c82944b7881243e424184b72aa20e9a135c4c304d504de1d18136805f275c017894493af114422e845f1b9d27566f2844b1bb1274e026841c937f0bd49008754935b26448c3432f83520cbc0d140bf935a02fc06386cf206a15943c28a99137e0abc4e8c841035526fe4d690350d9e15943c295af003e0a0c4df49cfa69e3d14332426d84ba168c2d081d503a60ea4076866504da04da4e6c0eb26b90bfe17f814b24f105862fc8160898f131c0de49ad953202fc4c689ac938f1d4c48092fc934b105412f498d81e229ac0c3818112730c3408d48978a0a50c2344c5f90d111ca61c387289107457c98584ba823b141408e486fa1c21e42426c50508124d52394c74505f2078c39446678fb21cd487242958d920a522d8d5cf112e13822d2c5b1269d0f061d7825b85fa2ca210bc38904b502fe60c8025134a02fc6168217261e23bc47e85ef2b162eb4471802b184e3e1c5fd4217877a0f0c1e08bd715ee50345bf40cb91060f2c36f80c30b4a070c0a380c30cca199c0c380ca838b054c0e240bf934a1eec01280bf042e21343e1cb3d05ce2eb210bcb7f05d62cf205fc9a50f76009410b884d004a269410b924715ee17240d68799175a0f64372847b0bde271c5fd8395017e037407680e9104209fc44a87f71842213c48289c90a2e1f0c49c8c26842f2dfc35f89cd175a085c57b898d0b92238c0158c2717f61b8c4b0886f2b9d201e09c8807037927361718b7e93931e6428c8fd92b9d1eb63d6952e938f0e544e2c1890351270606e84ce817f046c059c0bf016626fe12e81a8842f415498d9321042e3ce41fe49af831606a24d2cc2f134a2cf417389b91759269601289af134a30ba4dec8311c9526de410908f2b6d) (q (ReplayFast.packedGroup 6 0x42441d883910686088414486a8876310141d841ed82c607b2206c5fd081a1a3428885e71275103602f85d72ace22dc1e4879b0e960c1c00483e10e9a1b0c394840d0a8e25141da82870ce21cbc3c488af043e194c016931101a201bc7598d5d13d119c61f083c90f360ed414382a90e960e441a18581805a51dc11486f28a8f0f243a685d72ace0f8417d83c101ea087c0ce841502ca151a206c5d70d110fc602d8a9685af1d2416b43418412180c45a888b10ae24dc131874e86670f8416a86850f360f241da8671122e076437985a110be588a194ca75155622a4529431f844e567c28542d785ae090c06d422984521a6413c426d85021e4a12cc5e50c0622cc47e89748457099453141439d3a157c7dc40fda12a488a02fc05f0107016cafa405f860e002404185fb1386017c0419407060e00241f0948901b6090c0f885fb0f3a48ac8e588ab1dea0b444c0834107e21d92041c0830b0257d2041c05f060e00240a1839101062984059ca6b01663bd48ac86d0816709946ca408382860e4402f830700121ccc19180fd010605342ee9423040a36541958eb904ae02ca07ec43f19920c1c00483e1056e0a3414090212976009c1938329063e3ae472d8f03058e20dc41f86fb21560ccc76d840d043e194c15380710ce21f2c77288131d89020e02f83070012050c1c8873307c203f43b2822b04da0f842fc81d522b2020a115c3e11dea0fcc12c82c9064e3ae20a1c05f19920c1c00487330dde1db40a1810b04560c8c113959e8edb0f8414083c503f650cc82694bb28c6236ca9941438bfa050c54f891882870c8c0a1826d84da08120a1c6a107c217e443f814303a903f60eb81d11c8617e4a2e899101a2384c07e89f08ddf017c664830700121eb43b680f102161bba3b6c3070012017c664876d0f5b0f8414083c5204252ec3c980f301ea087c01990728f270f84aa281d08edb3b343b282611b291bbe1f081d703a217e4aa283a5102102ce2f280b28da303c41f0836d05aa19e43e844af895e5492286c50d2a45085607883e121f606640ca82150aeb0c3436642fd8b16259c1d782fd29ca0b6a25ec3af074a079a160c3af074a55b20f3d60112cd05ee8cd878e8287103423985750f25017e18380090bfa017c0fa82f9070e4b7c11581430fc217ec915862505a20f7a0a1c38705f20f2439782c12825017e183800900be1e742fd89b92456472c455834102860e443c487b307e61d920a1c3070012017c91589b90bfa050c11f81e70efa1a841fa801908fe144c27782d11d8e3afc0bd8edc83cf017c0a183070012472c4c0922b04f609e410082d110fe511c39081e70f5a50d20a1c30700121e744dc91cb0bf622ac1a0922b07c21ecc3b28dbf07ea51fc37787a5028649f4467945513210d061f080270fa50b5e3a487390eee1f3202fc05f0bfa0c1c00487e10bb6588c36486c30e8a0f241c882d70efa1a64379817d28ee0bf4368822b12d2247a16bc5fd060e00243f085db2c461b241e4879b07220f843b6827903a20f04037822b0581017e18380090bfa017c53589c30216100454f89910b42440416b87850f121f841e4962326220d043388eb312590b5e3f087452c464c4419f405f860e00242fe84bd0f0a1e243f085db2c46017c1f081d50bf217f43d6823d07e624b202fc5db2c461b2436183c9206a0c1c004805f01ea0f843d689991c8a4fa416b83af133e264485c93110681267ea2a851502f9266684583f32c691eb6a47963e80bf0c1c00483e10bfa075c1e085f913220af4988948f0682144c27792c1217201bc02f44bd860e00241f085fd0fc20f242ed8c5b2c461eb436186c9075e0bf40be84bd0cfe19e416b44bd8bfa0c1c00487e107c2176cb118c5b07921eb436483c105f6087c1d786c305fa05f484a85fd0fc21d14aa189990a2612f46b28a2c933317f43f085db291e588a4c0c391285925d65008a9c92831b8c612426d8aae160caed8a5504da27da12dc2130f5a525412d4225aa82192c1d7956c832f065c112493b81ae215c49b8e0a8c97192caa04547aa32154a1c1ca4b14ca4dbc52e42258706566a0cbc2250a8e065c1c18193050e24ec01642bd90860af416c46ad8d5a260454d46ad841213bc30188b511e22a6c987860114e91aae1e486ab0d591a3627b868c922f0ebc17c891692770804138490b94063e1c50641cd87c244a40e6833c8d3708a434d8278918b2b143008abc90232644ab7839b875e0e6a3e6c243288d1ece16894d728d91dd624282148edb03d407983e104f609e416482010d491d964f482ed14b90af616a904b20921a0c15e440181e20f8414083c51656031ca3184008e4301c424946cd850e46c2311c51d2ac905361f0814d2682087caad82148b17188c30f87748a7357a419f452f8d4209ea27dc369035108ee838823a885313dc214442b932606aa071c5bf0b722b72004c0090a5e038c5cc86f717560e4c2c190151751038e004852f1732038c50d8ba70b7613e427d8bb1072610ac01383dd019208145cd88d915ae1d6c0ed9620885713ec5d885e91436038c5d384f916ba10ac9a38ad688570f1c7ff842b175213fe2c1820489f7038c5d38a1b29aa2b5c38f86cd0eda2eba071d25314362b5c2df81db01c62ec429c8baf07864d245ae83dd0eba2e6c46c875b1f0e588448080a909be) (ReplayFast.packedGroup 6 0x54b446f8992845701a4aa740d180be17f41f080d1269a26e40158a6b030e0e4c115822920ee06ac4c989cd23360fba115c05f01a20e4c5358187030200ac1f080f10356056432540d180be0e4c0688221841248aa106c73905ad079e239847525ce12a436640d180be03440aac1552be1034602f80d102930be40c483852a5a4d4407989930349034602f83e1072603442fe81e7035606a40a4815904ba087c14381d70b5a07b43f094d1064507b619a82b483cf017c1f08393035606a40a48159030e087c32541cd83ae0a1c8ae41778c0622d441488b311fa242c0bb8b1f1f0e2c4a0e4cc051f0e310a068c05f0f360f2406882f903120e14a96925722ea0a1c11789930399034602f85fd07261d140f680d103ce53740b18511040626c40e4820483cf13bc102805f021e07262c181e681a31d1402f820d29ba03440b1c3e1299a4a640e440d18e8a08341e4807b0d86058c06842158d4206a4437948e841b0f243a2807b02c6017c1c983e10e5e0f04104c0f301ea10aa101c6a120c21e442c5842083eb30747c38bf481a3017c0f682050b06161c60594dd03da0e4c1f086a101a21a6c3c881490302149a0f3c5e515fe180c45988b511fa20a45fb8f8703cd07b61c985f903163d142568159034d079e2988c1c82f723045174177a6a62afa0b8c7ef15c905964fa8ab6812b0a1c0758485016a02520b1c61f0c420a52068c2790d36089c0be802d050e518a059c2eb1421017e183800900be02cc06880d8823f1aec4b040d980b60f8414085fd01b203c43358b2b05aa1a14a2581f507c20f14140946329ca1d2c199853c81b3016c0fa83c505021d2c1f080d901e603d408f83270556058ca0a829e82c745240b28991009207542d4898e823f03d4079811f282a1d7a08fc3c5050258549c5811e81b307d406c839104d9036602d81f50e960362068c307001202cc200805f004e0f843a581f501a20a0408f83910f26244c10f411f878a0a041f080d901e603d410f86a5241600f4a7940d985020f840e8879307364962068c5d5082a0594836855313225462059c0b3060e0024068805f1fe60fc42f280f107c2047c8df84ef01b20e1c1c89545074a0aa41048603116a20a41c1815185d629ca06cc05f0e9605c41a180b301a23fcc02d8307001203c408f91bf032e517406c83e1122e058c10483f10bca17f42778603116a222c478832904c64a7c1fc855102a2262418f819c82e302cc183800907c2017c3a580d11fe603c408f91bf00b6245c0b182090bf60fc42f285fd09de1c8430188b5111623c419482630e9e4a7c04b83f90aa249ccb29815102e218941ef88e7059602520b8c0f107c255144c484bd0f91058e3cd83c90d560ed208fc0b3060e0024068805f1fe60fc42f280f10e960f8435695670bae217c42d86d521221974560836d292a0e4490d955f26d502ce0688307001226e405940ef92aa25944ac894c816703bc1c883070012017c068816301e20f8415e817101661b4433f91590d4607642d486ea81670c1c004805f01a203bc1c383e102c603c415e81710bfa047c3f0874b02f60e4405984df02ee12bc2748a6282ef175418d832b02ee498c43b855281670c1c004805f01a203bc1f0816301e20af40b885fd023e1f841c881e701663ee46f48fd5089e08aa059c4a9091602cc53141e7860e002406880f1023505ee2ea841502ca2644aaf855282e31024010411f81de0e441c383070012017c0688163021603c43a583e1079222dcab382a90e9a1b0c4a2877f0f120af41e088af0c961cfc0bb817d0462523c08f84b109561bf453184ef0b4d047ea47811f09be2a5c2c38a510b7e0962077c3070012017c0688163021603c43a583e10bfa07b4106821502f646fc48b945d02e203bc06d9407291226cc12140ef87c21d2c07881ed01de251401640ef81de51dc10182430f8a564a0b8c307001255141d29495097a2144112833d2a5e498c03781391b7e05c446285e72c1e06e441488b50c06137cb29950e82f70f843a580f103da085410681630fc205ec0f383af05f60e6c16a81d9044e16ac016830d0129079e1f0874b01e207b410a816303ce0544a15833f067a0e9416a82db21b608820f3c0f1046e03bc0f3423787c244a419e833b06420a1c2c0421581e20be44eb92df03cf15d4016417b82f62b041d783a503cd08361f0874b01e207b43cd83c9116e559c154874d128a0f0412d83b5050e00b4a3b8229212107b62ea841502ca083416081ed0aa6147c59441638c460852068c16301a2016c34681790bca0d047f9805e81a3017c7f980d08443466c3c641e792ce079c2c5948481a3058c02f874b060e00241f085fd04420e1c1c88913115e194c10f823728ba075c3c980d10b5216ac14486eb0da64c32110c16300be1d2c183800907c217f4110830905f2275c96f8653043e0d1c01687e1050e0ec416a8eb10f1d0c262fe805f044217540b1874b060e002418483a5080a0ec43f08913068d10163c9821f0a42054429c4309860e002402f85fd044208dc0b1830907621f844a2834687630c8c350891c86131d2c1f088510ca6087c1a3839b05fa1f844b381e7290908de3a583e10bf20c244898001043e1dd485942218e9622ba0f6c41502ca550cab141638792017c15495670e960c1c004840d046e058c0f6885b2c32))) (q (ReplayFast.packedGroup 6 0x79c2c38b7683cf161c5778c13035a18e20e4c0d1025e06862c38ba4826f1d0c44b84090a0a11bc3648402825f270c53580950b52061c0c0863e81a3034409b8925025e11240e481a1184630541448a30839315bc0218528826f079c09b81a10391079e09b81a1025e28541718a2083932ea41708b7a826f06840688043025e238c102807b038a079c0e48247026e0a4414e82c11f0e240447895b6858351045b84289a8820a2214ec04318290726148812f0342034403d81c511c608145c780431876028423d84f12baa04dc0e4890111161252148c12f03420344021807b038a238c1028a15147e291445c88ef11fa04dc4314247944a2d9c5f1944117d5079e5238c431722510461e41c58086079a0d0c12f0e3e04bc47184fe826f06241c681c502a60682021d5c5008606043ed825c80870f8432981d5028e010c2d4813683cf0f843cd931b26ca415412383cf01aa0a1c42241c5a02606243f4412f825e2dec068812f05c6042c5d4412f81a2160c0e2812f14150716085812f1755042e4e18a6b01e216842d5818703020c3c1ff81c5005903460f3810b01a24d245bd40d18216034451841e795e6042e068810b0b72079c4c1807b14464d245b1423190520fa20f3c1e701a20af2117c7ed10f62b7a110c3892659079e47180d109fd043e57d8f8715c5034608780d113720b2a087c0d10216043c4dc8009029b560c41488b50b72400a087c22101a305349ac8231045e03440878c1f0b7e0b0c0f38c14821f08bc068810e829b08c411780d10299043e0878bbe829b06b40048c25029a2ea2118c0d115e508be068810b00f6238c078802b0bce2bcc2df898d045e048408d84df012e180c832881c845f2f2c5f68be717c60f5c3ca422589c65882068c5b901a20a4411281e701a30344112c22f14d606040c380f10b7224e4148410b821608c417c810b044a08c61188925053908c6118810b05820bd417cc1db14610bd617689fe857b580c4fe429d89fe042e08589b9057a0b2a13ec27d07aa0a72165cb7b05c62ea215ec10b137224942c18b7d05c62eaa110c9250441042e0858231057a309460a8c1f269e238c06e886b17510af615e823102162bfc6128c15058706b403d8bd316f602941618ba910d618e406e935117ed0b0e1dd8a6b005605cc5fb82f31f0e454448083791052131a15ecaf30463042c57f82310523160c14887990bd20b0c15e935126b2037460b886b17550af603d82bd035a0b2c17a8b7d0a362d7217ac8d90bd206b479f8827106223f43df8c490eae17a43cc8971280a145c8c642cb97ea2de44e38ba6858701ec15e81ad11c6305c5be80a51e7e11ec413882d10ce223429688b0857b00244718bd48523160c61588e30517065c5d8423181a208be47182218b062bd2085c10b0442076c518810b0442076c11789250b0628ca117c22103b6042c51881db035a01ec2c18a3326b2238c51482db1422288c4e38a1a844f4d641024225840227fa110c10b044227fc1768ace8443042c2c1820511c60342101c301265a0dcc1b882c3045e0e8c588817d0e82536a087c2e31721042e4c6810b021e080c4928a12840726340f3810a829b053461c410f9752043c4928e02821f043c9ac816283db0bd414541e7821e4d6450981639c062ea2087c5e7001206b40878163269a0f4c0cb86ed0f822404414814d1c96025c17181150b122dda0cbc2e31705058e509810e829b2dec3a98bf6821f0eec0d68bb117362d745d4879911b20bcc97e89011052205c1488e4a82172634068cac905c62b5a03dc10f0b7e16e42dd807b01a2294c7f98aa681a301ec0688ff3021e16fc52740d180f603440878163021605320b1c5b90b7e2952087c10f00f603440a6805b040a577c7f98150829b577c7f983070012053410281518b062a52087c07b060e0024078810f032e0544530410f860e01ec00489c30b4216a408784ef1372016c54b8a9314e625d423d86bf1202160c4458a9509220fe491d410f860e01ec00489c30b4216a454f95f5247603ac2048a9081d7161c54b407b860e01ec0048a6b01e2061c0c089390bfa01ec183800901d60e4c5358187138616b401580f113720f849a687e10356264c14381ed0f1e466c9ae40eb932a03c4090874507920e4c5358181030e00ac07883e10a1608941c981a90356567c350822704f6264c19b80eb10de079a03dc07b203a16841c9830700120f8410481d680f70e4c1838009021e088403d410f8e96043ca6e81628403076c579414982b206aa03dc0d1060e00241f0934d029201ec10282cb057a160c583407b860e00241c9874500f6539c087820102c501ee18380d100120f849a68205040601ec10ac5872bc901ee1e4874500f608c41f0934d0726085417c4203860e034400482310e8a0f241f0934d040a0e4c2fe85110b0e579410182f984120f8417e8793097a1e42101c39329ba080a175ce4522b211ca16dca3903b62bea16bc3d70dc63122165c7a302f20b2c3d181790bca1c1447788fd0b06218c4388b091f0e2b9a165c58305832b3c0ed8a14857b076c2c18a4481a30c1c0688008856b06b44f2429f87ae133a14ac70518610a265bd858316f908c61c983c90f3608c4240426d919e1e4212dd34915c5096690288790cfe11d2081c4df020611dc2808a06846f25ac45a423185f2) (q (ReplayFast.packedGroup 6 0x14742bc8423020617a49a780dd269a238c1e987bf120a1fdc26d86ed03ca287a081c02b0306011c10280d10d2a1adc08185e702e22b4a081c02b0306011c10280d10d6e05dc0de9349020506f60158047040a062c06885f9128e056c0a584ad0e3d060e0688047005608140bdc5d50bf2062c28e8579236624fc3d0848310e905de0158a3882e316fc03d8a19171a2dac0ed80a588a6180a023c02b01a217f402380a525da1b5c3f081710a2214047ed817716f21aec5c041778a023f6c35f85011fb61af460d4171814a03442fe92ed0fc2011c01580d125da1a4436b85fd145e13dc3fd410395a62c14a208b0c814b011c01584ef0bfa144406b85e5020602940ed93470cd2382a052c1030b7e011c01584ef0bca029430188b5105205ea052c4ef0bfa144406b82db145e284405286bf02e1040e023802b09de17f428880d713fa040c5788ac90d7e02840b8c6e31c5222b4715410381ae0b6c569883d1609011e068866102e2011c2f2802b020628a44388b6c82e3011c5718103831200ac068838d059e04dc38f40ffab324fb483c404780561c7c06883e1008e074407a80f3039e068a023c07b01a205c43a183d10bfa3c2402385bf068a179401580ff082a0b3c1ca93710f0e12bc08195e302ed05c6015871f01a204bc1a2802b0bfa0f840b88187030209740c1821f050e1f84aa094d1072a0c8c4d395e48307034409783e1008e16fc2f2802b0302097410f86cd03ae025c2d484ef086a596409c84b121e60edc0de8827105223f445a8f8705b6180a023c02b008e0af209bc65302960692023c0d1068a01ec2fe81370e863c241e8804702e203fe1f0818104ba087c96981cc808f01ec068874307a21d1c39b83e10baa00ac2fe8013002a00440ad84150c7e4b4c76485a90b5e44a41da81d70da60b2425994cf0a26011c5ee88cf01fe578c462413781a204bc09b81718ca6052c0d1413781a204bc1f08181043e075c2d496590812161c577412f82b610542a8410ba45603a44dc866f021500ae015922b01d226e4068866f00f6042e8e5818107ca17eca8f94a924561e7413f80b507a207b4a8140b58fb2036ca2786a72b4500ae015810b025e02d406881c90cde065c6018b730ef62ba2015c137025e00ac00483bd0bca042c05a819702e2060c3bd958b16b5060e5cf82e316dd05c65ba82e3174504de097802b021602d406887a30cde065c576817111de23f443d402b826e00ac085812f0f4602d42388b6d0e162fd209bc02b0216060c068410b81a2072405a812f021604dc004866f03ce07cc2f483bd048e2e24ac58b60848f0f5c2f481ad00120ef41798247117223bc47e89710f81091e4f28bb883e706b45c98c3f04fa2f0a0f3cad111f22b7a09bc10b025e16f43d180b501a207243378af5026e0a245be410b825e042c00481e71f0e240447883d705e656dc09787970012034433780b511e207cc0d68b792b522e9a0f9d5b70e0a2b32085c10b03cf04bc2de87a3016a034409bc66f15f62e0c14a8d49026d07269a780ed01d2073c318412f832e04bc5b680b5025e07242df80d1032e079c1718b9a83cf0efc0cb89c30b5216845fe8bf50e861afc05288070a9d07260688197030719bc571412f81a204bc0c18b8103ce2df20c1c12f030617a40e482f301a20ee412381ad051227945d5934d0a3a16340f98bae851302d454f8c1705ae029435f87b8848f04bc068866f15f2079c57a41f38742139a0e4c07b00122a7c5ea4183825e03440c18b9303ce2e5a0c1c2e300f604bc0c181c883cf17e49a6818b0a3a15e48c6858d0f36175c1d081f30b6907260048a9f17dd04be05a80d10cde04bc0f38f87120224143fb81c915922de437684e3042f179450441e797060726068866f05c604be097810b16ba04bc0858ad7025e3e1c0858901111602d40e48ba68217042c1798f87120621643ad83d701a217941f08a6b01e205cc0c383592bf60de410c827f050e0b52085cf871202222c05a807b0012042c5b18ae117a2072605292f6825f060c0974197871a27120c1cbb1016a03445c1810b13862bec2df83b90b4216a409b8c1d18622244052897a826f307405286bf12c104be03d8bda816b01ec0688183016a072409b812f05c62dca097c1370ade03440978009016a0724123413781a2072405a807b030604dc0978bb1032e2e820e4c1e70a0a0a220cbcc4516c102d605a807b01a2060c0cb82e316d9065e068856f00f604bc0c1813700120ef40cb82170b7a3e1c48088f1202e1ea439286b3112e0722117c37b0545085e2ab85bd045e240447887a90f4e1acc39288970e0a161c56540b581a215bc03d812f030604dc00483bd032e085c3d186f905223e1c2c38b9d09de1b8c204850508ee02d43c48fdc852316f448088f1202e1ea439286b3112e1af42c38b5e842f155c2de822f120223c43d487a70d661c9444b858715b1065e0cb80d1025e2ec20c1c5d520264d443238189042e16ac074818305fe220c01681cf2a5107ce34381f285134d349a783a90a6904de0688137051204bc004856f032e42ec4808af9035a2e043a98bfc816b141425b82cf035202d412e4289825e2eba09bc0d1025e00242b781370392079c5d58bf9048f179c1798c2b16fa2bd41dc82b483cf14742d241c981a204bc004856f0392079c2c38bf283cf) (ReplayFast.packedGroup 6 0x56d45d44003805626a400f80030056091c91591cb124a0f94a5483070c8203a4076818104ba06c4091816300a2045414441638bce472c12e8721245603742fe850b0122058c0da8583182e068461441b5984630540d0c4c5211e2082068c583175102460e7827f082224bc3c38550803f00ac04880c70df2000c0d985fd048e0c1c08a800101a2179c00f87e105220684b17802b00060f6437687c11c723bfc48081b511e239f49db86b3055e012c01580030366091c183800101a20b9cb1b93f7023603a412e41a183422eaa00fc0c7003e1594367903505060abc3c289d12b5e09749fb4091852a02420aec2cd29e1024637c802b048e07940cb82c904aa4d340c5934f039218c44d783a907424fdc06e80ed02720de411a822f0a2a057404882bd17fe133c5fa415d856a0574499820a84ab065c001802b048e0eec37c81ad0bfa0a1c3f0825504fa30745fa8c170dca3eb43ad82bb05723fec72893fb1ef109f600182550592179c0158247077606b413e8c3117fe1b9c3cb84c505e623bc47d886d11260aec5a1427d8006095416482c3120223c426280030056091c1dd81ad01222ff413e82bb1f5909561648bb1175e2e9c12a82c2850f00ac123800303661e8c14e828702c60b2c0518c2a8597290448089050fee20a437684ef000621ac10b80dd183e314408d429d80560f343d181970592179c2778247000616fc0d990f30bae1d0c359828705960b3c6158bff0dce11ec17982f51112224c42a8b4309a60afc2ae829c85eb4a7c3a783f9012e152c2a8811b0a42056c33242cf94822404445886b0e9e037404b811a85972ec45d582cb0dc60b3648089050fee085a165cbb105ae2e6a0f2c197000200ac1648003036603440f242c991b22ec41ea8bfe83cb1764164962f0bce079416142c99812161c60b41e5920a1fdc48081e5174a3034376821683cb11ec48287f71202222c0f2858701ba25c408d84d3012e110445840d18b4a4d349a785f9039218c42d185af0a4a0e841d580ed01a206c4ae642c38bce31243df897121761d6c5cd42a19862178460e427d84fa30a41f5809084b7194460e41e583ca2544192422f984a2ea44358c14812330c45d7886b1835000e01580cb000600ac12389a9060e2b5c0488afb2456472c49283e52952037407680e9030209742f38af503621c8c578858300a22bca048c02b13522b5c001809114822bc4483825b111e2524801421b8d1e1c4a0eec2f3045d000e0158247019626a400180f909de2bc456b81dd0bce20d43ff821b24560374410889511e256dc3208af8843700ac06589a915ae1b9c2f3847b0b76091c07c86f915f61e6485d886b120a241c06e87f726a24d3c2698ae315ea157c2ac84250aba0bcc43295fb0436020462f40ff8f3a17dc28e8b49030a063c0814003891200ac80280c7048e000c183922b239624941f294a901d20974276805182b610540978051030603fc15042c1875e256a15ec5c3257505fe065817e810b006c04242b58efe0e02154c68d00490a8e277802482bb1d8c3f94135826a057205dc0bb139d0a561838008815f129423640ad8bde19ca042c02307fd00fe01f8084800700ac4d480c7050e1e8c07c828d0bfa1f8437c81dd15ae20cc373880d1c7202bc00180ac850f00ac14381ad04fa306c12383bb052a190460e4295805626a45d385e927ca240c42c890907b21e64123819717ea0bcc4368295182e1d6c15d82b911fe0a762af835a852b062c9fb82e7166d09f613e8291124a48ac8e580e901da1c8412e8d6f109a04bc20a827f18221e140034291805626a42fe8c310fc21be48768505182216242c38c23039230a213ec02b0c8200ac36780c70aca40d42fe8f090f0a09f44d78289ac521624b0f428795e22be412dc02b0d9e031c1e68565206a43cc3c2825b04fb06ac08e81a902561cf212dcaf30b122bba123c9a90011090e26f8603116a20a44788242846f0d7c11b424386ae25aa11cc4f9268507ce18284cc83cf13ec0d541bf8012560c5d441718ece2432052c4f90149055e801851d046d050e29f93d306310346412816e805700ac38f804701a2050c0ab82df265e012411c414381a2011c0df8171005613bc2fe851103ce034403d814307a2011c10281f301ea03cc0e783e50f3a06ac9aa95030822103c166802d2b7e090a11cc551039b073411c944683e705c401586d701ae359434885872bca3ba20a1c0d10056011c0b885fd0a2213bc0a141e7a456011a0a1c3e5037e1d0c15487d9040a0e8c06d94072b46199c12184dd0cb626cc0a1819f0aa105c6068802b008e17ec1f281e7037e05c20f3d32f008652aa0e6c23912a5060ea67907882e30734023818300f605c41e8802b23960f943ce8367294d0736023818309ba05c40e641d78baa153c2a88521082a12b20e6c07b07a200ac02383e50bf61e7406885fd239617540c3818106ce040c89483b50b5e0a1c0e7825d082a15443bc9551283e12ca0c1c02b03061c7a0dec1892af5060e023944701a208e40bbc12f05bd05c602382f701a1040e2ea85b5090a18fa023c0d1008e00ac10285f9031646cc35b8183020606f40b881cd09e22c0c3ab877102ed07360b880d1008e00ac10286b703b6238c15e4177ac420f5c12d8b6c82e3060c015848d03060344023802b040a17e40c591b30eae))))) (q (q (q (ReplayFast.packedGroup 6 0x2becafb8c1d0b7e08e440e414d801e28e206cc00f15390266007809903822a7204cc099001e40140238a9c8133003c43e804100b608142f286950c0622cc449800f008230744118a38801f003c3ce809901b201ec2fd83e50012472c91588ab137252ec811821f004e06741c9820d296d036600780d91372002206cc00f01b205340158a82829b003c00483e50bf6009c1e582f1040a0ce42c18a8681b32b840ed8a228133026406c807b00be0e4c106825481b302642fd89c3001e03645ec8099144614040a685e7189a180445a8b63105223c43ae816315c210f49fe901729161acc04b81390e4a003c2fe85832b0e2f4a0b1c00f01b22f6404c8a23029a18048028b62829b003c5e88a8321e200ac1788ae081b302640078a830a6600aa04cc00f0011005e2de82511535003e00b879d0bf60264915800f2bbe01044e18021152e1da408c84b526b2421c0a680d9151505368598483278647fa06cc2f3149e2a6c183894f152a05ac4df872b253639fc1a68e64801f005c04c8003060e00ac00780d9124a08142fd83e52a3e48ac0a681db0b0628c4277816301e60b7c0e681cf025e154451783f90d761cc20b1c003013205340ed892523961c841028017060e00ac00780d90b0628c42f28181245603742fd83e52a3e1e742fe94612956286c04985872bca26dc517930d02061b1c28f88cf291d053600b80990006249410285fb07ca547c91589fd0b06080409f80f305be07340e785510822085209fc9fd02770ba456b40d995f2076c51b40998132005c52785bf077604fc4f8813b239648ac280817101e6053454d85e7189a2a5444e82a3051222d40e686b3004e20a4b21881d0272025cab189a501b104fe00b8099149e17ec0208021152e1da408c84b5153656d454a8b49117e14740cc82b08277250c04cc0030056005c183800f02c60a9c00f81630056000c3ae85e50eb2070c04c81cd02ed0266153800300561d740b18583002e0c1c007803912921794013827d132e13c4626889d116622d435c86b5112620a4478958d2c8620743d3813f0276026439384272456037407a84db09261b7437f950307ea3dfa0e1c02b0fce0a9c001875d02c6160c00b8307001e25242f285fd09de144460a8bf50c06073417988b5105223c4ac696430c6a04e40468bdd03dd007e01c8949003e000c015875d0bca17f415c85d509de070a15cc00300561d742f28759050e0ba45d3401f800600ac3ae827d05d2007a153c00300561d740b18583002e0c1c0078039129217942fe84ef15e61d6444e860315e21acc45a82b511e21e9c392812f0c9d058e00b83070056000c00789490bf62be451b899d02c622d4414964312fe04e460d82e9175e07340eb812f030e060410f82a6801f0f943ec95a1079a14cca038761001d0ad605d808b2b01070e801889d116a1acc414896b103a16bc3db41718bfa13bc0b841c1a10200aa00bc3070386000c02080c50bba0ad42fb8769002e11244e191cb245604648028923032a130c85f873d097611fc8ff40178ed217dc3ce851d216615dc24184850dd2005c0e08683289224f215ac1c30082000c2fe864512310a8e3008a728387070c013802b0539070e2fd83e5038657d419c83cb053b27c4148c2ed14e5029e0538a7283870f942fd83070f3a00ac17881c285132a4c3ac8a9a850f28dc3ac8a2e85074014015427d8b0628c20c1cad7174a16fcb21881d081204e404b818284c72b5c1dd914680b7016c013802a84a3575cafe82511291003e2fd800e84ab52dc16f4247872652dc1a3423580be27ba116c5e50bd22ada115d6532619086617482ed05de2c3a0f7c3bb060e07bc415965d062a590a105c437098201b40e841e984ba074a0dfc1bf15ad079621b806d023506d653f8a832aa629ca042c59d09a50086001802100122a0c020840100f500860208003019e17ec01090050c8a270c2c180848043033c4dc80210b0606860018a9481b317541f285fb0f3a58943b74021819e472c02083070aae000c01089ad14fe0b8c2c38a731522031c4ee4021819e155c8e58721245603a4020800304be10542c380211521033e06c87a30b0606d44e18a6b0b56010400185fd0fc213bc54a80cf0342412482585711f721094548840906a651420dac0d90df21e8c0d0c0030bfa2a743f080cf21d9064e0018a4e82bb000c54d40d98082000c06c931f15350366183804100062a6c2ed85572bea161c3a18a91074e1024a1580c12162152a067c003008214142c38a90816b14149f04083a63e01060208082810b2a041718a768107000c0414041816a000c4dc8041010a56ec0f48a9b14e61c1447788fd0369021600180851506036403d40858006270c02082a3152616842d48a6b01e20c1c3fc89bb0a9a1d1c39b83f9010a098c5278731153502161838a6b02e6270c2f180f107c226e4001828116560b5459486dd043201bc0d081930e5a06c4ac84041938616ac2d085a914d603c41f089b90006016c067807b02ba07a404283cf263601040e091290456412436a90f282bb000c3fc937c816b0024001815d245603742f38a7f152602d44db8a9a82bb057400195bb0c390576001805b152e000c53f8a9d05462a4c52786ed02b906d64ba83f083432a741f88a8b0eb60bcc71740cf850208b40674163984605345ec401f8012) (q (ReplayFast.packedGroup 6 0x2360c185bf001601ec02f8003008e17940078c311472316c2808c1d0c0622d441481b702721d143f882ef1681002e04680030016005c0108a9f151102360058a83011a028c05a80a7072e011c2f285bd014a002c280860317a222d441488f12916405c09c87252856161c5e740b580162a0c051800b011a029c5ec80470bca16fc05285010c0622cc45a889311fa011c2f2802b0b7e002c0f78501073a2f42052c00b011a17a405280a2814f002c51140a597a6002c2c180470eba08d44388a708147002c02d8ae0811b002c0078bda8017029c00585bf0146010404685d513b6055c00180eb00060084550408d814e002cada81a10145002e05380a3001616fc0018017001e2aec2f4808d1546161c27e8ab50c0622cc47e92fd1396033a046c0410b7e000c07185d50a56003c55d843f0a0a102405a8021156a1644aac954b014a2284277884104d241a4371808d1ffa1a9c9f58fa081c7000c02d966702ed029e12a80a2814b10bcb2240a38016028c05280a701c62a6c072813702f205442ea87010f8d054609b875d2b6a4d2453b41378b0e17a40a88a910baa16fc0dc40e581c6002c05180a5014e2a6cada85e9026e1d740bc95b513ee27ac45f80e513e504de2df855713f206fc4fb40e38146038a053c0a50146002c2f48288814b028c005800f014a029c11c813702e216fc00785e50b0e27d44f68aa50baa137c20482370c0504de10a80a3801604dc05181630056009c0d381c1001e17f43f083bb0b7e011c2c385e5002e070c2ea81e30a02180c45988b511fa23c44b58f870f4e16a41af854317e6062439281d6838716fc02385e5049214041c68603116622d447e958d03123a442b09040838316fc02385e5002e35bc2808603116623f47c3813517f9069e0238587038607040f18a2c82c7002c09b80a3034e058c00785fd0fc211542df80470bca003c2fe85010c0622cc45a88fd2b1a07d41c694ec834f002c02385e5050d058e51b84551835028e0d38163026e011c2c3800f0146304c0f1c5d50b7e011c2f281b8837f17540dcc4090486101a0d3c00b04a104de0058183026e08b400785fd0fc20ef42de80470bca016c00785010c0622cc45a88fd11e2043c3d3838d0e4a3ab4820413780b62be209ac38d026d029602d80a4813326ec49f400b826a000c00580990bd2016c52785bf077600840d381b9037e251a0dcc003152d069e2df800300b6253c0dc882711fa4bf45454135801602642f481e30b7e04d4118875d034d08c6545822713e104d604c800b03c60eec2df85e9002e00ac12485d70e86022409a82308493011c2c18bf70382089e1eb875b11b9078e02d89fd149e016c007802b008e160c0878af3120e56e4447824915e1002e0058003002e0084131400b8016078c04c85e9034e02642f481e30016089c0f78a9308aa27c2113c5fd1232009c0d3c9f110e229ca005c1e3013200ac1c680470b0e0f34005838d008e160c2df85e91462140430188b51052590c0c481a683c7016c0c9822700b6293c2c3858300b600ac0b2c38d02c9002e2eb84390e8643cc1fb86c503c649243c8800b107505961e68af304da2bba04cc0990006036204cc00f0132011c54e4099801e2a742c185e50132060c1dd85bf002e00ac044813502ca175c3a182318a9e06fe09c8231037105960078c248133003c04c804726b22ada04cc283001e155c2f282a313f605940df809885470a0c2df838d031213bc30188b51052590c0d3c139034d0a0e02d800f14b6016c007802b008e0f342c1858716122bf41c6826d8e8643cc36586c503c6492413640cf8006003c0678a9f151909ae0018a5a84c7272c54b42558006038a128c00f186108e60078aba826f06243fe8136845b016c4fe4215801e27ea0dfc05b03de02920b1c05b008e17940b14183801e016c57d40e380b6293a053c05b001e296a02dc18301c606fc2f4821500b6029c54d405ba00a016a10ac0170306038c02d85ff0521016e071818301f20aa40c180f900b608140df85e901c6220454941bf81c603620c1c1bf0306000c00b8a9f152d06fe010818393e2038e00b801f85e200aa00bc01f002e29fc023c02b00061d7200bc04701c6008400f80171435038e00f80e3050629fa071c047004213bc2fe8511001e2212023c01f001e2ec200bc0e3037e007c02381ef001217a456b8baf002e1404301843d116a1acc41485870305011e007804714fd06fe00f84a30429038e00f80e30bd2140430188b5105206fa10ac0f90bd2007c00484290c0622d4414826282ef2964ac18aae803f007c38d8009003e05dc1ec8307042a27c452786ed217601042df8f1f120215cc26f88291522590c40e81390afe253a10ac3d900060704b2489fd0dda15cc78f8a2d09be123420381c283df003c2fe86768387000c0158a372b720706001802b033b09f43ae4177803e1c6c0bb800313ce01020ccca97217609ac4808637152905de0bb800f0df2007c2fe851109de1dca0bbc28313e105c63ae8099a69229f200fc0d902e20264007800915f61e8c00f4163801e01040b18a3882e3003c0b88a9d014600ac00795b91861028e001802b0eba003c0514171801202640bb80a582e2003c020805b14b62ab44fd822d014905de020800900561d742f28163029905c600785bf0b762c120b1c00f0082) (ReplayFast.packedGroup 6 0x472c4dc922b030252a447983e50f3a02fc08583d103da0fd4a8181ab04f236fc09c830316660af45aa40a9884a3f2a052c36117ba4fdc095815b0362231a051c01f040a17c42ee860d269e062c9a688e32ad60e8405184c88057007c102934f00564d32010c01f040a00842f885d30c1a02349a7818b269a238cab583a1099251a4051c0b900da4bac9934021803e0814492802100cf000c2cb4021811a007c102934f00064c6c0a39055003e081403380b904664c9c3bf8020808712a492d4021831e01b42be401f82aa00842e9941b003e010c01080a50f12174c00f80a312ba007c2ab85f507c22c5c0ea80a70b6603f40cf84730092434a053c5f50e31029600f80210356054c0a3821f162d028e0108349003d026660885851845017e00182328043000c0468a350042007c02180032aaa2dfa010c00300421eec02f859714910236178801e8043008400f405f803e0bc40e24021800630b41278c2e803f007c9918020803f000c5d6801f0726032402f800e80f7546c3d3405f8006548200fc003003e017c03d8bf1144e2f341ea808d00062da41708a26811b000c8028be501c2133a03dc003144e0a14abb405f8006007c80985a1203a2f5a020cb9b1f0e2ec200fc01f0e3d00ce8e981d500570e84a3440278ba617d48698809038d007e0138307003d009e0018bad00060ba451a40218e3e007e8bb85d3283617d41e581af2106420436f80b7003e00740c381e9110e01b40d483950f12053a00fd0050a1d003e0018a3480171af435d8b788013000c1198a3480070024005800300f50026001801f036600240058021152e4d6454582f314fe009c2f48295008200cc1e181ad001e29044f2890114e623c480b92d90e4a2a5437c851d0baa24c404c4027801e000c54e400b8006002c02f801e8007002c046801f03b6000c0158027146600cc0d9800f0bfa0b6c05180a52bf20b5c2c18901146223c49db90170d661c9415a812f04ba011a052c00b003e076c001808d0056009c519813504f9028e005801f03b6003c0d982db0dc613bc2fe80330f461f846208a2e811b002c00f81db000600ac0138a330066160c2f283c30b7e06cc00785fd05b6286c5188a412b16161c4808a2f2bca20a44788409276e405c359872504562614a154033803e00cc046807b003e00cc0468021052a01040d981ad001e2a6c53f8a9d152e0f643768a410f3213bc37c935912022a2c0da81ef129e05acb1f85051ce10236005805f8366577a019c00b003e076c0018a370006002c00f81db0366003c16d802b004e28cc27786e3032e57e416b85831202241451887f7042e07bc517401f803e00cc527401f80be00cc00f807b953e008454b401f806627c400f90050521007e01984ef0bfa003c00f87a30fc22a7454985110d762e54876405f80f6017c02080090066007c010819914fd01ee02f8041200a003c145405f8066036400f8009077a017c802871e80bf17a4019801f1526562c53f404787c207440ea80f301ea16a42d089268067000c00f87a30056009c0bc85bd0016003c2fe87e100662bec4fe804700be01ec82085831202161c10088f12bca27842048ae100721ea43d386b30e4a0ad42a8812f02961a0203dc01f0066000c3d1802b004e05e44fe800f15f6002c02387570eb62b8c0c4822105de578a02fc00f15f61b8c4fe85010bfa007c3d187e118822bc2023c003003e04fc019c02b05e200ac80280332102000c3d1802702f2017c07080d0806700ac84080030f46009c13e8178803f011c00f8af9153603e40158027210235ba00fc04701f2002c00f95df005601ec56b83e1011200cc57885db18b6159481a87770e6a1e140de81a503a2080c7274033808e03e400595df0056009c10280330b06161c0b28ae301070f5c08284ce80f70ba4023401f81f24d9400f807b040a21fc434407b803e0a442ab83cf26ca4c6c82a879b05d229fc1f082810112427c149821f0ca64d2c1cd401f801603e40159081200a009c102801f020a017e0078583045d016e1d081d4808f011c0c989fc808f011c0ae8a36808f020c4f88083005642040ce4033801600cc07c800f05b600cc07c800f153a00ac840802709fe3092019c00f18620534007808304d5005e14083c5118600cc155400b811a002c02f8047001e17f405187a30b7a1f8402d80a5044e023402d80a30bfa003c005807b00be005c3d187e1014a0e5c2de828100060f841ee80470bca0f145fa8501087a180c35988b3116a1ebc47e882911e24ff480b80970e4a0acc01e83272976087c05d825d095a16842d592c520822cbca1340a5801601ec02f8003004e0f7402383c5001e28a47c380a9076628c202dc0a30b7a0234005807b00be000c1ee804700b62b8c11389fc81470234005807b00be0f7402380a30b7e0294053822717f9029e05280a30b7e0234005807b00be0f7402385e5001e316c2808603116622d447e8893073a07d2052c0a30b7e0234005807b00be000c1ee8047146e28a462d83d70eb6089451740a3811a002c03d805f00060f74023805b15f22b8c4fe8c5b07ae1d6c28086f115e1023604685bd0f46002c03d805f002e0a0400183e1008e17941e2805b001e17f457d8a390542140421e86030d6622d43d7882927fa025c159803d2976087c05d825d095a16ac2c1930d1849))) (q (ReplayFast.packedGroup 6 0xc14082d51652422c012828d038a03e424480c720c6436c0768e4d1f8238c46f88061010e00c40a980aa800702fc3f08159000e07140728095017e053c824905301e229ac54f800304be030408d4003a33605c435e80030019056605f87e1000e07145958ac106da03941d2908b27f22cac05f87e103623f2c07a8159139610940aa4159829e1f840b886bd02b21c447ee93b71fe223dc25388d51f62110c38941b18dc603820c1c1830269002e285800a83070b8c0754159829e03d4070815b07861af427583d706261c4a0a9d237101503b63868fc90e1a113c6fc400b89d63f72003c00b000e26e4076810fa45603a4327892502b2054c02840ed97ba064a003c1c5001602fc00388e303164d3c2d287e103321be407680e90a4a00b46fe849708b23ec2003c1c5001602fc3f0800700a2032c2b780e583061b5c28584eb1fb5001e00580bf0fc207141c980e5035640540d4812b02b2061c260825d0cca0c3400391b111da1282072c00b017e1f841c981c50a16255c26081a8814b168c8a5400b8016598c00581c5245603a48e58ea504ba44b4479847f07ca17d40df87dd0faa501ca278621083203bc90c897700962f72005c0e5038a002c0c593f703b5002e60080a506c2039475281c50dce1be421b8b4b01321b5c0058fc3089a37ca052cc0106c20714052810f239611fc0c081b10fba070c003410f838a072407286e724d644b475281d111a2234c47e88f104b62d2c04c810f2b6e131437b8ae083a307140e480e50dce13ac38981d10d762d2c04c41d1838a072427580a51d4a096c48088f11696026407286e70e260b9c35986bb03a2268c172410f84b613d435d871311a623c4262810f15e9029607281c5176602940edc2e703a107160a580e503ba48ac06e8a91124a2d2c60685eb038a49acb318c091042225447881da838b052c0e280e483bb052c5a58c0101ca304c85d890111e20b8c0ed926b16ed076e6088c09098a2bba0ebc3610bea174c1fe81530cca243a0e4c1c90d1e0d848968ea5072a2f744d78c01086e03bc85682772482456c3c841c983921a4c0e8d12d01ca3a9437382c916822cb46008b370b62133c1f58b3a839303941738b34838b0b8c5bb41c39e9624d20dfc7dd1cf1039607281bd98020092072c0e51d4a2ec460081bd1d4a2e9a0ded12d1d4a2e6c0728ea50df21b8c27283d7037a3a940df8bab038327049a741bf88f617bc2e085b113922e942848d2c837b03948968ea5180206f42e681c90dc22e6c5d38bb10dc62e942d88baa837b3a945d440e581ca3a942a48ba481cb03944928ea50bea1f7442e8e79177216145db40e596963a9407281bd17662ef20dec0e50d7624948e587211d4a17d43ee8e7901b6513c5dd86a70ed50396244843f1696472c49287211d4a14ac1fd81bd0d761f7406d944f0c421a9c20c80e51f2506f62c28bc08373172c7c3807b12021c94414898b067d06de30f9548836b2cfc5938b392b6a2afa0d7d0050049042e177810a834f4fdc5ee830b10e5069612682dd0e121c447f141a19e16092c6ce419da33a10ec88241658a760b1c85481648007000c360419980062f120c9c0030f8502fe00180be804b000c012418f80060c0a0c1c00313bd04f6001813c82ef000c8374171800629e20b2c0030b1d058e001859282bb000c2ca415b80062fea0abc003184105560018c2682a3000c54c414f800630b20a6c0031831052e0018c0e827f000c5eb413780062a3a09ac00316fd042e0018b3c81eb000c57b40eb80062eb2070c003185d03661888a86813303ac06c8c2901c20262075c003185a17d49678c1b1d4a2ebc06c8c2901c230442e686e709c21fdc48294f125de30c206cca9b000630b42f880d90c1a168c07085a481cb11346e840d981b2145c07085a5153503660018c2d0be24b3c60d847b01d62be42e481ad01b2000c61687990bde213c48090bb01c903ae0018c2d24d62e0417180e59d4a2eba070c003185a03842f884cb1836000c616850921ea000c0708c2d0a12463c2728c310dc6168c2f88ea526b22ebc11d86f917fa3d9c15f829e81c3000c6148c2d0a92038461840e38b92139423d84d30ac6167a070c0030bda1e6461685090bea03848a58ea51802406457c85b7175e306c61181ad07b21b9428c93290f8103860019177185903663ee8c3081a31e7c3d0817c819f03443ee869d0176501c3c085490ef2036c91c803b289e1abc1f2897d019e1f942f98e792456207ca9e956b035605bc19094af0d222872068c6a10a922814067c6a10d3a02ec050c2e905de2c8204ec09d157a0284561409d813a027c58c40bb8fba02ec064c3e3237102ee38e9324816b0e8493240a980060f140fd838f01f20f74054922b23960f942fd8187046602d4a6e82df11e6455c4cd827724721f5a05ac1fb041a1e0c479827281530f140fd838f00ce1d14822961b292a518c41d86992841014600180bf185a2bdc0cb8bfb00a226e44d489c3185e2dfc2f186e307ae43f43e0405180062eb4613819717f62bdc05f8c2d0b962f5c1dd81ad01520f948e5922b0bf6547c0c080dd0cca02d40d880030bd602fc6168bd7136e306402881151842161460740a980062eb405f8c2d184e30bc3f085ed0dca18e403d958b03ba2dfc3928c19167a031ca6886f9181e079405440b58006) (q (ReplayFast.packedGroup 6 0x242fa8b1701e626ac5a58b3f04fe065428c8137166e132c0a941999c96416418b419585de2ce20afc8012132057a0c9c5f12165063e29b91e520ba05720c4c06306aa1faa0c2c8bd0241060e2e9801f1ee208120bfc5f5001d05ee0bd8edf02823b4a0bdc14d02b23b3a0bbc5cd180d049e0938b27165a0af459c41718142059e4258a0482c7169c098805f1eb20904790407d887e01f20afc43f02c5057621f815c82b710fc2164081887e020203dc45900f5056622b807a80ef01dc03d407580ea01ea0abc4eb00f5055622f807a82a7161403d414f889a01ea0a6c44b00f5052e223807a828f111403d4143888601ea0a0c44100f504fe231807a8263117403d40ab815604c2072d09501c9021e1c78086823f171c08f4133828e075a094c099146d04762b6813281ff034414740f58caa274a010cb870041017e228807a80a3136c2cd84d68043000c007805100420542028c0f50006003c094805f029e054402880ff023904f68d9851d06b9040e28e86e92366061408141398ec6233209ac5cf055e211c25c41319d2e15847df40c38be2030a097c6e3148d04b634580730be241da093cb39157e050459340bf8fbe02fa08dc1a3004904660f38122805f00bc23b807a81df00f485692db093242ca072c84324460b52071c42500f503861f090950236227c8be94ac81b711d4072807a813f1c5401f409381de01ea044c0930cb101ee0a5807b18261f740a5807b182617cca0480dd013e2bbc0968c110b961e5c0d680db0dba598ca0d86111812173426f8c0b08f6020c0938c0c810714644c3407b80f61c940a58089038a28b454880831822038c09780a701c101ee03d8c110107052c041808880f7038c08c8c0d013e2bbc2e583c300f62fcc0a5912d15210466044817b1521038e04f81c5145a30244078aee8113052c04f8aef181617140718c0d025a30441e18a91225a2fcc03d8a910296302c0968c110e562f3c1c9872502322ddca5b80a7011104660a58a91225a2fcc0968119182104b65a5814a824f052c548941b0b46169208cc09f26062bba071c1c5145a2a4447180e185d22e92054c5cf2835027e0e28a2d013e0bb48028b76813f052c04f8089974a0ba4044409f9812027c6088089069251045bb409f8fbe0714287855a80bf1f6402f4089838a28b201dc5d1007641ac39a83a50d61020e3ef87432b460634b28836f0c21019e935808c808f107441c841a8047560c82387aa8017142408c40098006002c03387a302ee0022005c023001604d40338089000600240238c5b206a56e496987850eee020c9ac8918810740d436783cd0112062499682c0808f03840a68047013e03d4001800f0152038c8a681890106056a04fc047001604d4033808905020f8417885df105e1c5c45d836505a9011e0a680e10046019c02393650ca5011e00581350006003c07a809f0152011c8a680e3827a25fc09f4047808e04fc3a28393296e194a054c1ad0dc617bc3cc8003001e209c41888fd11264bf43de84d902b6038c06e94f902a9011e72581570e86011a011c00b026a019c04480030012003c011801507b604b4098815b09e602a42fd85f901c20554371875b02a2008407a894b029a1444069809f1c5a466c71540a987c2002c09a80672b7a0222033c00b026a000c09380f5001e019c05481670bf6472c455882f02620a4a093c003001e019c3ce800b026a0f840d98127027a52ec10682472299049e0018126826f06b404f89bd0661049e1f08151269a0554007802101ea04fc0a780670016203c3f382df026a05340ad82f3024e055c94d8379031e07f42c2852f0295049e0e6812e80a304f402840a982a2003c03380a90042049c094c9252299049e09e81268153003c0aa8129027e002c09a80a90217042c0074129801e019c0a78151004203d4a54800b02b604a4407814c82530bcc1de85b7091217540ab81410e564b6428c929b11ea0dec42988990b0a050a093c0f5029e43c402885d502990476878814c815302a40a8411ba12a425a08cc0ed03ce048208ac92904962452087c1290482049a078c0f1226e2d42078c6bd0d762c62074c0f90041032e30c88a5009a593a063cdf90dfe37f2061cf370c19014609f80f502ae56d40a7400b80060bb400740038006060c001811b018e002c02880c3018e000c012934d269e0e841d5819301d2069a061c0eb029a03840aa847d01e9014606580c70049002e06380bf0f3a0f940788051239605fc1e580c3001606540af821d03960462028c0c7004a249408795f100a103c606394a90049002e00586f4812b171c04a40c7818e054408a80068007000c09a89a902a1000e4dc80f102362a7c535800301c205540a89351030e06040ad864d029a0c3408e411b817e053a06fc0df276d03b6284812281b336843928139067e366429d80d881cb039422f845d088e376a072c9d508c611347da40cf819e55f41b540c195362a0c3958a94815715742af8ea0812b1aec4b9408784122c5a005c04b03d5001628e9152800702fc0e287e10006066437c81830016064c80284eb1fba001435984a7029e03d49db88f711aa086c3da40059262031c05f87e1000e07147f880b520c61c340ff8fe921b609bc7bc8f8b000a1a647fd817d069a3f8409b4003817e1f8400382b707c203c40ac90492096) (ReplayFast.packedGroup 6 0x77608b80bd24b5075e003810b015a077400381d70f1204620eec007005d076e38a80e483af001c0904185800e04140998184832b04543c481088283421c16881950df103e604887031f4e01ec6f6406184ea09ec1c59086802f422c00b404180c20102053c1d70282029a003c0ad01f2001a0bbc50f000e009200dc1db0c36000428e8133022e16d400d841d13a600440bb41dba1ba106420d861f27c6036a054c0a90a1d075e053807b1bbd052609d81490a3a143c24c81ae81871de43c180c283a304a451c89fd14524c0c5084177822e05dc00988ca839b02f481b41cb89ca13cc51741c98f12042a045c0ed011604820e3c09d0e1a1c0c0e2cfbd029e37b2064c13321950026064800881a303440044033806600220c1c183001105de0bb80088327064c00440a981520022096c12d001104d609a8008838725bc00441bf89a20022061c0c30011011e02380088197032c004400b8016002201dc03b001106f65d98008837318cc00440cf819e00220dac59900110296052800881db03b400441b396a600220d8cc010011009e0138008835f206400441a7969600220d1c3e70011067e2658008833b258c0044199a83600220cac73b001106464bc8008831b06340044189962e00220c0c8a5001105eeb27800882b7211c0044159a31e00220a9c4c9001105467b8800882934c140044147a52e00220a1d1d3001104f68698008827746440044137a2960022099c5f10011045e2e68008822b17d400441118a060022087c7df001104363ee80088217184400441098c1a0022082c60b001103fe304800881cf181400440cd8ba6002205ec5cf001100e63478091027e1bfc01c40b1801217c44b1877d02790196016806503c24772056c1bd0011028e9778008811b0024935808d035d024e23980928137420c004409586920022033c10f0f1200a663082610051003e3c48db9001e098412581471e8d003e0a0839e801300240074061827e01ec7d4405b87864c3c47b88d5111a23bc44988fd0d761e5c2e481ad08f6139437185ef012a410405690bb16864a7c433871309a6026c0a1856300c2039c40a815a80573a6c2b08fce802f0a040c882d48013002400b40038056000c085802b80560334051802b200a033414e402b804a03fc03385f50ba600ac09990d3038e02f4058825d00b503fe01280e9001d00ce2e985f5006503f624c804d100657fa064c6790d4637dc89081f1019103e62848002806b00d47fb92ae81e303c40a7807b1f3503c66f181411bad03ae0758dd502823782075c14f00f63e5a072c6750311035e43a912281a3181c31d40c98f9e032490040cd8a0e0314091408793a6200c00dc61f010e006c84b40bb8a7639b2053cf95029e374a04ec09d029a04fc6ee409d9bd6053c7dd4091812237440ac8dea812301ec09f8fa4811302246ee81411ba1022603d814f1f25021e3108413090d017e02f8fa302aa375a02fc05f00f637a203ac46106d21542007c003001d01461b18114809712644014049953a0544b318024808337c40ac8dd68073374c0ac8dec804703c4157895f014100666f8814d1bc5005600c85f501d2005407c871f014200e4102802307ca48ac8e581812a7a52ac488903300822ecc0b74041802a2f7405040398bea4d340c5934f2a7a55ac1d689af071e00e40b781a28073173428e9251011216d2011c2e9002a0064074813b014200e41c780f90e3e07ec8968041120201240118baf021a433a024cb4b003100e600a80a1072a005400c80e902762d2c2ab80a1225a17d41748b99175e010401c8901120a23c43fb930f276e2e9c387870309961be40ce80e300a20414770402397362ebc5d883c30371006600a801785d203aa00ac00907c203e42fa8b17014e4d3400b823f002a0a040fe80e5040a0e544da852f045206ac0f3804d1aca0abc28786c7093624842e7910b01fe008c08b810d003215746c540238222042403a8e0f083e382200ac3e1269a033402480a7002e005458b80f3135644b407480f916960e54043827f045206ac0f383d12446012c6b2852f04f609c4287869f05a2173c05d80d128361df40f9801910360ddc14b8ac90e0625045c0802316c5005e58b80f307c217d40ea934d014e26ac89680e901f22d2c00b82050122082c06b809c81e30bbc1768b1481af361c00c80d701e237dc1bb86e3168103c63ee80c881af01dc09b409d802e03e40bd80db0a1e10540a98194812303e400b84cb0292024483b920501fa0d3c1f9828101ae02740788e0c8123005c0488473009a06ac1c982ef0369052600b8a170d2e024443c8195029206ac3c487870c2211ac2a24149802e067c4c9804b0f4a06d209bc0e31b150126053801711c603344d585f50092132c21b85cf162e0434088941b072a06ac08b804b0efa09ea08bc1e71ac615746b540cd81f20812024c0a701d203e406b80f9002e0e546b281ab0a1e012c297401781d203e40b88009026e03e447182050bea0f840ea80a7162e03cc4d58117021a041417682ef157e2c542f58281002e0f141038049019a0ab459b86b30b92258423d888911262d0c26a86dd01c6413c1758148826f03e40b880090bea0f840ea817311c60814896810d05de2afc5968b2705e604dc1bc8b4b167e06640ca8bb322a22d0209bc0f902e2238c17782050bd6)))) (q (q (ReplayFast.packedGroup 6 0x3a8c0448e9d005e024c9208ea91d36198c01b88eb047e099c1a88e90806f001c75180891d3a00bc049815b0a5600dc464909902b900de04481771d39001e0448e9d000e143c6c080891d3a11a474d8007006e3aa43bc8eab0afa1574102403781123a74235818f1d2900be6c0813f000e3604347811108ca00e475586871d12046c017803d0352381408380450aae00dc83b4045946610c40af8081047e094c72f8e8e807b012c01e8e8f025a210c6c08265027e044423280391d2a3aac0178569000e01146c08cb30306570c0699149011e38f443a8055022e107c029832f1d51012e3888e9c807b360409f8d8108ca116c74a403988d23a8c2328e951b021d5c01c845b1d1d00e6421812d1256042201bcea31d2a190c01b946f00e638f474780fb04a60162017c111004900a62548153027a0f1c02580ae801f0bbc0d8800f02fe067a007c00f015a0bbc4f8401d812602b411f8038802f02f40a8400f817a00bc00e8017047e00a404990db001d00a6415899525b5007600e8076801f003c078401d847e00740888017005200f40788197030e1554007403d817a06540d44029817a0654088823f0caa1a8c33f8028803b005c00e80db0952024a00ec017003900e601180b2803b024c06d84a7001602f411f80030332065c15780230146043c0e84017819202b40288017211636fa00bc23f002e00e401e801d0502038201ec2110c1e083a01cc01d007a0e4c18d94fb0539007605680a4802f0074341862900ce0144006908b002e043c2864017a116058c05680a500721b6400b82810956119a01cc6d3007203e200ec06708fe422c8be817d003a1be435780e080cf11fc845861f22fa412400ec0ad00390146845823f0cfa1a8c32b8066801b08fc16980ad0019004e05e8158801b08fc8458051001a129c24f865b0026013c415821325b618f449081930d0e02442608179013e0262009d08b00f9003600681a5016208fc8458dbf2592004c0ad804f04260cb40ba80b5038605ec2d488bd09820762009c0b1259212641fc80132116014405e82af03f20a6405f889f026616d42b5848e817f08fc10c82e7141d02c6845861f22fa007616c80a4801b003431091930d060084379400da17a004400e91930266422c02891c5001a42ca052c23f02e102667b2824b037502460988265037501f62d389d90e22068202cc66d00b25404796807c811715840ed402f822204da005c007016200bc0058393072a20ac056812101b601b41c6825901da022c78b80910b4e1c3c0894091800e042c05f809900160e341c98395024202b407680b101b600bca38808b01220de4093408b815a001c058808b0242036c03680a50216002c0e787850385035e772855f1d1103560e580cf817a0412065c0ad0e3d002e00580ac819304540cf401b805e006c06d40c5817a0422061c62b0c2e04e205dc79119a618540a140b1815a001c0e4800a8123001c06680c502b2024204fc155029604c42b08d7c81230c74911408989be042a03bc0bd026d018e44d80d502790026004814104e100fe0e981d507c254f2006c483090a05f4219802c800b018c04e800500c60222002c063012200143be814f1f9100160488063029e347403b800511da4ae404380e70f1d0016048814f00c601dc027800d007e001c00282050ac23a644b68f61215a126404f87890f0e063204fce6d1a3a3e0447080b11f8901de048814f00c6003401f8f290176095c04f80772c4902ee0a78d1d010e039c7e4409f8a5639b405d809f1f8902ee68e80b1822a432a01fc14f0caa4b6caff8f29009a00fc7e280778f063f2201fce6d000e02ec38a803f047e01dc90c80cf025e3f0a048c063013a02443c48df88123018c04e80891fde31746c8891b012206ac04380e71bf10246031809d011231746ee800701c6081409981490186021c4fb8df50a7635da043c0fd01e9018e031801307f20242031c67d22fa4acc0a14013802603240b480b12116021c0658f6b0496422c7b580bd015a05547e8849901ae003403184c1040a158474f40638cea155c09985b50ad63a7c1aa80631092465445391d503ee39d44768fe48197021c00980c902d2591c85080112bfe064c24c813a810f03247d2867d25663a4cb2385570162422c7ad8013017a05a40238875001a021c351823f01ca1c547d587831f5d021e32b81df1e461c5412280e4808f04cc09c8483267e07c40be4013819205a4058801302ee05547cf40138c3604cc04380470026004484b82230c3e106486580ca82d334e46878655058902c60648dd11bd6195433e80b127c61072058c65518ba591c8508011238a064c24c80b081931a3c09f8dd118ba02b40988de702d237d44768d77019202f424c80d7211600346d781850aae04cc07785b5022615ac2a08d7e8193197c1f6841d0026004430d8223019105a60988de718ba05a40068145828a035c3439123010e425c008804681af02f424c80d682d304c46f380ad18ba1a3c38a8169017a12648458daf030a155c09980ef0b6a044c2b581db1afd061610284c10ac235fa0b4cc5d0d1e42b46cf86130a56422c089803f1aee186c0998087810e43a20a5c13102aa37ba091c51d02d102b600380ad0241046608c8de3029637a208cc155029e3ee2056c1d7000e048c0ee818501b6042c3c481190159) (q (ReplayFast.packedGroup 5 0x24c25384990952027400b839507220e2c00e820500920a743dd81c70e1a02541be903b2096539400d80ab035e01a4857401d8126129c09980ef00c2071a00bc00b001a024c25484a712be002c00680930952129c01180170039008e005800d012612a425380070126008c502401b812605dc2538499017a1e2c32f801b03720454383401ba2be0f443f18061007500661ca8010802f129c205401181420042005c00b002722f426081428023001c0b3400b8016003400d80130017001c00b8391072a143c005877f0f0a000400c801102d600ac01780310b5e121424e933f00e2235c0324031802e0e540058007026603442b5848f128500be003850f094e12a424c81348057005c1ca8029800e0a72008c007002e0e541c8850f00161dfc3c2800100321b6c014801100da0582014c007001600042878133002e0e540149005021e0e2c84b81b70056189c29280b9299d00ae003850f026602f426f856b01a211e424e890f01ba012445187b0803302f4099851d2b661ba40e6807f1375005e00b877f003200ac1c98007000204cc287800f020600bc00381330c62062c01f893302dd00be00380e9140900ae00c8a61001f001c09980c3001e143a00cc133019e003400d40178266003406280070a1e006a006c0070f1202a4085400b802e05da003c1b100160092002c0050232017c003800d1faa05546f8400d827e04c46f44007ac8e04cc0ce80ff017a4372002c02b000a001c00c813f029e3f02003c04100020512002c02b008202b400380310ac20814099857d0af646cc291815b06ea010c002800d2022004484590bd005e031c6f8402f827e3cf47188f6f0c920a6c152400d80621584020800d005d00c6700813f1fd900be017813f1bfe368c6bd810102c900be7f58f3d1c6239dc14d8164801b43a4006908b005e04fc7b781db1fd500be6ff808b1b6d00ae015842301e202b40008007029e157c10281330afa12fc1cc87810ef257fc11f91cd1bfe021c6bd80ef024a0362015c0ad000e00bc01880f1009a013c7378f2b006e081401580351b0d00de003857d073200d63bc823f024a3f32018c02f0022428a017c02f2bfe3fbc05680371bc6389c25f8031040a00ac6c3877900ba08fc7e68035020e035a01ac00700ae01e401a88011e5642dc86d8f6306960dfa01bd1e92bfe126400081932c8d00be056850f01e202f40a89646800f32cc0448e9d000e04440178ea3006e3a6c33e90a32c8e00446c08133008e42cc03d95ff1d2900de0448e9d000e04440a78d80805f022474e8007022204fc6c040079b02046c0038ea301123a740178e9b006e47ac7464037800e) (ReplayFast.packedGroup 4 0x4a435d805b13fa0f1c0a98097023e222444688fd11ee18b4937401b800e000c0d982048033001c08a8003040a005c0068a2f0a3a3fcc09d89fd02ee172402d81292ace1d44359818107f211944d0857711121d5c4744003800e069c094801b13fa033408a8105001a05dc00380170dc6069c094801b13fa003451785c70d7617b42ab80030f52562c4778a1b112619ec0c44003800e069c0948019001a0edc1de81a314463fcc001401b800e005c006805b145d00660038017001a28bc00d801f13fa069c00c401b800e006c102401d836604a200dc0070036005c00681c1145d006e1e9934c8033016c0944017800e28e408681470322001c0de89fd02521e5c01081b5000e1b745198a31001a28bc2e481ad039611eca1b8082800b04540df8004801b001c006819713e10036003800d147202f4051400d822a001c51480c9002e4bf448189050fea1fdc006848f003206a2006c0070dc617bc0b9818b001a28ca00bc00713e100363ad815701c602142b34003800e045400186a1001a123c0e9803f006655ac013809b052605b4036806b07222182006c0070d4203344c8945d230a018c317812b22da0a4ca9b839100de2182005c00d0016036c00b80190016003402487bb0dc61be40e2814d027e377a00bc189000e143c003800d0016))) (q (ReplayFast.packedGroup 3 0x2a002c1150006001400d800a800b0014007800d0049003e08a8071017a067c082908b098242840c5800f04f22982002c007022a069c0d4801f007e074c0ea848f047a55ac03683ad004a00b40cf8005090a0734009917d2142064c29180bb0246187c0658011100a1d5200fc115003e40140cf848f0195007e08a8007019a04140bb846908ca00cc0e9848f013602dca3780f6803b023414e401b802a00660cf8024802f001c08a84df01a9003600a8003800e000c102801d022a001c00c8a23002e17bc0018205001a28bcadb83bd11de562c47e8a1b25fa123c0cd8a288033001c00b800d145e006451885c10036) (q (ReplayFast.packedGroup 2 0x1d4824921911ca0302000c115004a02f40848783034e0624014828101e622ac1f0819f000204140438499205e087c85a84150f5e0024060894f1cf5003e08a828107c20624247819f000202f40828109034e024c2538499035e40bc10f8415082e1ebc08e8b8b0f21002e003801c8007000c00a81150032) (ReplayFast.packedGroup 1 0xe000c0068943022a0124002800b0dc6009405e81090f76067c00b81a7091e062454d8a4f0052003c347878301be1acc00080a701d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38569 : (runProg 6 (evenMask 217) (s38569,get4 s38569 0) p38569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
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
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h32 h39 h44 h56 h64 h68 h79 h80 h96 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,Z4784,Z923,Z923⟩,⟨Z1734,Z5666,Z1734,Z1734⟩,⟨(R u44 Z2453 44),(R (R Z6883 u64 64) u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R Z166 u12 12),Z3645,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1070 93),(R Z4972 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6116,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2612 113),(R Z7291 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3882,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1293 93),Z5159,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2050 56),Z6520,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2843 56),(R Z7486 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4471 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R Z5462 u32 32) u96 96),(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨Z2241,(R (R Z6778 u64 64) u68 68),Z2241,Z2241⟩,⟨(R u124 Z3087 124),Z7700,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,Z4819,Z959,Z959⟩,⟨Z1763,(R (R Z5733 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R Z6991 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3726,Z263,Z263⟩,⟨Z1128,(R Z5015 u12 12),Z1128,Z1128⟩,⟨Z1957,(R Z6232 u64 64),Z1957,Z1957⟩,⟨(R u124 Z2674 124),Z7386,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),Z4028,(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1341,(R (R Z5329 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6592,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z7525,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4530 u32 32) u96 96),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R Z6803 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7744,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z990 24),Z4874,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1820 44),Z5809,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2524 49),(R Z7080 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,Z3769,Z286,Z286⟩,⟨(R u24 Z1155 24),Z5078,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1982 39),(R Z6336 u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2754,(R Z7417 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z478,Z4259,Z478,Z478⟩,⟨Z1358,(R (R Z5372 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2170,(R Z6672 u64 64),Z2170,Z2170⟩,⟨(R u124 Z2983 124),(R Z7560 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z715,Z4584,Z715,Z715⟩,⟨(R u29 Z1509 29),Z5575,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R Z6834 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),(R Z7786 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3586,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z4941 u12 12) u32 32) u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,(R Z6016 u68 68),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z7210,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3854,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u24 Z1204 24),(R (R Z5116 u32 32) u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u39 Z2031 39),Z6408,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7457 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z503,Z4336,Z503,Z503⟩,⟨Z1395,Z5425,Z1395,Z1395⟩,⟨(R u44 Z2199 44),(R Z6721 u68 68),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3026 124),Z7600,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5616,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2381,(R Z6853 u68 68),Z2381,Z2381⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7817 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3370,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z4794,Z927,Z927⟩,⟨Z1749,(R (R Z5708 u32 32) u96 96),Z1749,Z1749⟩,⟨(R Z2482 u108 108),(R Z6936 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z218,Z3671,Z218,Z218⟩,⟨(R u93 Z1083 93),(R Z4985 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z6168 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3886,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1315,Z5177,Z1315,Z1315⟩,⟨Z2074,Z6536,Z2074,Z2074⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7493,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4513 u32 32) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,Z5475,Z1447,Z1447⟩,⟨(R u44 Z2253 44),(R (R Z6783 u68 68) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3096 124),(R Z7726 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R Z4838 u32 32) u96 96),Z969,Z969⟩,⟨(R u39 Z1783 39),(R (R Z5741 u32 32) u96 96),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2511 113),Z7011,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3735,Z269,Z269⟩,⟨Z1141,(R Z5024 u12 12),Z1141,Z1141⟩,⟨Z1963,Z6256,Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R Z7396 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z429,(R (R (R Z4078 u12 12) u32 32) u96 96),Z429,Z429⟩,⟨Z1345,Z5342,Z1345,Z1345⟩,⟨Z2133,Z6608,Z2133,Z2133⟩,⟨Z2964,Z7534,Z2964,Z2964⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z4535 u32 32) u96 96),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z5535 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R Z6809 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),(R Z7758 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z994 24),Z4896,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1825,(R Z5964 u68 68),Z1825,Z1825⟩,⟨(R u49 Z2529 49),(R Z7136 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3797,Z290,Z290⟩,⟨Z1186,(R (R Z5091 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u39 Z1989 39),(R (R Z6348 u64 64) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2777,(R Z7438 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z488,(R (R Z4272 u32 32) u96 96),Z488,Z488⟩,⟨Z1365,Z5380,Z1365,Z1365⟩,⟨Z2182,Z6683,Z2182,Z2182⟩,⟨(R u124 Z2987 124),Z7580,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4602,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5588,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R (R Z6838 u64 64) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3254,(R Z7790 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,(R Z4946 u12 12),Z1017,Z1017⟩,⟨Z1850,Z6036,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z7247 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3861,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5132,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u39 Z2035 39),Z6428,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2801 39),(R Z7463 u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z507,(R (R Z4378 u32 32) u96 96),Z507,Z507⟩,⟨Z1403,Z5438,Z1403,Z1403⟩,⟨Z2229,(R Z6726 u68 68),Z2229,Z2229⟩,⟨(R u124 Z3031 124),(R Z7611 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4735 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5633,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2385 45),(R (R Z6862 u64 64) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,(R Z7839 u64 64),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,(R (R Z4802 u32 32) u96 96),Z931,Z931⟩,⟨Z1753,(R (R Z5715 u32 32) u96 96),Z1753,Z1753⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6944 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1098 24),(R (R (R Z5002 u12 12) u32 32) u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1945,Z6196,Z1945,Z1945⟩,⟨(R u56 Z2641 56),(R Z7352 u64 64),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u24 Z370 24),Z3991,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1323,Z5314,Z1323,Z1323⟩,⟨(R (R Z2080 u103 103) u120 120),Z6556,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7500 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z548,(R (R Z4518 u32 32) u96 96),Z548,Z548⟩,⟨(R u124 Z1454 124),Z5493,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R Z6788 u68 68) u80 80),(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7735,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,(R (R Z4852 u32 32) u96 96),Z981,Z981⟩,⟨Z1800,(R (R Z5752 u32 32) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R Z7026 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z275,Z3756,Z275,Z275⟩,⟨(R Z1145 u88 88),(R Z5041 u12 12),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z6288,Z1969,Z1969⟩,⟨Z2731,(R Z7403 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),(R Z4096 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,Z5354,Z1350,Z1350⟩,⟨(R u44 Z2140 44),Z6620,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2970 u60 60),Z7542,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4548 u32 32) u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z5541 u32 32) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R Z6814 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R Z7765 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3531,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z998,(R Z4911 u12 12),Z998,Z998⟩,⟨(R u44 Z1829 44),(R Z5980 u68 68),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2549 113),(R Z7169 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z294,Z3826,Z294,Z294⟩,⟨Z1193,Z5096,Z1193,Z1193⟩,⟨(R u39 Z1996 39),Z6368,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2781 u120 120),(R Z7445 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z495,Z4280,Z495,Z495⟩,⟨Z1374,Z5388,Z1374,Z1374⟩,⟨(R Z2186 u108 108),Z6696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2991,Z7585,Z2991,Z2991⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4652,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1552 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2358 109),(R Z6843 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3259,Z7803,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4953 u12 12),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1867 u68 68),Z6064,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2588 49),Z7268,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1254,(R (R Z5139 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u39 Z2039 39),Z6444,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2831,(R (R Z7467 u64 64) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z511,Z4420,Z511,Z511⟩,⟨Z1409,Z5447,Z1409,Z1409⟩,⟨Z2233,(R (R Z6747 u64 64) u68 68),Z2233,Z2233⟩,⟨(R u124 Z3035 124),Z7625,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z894,(R (R (R Z4740 u12 12) u32 32) u96 96),Z894,Z894⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5646,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),(R (R Z6873 u64 64) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R Z7845 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4812,Z936,Z936⟩,⟨Z1759,(R (R Z5720 u32 32) u96 96),Z1759,Z1759⟩,⟨(R u49 Z2494 49),(R Z6958 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z249,Z3710,Z249,Z249⟩,⟨(R u24 Z1111 24),(R (R (R Z5007 u12 12) u32 32) u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1951,Z6216,Z1951,Z1951⟩,⟨(R u124 Z2663 124),Z7365,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z383,(R (R Z4008 u32 32) u96 96),Z383,Z383⟩,⟨Z1332,Z5318,Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z6572,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z7517,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4526 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1471 29),(R (R Z5510 u32 32) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),(R Z6795 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7739,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,(R (R Z4858 u32 32) u96 96),Z985,Z985⟩,⟨(R Z1814 u103 103),Z5797,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),(R Z7033 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3763,Z282,Z282⟩,⟨(R u24 Z1149 24),(R Z5050 u12 12),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1974,(R Z6312 u80 80),Z1974,Z1974⟩,⟨(R u56 Z2745 56),(R (R Z7410 u64 64) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,⟨Z1354,(R (R Z5366 u32 32) u96 96),Z1354,Z1354⟩,⟨(R u44 Z2151 44),Z6656,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2976 124),Z7552,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z694,Z4556,Z694,Z694⟩,⟨(R u29 Z1505 29),Z5553,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),(R Z6829 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,(R Z7775 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1002 24),(R Z4919 u12 12),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u44 Z1833 44),(R Z6000 u68 68),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2553 113),(R Z7200 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z298,Z3843,Z298,Z298⟩,⟨(R Z1197 u88 88),Z5105,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2001 39),Z6388,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2785,(R Z7451 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z499,Z4314,Z499,Z499⟩,⟨Z1383,Z5407,Z1383,Z1383⟩,⟨(R u44 Z2191 44),(R Z6708 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3012,Z7591,Z3012,Z3012⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4676,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1568 29),(R (R Z5606 u32 32) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),(R Z6848 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3291 124),Z7810,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3639,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4961 u12 12),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z7285,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,⟨(R u93 Z1281 93),(R (R Z5146 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,Z6500,Z2045,Z2045⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7481 u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4430,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨Z1413,(R (R Z5455 u32 32) u96 96),Z1413,Z1413⟩,⟨(R Z2237 u108 108),(R Z6761 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7629 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z908,(R Z4745 u12 12),Z908,Z908⟩,⟨Z1712,(R (R Z5657 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6877 u64 64) u68 68),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3337,(R Z7850 u64 64),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z924,Z4787,Z924,Z924⟩,⟨Z1735,Z5674,Z1735,Z1735⟩,⟨(R Z2459 u64 64),(R Z6886 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R Z167 u12 12),Z3647,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1076 93),(R (R (R Z4980 u12 12) u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6132,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R Z7298 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3883,Z360,Z360⟩,⟨(R u93 Z1299 93),Z5163,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2067,Z6524,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7487 u64 64) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z541,(R (R Z4472 u32 32) u96 96),Z541,Z541⟩,⟨Z1441,(R (R Z5463 u32 32) u96 96),Z1441,Z1441⟩,⟨(R u44 Z2243 44),(R (R Z6779 u68 68) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3089 124),(R Z7704 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R (R Z4827 u32 32) u96 96),Z960,Z960⟩,⟨Z1765,(R (R Z5736 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6996,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z265,Z3729,Z265,Z265⟩,⟨Z1131,(R Z5019 u12 12),Z1131,Z1131⟩,⟨Z1960,Z6240,Z1960,Z1960⟩,⟨(R Z2677 u120 120),(R Z7387 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4032,(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1342,Z5330,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6596,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z7526,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4531 u32 32) u96 96),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5531,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7747 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z4875,Z991,Z991⟩,⟨Z1821,Z5852,Z1821,Z1821⟩,⟨(R u49 Z2525 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z287,Z3773,Z287,Z287⟩,⟨Z1160,Z5079,Z1160,Z1160⟩,⟨(R u39 Z1983 39),(R Z6341 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2768,(R Z7421 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z480 u12 12),Z4260,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1359,Z5373,Z1359,Z1359⟩,⟨Z2171,Z6676,Z2171,Z2171⟩,⟨(R u124 Z2984 124),(R Z7563 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4588,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),Z5576,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R Z6835 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z7787,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1007 24),(R Z4942 u12 12),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1838 44),(R Z6020 u68 68),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2558 113),Z7216,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3855,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z5127 u32 32) u96 96),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z2032 39),Z6412,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7459 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z504,Z4344,Z504,Z504⟩,⟨Z1396,(R (R Z5432 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2203,(R Z6722 u68 68),Z2203,Z2203⟩,⟨(R u124 Z3028 124),(R Z7604 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z5618,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,(R (R Z6855 u64 64) u68 68),Z2382,Z2382⟩,⟨Z3317,Z7833,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,Z4797,Z928,Z928⟩,⟨Z1750,(R (R Z5710 u32 32) u96 96),Z1750,Z1750⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6938 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,(R (R (R Z4991 u12 12) u32 32) u96 96),Z1091,Z1091⟩,⟨Z1936,Z6180,Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z7312,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z3946,Z366,Z366⟩,⟨Z1317,Z5182,Z1317,Z1317⟩,⟨(R (R Z2077 u103 103) u120 120),Z6540,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2852 56),Z7495,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4514 u32 32) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u124 Z1448 124),Z5476,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z6784 u68 68) u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7729 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z4842,Z971,Z971⟩,⟨(R u39 Z1784 39),(R (R Z5742 u32 32) u96 96),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2512 113),Z7012,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3738,Z270,Z270⟩,⟨(R Z1142 u88 88),(R Z5027 u12 12),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1966,Z6272,Z1966,Z1966⟩,⟨(R u113 Z2714 113),(R Z7397 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4079 u12 12) u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5343,Z1347,Z1347⟩,⟨Z2136,Z6612,Z2136,Z2136⟩,⟨Z2965,(R Z7538 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z4536 u32 32) u96 96),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z5536 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R Z6810 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,Z7760,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z995 24),(R Z4905 u12 12),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z1826 44),(R Z5968 u68 68),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2530 49),(R Z7151 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3799,Z291,Z291⟩,⟨Z1187,Z5092,Z1187,Z1187⟩,⟨(R u39 Z1990 39),Z6352,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2778,(R Z7442 u80 80),Z2778,Z2778⟩⟩,⟨⟨Z489,Z4274,Z489,Z489⟩,⟨Z1368,Z5381,Z1368,Z1368⟩,⟨(R Z2183 u108 108),Z6684,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2988 124),Z7582,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4604,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1534 93),Z5591,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),(R Z6839 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3255,(R Z7793 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,(R Z4947 u12 12),Z1019,Z1019⟩,⟨Z1856,Z6048,Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z7256 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z3866,Z329,Z329⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5136,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6432,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u39 Z2804 39),(R Z7464 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z508,(R (R Z4379 u32 32) u96 96),Z508,Z508⟩,⟨Z1406,Z5442,Z1406,Z1406⟩,⟨Z2230,(R Z6729 u68 68),Z2230,Z2230⟩,⟨(R u124 Z3032 124),Z7618,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4736 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6869 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3324,(R Z7841 u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z4804,Z932,Z932⟩,⟨Z1755,(R (R Z5716 u32 32) u96 96),Z1755,Z1755⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6945 u64 64) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1106 24),(R (R (R Z5003 u12 12) u32 32) u96 96),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1946,Z6200,Z1946,Z1946⟩,⟨(R u56 Z2647 56),Z7357,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z371,Z3992,Z371,Z371⟩,⟨Z1327,Z5315,Z1327,Z1327⟩,⟨(R (R Z2081 u103 103) u120 120),Z6560,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7512,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4519 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u124 Z1455 124),Z5498,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R Z6791 u68 68) u80 80),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7736,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R Z4853 u32 32) u96 96),Z982,Z982⟩,⟨Z1811,Z5768,Z1811,Z1811⟩,⟨(R u113 Z2516 113),Z7029,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3758,Z276,Z276⟩,⟨Z1146,(R Z5042 u12 12),Z1146,Z1146⟩,⟨Z1971,(R Z6292 u64 64),Z1971,Z1971⟩,⟨Z2734,(R Z7405 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4146 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,Z5358,Z1351,Z1351⟩,⟨Z2145,Z6624,Z2145,Z2145⟩,⟨(R Z2972 u60 60),Z7543,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4550 u32 32) u96 96),Z671,Z671⟩,⟨(R u93 Z1497 93),Z5545,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2325 109),(R Z6815 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,(R Z7767 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z999,(R Z4912 u12 12),Z999,Z999⟩,⟨Z1830,(R Z5988 u68 68),Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R Z7192 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z295,Z3827,Z295,Z295⟩,⟨Z1194,Z5101,Z1194,Z1194⟩,⟨(R u39 Z1998 39),Z6372,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2782 u120 120),(R Z7447 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z496,Z4288,Z496,Z496⟩,⟨Z1377,Z5389,Z1377,Z1377⟩,⟨Z2187,(R Z6700 u64 64),Z2187,Z2187⟩,⟨Z2992,Z7586,Z2992,Z2992⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4656,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1553,(R (R Z5601 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u109 Z2359 109),(R Z6844 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3260,Z7804,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z4955 u12 12) u32 32) u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6068,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2589 49),(R Z7271 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1255 29),(R (R Z5141 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z6445 u64 64),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7477 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R (R Z4426 u32 32) u96 96),Z512,Z512⟩,⟨Z1410,Z5448,Z1410,Z1410⟩,⟨Z2234,(R Z6751 u68 68),Z2234,Z2234⟩,⟨Z3044,(R Z7626 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z904,(R Z4741 u12 12),Z904,Z904⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5653 u32 32) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),(R Z6874 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,Z7846,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3410,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z4815 u32 32) u96 96),Z941,Z941⟩,⟨Z1760,(R (R Z5723 u32 32) u96 96),Z1760,Z1760⟩,⟨(R u49 Z2496 49),Z6965,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z256,Z3718,Z256,Z256⟩,⟨Z1114,(R (R (R Z5010 u12 12) u32 32) u96 96),Z1114,Z1114⟩,⟨Z1953,Z6220,Z1953,Z1953⟩,⟨Z2664,(R Z7369 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4012,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1335,Z5321,Z1335,Z1335⟩,⟨(R u45 Z2090 45),Z6580,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2928 113),(R Z7521 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4527 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1472 29),(R (R Z5521 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R Z6798 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7740 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z4859,Z986,Z986⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R Z7035 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3764,Z283,Z283⟩,⟨(R u24 Z1151 24),(R Z5056 u12 12),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1975,(R Z6316 u80 80),Z1975,Z1975⟩,⟨(R u56 Z2748 56),(R Z7412 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z465,Z4155,Z465,Z465⟩,⟨Z1355,(R (R Z5367 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u44 Z2152 44),Z6660,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z7553,Z2978,Z2978⟩⟩,⟨⟨Z695,Z4564,Z695,Z695⟩,⟨(R u29 Z1506 29),Z5566,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),(R Z6830 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,Z7782,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,(R Z4920 u12 12),Z1003,Z1003⟩,⟨Z1834,(R Z6008 u68 68),Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z299,Z3847,Z299,Z299⟩,⟨(R Z1198 u88 88),Z5106,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2002 39),Z6392,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2786 u120 120),(R (R Z7452 u64 64) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z500,(R (R Z4326 u32 32) u96 96),Z500,Z500⟩,⟨Z1386,Z5419,Z1386,Z1386⟩,⟨(R u44 Z2194 44),(R Z6712 u64 64),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3018,Z7592,Z3018,Z3018⟩⟩,⟨⟨Z792,Z4688,Z792,Z792⟩,⟨(R u93 Z1590 93),(R (R Z5607 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),(R Z6850 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3293,(R Z7811 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3641,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4964 u12 12),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6092,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z7287,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3879,Z354,Z354⟩,⟨(R u93 Z1286 93),(R (R Z5147 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2046 56),Z6504,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7482 u64 64) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z4444,(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨Z1415,(R (R Z5457 u32 32) u96 96),Z1415,Z1415⟩,⟨(R Z2238 u108 108),(R (R Z6763 u64 64) u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3082 124),Z7688,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z920,(R Z4750 u12 12),Z920,Z920⟩,⟨Z1723,(R (R Z5658 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6878 u68 68),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3351,(R Z7851 u64 64),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,(R (R Z4788 u32 32) u96 96),Z925,Z925⟩,⟨Z1736,Z5691,Z1736,Z1736⟩,⟨Z2469,(R Z6931 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z194,Z3649,Z194,Z194⟩,⟨(R u93 Z1077 93),(R Z4981 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6148,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z7299 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z361 24),Z3884,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1304,Z5164,Z1304,Z1304⟩,⟨Z2069,Z6528,Z2069,Z2069⟩,⟨(R u56 Z2846 56),(R (R Z7488 u64 64) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z542,Z4474,Z542,Z542⟩,⟨Z1442,Z5464,Z1442,Z1442⟩,⟨(R u44 Z2244 44),(R (R Z6780 u68 68) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3091 124),(R Z7711 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z4831,Z967,Z967⟩,⟨(R u39 Z1770 39),(R (R Z5737 u32 32) u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),Z7004,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3732,Z267,Z267⟩,⟨Z1139,(R Z5020 u12 12),Z1139,Z1139⟩,⟨Z1961,Z6244,Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z7390,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,⟨Z1343,Z5340,Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R Z6599 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R Z7530 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4532 u32 32) u96 96),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R (R Z5532 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z6807 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3179 u64 64),Z7754,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z4887,Z992,Z992⟩,⟨Z1822,(R Z5956 u68 68),Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z7087,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z288,Z3793,Z288,Z288⟩,⟨Z1165,Z5086,Z1165,Z1165⟩,⟨(R u39 Z1984 39),(R Z6343 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2769,(R (R Z7422 u64 64) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R Z483 u12 12),Z4261,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨Z2179,Z6680,Z2179,Z2179⟩,⟨(R u124 Z2985 124),Z7578,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4596,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1531 93),Z5580,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),(R Z6836 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3242,Z7788,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1008 24),(R Z4943 u12 12),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1845,(R Z6024 u68 68),Z1845,Z1845⟩,⟨Z2574,Z7224,Z2574,Z2574⟩⟩,⟨⟨(R u39 Z319 39),Z3856,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u24 Z1207 24),Z5129,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6416,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2796 56),(R (R Z7460 u64 64) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z505,Z4350,Z505,Z505⟩,⟨Z1400,Z5433,Z1400,Z1400⟩,⟨Z2209,(R Z6723 u68 68),Z2209,Z2209⟩,⟨(R u124 Z3029 124),Z7606,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4732,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5620,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2383 45),(R Z6857 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7834,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z929,Z4798,Z929,Z929⟩,⟨Z1751,(R (R Z5711 u32 32) u96 96),Z1751,Z1751⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6941 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z4996 u12 12),Z1095,Z1095⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨Z2626,(R Z7319 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u24 Z367 24),Z3980,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1321,Z5192,Z1321,Z1321⟩,⟨(R Z2078 u103 103),Z6548,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7496,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z546,(R (R Z4515 u32 32) u96 96),Z546,Z546⟩,⟨(R u124 Z1449 124),Z5480,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z6785 u68 68) u80 80),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u124 Z3100 124),(R Z7731 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R (R Z4849 u32 32) u96 96),Z979,Z979⟩,⟨Z1789,(R (R Z5745 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z7014,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z271,Z3739,Z271,Z271⟩,⟨(R Z1143 u88 88),(R Z5028 u12 12),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z6276,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7398 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4080 u12 12) u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z5352 u32 32) u96 96),Z1348,Z1348⟩,⟨(R u44 Z2138 44),Z6613,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2968 u60 60),Z7540,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4546 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5537 u32 32) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R Z6812 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z7761,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z996 24),(R Z4906 u12 12),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1827 44),(R (R Z5972 u68 68) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2531 49),(R Z7162 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3800,Z292,Z292⟩,⟨Z1190,Z5093,Z1190,Z1190⟩,⟨(R u39 Z1994 39),Z6360,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2779,(R (R Z7443 u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z491,Z4276,Z491,Z491⟩,⟨Z1369,Z5383,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R Z6688 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2989,Z7583,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z767 79),Z4616,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1535 93),Z5593,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),(R Z6840 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3257,(R Z7795 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,(R Z4950 u12 12),Z1024,Z1024⟩,⟨(R Z1865 u108 108),Z6052,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2579 49),Z7260,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5137,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u39 Z2037 39),Z6436,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2807 39),(R Z7465 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z509,(R (R Z4380 u32 32) u96 96),Z509,Z509⟩,⟨Z1407,(R (R Z5443 u32 32) u96 96),Z1407,Z1407⟩,⟨Z2231,(R (R Z6730 u64 64) u68 68),Z2231,Z2231⟩,⟨(R u124 Z3033 124),Z7619,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4737 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5637,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),(R Z6870 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,(R Z7842 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4806,Z933,Z933⟩,⟨Z1756,(R (R Z5718 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z6951,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3682,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1107 24),(R (R (R Z5005 u12 12) u32 32) u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1948,Z6204,Z1948,Z1948⟩,⟨(R Z2652 u60 60),(R Z7361 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4006 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1328,(R (R Z5316 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2082 u120 120),Z6564,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u49 Z2895 49),Z7514,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4520 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 Z1459 124),Z5501,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R (R Z6792 u64 64) u68 68) u80 80),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7737,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,(R (R Z4854 u32 32) u96 96),Z983,Z983⟩,⟨(R Z1812 u103 103),Z5777,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),(R Z7030 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3759,Z277,Z277⟩,⟨(R Z1147 u88 88),(R Z5045 u12 12),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,(R Z6296 u80 80),Z1972,Z1972⟩,⟨(R u56 Z2736 56),(R Z7406 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4147 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1352,(R (R Z5363 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u44 Z2147 44),(R Z6625 u64 64),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z2973 124),Z7544,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z682,(R (R Z4551 u32 32) u96 96),Z682,Z682⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5550,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6816 u68 68),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3207,Z7770,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1000 24),(R Z4914 u12 12),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1831,(R Z5992 u68 68),Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R Z7194 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z3829,Z296,Z296⟩,⟨(R Z1195 u88 88),Z5103,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1999 39),Z6380,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2783 u120 120),(R Z7448 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z497,Z4292,Z497,Z497⟩,⟨Z1380,Z5398,Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z6704,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,(R Z7587 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4668,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5602 u32 32) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R Z6845 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,(R Z7807 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z148,Z3633,Z148,Z148⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4957 u12 12),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6080,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2590 49),Z7278,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3876,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1266 29),(R (R Z5142 u32 32) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2042 56),(R Z6448 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2835 u120 120),(R (R Z7478 u64 64) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z528,(R (R Z4427 u32 32) u96 96),Z528,Z528⟩,⟨Z1411,Z5453,Z1411,Z1411⟩,⟨Z2235,(R Z6753 u68 68),Z2235,Z2235⟩,⟨Z3051,Z7627,Z3051,Z3051⟩⟩,⟨⟨Z906,(R Z4742 u12 12),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5654 u32 32) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6875 u68 68),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3333,(R Z7847 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,Z4816,Z945,Z945⟩,⟨Z1761,(R (R Z5724 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z6966,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3719,Z261,Z261⟩,⟨Z1120,(R (R (R Z5011 u12 12) u32 32) u96 96),Z1120,Z1120⟩,⟨Z1954,Z6224,Z1954,Z1954⟩,⟨(R u124 Z2668 124),(R Z7376 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4016,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1336,Z5325,Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z6584,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z7522,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z562,(R (R Z4528 u32 32) u96 96),Z562,Z562⟩,⟨(R u29 Z1475 29),Z5522,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),(R Z6800 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7742,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,Z4867,Z988,Z988⟩,⟨(R Z1817 u103 103),Z5801,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,(R Z7067 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z284,Z3765,Z284,Z284⟩,⟨(R u24 Z1153 24),Z5073,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1976,(R Z6328 u80 80),Z1976,Z1976⟩,⟨(R u56 Z2749 56),(R Z7413 u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z466,Z4156,Z466,Z466⟩,⟨Z1356,(R (R Z5368 u32 32) u96 96),Z1356,Z1356⟩,⟨Z2156,Z6664,Z2156,Z2156⟩,⟨Z2979,(R Z7556 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z696,Z4568,Z696,Z696⟩,⟨(R u29 Z1507 29),Z5570,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z6831 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z7783,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1004,(R Z4937 u12 12),Z1004,Z1004⟩,⟨(R u44 Z1835 44),(R Z6012 u68 68),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2555 113),Z7205,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨(R Z1199 u88 88),Z5108,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2003 39),Z6396,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2787,(R Z7453 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z501,(R (R Z4327 u32 32) u96 96),Z501,Z501⟩,⟨Z1391,(R (R Z5420 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u44 Z2197 44),(R (R Z6716 u68 68) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3020 u60 60),Z7593,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z4692,(R (R (R Z798 u12 12) u15 15) u32 32),(R (R (R Z798 u12 12) u15 15) u32 32)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5611,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2364 109),(R Z6851 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3296 124),(R Z7814 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z164,Z3642,Z164,Z164⟩,⟨(R u29 Z1044 29),(R Z4965 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),Z6096,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2604 113),(R Z7289 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3880,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1287 93),Z5156,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),Z6512,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2839 u103 103),(R Z7484 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z536 u12 12),Z4452,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5458 u32 32) u96 96),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2239 u108 108),(R Z6773 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7696 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z921,(R (R Z4757 u32 32) u96 96),Z921,Z921⟩,⟨Z1729,(R (R Z5661 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2435,(R (R Z6880 u64 64) u68 68),Z2435,Z2435⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3366,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,Z4789,Z926,Z926⟩,⟨Z1737,Z5693,Z1737,Z1737⟩,⟨Z2475,(R Z6932 u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R Z4984 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z6156,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7305 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z364,Z3885,Z364,Z364⟩,⟨Z1307,Z5176,Z1307,Z1307⟩,⟨Z2071,(R Z6532 u64 64),Z2071,Z2071⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7490,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u79 Z543 79),Z4476,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 Z1443 124),Z5467,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2247 44),(R (R Z6782 u68 68) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3093 124),Z7725,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,Z4833,Z968,Z968⟩,⟨(R u39 Z1782 39),(R (R Z5738 u32 32) u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2510 113),(R Z7008 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,Z3733,Z268,Z268⟩,⟨Z1140,(R Z5022 u12 12),Z1140,Z1140⟩,⟨Z1962,Z6252,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R Z7391 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1344,(R (R Z5341 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u109 Z2128 109),(R Z6600 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2953,Z7531,Z2953,Z2953⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4534 u32 32) u96 96),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1488 93),(R (R Z5533 u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2316 109),(R Z6808 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3181 u64 64),Z7755,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,Z4888,Z993,Z993⟩,⟨(R u44 Z1823 44),(R Z5960 u68 68),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2528 49),(R Z7127 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z289,Z3794,Z289,Z289⟩,⟨Z1167,Z5090,Z1167,Z1167⟩,⟨(R u39 Z1987 39),(R Z6344 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2770,(R Z7436 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z486,(R (R Z4270 u32 32) u96 96),Z486,Z486⟩,⟨Z1362,Z5376,Z1362,Z1362⟩,⟨Z2180,Z6681,Z2180,Z2180⟩,⟨(R u124 Z2986 124),Z7579,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4600,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5587 u32 32) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),(R Z6837 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,Z7789,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1009,(R Z4945 u12 12),Z1009,Z1009⟩,⟨Z1847,(R (R Z6028 u64 64) u68 68),Z1847,Z1847⟩,⟨Z2575,Z7238,Z2575,Z2575⟩⟩,⟨⟨(R Z321 u15 15),Z3857,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5131,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z2034 39),Z6420,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7462 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z506,Z4352,Z506,Z506⟩,⟨Z1402,Z5436,Z1402,Z1402⟩,⟨Z2215,(R Z6725 u68 68),Z2215,Z2215⟩,⟨(R u124 Z3030 124),Z7608,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4733 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z5632,Z1659,Z1659⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6858 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3319,Z7835,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,Z4799,Z930,Z930⟩,⟨Z1752,(R (R Z5712 u32 32) u96 96),Z1752,Z1752⟩,⟨(R Z2485 u80 80),(R Z6943 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1096 24),(R Z4997 u12 12),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z6192,Z1943,Z1943⟩,⟨Z2628,(R Z7331 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u24 Z369 24),Z3988,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1322,Z5313,Z1322,Z1322⟩,⟨(R (R Z2079 u103 103) u120 120),Z6552,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7497,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z547,(R (R Z4516 u32 32) u96 96),Z547,Z547⟩,⟨Z1453,Z5492,Z1453,Z1453⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R Z6787 u68 68) u80 80),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7733,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨Z980,(R (R Z4850 u32 32) u96 96),Z980,Z980⟩,⟨Z1799,(R (R Z5746 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R Z7015 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z273,Z3741,Z273,Z273⟩,⟨(R Z1144 u88 88),(R Z5040 u12 12),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z6280,Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R Z7400 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4084 u12 12),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5353,Z1349,Z1349⟩,⟨(R u44 Z2139 44),Z6616,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2969 u60 60),Z7541,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4547 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z5540 u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6813 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,(R Z7762 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,(R (R (R Z4910 u12 12) u32 32) u96 96),Z997,Z997⟩,⟨Z1828,(R Z5976 u68 68),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z7165,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1192,Z5095,Z1192,Z1192⟩,⟨(R u39 Z1995 39),Z6364,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2780,(R Z7444 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z492,Z4277,Z492,Z492⟩,⟨Z1370,Z5384,Z1370,Z1370⟩,⟨(R Z2185 u108 108),Z6692,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2990,Z7584,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z768 79),Z4620,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1536 93),(R (R Z5598 u32 32) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),(R Z6842 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R Z7796 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,(R Z4951 u12 12),Z1030,Z1030⟩,⟨(R (R Z1866 u68 68) u108 108),Z6060,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2587 49),(R Z7264 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5138 u32 32) u96 96),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6440,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2828,(R Z7466 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z510,Z4384,Z510,Z510⟩,⟨Z1408,Z5445,Z1408,Z1408⟩,⟨Z2232,(R (R Z6733 u68 68) u80 80),Z2232,Z2232⟩,⟨(R u124 Z3034 124),(R Z7622 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z883,(R Z4738 u12 12),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5642,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6872 u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3326,Z7844,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3405,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z4811,Z934,Z934⟩,⟨Z1757,(R (R Z5719 u32 32) u96 96),Z1757,Z1757⟩,⟨(R u49 Z2492 49),Z6954,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3684,Z247,Z247⟩,⟨(R u24 Z1108 24),(R (R (R Z5006 u12 12) u32 32) u96 96),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1949,Z6212,Z1949,Z1949⟩,⟨(R u124 Z2662 124),Z7364,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u24 Z373 24),(R (R Z4007 u32 32) u96 96),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1330,Z5317,Z1330,Z1330⟩,⟨Z2083,(R Z6568 u64 64),Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z7516,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4525 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1468 29),Z5508,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R Z6793 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7738,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R (R Z4857 u32 32) u96 96),Z984,Z984⟩,⟨(R Z1813 u103 103),Z5778,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),Z7031,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3762,Z281,Z281⟩,⟨Z1148,(R Z5046 u12 12),Z1148,Z1148⟩,⟨Z1973,(R Z6300 u80 80),Z1973,Z1973⟩,⟨Z2743,(R Z7409 u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4148 u32 32) u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,(R (R Z5364 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u44 Z2150 44),(R Z6628 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2975 124),(R Z7545 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z693,(R (R Z4552 u32 32) u96 96),Z693,Z693⟩,⟨Z1500,Z5552,Z1500,Z1500⟩,⟨Z2329,(R (R Z6817 u64 64) u68 68),Z2329,Z2329⟩,⟨Z3208,Z7771,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1001 24),(R Z4916 u12 12),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z1832 44),(R Z5996 u68 68),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2552 113),(R Z7199 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z297,Z3830,Z297,Z297⟩,⟨(R Z1196 u88 88),(R (R Z5104 u32 32) u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2000 39),Z6384,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2784 u120 120),(R Z7450 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z498,Z4294,Z498,Z498⟩,⟨Z1382,Z5401,Z1382,Z1382⟩,⟨Z2189,(R Z6705 u64 64),Z2189,Z2189⟩,⟨Z2999,Z7588,Z2999,Z2999⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4672,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5603 u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),(R (R Z6847 u64 64) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,Z7808,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z160,Z3637,Z160,Z160⟩,⟨(R Z1039 u68 68),(R Z4959 u12 12),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6084,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2591 49),(R Z7282 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3877,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z5143 u32 32) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 Z2044 56),Z6496,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7479 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4429,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1412,(R (R Z5454 u32 32) u96 96),Z1412,Z1412⟩,⟨(R Z2236 u108 108),(R Z6759 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3079 124),Z7628,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z907,(R Z4744 u12 12),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5656 u32 32) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),(R Z6876 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R Z7848 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z957,Z4817,Z957,Z957⟩,⟨Z1762,(R (R Z5732 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u113 Z2506 113),(R Z6970 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3725,Z262,Z262⟩,⟨Z1127,(R Z5014 u12 12),Z1127,Z1127⟩,⟨Z1956,Z6228,Z1956,Z1956⟩,⟨(R u124 Z2669 124),Z7383,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4024,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1337,Z5326,Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6588,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z7523,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,(R (R Z4529 u32 32) u96 96),Z594,Z594⟩,⟨(R u29 Z1483 29),Z5523,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),(R Z6801 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7743,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4869,Z989,Z989⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R Z7074 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3767,Z285,Z285⟩,⟨(R u24 Z1154 24),(R (R Z5077 u32 32) u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1978 39),(R Z6332 u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2750 56),(R Z7415 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z476,Z4184,Z476,Z476⟩,⟨Z1357,(R (R Z5371 u32 32) u96 96),Z1357,Z1357⟩,⟨Z2161,Z6668,Z2161,Z2161⟩,⟨Z2982,Z7559,Z2982,Z2982⟩⟩,⟨⟨Z714,Z4572,Z714,Z714⟩,⟨(R u29 Z1508 29),Z5571,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z6833 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u64 64),Z7785,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,(R Z4938 u12 12),Z1005,Z1005⟩,⟨(R u44 Z1836 44),(R Z6013 u68 68),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2556 113),Z7207,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3850,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1200,Z5109,Z1200,Z1200⟩,⟨Z2030,(R Z6400 u64 64),Z2030,Z2030⟩,⟨(R u56 Z2792 56),(R Z7455 u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z502,(R (R Z4328 u32 32) u96 96),Z502,Z502⟩,⟨Z1394,Z5421,Z1394,Z1394⟩,⟨(R u44 Z2198 44),(R Z6718 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3023 u60 60),(R Z7596 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R (R Z802 u12 12) u15 15) u32 32),Z4702,(R (R (R Z802 u12 12) u15 15) u32 32),(R (R (R Z802 u12 12) u15 15) u32 32)⟩,⟨(R u93 Z1592 93),Z5615,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),(R Z6852 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3302 124),(R Z7816 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3644,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1065,(R (R (R Z4968 u12 12) u32 32) u96 96),Z1065,Z1065⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6100 u64 64),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2605 113),Z7290,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z358,Z3881,Z358,Z358⟩,⟨(R u93 Z1292 93),Z5158,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6516,Z2048,Z2048⟩,⟨(R u56 Z2841 56),(R (R Z7485 u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4470 u32 32) u96 96),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R Z5459 u32 32) u96 96),(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R Z2240 u108 108),(R Z6774 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3085 124),Z7699,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z922,Z4761,Z922,Z922⟩,⟨Z1730,(R (R Z5662 u32 32) u96 96),Z1730,Z1730⟩,⟨(R u44 Z2442 44),(R (R Z6882 u64 64) u68 68),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38569 ok38569)
