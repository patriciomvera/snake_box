import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s42892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 972886381095862292) (lf 57349)) (node (lf 12416589991) (lf 1008901984982138926) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 810743596075876398) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 140754334040102) (lf 16443613413) (lf 16443613413))) (node (node (lf 40133852209159) (lf 3547567) (lf 1108004266595762212) (lf 40133852209159)) (node (lf 61026049777679) (lf 139648916504660) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1008911876090396736) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 140750777180230) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840614172431630340) (lf 3506545) (lf 1153029269094957112) (lf 83418980840614172431630340)) (node (lf 93091568025198314593222676) (lf 123156980039726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12617996332616565440534) (lf 738675560435449868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445818464107210014896) (lf 6124994647185017716744) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1286299) (lf 16107724912) (lf 9076861061328427384936) (lf 1286299)) (node (lf 12953526425) (lf 9371648634557661675544) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 1130531059751780372) (lf 8389369885) (lf 8389369885)) (node (lf 1040507) (lf 1153030365653811212) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3440927) (lf 9002803823975835500566) (lf 1597579)) (node (lf 828759099600830600) (lf 1135006073083625524) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1107982275759226928) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3375437) (lf 8781532975879558823974) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1144052852273938499) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 9298239987019668127816) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 1071984265065775208) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838675991) (lf 3473789) (lf 9076897063737167347768) (lf 5838675991)) (node (lf 31339772796967) (lf 112162400469046) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1062926486128656396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 7305658325498614562824) (lf 8389566549) (lf 8389566549))) (node (node (lf 532509) (lf 107212584943640) (lf 532509) (lf 532509)) (node (lf 2056347) (lf 9298077831044803428376) (lf 2056347) (lf 2056347)) (node (lf 1827031) (lf 118757658902550) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 7231862345302922264590) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 1108004265656238102) (lf 11074084997)) (node (lf 1417261) (lf 918839888039215168) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 9298059832039456702516) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 1130537659237564472) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835717) (lf 3440987) (lf 1153051258119880742) (lf 112711552835717)) (node (lf 12953460911) (lf 94568469331996) (lf 12953460911) (lf 12953460911)) (node (lf 1958111) (lf 698139315229851656) (lf 1958111) (lf 1958111)) (node (lf 140203773452463) (lf 1099009161364930670) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386017198226) (lf 10469531676) (lf 1153051260133146692) (lf 963870386017198226)) (node (lf 135802102669463) (lf 13422461000) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 792718756098211854) (lf 761939) (lf 761939)) (node (lf 7986896951) (lf 9002893888271801679880) (lf 7986896951) (lf 7986896951))) (node (node (lf 10773132750418740527108) (lf 918820090991370268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523358271) (lf 6641611587432091074604) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 882795697320525860) (lf 843843) (lf 843843)) (node (lf 9445881521099734106302) (lf 8707745986390446866446) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 9002839860469435924516) (lf 4764852231)) (node (lf 130304007577765) (lf 1144024264971190339) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 7896107283534492270646) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1107993270875504708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3309929) (lf 1062968271127281712) (lf 10134659219)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 138003205914632) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 7305550239107557474312) (lf 16175194349) (lf 16175194349))) (node (node (lf 84122774184073) (lf 13423370312) (lf 1153055658313941062) (lf 84122774184073)) (node (lf 35737953558553) (lf 17046683732) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 140754333843470) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365750) (lf 9003074032256896827400) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10847144912192639614982) (lf 918828892922937388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543153) (lf 8855301941074556616748) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1130500274633703462) (lf 1990819) (lf 1990819)) (node (lf 1157564759124213952) (lf 9076861011850404134926) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 1062968269248233492) (lf 77978150488493595035746308)) (node (lf 15637880999) (lf 1135002774548742190) (lf 15637880999) (lf 15637880999)) (node (lf 46734412161093) (lf 7896026214343152943150) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 882802294390292528) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989885655097350) (lf 3293509) (lf 1153052357497307172) (lf 1188989885655097350)) (node (lf 97318524510375) (lf 1135024766928781398) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 9298167925027583557696) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 129756868862060) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321931657349) (lf 3375481) (lf 1044953873154637880) (lf 86321931657349)) (node (lf 134702322573477) (lf 100067638165556) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 792718755963994124) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 8707538817509052563464) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329101) (lf 17046986878) (lf 9003083094431732973676) (lf 1946329101)) (node (lf 516139) (lf 9297933715856727310360) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 140747891441684) (lf 16980353229) (lf 16980353229)) (node (lf 2089211) (lf 9076861010750892507148) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3195173) (lf 8781478923887937257494) (lf 1089541)) (node (lf 1044936280432230536) (lf 864791194952532022) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821732469624815622) (lf 7527091336166825705524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 882806692436803640) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 8707755006783841157158) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 95667712540696) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758931085) (lf 9298167931624653324364) (lf 13758931085) (lf 13758931085)) (node (lf 13503584177088541573166) (lf 1108013062084804712) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 3691175943) (lf 3383707) (lf 8707755023276515573828) (lf 3691175943)) (node (lf 65424767508519) (lf 131953610063926) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1098963530625744908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 972874285662470152) (lf 7852433461) (lf 7852433461))) (node (node (lf 794689) (lf 1135014318682636312) (lf 794689) (lf 794689)) (node (lf 4362575901) (lf 8264916049926136627228) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818524) (lf 1062934734277804054) (lf 193520556818524) (lf 193520556818524)) (node (lf 2089087) (lf 1153011674090078222) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 9076861016248450646038) (lf 13221601413)) (node (lf 59926672416805) (lf 963875879145463872) (lf 59926672416805) (lf 59926672416805)) (node (lf 1477237857281687620) (lf 9371864822732938641460) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638257865) (lf 891820488761327684) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891447050372) (lf 3375457) (lf 1153055656166457382) (lf 918828891447050372)) (node (lf 16174686381) (lf 105563585773596) (lf 16174686381) (lf 16174686381)) (node (lf 16040845511) (lf 1130493675550572552) (lf 16040845511) (lf 16040845511)) (node (lf 1974385) (lf 140754334629998) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 11678277678) (lf 1153056757691367492) (lf 1253401)) (node (lf 135802505322663) (lf 138551887888456) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 891797947900542990) (lf 680011) (lf 680011)) (node (lf 7986667575) (lf 8707754990291166740488) (lf 7986667575) (lf 7986667575))) (node (node (lf 12148121765) (lf 1008892084880957468) (lf 12148121765) (lf 12148121765)) (node (lf 516143) (lf 8855220876281263800364) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 138003206144036) (lf 1925349) (lf 1925349)) (node (lf 141304359002353) (lf 8707754993589701623822) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 972885282657959972) (lf 9597689991)) (node (lf 1062946280693907620) (lf 1008918473160097859) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906181) (lf 9371846809433940754486) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 118760544624710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3244397) (lf 140751985311792) (lf 14161207443)) (node (lf 31339638579237) (lf 117659287601196) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 9002650693891923230728) (lf 17248952559) (lf 17248952559))) (node (node (lf 119307280507017) (lf 1335380) (lf 1099005866923688040) (lf 119307280507017)) (node (lf 3825639449) (lf 139652339056726) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 1130494775867523092) (lf 1663131) (lf 1663131)) (node (lf 9372058511608756486326) (lf 9076870015751124008968) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15503581351) (lf 1008900880973979692) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 8855337969871575646252) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 891803996086911014) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1153055654555844622) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1153052356423565332) (lf 1335429)) (node (lf 15637815461) (lf 878307492533633076) (lf 15637815461) (lf 15637815461)) (node (lf 97926681079912863791333380) (lf 7379562416274619760686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 118759068229680) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004103) (lf 3227975) (lf 9002803832771928522790) (lf 13490004103)) (node (lf 131403519221927) (lf 1135030264486920288) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601153092) (lf 9372081002112122585152) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007368015970476) (lf 138005085618292) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 1108004267937939512) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 12080283700) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 882790748511567884) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 7231862342004387381256) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321998758028) (lf 878287699444989976) (lf 1153055660864077932) (lf 86321998758028)) (node (lf 1564843) (lf 8264961083723387158552) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 1130494776001740822) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050675347548) (lf 1153056753933271052) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 8560172038198548529174) (lf 4630585349)) (node (lf 7181017131) (lf 963877534855512118) (lf 7181017131) (lf 7181017131)) (node (lf 127008023060679) (lf 864790090139303988) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 118759605100600) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 3473749) (lf 1062968270456193062) (lf 42334217805837)) (node (lf 1369129474381430828) (lf 109961363914776) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130305886822541) (lf 1144037459110920276) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 1071986464089030764) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 3506559) (lf 1071975471724216388) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 112163071557696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441666201) (lf 140747891376140) (lf 119311441666201) (lf 119311441666201)) (node (lf 138554908754148) (lf 8707691939896383438856) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 303139) (lf 783715955829489692) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 9371810766343270563868) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 1130538756467507222) (lf 141302345474265) (lf 141302345474265)) (node (lf 14093884496544365527102) (lf 8707610878401625505806) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 1153056754604359702) (lf 7231862348606289805445)) (node (lf 90673421238059478307651620) (lf 1135014321366990912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512069) (lf 9372080995515052818484) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 1044942876092203076) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3490145) (lf 9002839867066505691184) (lf 1171471)) (node (lf 1466419) (lf 117658213859356) (lf 1466419) (lf 1466419)) (node (lf 1843405) (lf 1130500272620437512) (lf 1843405) (lf 1843405)) (node (lf 62129722695729) (lf 140753998405750) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910025) (lf 13087703092) (lf 1098997069622706246) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 1044920335231418382) (lf 1810643) (lf 1810643)) (node (lf 140204310421719) (lf 1153030365385375752) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15369412773) (lf 1144000075715338268) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 810742496564248620) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130533259848810532) (lf 1925351) (lf 1925351)) (node (lf 141304358904001) (lf 1071975468100337678) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 8707755005684329529380) (lf 10134610055)) (node (lf 1433647) (lf 1135019264605519939) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 9371954895824997842998) (lf 14564270217) (lf 14564270217)) (node (lf 132507057873069) (lf 1062958374113345606) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 15944596496403) (lf 3244399) (lf 9003083061446384140336) (lf 15944596496403)) (node (lf 31339638464533) (lf 139649520484396) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200348022960848916) (lf 1130537656016338952) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16175177961) (lf 6124985639985762959368) (lf 16175177961) (lf 16175177961))) (node (node (lf 119309428007061) (lf 14362894422) (lf 1099008065946943596) (lf 119309428007061)) (node (lf 12416639157) (lf 138554572243056) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 1130504671472320532) (lf 6510321741) (lf 6510321741)) (node (lf 7852597305) (lf 8707502790911056789516) (lf 7852597305) (lf 7852597305))) (node (node (lf 100617059360903) (lf 1135014320024813612) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922744) (lf 8265060173910305767468) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 1153003977911222292) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 7305658333195195957270) (lf 1335431)) (node (lf 12416589961) (lf 1008905283517022260) (lf 12416589961) (lf 12416589961)) (node (lf 918844288368394372) (lf 8855337970971087274030) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986864231) (lf 1062946279485440048) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490135177) (lf 3408201) (lf 1153022670817132582) (lf 13490135177)) (node (lf 131403384938639) (lf 1135039055815114819) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 1135017065582329928) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574827) (lf 17181638779) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 810733704834072708) (lf 3375485) (lf 9076861034940148318264) (lf 810733704834072708)) (node (lf 1098979476296319124) (lf 138550545711156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 138003205947404) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566579) (lf 8781388844198808289288) (lf 8389566579) (lf 8389566579))) (node (node (lf 188431) (lf 864774695634100248) (lf 1153056760509939822) (lf 188431)) (node (lf 1466523) (lf 864774696976515096) (lf 1466523) (lf 1466523)) (node (lf 1040479) (lf 882790749182656534) (lf 1040479) (lf 1040479)) (node (lf 114852565098911132447113276) (lf 8707538820807587446798) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 972886381230080022) (lf 4630683653)) (node (lf 11745452171) (lf 1144014371850010678) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 7527172400960118521908) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 1062950677531951160) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 3424599) (lf 140751985229862) (lf 95118293049483)) (node (lf 1369155863667154988) (lf 123155503644696) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1663119) (lf 9372081028500401651824) (lf 1663119) (lf 1663119)) (node (lf 16175194287) (lf 1108015261108060268) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 10939990040) (lf 8707908145663846449220) (lf 118209782145171)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311374549144) (lf 1130485979371716622) (lf 119311374549144) (lf 119311374549144)) (node (lf 1135041812513980596) (lf 7305793433487435923464) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1400995) (lf 819740898585133084) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9371846795140289593372) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 747687708499165220) (lf 843877) (lf 843877)) (node (lf 141304358887647) (lf 1153018271159943182) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 1153012775078117412) (lf 2617319431)) (node (lf 97318390292621) (lf 963880284506996808) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 8265006136212335362102) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 1071964473856475204) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3309923) (lf 1153029268558086192) (lf 11745222795)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 1974497) (lf 1130511267736879112) (lf 1974497) (lf 1974497)) (node (lf 1657386792662138928) (lf 5534662808028219293704) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3825410069) (lf 12885450816) (lf 9003074066341757288518) (lf 3825410069)) (node (lf 1515577) (lf 14362001492) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 1130534357884059662) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 1098997065461956616) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 810742501865848876) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 7379517379178834346028) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130538757407031332) (lf 1990891) (lf 1990891)) (node (lf 141304224555201) (lf 8707908115977032499214) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 1044953871812460580) (lf 13355901063)) (node (lf 61026184060967) (lf 123151745450051) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181279307) (lf 9371846814931498893376) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091621) (lf 1098987171132375110) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 3408241) (lf 1153055656837546032) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 109962840309806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509764628) (lf 140754333794312) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248952553) (lf 8707529810309797806088) (lf 17248952553) (lf 17248952553))) (node (node (lf 972878684850667668) (lf 15033983072) (lf 140753462034542) (lf 972878684850667668)) (node (lf 12416639129) (lf 6715317487938654404632) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 1130512368053829652) (lf 8389369941) (lf 8389369941)) (node (lf 1693418338862825528) (lf 1153018271025725452) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 11879637157) (lf 900827139535339566) (lf 11879637157) (lf 11879637157)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 8707691946493453205524) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 8707754996888236507156) (lf 90117)) (node (lf 11879637129) (lf 1080959579020197934) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 828759098861748272) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188963496369373188) (lf 3178821) (lf 140751985213476) (lf 1188963496369373188)) (node (lf 91276186993368266130636814) (lf 139646433132611) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 1080969471202066496) (lf 1925323) (lf 1925323)) (node (lf 139104127590605) (lf 140754334302278) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321931657363) (lf 3506547) (lf 972886383511781432) (lf 86321931657363)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 1130493675819008012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1990771) (lf 7231799291609604079624) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 16912769148) (lf 1153051262549065832) (lf 1269907)) (node (lf 499763) (lf 6420241640352802766872) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 1062934734143586324) (lf 15101305037) (lf 15101305037)) (node (lf 1007731) (lf 1044953870201847820) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1153018271696814102) (lf 1335443)) (node (lf 1044936280432230564) (lf 1135006070465912884) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736550504451858498) (lf 9298239972726016966702) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1130538758212337712) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3391821) (lf 9076680881059448520742) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1144052856904466556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 9372081006510169096264) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 1130534363923857512) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447000599) (lf 3506557) (lf 1153055657374416952) (lf 47832447000599)) (node (lf 31339772796951) (lf 12214501430) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 972868788104249352) (lf 8389566517) (lf 8389566517))) (node (node (lf 794653) (lf 1008895936929988632) (lf 794653) (lf 794653)) (node (lf 1126004372394033306) (lf 8265105198911463276568) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 17114587351) (lf 138003206029334) (lf 17114587351) (lf 17114587351)) (node (lf 1153060609606975708) (lf 7305649321597894688782) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221568645) (lf 3440941) (lf 140751985098774) (lf 13221568645)) (node (lf 26941055131685) (lf 918839882200670272) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 9371846808334429126708) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1130538758749208632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552966797) (lf 3473755) (lf 9076870032243798425638) (lf 112711552966797)) (node (lf 16174686383) (lf 95667980976156) (lf 16174686383) (lf 16174686383)) (node (lf 1826959) (lf 698140414741495816) (lf 1826959) (lf 1826959)) (node (lf 16040911023) (lf 1130537662861443182) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 9003083072441500418116) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 117661166649416) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 1130504671069667342) (lf 761931) (lf 761931)) (node (lf 8523800679) (lf 9076680864566774104072) (lf 8523800679) (lf 8523800679))) (node (node (lf 10773348927599370608674) (lf 85767544659996) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228309039) (lf 7084333445201925619756) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 891802896575283236) (lf 843811) (lf 843811)) (node (lf 9445881521099733975230) (lf 8781532962685419290638) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 9076626836764408348708) (lf 2617434119)) (node (lf 130304007577741) (lf 1144024269602144328) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270277) (lf 8265042165009354391606) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1130538759554515012) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3342697) (lf 1071975470382039088) (lf 12013707411)) (node (lf 16308920467) (lf 109962706092076) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 972855593964519432) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094462613) (lf 13691543628) (lf 1153056757825585222) (lf 101715094462613)) (node (lf 4362543159) (lf 123159664394326) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 698140415546802196) (lf 2056403) (lf 2056403)) (node (lf 1144050111280234678) (lf 9076861008551869251592) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811120685952352403462) (lf 918841537910636588) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 9298023798844391161900) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8929278100447367282850) (lf 1130504672680280102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157564758318907584) (lf 1153051256509267982) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 9003056024455457079316) (lf 1106053)) (node (lf 15637733513) (lf 1144009973803499566) (lf 15637733513) (lf 15637733513)) (node (lf 42336097181701) (lf 8264961095818015064110) (lf 42336097181701) (lf 42336097181701)) (node (lf 15369543845) (lf 1130511270421233712) (lf 15369543845) (lf 15369543845))) (node (node (lf 1188989885655097348) (lf 3342661) (lf 1153055656032239652) (lf 1188989885655097348)) (node (lf 131403519221931) (lf 1144031961552699459) (lf 131403519221931) (lf 131403519221931)) (node (lf 42336231399437) (lf 9371954901322555981888) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 138004548747372) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339658901) (lf 3408249) (lf 1062968271664152632) (lf 99516339658901)) (node (lf 134702322573461) (lf 105565196386356) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 1130500272888872972) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 8781325793804024987656) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537050976269) (lf 17046683715) (lf 9076870070726705397868) (lf 33537050976269)) (node (lf 417835) (lf 7084333434206809341976) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 140754333892628) (lf 14832738461) (lf 14832738461)) (node (lf 2056435) (lf 1153051256375050252) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3227941) (lf 9076626829067826954262) (lf 872488965)) (node (lf 1044936280432214152) (lf 878307492667850806) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736550504384708614) (lf 8264961099116549947444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1130511270958104632) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3375445) (lf 8781541983078813581350) (lf 1155085)) (node (lf 62125695688749) (lf 98966247473176) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906611405) (lf 9372026965513663807564) (lf 15906611405) (lf 15906611405)) (node (lf 13503584177088541540398) (lf 1130538761970434152) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5838921751) (lf 3408255) (lf 1153030369411907652) (lf 5838921751)) (node (lf 65424767508503) (lf 138550679928886) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1130537656284774412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 8707655911099364409352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6510092317) (lf 1143997876692082712) (lf 6510092317) (lf 6510092317)) (node (lf 8389140541) (lf 8855220867485170778140) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 1071941933532561430) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902529118) (lf 7231871352502177021966) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 1153051257046138902) (lf 11074183301)) (node (lf 59926672416781) (lf 1008911880586788928) (lf 59926672416781) (lf 59926672416781)) (node (lf 1477220814650114056) (lf 1008905279020630068) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175145189) (lf 1130512371275055172) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828892453707914) (lf 3408225) (lf 972878686393401392) (lf 918828892453707914)) (node (lf 132504104607917) (lf 109961632350236) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040648847) (lf 747682759421771784) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 1130538762775740532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910037) (lf 13087653934) (lf 1044953874094161990) (lf 1677910037)) (node (lf 135801968320663) (lf 139651399532616) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007699) (lf 1130512367651176462) (lf 1007699) (lf 1007699)) (node (lf 69826975260727) (lf 8781541966586139164680) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11611185285) (lf 1008913529384468508) (lf 11611185285) (lf 11611185285)) (node (lf 8523341871) (lf 9371729710346070769708) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1044925283906158628) (lf 1990885) (lf 1990885)) (node (lf 141304359002337) (lf 1153030365788028942) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 8707745998485074772004) (lf 10134560903)) (node (lf 1062946280693907596) (lf 1080976071694614604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119310502109321) (lf 8265105215404137693238) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792233005) (lf 138003206422598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 3309933) (lf 9003074054247129382960) (lf 14161436819)) (node (lf 64325255864371) (lf 123156845821996) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089988771729391762) (lf 1071941932593037320) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419363505) (lf 9076437670186895654920) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119309428007063) (lf 688195) (lf 1108013066178445416) (lf 119309428007063)) (node (lf 4362543129) (lf 131956428636256) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 792718756500865044) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7986913385) (lf 1153052355618258952) (lf 7986913385) (lf 7986913385))) (node (node (lf 12282290311) (lf 1080958479508570156) (lf 12282290311) (lf 12282290311)) (node (lf 141300197695665) (lf 9298059827641410191404) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 1130512369261789222) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1153056754067488782) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 7231862349700968775702) (lf 1597573)) (node (lf 12416491657) (lf 98966985932852) (lf 12416491657) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 9371810776238875213870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 138003206242352) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268778629) (lf 3293511) (lf 9076590809066900946982) (lf 10268778629)) (node (lf 96218744414351) (lf 1144037461594194016) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 8855355999663247949896) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298226494919463764140) (lf 135254427000950) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 702645114753925252) (lf 3539321) (lf 9003056044246666379320) (lf 702645114753925252)) (node (lf 134702322458773) (lf 117659824472116) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 891797947766325260) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 7305649318299359805448) (lf 16309182643) (lf 16309182643))) (node (node (lf 120956816408724) (lf 783715955561054232) (lf 1153056760375722092) (lf 120956816408724)) (node (lf 1564827) (lf 9371765728147973521432) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 792718756635082774) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 6124994650483552600078) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 8707745990788493377558) (lf 2483134469)) (node (lf 11745468587) (lf 1008906383028650038) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 138003206307896) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997285959254020) (lf 3539285) (lf 1071975469710950438) (lf 9887652997285959254020)) (node (lf 11216124835161333678124) (lf 112160387203096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854107422429315212) (lf 1144052852273938516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 1130534364192292972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834823) (lf 3539327) (lf 1098997069488488516) (lf 100615582834823)) (node (lf 93696104730989123407855654) (lf 12885590080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622395033) (lf 140754333827084) (lf 123709622395033) (lf 123709622395033)) (node (lf 1135041812513980596) (lf 8781478916191355863048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 319523) (lf 878297595318222876) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 900805693018800156) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 140747891458070) (lf 17248821469) (lf 17248821469)) (node (lf 115457101795695841518534718) (lf 1153012773601722382) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3309873) (lf 7231871364596804927524) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1144021520621748288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 7379562420672666271798) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1130531062973005892) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 3514795) (lf 9076626843361478115376) (lf 3154239499)) (node (lf 3691421747) (lf 123155772080156) (lf 3691421747) (lf 3691421747)) (node (lf 1974477) (lf 828747552714588168) (lf 1974477) (lf 1974477)) (node (lf 1657386792662171752) (lf 140754334695542) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3825410071) (lf 12215148598) (lf 1108004268877463622) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 131955086458956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 1130531059349127182) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 1044953869933412360) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 783720904101576748) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 8855247897879028072492) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887)) (node (lf 141304358772929) (lf 1098997065864609806) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 8781541981979301953572) (lf 11208351879)) (node (lf 26941189349415) (lf 1135019269370642508) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012041) (lf 900825484228100160) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639757) (lf 1130533262130511942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004465171) (lf 3285391) (lf 9076870037741356564528) (lf 29139004465171)) (node (lf 64325255864357) (lf 98967723868206) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879316) (lf 1107970729612066824) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856689) (lf 7231790284410349322248) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119309428007049) (lf 15033172003) (lf 1108015265201700972) (lf 119309428007049)) (node (lf 101717107974297) (lf 139654083887216) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402717) (lf 882790749048438804) (lf 8389402717) (lf 8389402717)) (node (lf 206716105818216) (lf 8707538819708075819020) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 127005875364007) (lf 1144008874291871788) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922736) (lf 9298077842039919706156) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 972874286467776532) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 972868789043773462) (lf 1597575)) (node (lf 15637881009) (lf 1008905279020490804) (lf 15637881009) (lf 15637881009)) (node (lf 8412634141899923931268) (lf 9298059828740921819182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1071953478740197424) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 3424585) (lf 7305793449980110340134) (lf 900803497552822404)) (node (lf 7010555477762724118670) (lf 1135039060579942512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285601103884) (lf 8855446071655795523656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856929839) (lf 17181925592) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 810733705035423876) (lf 3391869) (lf 1153051259327840312) (lf 810733705035423876)) (node (lf 1098977826827436180) (lf 139650057355316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164759) (lf 1044920335097200652) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679253) (lf 9002749773083725561864) (lf 7852679253) (lf 7852679253))) (node (node (lf 778255) (lf 864780748853870616) (lf 1153056760912593012) (lf 778255)) (node (lf 2056371) (lf 7896071238244798824472) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130511268676403222) (lf 15101321431) (lf 15101321431)) (node (lf 141304224719085) (lf 8781325797102559870990) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3309863) (lf 1153030366324899862) (lf 4630814725)) (node (lf 15772016811) (lf 1144014369366499382) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 900818887158333492) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 1130533261190987832) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 3490135) (lf 8781713119864653971494) (lf 112710479093899)) (node (lf 11879702701) (lf 131951596797976) (lf 11879702701) (lf 11879702701)) (node (lf 1827015) (lf 107762542403652) (lf 1827015) (lf 1827015)) (node (lf 17114718443) (lf 1108015258960576620) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145159) (lf 10201096216) (lf 1153049061109858372) (lf 118209782145159)) (node (lf 105015777091751) (lf 138551351017536) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905540248) (lf 738675560569667598) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 138554908639412) (lf 972885280778911752) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1466531) (lf 864776894858919964) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 918820091528314908) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 1130494776941264932) (lf 876645) (lf 876645)) (node (lf 141304358887615) (lf 972878684111699982) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 972874287541518372) (lf 4764803079)) (node (lf 95119232770189) (lf 1080973874818842696) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512009) (lf 9298023804341949300790) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1130534361507938372) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 3342691) (lf 972886382974910512) (lf 11745222791)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 15101173961) (lf 891797947497889800) (lf 15101173961) (lf 15101173961)) (node (lf 1657386792527921200) (lf 6051171642093026263048) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 31337759285257) (lf 13087801408) (lf 9076861042636729712710) (lf 31337759285257)) (node (lf 35737953558581) (lf 15033172052) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 1098963530759962638) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 1108004264716713992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10846928735012479320070) (lf 810742495423397932) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1144019871287656622) (lf 7527091331768779194412) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925315) (lf 140748495478820) (lf 1925315) (lf 1925315)) (node (lf 141303419248833) (lf 1153049057485979662) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 1062968270321975332) (lf 13356032135)) (node (lf 61026184060943) (lf 138549404860500) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328511995280900106) (lf 918839882737614912) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823917) (lf 1130537660177088582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801155093) (lf 3441009) (lf 1153056756349190192) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 698136016963354636) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 8781316786604770230280) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969822186296669536392) (lf 16107044899) (lf 1108019663248212084) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 7379400274593406222360) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 118757658886164) (lf 6241820701) (lf 6241820701)) (node (lf 206716105719864) (lf 972878683977482252) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 12416508069) (lf 918829992434565166) (lf 12416508069) (lf 12416508069)) (node (lf 614467) (lf 9298167914032467279916) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 1153022669609173012) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 1153030366190682132) (lf 155653)) (node (lf 15637815463) (lf 1080959575597277230) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 7379517380278345973806) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 828759096714264624) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989884648439812) (lf 3195205) (lf 9076861023945032040484) (lf 1188989884648439812)) (node (lf 91277957943850287122169894) (lf 1080981565829988419) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 1135012667535818816) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 127557845606504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190675) (lf 3211639) (lf 9002902921859335503928) (lf 99516071190675)) (node (lf 101716973740181) (lf 138550143057966) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 747682759690207244) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986896979) (lf 7305586267904576503816) (lf 7986896979) (lf 7986896979))) (node (node (lf 1269899) (lf 16912449603) (lf 1153055660595642472) (lf 1269899)) (node (lf 1007677) (lf 7527046284777389129752) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 1071941933398343700) (lf 16980386013) (lf 16980386013)) (node (lf 1007723) (lf 1062968268711362572) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1597587) (lf 3211553) (lf 7231952421693516349462) (lf 1597587)) (node (lf 1044931881714614408) (lf 1144013272338382900) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12027664485213765386246) (lf 9372026949020989390894) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 140749300785200) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3440973) (lf 1153029267886997542) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 85772107743256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738501) (lf 1008918473160163404) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 1099005862830047336) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3691175955) (lf 3539325) (lf 1153056756886061112) (lf 3691175955)) (node (lf 65424767508531) (lf 117659958689846) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 1071941932861472780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 9002758780282980319240) (lf 7852564565) (lf 7852564565))) (node (node (lf 532505) (lf 1008889885857701912) (lf 532505) (lf 532505)) (node (lf 4362575925) (lf 9371909843336049639448) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 1044920335768289302) (lf 2089183) (lf 2089183)) (node (lf 1153060609606910172) (lf 972867688995258382) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 8707908120375079010326) (lf 10000375941)) (node (lf 24741897609229) (lf 918841539252813888) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 8855355988668131672116) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 140749837656120) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774704907278172292) (lf 3490139) (lf 1153052357631524902) (lf 774704907278172292)) (node (lf 132504104607919) (lf 98966515908636) (lf 132504104607919) (lf 132504104607919)) (node (lf 1958031) (lf 1130485978969063432) (lf 1958031) (lf 1958031)) (node (lf 17114718383) (lf 1130538762373087342) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386017198214) (lf 11544059948) (lf 1153052359644790852) (lf 963870386017198214)) (node (lf 135801968418983) (lf 123158724870216) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 882790748645785614) (lf 778323) (lf 778323)) (node (lf 8523800663) (lf 1153029265873731592) (lf 8523800663) (lf 8523800663))) (node (node (lf 10773348923200854310916) (lf 107212853379100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516151) (lf 7527055302971760164908) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099197104318) (lf 1153029266276384782) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 1153022670682914852) (lf 4764917767)) (node (lf 130303739076749) (lf 112155823800387) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 8855337975369133785142) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 140750642962500) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3391851) (lf 1098997068146311216) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 1130531058946473992) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363561) (lf 8707502788712033533960) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 119307280507029) (lf 13690830915) (lf 1062977069904658536) (lf 119307280507029)) (node (lf 3825655833) (lf 131955757547606) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 738675560972320788) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 1153051256106614792) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12282355879) (lf 94568939421740) (lf 12282355879) (lf 12282355879)) (node (lf 106115691389105) (lf 7527172396562072010796) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 882796796832153638) (lf 1876069) (lf 1876069)) (node (lf 1157563658807279808) (lf 1153052356020912142) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1153049057888632852) (lf 1138821)) (node (lf 12416589989) (lf 819754099167117364) (lf 12416589989) (lf 12416589989)) (node (lf 55531042086981) (lf 8855256906177794457646) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 891809493645049904) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268778631) (lf 3162439) (lf 6789194543922755797030) (lf 10268778631)) (node (lf 105015240155303) (lf 1080987063388209219) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551710733) (lf 9298239982621621616704) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368016167084) (lf 130856380489838) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516071190661) (lf 3424633) (lf 1071975470918910008) (lf 99516071190661)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 828747552983023628) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662515) (lf 1153003977105915912) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038557708) (lf 17047249022) (lf 1153052362329145452) (lf 10478164998020038557708)) (node (lf 11585104751533025017898) (lf 7084369463003828371480) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181)) (node (lf 2056427) (lf 1153052355886694412) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1153022669743390742) (lf 1409359877)) (node (lf 1400875) (lf 900827140072210486) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 7379562419573154644020) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 891813891691561016) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 3391829) (lf 1153030367398641702) (lf 24740957888523)) (node (lf 62126769446959) (lf 100065759117336) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832738445) (lf 9372081008709192351820) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735787) (lf 140753058881640) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 1044953873959944260) (lf 84023517546404981246148614)) (node (lf 65424633258023) (lf 139650191573046) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509769) (lf 1107970729880502284) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 1153018270757289992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6510092313) (lf 774704902311346204) (lf 6510092313) (lf 6510092313)) (node (lf 4094074925) (lf 7379508363183486566428) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1130534358420930582) (lf 17248821471) (lf 17248821471)) (node (lf 14093884496544902529086) (lf 7305658328797149446158) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221666949) (lf 3178801) (lf 1153052356557783062) (lf 13221666949)) (node (lf 59926403915789) (lf 1008911876090257472) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477237857281687560) (lf 9298167918430513791028) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15638241481) (lf 118760410406980) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 8707691961886615994416) (lf 7527046286980775231620)) (node (lf 16174817457) (lf 112160655638556) (lf 16174817457) (lf 16174817457)) (node (lf 1071978770662473870) (lf 1130494775062216712) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946225) (lf 140753864188020) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13745439023113) (lf 12080930868) (lf 1062968272603676742) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 13690896460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844770111562) (lf 118757658837006) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69826975031351) (lf 9002902895471056437256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15369347237) (lf 1080949679992627228) (lf 15369347237) (lf 15369347237)) (node (lf 1040447) (lf 7379508371979579588652) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 1130531060825522212) (lf 1876163) (lf 1876163)) (node (lf 141304359002305) (lf 1044953870336065550) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 1153029267752779812) (lf 11208302727)) (node (lf 1062944631225090188) (lf 1080976073842098252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 8855401025763917086774) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 1044943975603830854) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 9076861030542101807152) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 131952938975276) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 1130534357481406472) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194289) (lf 1152999579059339272) (lf 16175194289) (lf 16175194289))) (node (node (lf 101715094446217) (lf 1597524) (lf 140753059381352) (lf 101715094446217)) (node (lf 11511056563710617616408) (lf 138553498501216) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810525) (lf 1130500273425743892) (lf 1810525) (lf 1810525)) (node (lf 7986913337) (lf 1153055654153191432) (lf 7986913337) (lf 7986913337))) (node (node (lf 15503646887) (lf 1080971124496269356) (lf 15503646887) (lf 15503646887)) (node (lf 106115624272048) (lf 9371846803936382615596) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258149) (lf 118758397141030) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 972859992816402452) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 972867689532129302) (lf 1138823)) (node (lf 15637880997) (lf 107214463991860) (lf 15637880997) (lf 15637880997)) (node (lf 97926681115943859833552900) (lf 7527172397661583638574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1044931880975925296) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3342663) (lf 1153018272770555942) (lf 110511187370117)) (node (lf 131403384971431) (lf 1144037459110920259) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124496039062568972) (lf 1008916274136907848) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298240007367613317292) (lf 138005219836022) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 810733705035423890) (lf 3187075) (lf 1153049060304551992) (lf 810733705035423890)) (node (lf 828761849185206420) (lf 123157382692916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415255) (lf 1130512367516958732) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 972867688592605192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 120956816408716) (lf 810731500307120152) (lf 9076897093423981297774) (lf 120956816408716)) (node (lf 2056383) (lf 7379562404179991855128) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 1130500273559961622) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675216444) (lf 7231799294908138962958) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 9076680872263355498518) (lf 4630618117)) (node (lf 11611234443) (lf 1080963977066709046) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 9298023803242437673012) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1044936279022436408) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474035109892) (lf 3359063) (lf 1098997067475222566) (lf 9887797112474035109892)) (node (lf 1369155862660497452) (lf 10201235480) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1663175) (lf 9298240000213807661152) (lf 1663175) (lf 1663175)) (node (lf 17114734831) (lf 1099008061853302892) (lf 17114734831) (lf 17114734831))) (node (node (lf 118207768879239) (lf 107214463729699) (lf 1108004268743245892) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 117660629778496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 698139315632504846) (lf 123159866687688) (lf 123159866687688)) (node (lf 138554908754100) (lf 9002839845076273135624) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1351843) (lf 810737553593761820) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 8265042150715703230492) (lf 8389107757) (lf 8389107757)) (node (lf 17248821465) (lf 140747555692566) (lf 17248821465) (lf 17248821465)) (node (lf 141304358953199) (lf 972874286065123342) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1006706695) (lf 3375413) (lf 7305658340891777351716) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 918844288233209928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147973) (lf 7527136373262611120182) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239495) (lf 3162467) (lf 1153022671488221232) (lf 3154239495)) (node (lf 3691405331) (lf 131951865233436) (lf 3691405331) (lf 3691405331)) (node (lf 1843401) (lf 1130504670667014152) (lf 1843401) (lf 1843401)) (node (lf 13577312605488510992432) (lf 8707493781512778776584) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 31337759301641) (lf 13087719478) (lf 140751985492038) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 138552156323916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 1062968268442927112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 783720897659125804) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1098968479434702884) (lf 1892547) (lf 1892547)) (node (lf 141304224686305) (lf 1108004265119367182) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 9002902910864219226148) (lf 13355835527)) (node (lf 61026184060971) (lf 1144026463994478659) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906121) (lf 8265042170506912530496) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 1071965573368102982) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509587) (lf 3342703) (lf 1153052358302613552) (lf 46731190509587)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308434414017740820) (lf 1130538755527983112) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248952557) (lf 7305577260705321746440) (lf 17248952557) (lf 17248952557))) (node (node (lf 828746454143238280) (lf 15033720928) (lf 140753327816812) (lf 828746454143238280)) (node (lf 12953526455) (lf 139654889193596) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1130511268542185492) (lf 6510321693) (lf 6510321693)) (node (lf 1693418338862825528) (lf 972867688861040652) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 127005338427527) (lf 810743601377476654) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441873584) (lf 9371864818334892130348) (lf 140750441873584) (lf 140750441873584)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 1153018271562596372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 1153012774138593302) (lf 1204363)) (node (lf 15637815433) (lf 1080962877555081268) (lf 15637815433) (lf 15637815433)) (node (lf 1026930679425286276) (lf 9371846805035894243374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1098975076504469552) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3457353) (lf 972885282792177702) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 1144046257687216240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980293) (lf 9298167929425630068808) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574823) (lf 1062977065811017832) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 3416479) (lf 9003083065844430651448) (lf 1237015)) (node (lf 1098979476296204436) (lf 105565330604086) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653068487) (lf 1130531059214909452) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852679221) (lf 1153011673687425032) (lf 7852679221) (lf 7852679221))) (node (node (lf 1288081174635397134) (lf 864774695835664408) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1400987) (lf 9298023787849274884120) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 891797948437413910) (lf 1843423) (lf 1843423)) (node (lf 141304224719069) (lf 1153003977508569102) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 1044953870872936470) (lf 9463472261)) (node (lf 15771984011) (lf 1144021519950659638) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161895) (lf 1071957876786708536) (lf 7584161895) (lf 7584161895))) (node (node (lf 95118293049477) (lf 3359067) (lf 9003074048749571244070) (lf 95118293049477)) (node (lf 106114751783085) (lf 138548666662936) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958087) (lf 698134917183275016) (lf 1958087) (lf 1958087)) (node (lf 16040943791) (lf 1130538762238869612) (lf 16040943791) (lf 16040943791))) (node (node (lf 819738705199775878) (lf 13087473688) (lf 9003074065242245660740) (lf 819738705199775878)) (node (lf 101717107859607) (lf 139650862661696) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866572952) (lf 747682759824424974) (lf 123159866572952) (lf 123159866572952)) (node (lf 2023543) (lf 8707745983091911983112) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 878307490923020316) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 8855355975473992138780) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 792723704772952100) (lf 827459) (lf 827459)) (node (lf 140204310388927) (lf 1153022669206519822) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1543626759) (lf 3522869) (lf 1153018272636338212) (lf 1543626759)) (node (lf 130303739125901) (lf 1135017070347386952) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 9371810780636921724982) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 1098986071620747332) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3178857) (lf 1153030368069730352) (lf 95667109314694)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 16175079629) (lf 1130512367248523272) (lf 16175079629) (lf 16175079629)) (node (lf 132507192107241) (lf 6124958618387998687240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410057) (lf 13423108168) (lf 1153051260267364422) (lf 3825410057)) (node (lf 31339772813337) (lf 16107044948) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1130537656418992142) (lf 2056415) (lf 2056415)) (node (lf 135805189939383) (lf 140751984984072) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10847144912193109418018) (lf 819749701120606252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 140754334023716) (lf 1925283) (lf 1925283)) (node (lf 1157564759124345056) (lf 8781713106670514438158) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 1071975469576732708) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 138546787287107) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 8265060184905422045248) (lf 1679563) (lf 1679563)) (node (lf 139104396091597) (lf 1107994370387132486) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190509573) (lf 3457393) (lf 972885284000137272) (lf 46731190509573)) (node (lf 93091568007182266614972436) (lf 11677630510) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65426780905495) (lf 698139315498287116) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175145137) (lf 1153002877594271752) (lf 16175145137) (lf 16175145137))) (node (node (lf 972878684850667656) (lf 16107462768) (lf 140753864687732) (lf 972878684850667656)) (node (lf 106115288703129) (lf 702645110390882328) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 138003206012948) (lf 8389369933) (lf 8389369933)) (node (lf 206715971502136) (lf 972885281047347212) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 11208532105) (lf 918841538044854318) (lf 11208532105) (lf 11208532105)) (node (lf 680003) (lf 9372026947921477763116) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1130537658029604902) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 972885281584218132) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 1044953870738718740) (lf 90119)) (node (lf 12416508041) (lf 1080971124630487086) (lf 12416508041) (lf 12416508041)) (node (lf 1613893) (lf 7527091332868290822190) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1130504673351368752) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143286557491204) (lf 3227973) (lf 1153051257985663012) (lf 9740205143286557491204)) (node (lf 91277957943850287122169870) (lf 1135024762163740739) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 1144019866924777536) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 138004280311912) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626131) (lf 3252619) (lf 1153030368606601272) (lf 99516339626131)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1130494775330652172) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395719213236274) (lf 972859992011096072) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286173) (lf 16913031292) (lf 1153056760107286632) (lf 1286173)) (node (lf 516147) (lf 8264916047727113371672) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1098963531162615828) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 8781713105571002810380) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 972878684648570902) (lf 7158066364012550996100)) (node (lf 1044936279761125512) (lf 1144021519816441908) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736542807803314182) (lf 7379517383576880857140) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 140754334122032) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3457357) (lf 972886382303821862) (lf 11476787339)) (node (lf 1450033) (lf 94568200896536) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 8855446073854818779212) (lf 15906480325) (lf 15906480325)) (node (lf 13503521126143666995246) (lf 1130537662458789992) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838659603) (lf 3359103) (lf 972886384317087812) (lf 5838659603)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1130534357749841932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 1153012773199069192) (lf 7852564533) (lf 7852564533))) (node (node (lf 794649) (lf 1134990677303123992) (lf 794649) (lf 794649)) (node (lf 4362575917) (lf 7527046286976412385308) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130531059885998102) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 8781388847497343172622) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3506477) (lf 1153049058022850582) (lf 11074117765)) (node (lf 26941055082509) (lf 107215269298240) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 140754334187576) (lf 16175145191) (lf 16175145191))) (node (node (lf 918820095354028164) (lf 3318163) (lf 9076897053841562697766) (lf 918820095354028164)) (node (lf 12953460909) (lf 100066027552796) (lf 12953460909) (lf 12953460909)) (node (lf 16040681671) (lf 738675560167014408) (lf 16040681671) (lf 16040681671)) (node (lf 9372026984762366017710) (lf 140753461534830) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870385950048390) (lf 13087637548) (lf 1153055658179723332) (lf 963870385950048390)) (node (lf 105015642742935) (lf 131954818023496) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 1130511268139532302) (lf 778315) (lf 778315)) (node (lf 8523800631) (lf 972886380290555912) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773348927598900822020) (lf 963856087936163868) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 8264925065921484406828) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 118758262923300) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 972886380693209102) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 7305793448880598712356) (lf 4765048839)) (node (lf 792728653582860428) (lf 963882476215304259) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13490495625) (lf 9298059833138968330294) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 140754334285892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3195245) (lf 1108004267401068592) (lf 12013723795)) (node (lf 1482805) (lf 11543412780) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1062934733338279944) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 8781289765007005958152) (lf 16175194345) (lf 16175194345))) (node (node (lf 101715094462601) (lf 13691805772) (lf 1071984269159415912) (lf 101715094462601)) (node (lf 4362543157) (lf 138552827412566) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 747682760227078164) (lf 2056395) (lf 2056395)) (node (lf 1144050110474928310) (lf 9003083039456151584776) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 11745419399) (lf 1008900885470511148) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744825) (lf 8265042159511796252716) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1130511269750145062) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 9076897040647423164430) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 9076861015148939018260) (lf 1204357)) (node (lf 11879620745) (lf 864790095440904244) (lf 11879620745) (lf 11879620745)) (node (lf 46734412128261) (lf 9371765740242601426990) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 1130512369932877872) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3211591) (lf 972874287675736102) (lf 110511187370119)) (node (lf 97318524477583) (lf 1135030259721961539) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 9372026958916594040896) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 138004682965102) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626117) (lf 3449251) (lf 1098997068683182136) (lf 99516339626117)) (node (lf 134702591025317) (lf 112162266251316) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 1130504670935449612) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880275) (lf 6125057697579801018376) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 702645109250031640) (lf 9076897092324469669996) (lf 121506572181645)) (node (lf 1564851) (lf 7379517368183718068248) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 747682760361295894) (lf 6510338135) (lf 6510338135)) (node (lf 2072701) (lf 1153055654421626892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 972885281718435862) (lf 2483101701)) (node (lf 3154485291) (lf 100066497560630) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 7527136372163099492404) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1130512370469748792) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888517) (lf 3424597) (lf 1044953871946678310) (lf 24740957888517)) (node (lf 62126769446957) (lf 105563317338136) (lf 62126769446957) (lf 62126769446957)) (node (lf 15906480269) (lf 1135030259721961556) (lf 15906480269) (lf 15906480269)) (node (lf 16175194347) (lf 140754334580840) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615582834835) (lf 3473791) (lf 1062968272469459012) (lf 100615582834835)) (node (lf 65424633159703) (lf 109964048269376) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509721) (lf 1130538755796418572) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664461493) (lf 972878683709046792) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1297089473536032792) (lf 878296495806578716) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4094074909) (lf 7379517370382741323804) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 1130537656955863062) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544902398014) (lf 972868788506902542) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3211569) (lf 1153055655092715542) (lf 13221798021)) (node (lf 90671650296583557193433100) (lf 1008913531800387648) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1477237857281671176) (lf 9298239976024551850036) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16175145161) (lf 138003206406212) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828892453707908) (lf 3473761) (lf 8781478938181588418608) (lf 918828892453707908)) (node (lf 1080969475564880044) (lf 10469670940) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1679561) (lf 792718755695558664) (lf 1679561) (lf 1679561)) (node (lf 62129856913457) (lf 140754334679156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 31337759301653) (lf 12080144436) (lf 1071975471858434118) (lf 31337759301653)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 138003205963790) (lf 1827037) (lf 1827037)) (node (lf 113039213249465437307715638) (lf 9076689871766028861448) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12148056197) (lf 1134992876326379548) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 7527082324569524437036) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1062939682415673380) (lf 1876131) (lf 1876131)) (node (lf 141304358904033) (lf 1062968268845580302) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 972886382169604132) (lf 13355786375)) (node (lf 1062946280693858444) (lf 1135019267223158860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15638143177) (lf 9371909859828724056118) (lf 15638143177) (lf 15638143177)) (node (lf 139104396091627) (lf 1130531063107223622) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3211631) (lf 1153051258790969392) (lf 1220629)) (node (lf 33538930286629) (lf 138550008840236) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262509879364) (lf 1098963530357309448) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419347177) (lf 6051198663690790535176) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280490633) (lf 14362001443) (lf 1071986468182671468) (lf 119307280490633)) (node (lf 106115288719541) (lf 139653010145376) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 828747553519894548) (lf 6510321749) (lf 6510321749)) (node (lf 7986815033) (lf 1153056753664835592) (lf 7986815033) (lf 7986815033))) (node (node (lf 15503515783) (lf 1135001675037114412) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231119024) (lf 918828887621337132) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 138003206160422) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 8707538824106122330132) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 7231871356900223533078) (lf 1204359)) (node (lf 15637717129) (lf 963877534721294388) (lf 15637717129) (lf 15637717129)) (node (lf 1026932878649893058) (lf 8265042160611307880494) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 1130531061630828592) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 3375433) (lf 972878685722312742) (lf 13490004101)) (node (lf 131404458746023) (lf 1135039058432458864) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285601153036) (lf 1080973869248577608) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 17181638811) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 3219847) (lf 9003074058645175894072) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 131953475846196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116164807) (lf 118757658820620) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 8707601867903835865096) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 819738699561877528) (lf 1153055660998295662) (lf 990878240020267148)) (node (lf 1466539) (lf 7527136356769936703512) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 1130504671606538262) (lf 778327) (lf 778327)) (node (lf 14020088513050138345532) (lf 7305586271203111387150) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 1153029266813255702) (lf 2483200005)) (node (lf 15772000427) (lf 1135014320695902262) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 9371810779537410097204) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 1130531062167699512) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 1108004266729979942) (lf 9887797121270128132100)) (node (lf 1369155863667154990) (lf 117657945423896) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1958091) (lf 9372081019704308629600) (lf 1958091) (lf 1958091)) (node (lf 140203907735727) (lf 1130537662727225452) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 10200834072) (lf 140751985475652) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 123158187999296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123159866687640) (lf 698140415144149006) (lf 123159866687640) (lf 123159866687640)) (node (lf 134706416615604) (lf 1153022668803866632) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1368227) (lf 810733699330375708) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 9298059818845317169180) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 140754333909014) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358953151) (lf 9076590795872761413646) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 972868789983297572) (lf 1543577607)) (node (lf 97318390292645) (lf 963880277192015939) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 864791189650931766) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133265261412394) (lf 1130533261996294212) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1215997189164187654) (lf 3195235) (lf 972885283463266352) (lf 1215997189164187654)) (node (lf 7717969971) (lf 138548935098396) (lf 7717969971) (lf 7717969971)) (node (lf 1974473) (lf 882790748243132424) (lf 1974473) (lf 1974473)) (node (lf 1657386792662171696) (lf 5460875831733246869512) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1677893641) (lf 12886237248) (lf 1153049061244076102) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 139651667968076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 1071941932995690510) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 1071975467697684488) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 878297596391964716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 9371756731943835041836) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1130537657895387172) (lf 1892515) (lf 1892515)) (node (lf 141304224686273) (lf 140751985033230) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 1153030367264423972) (lf 11208417415)) (node (lf 26941189316623) (lf 117653516222531) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 9298059838636526469184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307900154029) (lf 1130534361642156102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 3375473) (lf 9076897059339120836656) (lf 29139004497941)) (node (lf 64324987297813) (lf 105564793733166) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 140747891343368) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347121) (lf 972858892499451912) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 972861642219094152) (lf 15033172035) (lf 1108016364713328750) (lf 972861642219094152)) (node (lf 106115288719513) (lf 6346382606463792283672) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 891797948303196180) (lf 6241820749) (lf 6241820749)) (node (lf 206716105818168) (lf 972874285930905612) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 8486322024707295297670) (lf 819750800632234030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 1135001672419541036) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 972878684514353172) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 972874286601994262) (lf 1335435)) (node (lf 15637880969) (lf 1080971125033140276) (lf 15637880969) (lf 15637880969)) (node (lf 1026932878448541828) (lf 1008901980485746734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 1130537658700693552) (lf 7986798663) (lf 7986798663))) (node (node (lf 2885804043) (lf 3244363) (lf 8707745999584586399782) (lf 2885804043)) (node (lf 8781442908838841073806) (lf 1144046255204073539) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980237) (lf 9371954905720602493000) (lf 13758980237) (lf 13758980237)) (node (lf 62129856897071) (lf 1130533264412213352) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3691192343) (lf 3441021) (lf 1153052358839484472) (lf 3691192343)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1062934733606715404) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415253) (lf 7231871349203642138632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 237593) (lf 83568521404440) (lf 237593) (lf 237593)) (node (lf 2056363) (lf 9371810764144247308312) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 1130512368188047382) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 6125057700878335901710) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 1098997066401480726) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 900827140743299136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 8855337974269622157364) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 1130534360702631992) (lf 7584161893) (lf 7584161893))) (node (node (lf 112710479093893) (lf 3391835) (lf 9076861025044543668262) (lf 112710479093893)) (node (lf 132503030849709) (lf 139648178307096) (lf 132503030849709) (lf 132503030849709)) (node (lf 1630351) (lf 698136016694919176) (lf 1630351) (lf 1630351)) (node (lf 17114718439) (lf 140754334613612) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 10940022812) (lf 9076861041537218084932) (lf 963853893275631750)) (node (lf 135802102669479) (lf 112163608428616) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130494775464869902) (lf 778333) (lf 778333)) (node (lf 8523800691) (lf 8781532959386884407304) (lf 8523800691) (lf 8523800691))) (node (node (lf 55528894341157) (lf 900805692213452828) (lf 55528894341157) (lf 55528894341157)) (node (lf 532543) (lf 9371864809538799108124) (lf 532543) (lf 532543)) (node (lf 876647) (lf 828752501791981604) (lf 876647) (lf 876647)) (node (lf 9445881521099734106334) (lf 972885281181564942) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 972878685588095012) (lf 2617368583)) (node (lf 97318390243469) (lf 1144024267454660680) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 7527172402059630149686) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 1130537660042870852) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 3211625) (lf 1044953872617766960) (lf 1543675923)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 131956429390024) (lf 118757658787848) (lf 131956429390024) (lf 131956429390024)) (node (lf 141303419363565) (lf 7231763262812585050120) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330428896601853558792) (lf 13422362691) (lf 1153052359779008582) (lf 10330428896601853558792)) (node (lf 3825655861) (lf 16912449620) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 1130538755930636302) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365782) (lf 1153049057083326472) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10847144907794593103878) (lf 878307491996762156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362575921) (lf 864785692092792876) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 792724804284579878) (lf 1990851) (lf 1990851)) (node (lf 1157564759124345024) (lf 9003074035555431710734) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1098997067341004836) (lf 1122313)) (node (lf 34637770711055) (lf 138551552344148) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 9298077853035035983936) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 1130538759688732742) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 3482023) (lf 9002893914660080746552) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 117659421818926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672326) (lf 698140415009931276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248952497) (lf 6051207670890045292552) (lf 17248952497) (lf 17248952497))) (node (node (lf 972878684850651272) (lf 16107044931) (lf 140753998905462) (lf 972878684850651272)) (node (lf 12416622745) (lf 9297861658262689251352) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 1044920335634071572) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 972886380558991372) (lf 1024123) (lf 1024123))) (node (node (lf 15637733541) (lf 95668451049518) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1130538757541249062) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 1153029266679037972) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p42892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8e197930ea643187c27e8428a63f238498ec087100b231c40243558c6601bc21e435386a60e3c1aa531b807a4bba936c1b124d94c3e0d9930ea63320dc408c90710214c5e2ef85d3262b144c21e5313801e002c09e53118366077c9578086a61f185c03181e0829f06cc06f814f064e0784479c12d1072205e4798816a61b16842168520a447169435a87be8e770f64911473588ca17f4328414587560e941d38bd48283051400b81408d2b1cec2e58734832b02ec0ca46918d2a1724348530b9242211647f8844a6131c8c3948c84a60f182c0eb53058cb21b1a981c0a101894c063848732a5ff181c39952fd87aa0d3297dc5e1004d4be6070813ea5ef171c2e486c6a3630a1c3c091b091c721d447147e98fd223720e2c1b1006609340e252f581c2045a979c0a101b94bc62d0856aa5df028406452ed8f121e1c3f047678e121cda3b1c7630ba61d9a975c1b703ef18d40fb449b87a2126a974c2c707e54b9e4998873871a220443952e5866a4b8e4968863921e218a5c9c7490e8a2e4a970c62d0f6a1d8296fc3ff0c0e107a96ec26904de08d406352db8ec21d7c1a58522a5b30d0429147bb8f764b5e1e886c6a5ab028406352d3830a0604063525ba4b6437a968c1b9046a009a967caa503462ae2966c05b253d4b2e19481e0a5930f441f652c780b600bc94f488d8ffe1fa63f4888d084d4b1600c85e2a587188c213c3f9084d105e1ff8416a58345ec3b89110a57f0fe40338428a57b01640338f4ca5770b641d152b98eda442295bc17102254ad61ce8266a56706dc31885e2a5630784957d1bb0ffd4ab6074850b09d54aae03480a6a5534aa458c872116214aa6391872916bd4a9e042882990524a9648b880090a3241c42852a38c86077c8dd88dca5432454426529f87f2109c042888d122a1ffa493c927125222aa94ec76b1c454a6e119829aa53313bc94bc91f115f243c457529587fe11ac021841ca5272ce40d08ad4a523178c3c5870f0ad54a3e2348650a51b013420e528b8e1a1cc2944c36506d6314a943c3bd07c54a1648f890d8eee1fd63fa890ca50715cc3c8441187ee1042211c3f908454a0648a888ca4ff06c40e247938efe1e4a93ec06b013549ee0d08aae8f231dfc3c85279956e04ac5565277a4ee330c0a58cc0a4ef055c0a88d62a4eb1dfc1d88792a4e71894328526f8f1649ba938c80d105549be385856aa4db0bc42f68037038d029e11980a701b9033e07081128197032c00680cea4d71e242d1875b0f85499e1da866b0f2d1e963c483d30b3e1f4c3e1862d0b0a1e9432c811a8a87167c933449b84660af41504495892a150c24d52698ade16a2933c7890fa649961e987c4a4c7485c41052618b121e9208dc7870f461e9438486010bc5045608a800f02351fb602684188fd700243f687ea893f029424f80c8a4bf469c464525d857a0fb240cc90f1031496e865876f21cd49661ec87c6a4af17f420b52558bda071291ec4012479494e1a882d902314946288843c8527029c14980dca49f0b841d1524d8ede42da925c2d9069d492612082ce8f8f1e243e3486991e621a2923c3ff036a013c01348ed922a23b2922c4b5097712ec28c856a9ab335646ab856aa487182c027841a9113231c4445241922e20a291fc7090ec948f62898457087948ee07183a2a47303840258313022d20c628887648fe71fcc41840a9830a02a2144c28d05120e8a91bc1cb004d48d625f84bd054148ce2aa83a2a46306dc0fb40e781ce04f2917c0e1027948b62c38194a45712fc706522984660a82913c381244b0b1c1f6521583024852911c7890b4a1b143e25221836e18dc0fb4887910e2036483880ca43f06040ca481391e6204a474c90711d1217638487308ff71fec42e521d8f0e1e9290dc917110922d649488b49083247442052199236232a45dc8d31175485e3fa88b890cb22ec4698864a41f060490752158b160652909c889118e20ba908c5890965206e2c5881aa41f16340ca47c18f121f02906c885122e237a905c72307621e52904c2c123e9481e8fd86d6a40b249c4948854a40708cc14e52018c4e1942343c2330d0e073413451ff8b8e1d828fec62d0ec147ee493892911ed23f68e9866712421b5c3fbc7f711f9474e1d991d2a3f3469c48c51f79256246c8f4c3af23d147d61c083eca3e70df41f651f1872e0a928f7c0bf032947b60dc81bb074547ae119826aa39b47345a34481890215aa8e0c77f23811ff63fe885f066947a63bf85810e461e528f3c3bb238947968e483e2a3c7072413351e190f2215e48e8856a3bf100c202856aa3bb25844ae8026a3b70b4c17d51d989c613ca8ebc4e30a0547563338252a3a716043338796a3a30b648e7c233074547361578ae2a3971dfc1b3872307c61e4c8e4c91b10f1471e0858192a38b0b4c19a51c386f205f28e0c5810f2946fe303841ca37b209c8ddc915106546e649983e310ff1fec43f48d58fd223542e251b1a3621ec28dbc379236b0234099817ca3670a1c8d8c92f109723fc42551af87b20f443ef4849925221228d6c0e1004d46ae47c891b923a246a40fc929103d46a6498882391a6208a8d3c929124d46961bd83eca347249c49488769037060406181948ff31fe440d51a18bb217242c681930f4e042c39b41938302064a8cfc09902fd4676330839d0ad5) (q (ReplayFast.packedGroup 6 0x4f8e594812b16c94f862c58196a7bf0c9c58f53dd80de4a3a9edc5fd26f14f666e18dc50ad54ea602f93a8a7af185c0ef53bf8bd6190a9ddd33526954e760309320a7234c4496153818c06106a9b2c1690a714d063ed83f4a66f161c0cb5329813a0a0498cc0d72632077a990d2c30c4609dc988c895107a077a96dc8f10d4d4ae62fc8650a54718dc21e528f8c5210f28f1c60123c54a368ef93bea4cf0ffc94652558c6a4b6a926c059262123f63bf88fca417185c95151ef8bce4e728f3c62d2775475630d934091e7019c47951d3a49a425a8cec78d233946863c691a092530ed48ea491d87fe4f5a48bc171266d245602a93a8921f1b349c8490780b24d1a481c3ff265123fe033936491cb0fe499048db80ce4e0246cc76b2571234e0d8925491a31dfc93347a58f4a150a463c5fd251d23162c591ee8f331dfc3cc41c38362070a0e0c1b10381071e0d881c6882b0fdc20a48c386b6479a0f1c1b303c5076e0d981da88530fe421441df8366077a0eec1b303b91eb63c087ac8f671e043d947af8f021eba3d5c7810f551a1e15d868691831dfc8e948818efe482a3cac77f0f2910ae1fc842a8f2f1dfc3cb47b18f021ec2433c88110cd2076440881c90e3234c43848a991a6234243ac8d31151201e43a88068fe3231c3f84893918e224a453c8ff114d227647f889c9137243c44d4859921e216232bc91d0cad21be48e886e8fdf24743f748a3923a228a44fc929113d217e494885e88f7241c23d480b922e202a3f3c9150fcd1c1e48187068caf239432b45c591b6171245fc8d90b891536460854c917b230c2a6489f917a1532438c8c50a9921be45f854c88f7227c23d438d90e20e32436c86f07191fbe436838c80131fbc00447e78fce00223f8c7f100114cb63cd860126594d76030935ca62f01e498b534b80ce4d2a1aac40106a94c1e0da9306838b17c40e252ad880a4ab2911c78924454b0e03392c2a4c31e1c93047ed87fe1fb292ec3d124b949963c49264a4af0ffc92b523d80f248f2149c073052548b60c0922c81db060c07647158f161c5211fc1b9047d1efe3c487be8f871e243e147c58f121f120c8c1810321065e0c0819683af06d40eb441987fe106220fc3ff083d19863c686608f471e1c3d147a18f0e1e823cfc7870f3d10f6200843c85cb06ec17244eb880a13aa3d3c7870f4d47061db91c088370ffc20d53a18b4a4e829cbc633272d49ae1eb926aa44301ec910524387fe490a9ebc4a908354f561cb8391069d4f4e56c8747158d4f46242856aa79f027406b53cd88be10042888354a797196434553638c064d8a8e8c3d523a14f261738116907b21d441e433986720e8a9dac62d27694a8e0d982790d9e4a8a294c6150a514f1e30a87e8a6674ccc32153c58ac214aa9e1c5a10a4906562c58194a783232c456c91d11594efe937856b01d213aa9dec0e50ad54eee287875ea77306cc14081dea76f13b4209c3f7082507860d981e0a6e706cc30b9372a68306cc9ae828126814ed63da875e83ef01dc0db834b03ed4a9630092a4a767185421353b1800602129d7c0d9004d4cc60d99330a75b05ac29c53ab89fe22e62a688b9121e23029d4c617268d4e9e2f586110d9e190a9d2c7090c0e4d5a471c80711c6190a9d1c8e3100d4e863629258a73f05c429c539d8da2190a9b0d2af0105147628e9360a73720f42e2887511b54c5603c9314a73305440415397880201e428f843c829f018c0a748e7922e239a9cac47d0ad54e4e06b880f922a203a478c90711e14e4612585ef091e4dba9c7c15701054e3602d814d01be23ca9c5c833056923ce19784fd11e64d2a950c1b325414e2635388f5907a21d447a53498bfa4d2220ec3ff0092107215bc3e1056d21ae494886b07194e1e1e987d107e54d1e0d99346a70b1c243af53838bf2196436e868e884b0fe42125381864e4d2a9bfc16f007e026a99ec067267a4d2a9bed31901ad4dee0a98b8ea67b4cf441e537987fe10729bbc4271123035c4088890a6eb15842ad8520a543077c15b8833a54220ca40ac91510294dce19381e0a6e31584290536387fe01249b14305860a0e8a99fd33f010d022e0d9808aa6df1954336536d89f61d8a9b5c0df02594c56314840108ba4c529b4c4010bfa012422a841ca6cf17542eb8026a6cb0fe4197932126964cd699a8892a6c712c420d53618a2e15aa928c4010c4e1174928535f8c361a9a9aec61b084d4d6e09b817ca6b3016c21343498e1a0e8a1a2c34506920e8a46bc91711ae17129abc3110e6d4b2e0d980590117188496540898cb21a3a000c0890002022a997c3f70062104a8f1d32f0f3608cc8f18694a6930ffc9a453558c464b329a9d32b0d154a96384879b0e6122169528884a6a306cc310832f03c14d3e1f0836ca69301349a4534d8c3e4b329a5c1b30c4607829a4c46908394ac60d98155064e4ac4044534784ee077a9a2c31f268713ec3b2534191264cd40ef533f900e4cf643a88952585033e02280cea37f002c00d91bea67709641d15339a436223a294c52910794cde1888116a66b231c41d450f8bb21b1a285c50f0a1615aa999d28111b94cc613c81dea65f1e6c996c68d26571764398452990ea225421345278a4e156429453298e12181c2f152958c0e4a52993c3ff237d001602b812d000a021a992c151010d) (ReplayFast.packedGroup 6 0x16fc36481ff210a0adc177918e8d5320b49ae469d8c3a241a177c2f328610ade2fd8650813f142c876918b1d7609ec0a78f63251a015440988010ffe200c428880f01ae027c15b91bb24823e242cc83cd0d3a1ebc9a3892b217e07fc8429369227e17dc0e382ef05d21fba2dfc6a90b7e1aaa946c14f1ec6142c876918b04f60154015809d2672204e0a78f63010a020c0aa815b22e6412480793152692456c221913e8a17462c40994211f12084410d8205210a446485f861d253e142c9948fe08a17508c21f814f1ec600ac4098ebd1d72110c8b9913f2692403c178815b010620043ff92412376071ca2f85f52092463c92b84a5093a142c29a859d25194a7e8c58205217e053c7b194211f1200ac40993b71fc212fc94f915aa88717dc208529fa31618740a7929f1ec54ede30e802b276d50c62fa81c688ff11fc330542f85b20d42a14d44922b5204e0a78f6300b2081485f410190260402a10c21b223250848c58205217e18740a78f6300b20844842802f2852077c1408fe1097e456c416933ea853053c7b1802f26c120b60a78f63105a110c024913ea49349240e05421829e05747b153b78502021495781dea727053c7b1814d20924c548b95339a7261ffa93ed3b7231d24760a89048905b053c7b1843f088624720a7d17324fa20b48ad806f007a053c88c817308be026a416c14f223220b430a944c905b053c88c944d24fa00f48b98471105a1104a14482da2e620b4876933900da42fc0348fe1275211c441d889300a6053c88c8173085213eca18853aa67349f401e9173029e44640b99420a4fb053c88c8207217e20b4876927d2092018c10f91810c2e084c8428f890066091c469882723764d1c7f081df04f2510a93ecf89029e446441690ed0426087c1039085230242fc2f6861728d2209c8dd93a91fc245cc2389463284511d60b4927c86db0f3c8d2414f829e01ac0349446829f45cca189173029e11d41b694711fc10db641690ed267242fc8b9814f08ea50bc25f84c526fe456c8c5900f00ce09e40ef8839107621a4449842b09f614ec0a4816920920f84193836d05e2085c84253398416053e8b991810ee2463c8c99295227e11c42da814f22b6110499c806528dd053e0a790bf22e618dc25f923d288f50e47f05339829e42fc0369181232645cc2da84710ee2463c94a913f28ba20b4876942f288e4dfc80784bf0072456c99c9333a666109aa23d19322e616d4a398fe0a6731b24a2384df22b6121c2139339082151ce8b9847128e30664a37d04902d214f2906c411241a190a0a7d18122e61dc48c79295227e20b4876814f00a601bc034915b1fc21104990414fa30245cc3b8918f252a44fca2e882d21da053c7c4946f22b61104033920b231613149908fe0a8df20b4876942f097e3f84a36c05f28b5053e8b9847126fe403c8c985b5285e00f404d81692092053c27d8534a87f0f8415c542fa87e46043088615285d51ae25e915aa87f50fc311861d285f50bc8ad54698066091c93f5467a7ce464aa32c03905e2071aa31c06700d645cc0b4882d21da026c0148041007a42147c4824724fe209c8dd928126960c7c0a0946189f610aaa2fc063064e0782a2ed1730bd617a489f9295231d516e04e93f0a8b313cca2bc8af0a9951562a78524a8a704c40765451a482237c321544f91161fcc0e3544d843e4602a25c0670c464cc2a24c4bf1fc1511e367942ea88b06647f0491da27e17f448e5443898a462aa20c6f90ca14f9e31293e6a87f082c85f543d8bee49fc9098412a8772aa455782a9154d50e60cc9048a86f0fb4a1ac39104d5507e97387ac905b20b4a0f537b80861062375c6eb232520b68b98471043244644168fe100be4dec807821d041e4604842926d104e46ec9b9904902d2464ca19c5b50a7950be25e918aa6f745cc9bd915b00de117c9bf537ba2e605bc01f8203217e50bc9bf821900d60874107911906a641248c0908511b617b441a924126f6110489f9327231e106417984a9038e00cc7c4537b864e4deaa17d17308d644fc23a9181105a3f840308615087e109c4478895107a49042f58219041e44649a5908506be00ec0e35425840a46029efd241038d20b610e9181105a44fca12820f210a08748c082192232080c85f93df007e403c936882727fe508a416c219223208748c0942f22e5204e409882ca7bf50cc8b9817302d244648248203217e0d4c23893dea86701a4a10d421013550c62da9192a85f4a543b8918ea85b042ca04542b821612b40c95429a27e509e2548418a84b1104a11c4bf22b550862389172a83f080c85f53c980764f240e35419867a5064910541d90c20cd2a0dc62300ce09e49c853ed853218c49185015a7da4052a0cc1e50281505e1bb83ec8cbb0e8c12ec25d0cba502a448c06126ba09ec448541585b20c52a09d21b082108ee11d85e2a82309ec353540f8ba21a2aa06c65f2817028c11f48878bde027401a824b016e221c20854098b16064aa03c3d7074550162c2879ea807180c20f540180c64dca9ffd28125854ff618f8764a7f7196448153f98be6104a99ac1e1266a10a296dd20b106e16ec96d53f78bd6482a9facab102422d0a9f9c0430bfa106a9f8c27726314fbe0d1819315954fb627e9080a7d70c9c99e53e9963e04ac5a153e78dca19429f2c6272709))) (q (ReplayFast.packedGroup 6 0x1ffc94081c70b7217dc89f8651029e3d8c02a8454868f51fc8c0814928463f8404f8631068e4a340a78f6300aa00bc04188010ffe490494081c70b7217942fb913f0ca2115622a843f28e90d1e1a18347029e3d8c25290ed28fe460410491190292508c7f0809f0c62015475e8eb907460a540ff9085005e0bcc041918f10021ffc15b9241250210fc32f85b90bee109c89f845522b5197e0a78f63005e027c32f927f28d20904a058f88a4fb49f4a329084a4fb1794305860924fa44faa49c14f1ec61114a3bd47722b551fe04f947f28d5524645b84fea91f012420c548788a64de2a3fc14f1ec651fc89f9487005e00ac842948d9f1212a4a1254878c2a053c7b19483888a4b32a3fc615029e3d8c2229330a8f300b49665477897a027aa14c5ed28d15096305804f083d508e04f86e92325506642882b4a7671854222802f231717b4a22479d80564b32264c23f07451296a12809f1fc2053c7b184a509921bae222946a8993053c7b1805503f242140178084898f00c404344a5894a07e484244a5813e1bac04f8291029e3d8c7f080550c6217b401788012482071c173820122320bbc8c7926d201e12948ad92211d7a3ae426484c70b761b1c1eb87c322e61a543ce856b0a1a49bc07284ea894b1ffc940814f094a3d8a2ddc5d90b921cda252c4452765027e8c5809f230216ec7c484a528f24214a4490ed2832508c85f942929063f82a14d42928ee51faa14c14f1ec6015402d9428a8335064824814f1ec6521c0a78f630b763e2425288e1100a51f2a44c5ed0c221b3ca289468a847053c7b1918b00b212942dd8f89013e4604a3c90850bda00ac30886430d92464ca3f88010ffe49048dd88d3038e0904a115483a832412425285bb1f12462c0a78f6328f61ffc940935d290551ee0158055010951e68c5809f230251ec36790ed28f2462ca4484a50b763e240a78f6300b24edca3b8fe0a917118c9bc547ba2e6522440288e128f55226a0c9049029e3d8ca3f948780b2016c85f9483a906456aa42c51308a64a8aa41c637290348f48b9547f894a053c7b185bb1f1251f60158084a8f712948c5809f2302184432193bf0bca44fc2319426a8f307e485f54778ffe4a04252918b013e460430884bf28eb109c8ad5419829e3d8c02b84a52316027c8c086112832456c44684a5029e3d8c2dd8f89264b015c0159324a88b238c0425419897e5112252c09f230250648249475210a17b42525475829e3d8c21f809f2302111c89f94738c16509e0279378a83316ec7c4809f2302053c7b1844522b645cc8c5923d0c6e12fc85f8fe100b20a0404e937d28c512962dd8f89029e3d8c01580572732053c7b1809f2302111c89f9173088a456c21f85bb1f1200ac75e8eb910021ffc92091bb038e5064a1384a528bb12d428644a5894a105c3f68607201e0bdc8c75419813e46048c5807b00ea5062a13c14f1ec6027c8c0844522b610fc8c592a3097e506685f94631fc1143628685070ad516ee04f9181029e3d8c2dd843f088e44fc963c049284d040608081c68b77462c04f91810c22053c7b185bb210a17b4a0c92c700b242fca2e820121da1b3c321947191c251be4028000a8bb053c04f85bb0456053c7b192c700aa3f840508059217e014ca10c28f01b94b1ea0c809f230216ec84285ed28ba4b1c8ad918b0c22053c7b1808710021ffc402921b248246ec47088d3038e190c12086c90d9e43b48c99423217e080488c82f105de403c8c79173008a508422b85b5227e137ca18c4870821508e8c5809f230218449eb81e104e20d7c16783eb2231506604f91810b7642142f6945d23161844a0c942310021ffc40292412376238446981c70c86090436486cf06d243b48c99431223150660a492c722b6053c7b1805700b2412485f815d22e644642899418a84751740a780851ec516eea2e814f1ec6508c7f08055010a508c7f0918b013e460430887ff100a51bc47688e121da1b3c32185bb2821508e9639422a8df053c7b18055013e46048c587ff237607e485f946385024f5aa2ed2c722b6053c7b1802f0062421489f860b289b114420e52c7a316027c8c08611029e3d8c9668029258d51260a68086a8630fac167820104e24f5c85f542188c64c9a963c14f1ec600bc0189085105b44fc30584a9083d142e2fe84650839027e28590ed2316053c7b1809f22b6016c963882d08863e248b9913f00564d24807942110021ffc92091bb0d5242fc0ff9085048e0704178891ca8434d24807814f1ec63e24015938ea58f462c04f915b0a1643b4963941b217d4b1e8c5809f22b6186c0a78f6303fe4b1c8425369809a4c9a998c03125994a7e45388bc813f12fc04f528d83fe421248ec20922311aae24392568d531874998409f8a1643b48c5814f1ec63f8404f91190d5246ec34e8209217d1aa604f91190d52053c7b1850b21da01548c587ff10120214041891d1f120274355900f2726456c30d820927e242fa355c91d1f1210fc0a78f63251a44fc22186ab22b54a3635485fd009a085420d9085090e091c05b491d905a456c0a78f630d5745cc98a891c8d53053c7b1802f042a421204fc14f1ec6027c018802d227e403c2dfd34922e5027e9468f89029e3d8c28590ed231609ec02a881310021ffc92091bb250223b434e90bf0c561aa48ad8459013e) (q (ReplayFast.packedGroup 6 0x52ee1b28747284e1c84a4054b98af22202a5bc747066952c60d28b2f058e52c2a5ac665240f481c3d854b1833e2b2c0d38b45245a02e40a48587032601140d28b2f0b3a0604a4c8b4b09b22d1ca5886970d422be424d823307a2036c1f991dd01361f6407080e3020e0e8c34a92a919e205446d754b1a9322d2c2cc83cd0b0e064c916804510362cfca5785b707e60fd41e883cf06b22be458f811f29622d2490e87a30d0a245c9ab80e10e1252ce3a39050a96316641e6857d0cca1ec4495892d125e24c448d88630fee208c3cb86d7033a0e0c13b8330a95f1f643d88b49125615f4332891b0f2252b63908b40a957069455854a990960a12a53d26f0e6d5296a3c8880a94724aca50c91b1101527e1cb8268a93b0fb4a4dc39104d152661e987d307e5525e2bc87210f29525639091c0a9271d1c8cc548da3f21e52a40c77728ff1fd44965479a3f2509aa3bc8af09dd51d61e883f2a8d703bca33c587032550e63a687aea84f0f1ca11c7470f5d504e169886aa7f34a7c24853dd875a15dc058939381fe06329c0d1f90f5d4dce3fa891ea66b22ec498532790ea248a93ec91f24931fd43be51ad8e4245c28c9cfcd033240f28c7c04d270146062ec868aa2e71cf41a8515b83ca0a6a89fc66b1f1544f61e7837707e140661ea833905493c1680c8f0500ce01947804f05a0323c840318f04a033015c02c805b203144662fb946888c311849ee50ed8bf617f489e50bf80aa020a842c15b28ca41264148000a01f03840b28fe1808a045a0c7c045023206040c7856a9f1301c48d64f638c46077a75ec89f115613da75dd2a728d1053e07182e4813f053c262809e90db00bc95394288b7b504c40044a589da4fe222ec4fb063e4cd214bc60b08c610720c5c5d90e6d053e0a78f63031644fc018845d1fc2015404287ff25020a5c85f809f097a129222ec09f029e3d8c0c5913f088651aa0c5c18b052e42fc0a78f631fc2015475d845d1f1245cc9a491810b7a4214017827f010a10fc416c4a90fd909fe2f6802f0c2e015440087ff248246ec46981c7122a4f5c0f082d3075a09f413f86eb90d620fc12945bda91a11768b9845d2302062c02685bd264e463c2f4814f1ec63f8404e802b00aa027c9bc84190c16121c842882d10021bac042482d829e3d8c015880b248202d417781c7030e44642dfc2e702e204522dec297217e053c7b1845d2302185c21f802b08a23af222ec5bf03150c262fe92668317519c876900f272616f40c5814f1ec6117488c815b052e42fc01681b31fc2015404187ff06123e2404e882d210a21b489f83f70fce037c824915b042246028adc14f1ec600b430b844728ea3af6966915a90db182c027948b22e520b64009241029e3d8c016809f05e249b40e391810bee189439a913e86132004920814f1ec600b4184908505e249b40e391810bee142c89f4309808e20b40238801013e3af475c82c1042250348c083092326204e1f483a28613490490d814f1ec600b422385eb24fa104c0eb84ed0612463a2dec18b28ce0b1c876418b831616f42dc900f029e3d8c22e911902b60a5c85f802d03663f8402a939328ce43b44098087249a20043ff8271101649048dd82cf03c20904436908504be07247c4809d01661fac0798363161521b617881c09027519c876900f2726062c0a78f6308ba44640168fe110da460440988010ffe084492091bb210a50e41788271249121b621f85e50bd617b489f94272109062e807814f1ec6117488c815b005a3f8402a8083052e42fca1191810c2e519c876900f2726053c7b1845d223200b47f08055013e1a5c75d88010ffe201440592412376238493693d726e60784842827104fa09fc8248321059e090412f8f89013a02cc0c5886d0fee51d48ad84450dae190aa3ac09f0c5e5202a11d46721da403c9c9814f1ec6117488c802d1fc2204c40087ff248246eca1182712871204e0a78f6300aa204aa1cc297217e053c7b18fe100aa027ca1c81dea8cf403c0a78f6308ba44640ad8297217e00b47f08055013e020c3ff91bb268e50e6311946aa727027c37686e721da4e4c8c05423859e0844120927f21091176807845d23020a5c85f8617029e3d8ca49947928ed4f264328502a7270a5c85f814f1ec600b47f08055013e4ea441d8805010602140a68445209245cc8ad862f247911760a78f63005a0a5c85f8fe100aa027c312845d2726456c311821b21da4d1c41d8805010a110c89f891d8dce1cd222ec14f1ec600b47f0805501060a5c85f814f1ec60854842802d1fc201543ff91bb043643b49a384550c46463c8ad85fb08ba45ca32fc43f0dce194222ec09f08ba519a252d2c322b50a5ea3f9181052e247222ac5f505ee020c41481c6852f3f84a1c814f1ec6057403b947f2302053c7b184a521da51d4842802f1fc20154409880124820bbc8c785fb052e508c04f8631036e115417382f1201e0384328865f1f1251a42fb8465227d197e32f8045227e17dc9e45475a8fe07fc8c0544788de19421a3c43f0ca10a5ea23814928fe4604a11814f1ec63f8404f863100aa3af475c8077041244641a3923103fe0a5c14a9085005e020c400924105de463c22a82e705e2403c07083a3251b1c34172465f808a0ffc013841f0176046222ac14f1ec600bc02a808310024904177918f0bf6) (ReplayFast.packedGroup 6 0x1f341f850cda19a1e6c868557b914622b424b854909e555d624280a8aac70ed41d98bb6a7bb042c0c84bb99772068c64f481d87664f74395881d124a550aaadc7d90f4648740c5c60103161a3a558c8552ac6556c55881a7168a55ecaba557f8fb24872abdc58715c6199caae87d9169155d6aad88552ac62ac40d38b45245a161c0c9957503021344571804501561b2459f92ef01920294051957b16921e1c3ec87a3243a532c30085ab0d1e14e432c957d8a1a1332abdc599079a0ed42be8797123224848d388450f62509caa28697163e2be41e782c10541143e2e9850eaaf315f43cb46eb845e1baaabbc7810e8e0b4c97387aeaaeb06045a28587245a064c0228b4b0f120f4c3e9859f0b6e1f0c24f856b0a1255ce07295718e1e13aaab7c33d00ee48baab6c2ab19252ece495891b292e2eca825c199209555ae3a29569a50a4702ab3c77728fe1eba8d4c12b0f6646a40ce5563aac6559626c8b46aac72d140d38ab0aac30f3ca95555581565552aafc86b107e0942aaec6630cce48745a4555b9562067c5655559859a4d02aabc4970a8e16a2aaac0ef0321554e35087acaaa30b4c1e3872306be1d1c17c8775066606f431d81d90445553e169835f05f155363eb82cd07e9552e30486050f4d55261e882c107e5551e1e7837507e1508e2c89422aa8b08bc1558252aa8719ac2be8798aa7315f446848438e520e261d3953910f20f8c1c4838704a60bec42c8842aa73210442b9538aa830e2c12182f8aa7f0e1c17d553d86fe05faa9dc7210eed54e6129838b05f554de45784f2aa6b0ab486a553383e24bf2338c67b0ce2178aa7bc59529ed54c61e087aea82f0f3ca0b54c986f65322a97d4bf126154b699a8502aa570dd41f6552985a60d7ca7a55278b22509a60ac2cb270d215660a8855165d5496a608794aa47138ca90c74509e6249c3d754ff8b0a167c3e583d7243a1f0c3e2867529fd4e062cb83cd0e8a4e04a4a550d83920c52a77c62b0ca146d635087b090ab21540d08aca975b180c9bc495d90e2248a42acbad1036546c2c394ab12ba258459f81932a0654340778b41074a15dc39491b5163e0b4c1ad94ef05f6047409a88551686217c3a488c2a36b2eb4a8d94ab2a06161c0c98b410e52206c59f857712ba2584a8683a501de04cc8da852f02de2d0c271836709e622cc45687fb12160c040de81eb06a6089c39e863b0ef146d68da94aaaa3f47943ca54efa9de0e942978b4309c61ca41b384f305f654763fd88b2aa3706a45a2550983d60d325d6d50903522eb45a254d585a652c639594f4975b5424a559509034252c4a6a82d32a060dfc5d655198b32509aa8bc5790eee4dcc3ca55038b0e064c0858b0ca9ab0dfca6a51c987c647243cb54d5a96254240d083c506b22b2c586858703260e945a080ef02e21ca417d951710aa2d248d394d50f96540c5a5551795962c3440d858703262cfc5a080ef0aee53d2a8ad3270921544e97187aeaa23161ca86550f8b3e1f2c2db550da45a064c02280b90206009aa85c1710b6d542660a8b2eaa0f0b4ca7ac3b129e920861e2859702561d240ce833510c62082a82c00b002e14bc08c8176a9f31614a7c55038b32508aa76c7470f5e51fc3ba54b1982a52c4a8194ed1729540ea558379163d54061d58665239553fe316811aa9fb1ae414e54fb903a22caa7cc7d5298553de3a287aea9db0de462954c58efe15cc1d8886b1232220291fc54307a6167c3e1862d247d3056a628c1529d953d617d8859123e1e52a79c13529e30e04a77c08d02f953b65a594eb87a6489aa74d2192505539e1e987cd192e0fcaa70cb4503462b2a64bd20f0b1a098c90e4c15982a325c3648b4503462b2c40d84dea9bf0724a6b879b04d1535e0e4831699330af4a3a4c97a98a325ca6b94ac992f537c60a94c519320ddc1be8599163e2d245a08c971619537e3eb8b46993316641e687a90fba0b2c1f683cf29be53846338c410e8e0d7c3d7892d19321fd4a72c7290eed538616594df0b325382a71cc6303462ebaa70c2cb07da0f3ca708919234e509c58f54e1a9c23254a5c8c3ca9c315cc4408b0ca9bf0fb41e78b1f16921664a13892b12362d041f683910e4215e43c894dd8cc6536e0e48268a9b303bc0c954d785962d1aa6ac58529953056a628c1529a30e04a6454cf8b3614bc2db54c9858e0fd2a56c38107e9305660a94c507021f6c5a3925d0b320f34a5687b10d422be2a56c7d9169224ac48d8acb295a470260ad4c5182a52be1c0925ca8f301cc0134c15a98a0e0460a4c97a8f252e2649c6a1240d3056a6294cf0b0e064c08587d90fb6206c2cc83cd182a1a5c3d8892b123652bc64b8c93187e32842bb8880982b531416394cf245a02e460a80dd00d201c4a6b54af967e2be435094ae982b06042ce858707da0e548ef8193021648b405c81030212206ca6894d50b6a1f6434a87db0b320f345a394c9182a306c3328c3b22e1535e2da817ca9ab161c0c987d90fb648b405c81030212206c132868b0b9e17e4013808d0455534e2978437026a149aa68c5d90bba120c013818f099a10dc27551818b964602a67d4c5058e161c0c994cd87ea05c4a65c59d0b6d532635094af167d30ee39087231875531e1398332a98b52c455854c38cfe4872a60c923297f22a42d454bda84e1c84495891b2505)))) (q (q (ReplayFast.packedGroup 6 0x7f40ff8ce71d3a5646223958f8c2a4b32ac4c247128d51462ab856907fe12cc200957f049217c44f195891a22344c01d958f1a361b4430a844128a2234aac7c5570ad20ffc259824913c6562431886e713da19944f887a7056e11bc68b5589849217c420083ff0c62155c019848f1c92562472886e713da19944f887a7056e082c21f8cd700b63aeaac4c24907fe1b444f686e91cc955fe20083ff2afe092c4a3557f830606046888d131a0217bc0fd81fd03fe343465e8d1b0062111c02d86d10c2a190c4708805010e05240ad811319f955966928d1f0bce0e741358d0903060e4c0c28d05053a09e4ab182491a0206d492380271a22100468980670882482aab1c183030a275c4e98026aabb09246805551830a060c9238d110c2206dcaa180270802344c22081fd26b232f2aa1c1850306491c68880290082012c65e8cfd088e190c47088052a42056c0fd8d0caa43021c85f805b19f6546e25f8d12aa070cb414254e583ca0de411454e390c621eaa62d20f008a319a0f6c1ed044931061898c40a97f08e415054ab8cf219bc2f1472f8e5a1cbc2f154238ba6171c39b53ef8c0e4da49bc93c5817e065a9c3c5610ab614928d1c5a1278a1332866c1a3159102263708088956307ac1a9414595620514a55495d8efe2572651c0e303ca0d5a64ec5090ad52ac65588b2e828b2ac40a2951b165d32562c6921c98cf16340c94c658b4a1f0a421c3671085318e085831c97db0e9c1548bec98bf1e8c37a87a6988715c4a5f4c418c12075a61fc58d238d30f61bc81eb044130ee2d0843709990a8e362829f85460e4414f48d18ae253044684bed845e094a0a2cab1028a2cba5d7c597079a138c2bb87292a412d2e26c87de8e1f07ac275870f06a52d263e786b717d905165588145175d25764ae8796967f1d6cac4485586ce0d8c6134145828a0efc5f5858710aa2c345718b4b06ce0e9426884d9239a2cfc8e58b49241e064c3e587a3015603bc38b8388963f07949ea829c828b16641df9503168205143a28c38828b30ec42a83bf0b32540c5a083a5028a1ebc49589331236525c58f4b43826a05f258fd503074a0d9c43f83e30b0e2d0c2cd85b716921f548e641459876215455881452a062d0439483670e7a1d1c5718b430f522c7c2c3859b0b6e134409b817d06a613648e687df167e080c8664c3b96820efc2cc950318721d142978b4298731ebca3f8c1d86ce539260dc74523ad2fb61ec87c4828b0dfc0a24beb8b0e471a0a2cab110aa051426c8b2f17d62ebc33183bf0b0a064c3d384d101de1c5c60d91cd17d9306e5e68c3f0cd230e25f6c359074a0f8c43c885705f60b4c5718bed0cd20de46324bed86f2317a59fcb470cd22cfa5f5cb2f0b0a0d645d791cd161a2b8c907819301562d04077884297d3483c257926097b30f8c8d187ae828b2ac442a84d9165e0efc0a29565239a2c345718bd916912f9e10082a497b3199c8e54bb98e4619acaa191cb1232247c43588592a812ebe56581a1165d2ac642a8ab127de2eba5dbc3d30fa656325dac5852afd2ebe1c08baf17d20b34aa6955907ea2fac5f387d10ae6164c5f6941717b22ecea979426975f0e0460d8c1d168e0b34aa683f50fa20e04a0b83ed07722ecc6318baf2ac62ee4a7181a30b321d1c64e87af1256246ca4b8c94976730f46218c41184e164c1da8573284e30eca464baf98c62ed4ab18bb717722ebc2c98bb3284d318e08581930b162d2c5a28b4116922cfc58f85930cd652f260dcc1b183b30743ed8b46983b0e041fa82cd168d306e631838118362d1c1668c1d07720fb260ed20907020b34aa69387282e328c60e8c6718d1306e6318b4724120e04166954d282e306a633c22f05a6531260dc3cd0b260eb463394232aee24ac496822f10ae218c3fa95511835319e2c98c6729c315cc64fd4c11101326e08184e901d9318e1c08c9b059a0fd43e88c9f079a16641d69209282e305c631822f2aed4fbe55888552b1e5654a708181168a2b8c5a485930f0e163490793ef02162c34ac886630cd2557459f87cd017646845a59209079a1e0457183ad15f208fc11786a12aee561c58f892b079e1fbc16883a2ab2353845a2858d27de042c586920f0156564441f91a707024824ac08af92b162d2aac8c3ad2a8a5642acacb4515c62d042c98573076a5304a4b558f95622154571958f0fa6150ca858697247e2d24565838107ea23f615388fca47f1f4c2c287a32a1e564c297923eab1f2d2c42a8ab115c60f342cc958f06ee564caca95990b0e064ca0b810b054e1a541da866718761e4c48c8921234e1fdc3d786c909a21b6c348876f222d5666558885515c6563caca83770b320f3456588c11232469cac387af0d421cf43a28af9168604dcacbc1e506a556565a495938fb244f2ac7cb1f2b1e1a84ac88ab0ab1f2ac4ac7959195f248261e89208ab1f21545588ae32b1e56448d48b42ab232ac442a8ae32b1e16641e6819916861d343d9892d242e140c2718b40ab1f0aac2cc83cd0b3614bcac787d91692199c903558f8b6e161c2c28acb11fa2d228d4c599079a1d348d4550b8b0e064c1e987d30b3e542c1f8558d86fa0fc2822c2ab045e19a405882529fb341140cc8fd8aa6f54dc48f558b8d42561aac4c13706a1561e1e685990f6156162cf85b6ab070ba4435558187a6) (q (ReplayFast.packedGroup 6 0x12cc72c8b85891e2b92429c39d072623ac14e82a104e226bc01488532aba2e142f8927f1056214415a86c90da21b347508d250c5612fc73a805b1d76110c74688c71cb1214e1ce839311d60a7415089af04d615a40c18557030a491c259804b030a060c92382710052356471e86cd287e546c12582b5109e214c4738805121e020c6b98149029a056c6cc8e292aa30cf4989551b9a22110ca8d543f8d9a06140c19247010a1ffc401928110a20ad41258d110bde55440ff8d1a9c7b349472c824b091e073c0f281fb179e2f6c1af8e3c9ab306140c1924700b6546cabf86cd04960ad442788e7121e12fc7244b85805215a42af85570aca55746808dd30d9a0ad4427885311ce20144878dc1009a35944ed95a30105276e0c1814902b605346df8d8d067a04f2475c9af073a09ac475955d170a1b346ac89db198e50fcab28db8a87f23ac6ac89db198e0e7413589af170a1b34aae80292b3248c4ad282091b7e56a44018851287d56a601485690abe155c2b295a9010a016c02b93d91b1a4c546e355a9805215a42af85570aca569c85f80831a76568e02d95a2ab4f056c0aa8d651b8e363402693151b82110c6e155a58052331c1158dcb067a363402b95a5010a020c223814d1b8201346b255a58c22179c36685690abe155c2b28803100a214447095890c8634ec22295a3897e4f62accc60f0c6e18ac6e18dcb00b6179c22294449a6b4e8c04249db93b60e7413589af11d62e14aae86cd038a20ac47488512b12243c0c295992aba26bc026818501ba0e7413581811a6a56860c48ac093b735641ce826b135e23ac5c2955d0aae157c2b48565233a00a46808cbd0be249fc41391bb13b634145ebc0590d51276e32a86cd1a0217c4014927f2482237c41388150362004400983992b42346c3158209246234344ed8d1107ee2f5c46a87030bc617ec3258d29062e0bcc5e94bd78c32186c6968d1324a2345a4edcd0d1a0206c40088013073201342fe8cfd062a178c178870313b62f0446a86190d4a34b43a98bd6ab431844321843f088e11146888d131a2e0134a4292a3244233f467f84fb063e015c0a6936a9ab30e7413589af11d62e14aae8d591a0217c4366802924fe20ac428959b2b1233ea6acc5570ad226bc02184b3073a09ac4758b850d9a55740c28d59038a20ac4748851121e5624accc0dd1a89562613d82b49ab3010c0c28dc1091e2f1413d80dd1a752e16aae8dd30be2349401481c5105620bc406880511122e14021804d19d636142b4855f0aae15940ab90bf0106356402d957f897e39d2a28c18128a12e1669280290ad206042ab84b31cb2123c5e28ba708221054abf8ceb007e024c6c280f9170955fe2b4855f0aae159422180b71cea034ca38c4bf1ab123ae4d7839d04d615a40c181810aae0614923804b096623ac72c8d251b0a123c125945183122e9a475c5570ad206140c19247096626bc1ce826b0d9a012c02081850306491c01481cf28a2092c4758cd71ae651c46f2956584f2187402c82b51066077aa38c1850306491c0fd81ff1c5239440ad86112a8651c48f7554387260e6421f84451c92393491092a30c6e48f4288835091d7092c0c0848f0bde243c5e28ba7179e23ac13c88890822105407f8d67198207fc2238d7ea8a31b3432a8041030a060c9238d11197a17bca288d0503fe346c3089542a8a309e430e8059140f4e240ef49af873a09ac0c18393030a5144acc81b5037a491cac48027080226bcad0824b2afe34946888d131a0a559414e86cd04f2346c50382170c9e32f422189f8ab4310042ab856909660e740c083931a3e3ac472a8e712b420a746fa827913fa02c44d955a18c3600d40fe81ff19ce3a74221805b010a1b3c9d193be935f0e741359599030a060c0da80270b9a075c0c08393135e46940d089deab3351441ce826b03060e4c0c295992b420a740db80272aba251aad0d55d2ac6566c2b481830abe0614acf81b7004e1004266555dab42557468f55a1848e092c6e7559fab3e09ec13b8df8ab3f15a42af85570aca34f4acec2791ab1566e0c280dcab3351441ce826b0ad2060c1c98557030a38646848e1b1b7a566412684b307fe009c0db829d1bbe558c14080dd1a8151461ce826b0ad2060c2ab818528a2386468495891b7a0934acc84b307fe251401355999b7a09340c181852b32123c70483ff004e06dc2e7841b08ce119411255899a1238642b481830aae06140da9247004e12cc704848f12cd51461ce826b0ad2060c1c98557030a5144ac484c50536566c0da9247004e12cc200959d1a0a33ec6888d1300be4c8422084431a36085c65e559d8496567cab1559b87260e741359451098a0a6cac485690306155c0c2959d0496566cab1802707fe12ccacfd599091e379413b8d44ab3b341467d8d0104ee0924ab1559b873a09acac4824b128956660c1818513c2278c0135589873a09ac0c181852b12009c68f81b51b9e091c4a25589873a09aca288df51a3e0ffc2008e551ce200d431180672b12373c12385f724fe209c8dd9347098a3552ac4cdf5080239c431183ff1caa00d4ac48e9d042e339cacac443259956266fa84011ce2019c31183ff1caa1104ac48893084d56260338623030a20ec9d481df1aaa09c406e5451830606140db802707fe1004a288d1f1caa39c401a95891b9e) (ReplayFast.packedGroup 6 0x380c989813f03f60c7c2898ddf26963832078c39d07260e6422384431c2a383425e9251262a12fc10a81ff246a386c71083571a82380c6ef82810652301a040c5570ad2101c25980071a12386424789af073a09ac040804b01e2073c5e740f19baa35aa040c5570ad2101c25980071a12386424789af00520e74135808100a2231c078831117de1e9c32f8e1c918f333c6de848f0bde0e741c98399038a20bc1158221111218ac20884431c1a384491e9251246a0d4491840f181e205c470840f183020452040c181174e00fc0c48d6a800f26bc1ce826b000e347c0408ce70082557401f8d8303025682040c007135e03c472a8d1f005202046e7804b11d63a745ee9591118d2f7600389af01e239540148d1f0102373c02588eb1d3a111c6aa947b0ffe201474491bb11c24ea46fa93a71d622f7425e92cd1ce12f7630986151d7239c42888457254523ae6c18e5511d6110c7388e890c5212f425f923d1d6235546d4809d04f6015499c8bd091d739540408dcf1b0623ac3ff91bb25022f945f98e7125862f725f9ce8924a2027c0ff82151bea022c71c4be580b22f760ff8df491d72f440428e891b52016c98a8e70810344644178805010239c402d8443010902064759119105e2014413880f010251ec25f8d548103020425e84bf1d6235545edc09d04f6035a475d11910a720bc4028001217e110c47540f19a3e00a40278043009a55746e78ce71b0603c44298e8917a236a45ed8e9d11a6209c8dd8bdd0002020c22280591ce252146fa4bdd830605240ad9313027e38e418f8513067a39c49a58df497b700a45e88da9262a39c402d938e97a3015c0a6808291d73554463c4bf1ce1214e68f8801248249fc0e094290bca17d41738e9d1d6a3a2420b94230d2a231c37c926081e3010c673804f1b9e00a40788801248250a474e84691d111aae39b87091d7103c621f808500b63a242298e70800f26bc1ce826b10a6001c35588eb0aae010c01f8569096603c41258bd1091e51446bd4bd1808600fc0148e3d1ae606c412584bd1c9207141fc8827105620342628d45013a01840598ae701ea1f9a475c6ab000e337a471c09d016d1aae003839d04d626bc42980f1049615a42ab86ab080e123c2598181174e0e4c0d181a117e22f74443c5b507e51aae1ce826b135e214c00386ab01e2092c0c08cd7009a568466046ab81e2092c0c08043007e1aacad08d728d57155c2b48043096600fc020824b091e514424785570ad212cc1cc8471097a2f946bb84411afe189437382b70636087c6c340f1805232f40218041007e3444aae8d0101e2346c355862508e6221637382b68d5733f46808d11073223aa078c5ef0da2234c92088df097a344c22086150c85001e429800701e212f468940f1800e214c4d78029098a33ec4278d1b0c4a03c42218d111a2e1b9c46340f18052213c68d805b010a20043ff9241237603c40ff8d050c464d1a078cd010be2557493f8d00800f214c4d78029073a09ac00386ab01e2213c2628d50909f016c36885e7088a1854a2240f180b60fe41258029013a213c4428e51009e01346e58d7f03620714413882b105e1f9c4068805016603c404148858886221a427c6d10bce111430a88e328f51aae01484bd049639b436886ab100220d442782b504e222140268d77098a35249d490bf1bd205340ad8631246236745c2c33d1c5922162b4855709662e1472446ab8bce15a40c1855f0aae15940c2921b248207149ec92471c9216f624784470821001e2de85f128d220bc4028853135e00a425e80071d7651ec02d84c51a91001e37380070be251a441391bb0c4a092c1ce826b0d56110c44287351c9922163738625110a231c72e488580b61b9c31288850412231c6f28623268e13146a248858aae1e9c0de856907320c5c44282f31ab22f3c46384b2910b231c71446ab8aae1e9c2f89469105e22241258029073a09ac73c8e690ad2155c46384b31c92123c20a865f8e422fca003c5f128d220ac4068625049600a42fd86ab016e001c32f8eba8d5700a444284650d55221624785fb0be218943738651087e116475d805b1c9116f6429824b135e00a41ce826b0ad2060c2ab818517a22214923804b0bfe073c10a84b31b0e16f42478e291bca35cc0ad805901061ffc8dd808b0ece39822dec6250aae2f3c5ed921d0dca0adc21f8dd51ace35cc6b780590bde0da42de80829bab06046ea8ba697b706045d38bcf17b6375607f8bee97b72f3c1c983991ade1ccc1af8709069e2f6a6c3c5570ad212cc0c087a71baa2f3c5d38bf317de1cac07f8d869bab123c7148e5d1ae61b9c17a8d5997a619945ea4885849600a41ce826b0aae36e402c88850f4e37546ac86250ad2155c373943f0e6a12caa1fcbf30e422fba442c5fb1ab2189437387350ca2370421f85ef082222140424d598c4a123c48e8dc097a32f444298625049626bc01481ff098a34ec04e86e71ab2200440580b7091e1cd46e04d5980aa00a404295a7217d2f460ff82091b7d221e24788868e071c0c46a48eb9a520c6c27682f717a1214e47589af10a60e74135827100523564366943f197a010c0208d112aba34042f782b524fe546e920884ea87f1b3412582b5109e239c920890f038a38f671e804f0086331a71eccd7008237026acc5690aae3494675824b0086))) (q (ReplayFast.packedGroup 6 0x12c1ce8393097e48d449a87ff100a46ec40a88e11a9a115c60c8d5700aa24546fc8637254648f427d8d5898331b3c9d38c1904f635126accd571b0a36ac48a80df029a37e4096831f2461353674693a71c992e1602a80571a9a48f469b493580560004a3d80850292353402b87671a6d202e01581850306491c73a8e49274e23844028001010a052402c80571ab237a46ce8d77027a056c5c240b39baa21b4712802b030a060c92380070c0a06d482481810cb24a946c983f70bd6131425e8d49013a0154a3d88012436202c2098411090e1a3c12081cb039202cc01381191aee03d407f89350fd54a966ea886d264a38960c28183248e345c68892a51c4a3492952c1850306491c68880310bd602043678611274e4a9446e8d1325024d62712c03125f521b60408dd510da1b3c7128d011a4a00bc97dc4bd2b1e344a6c3c6031b0d38960408dd500564ce40408e1d25f521b60408dd5000e4ddc01593a310da389497dd2fb1b8d389625e8e24a747185402d92b7010a371c40288e10c864efc2f28dc1271f118c6b353779a2e34042f6802f254a344c30a805b26654a9625e8d250c22190c9d192a4a6cf1d9c6cc5339ab1e21b631d85690abe155c2b293d910da522402c805500ae39d46f48d491b3a4fb419e822aa653392495b8dc0a5f721b4a4480551d1a132c6a652a5aa4202140a480570ece33fa824cdd52092001c37086c9010215a42af85570aca4a9497d932527b2522473a53258056563a97dcd011a264ade02d93b2a54b001c37080810306061492392a51a2234946898031274e016c69a52a5830a060c92386c9256e396473a861525494ade01581850306491c3648611254a4b3472452a580564efc4708805000202140a4805b1ab2055c6bb5049800e1b8436480811baa060c0c284012092345c74686112912371c0da9247004e393402593bf1af62384402919d82ae0002824c0070dc2389625f845701020e741c9839905422be4acf863724624a8c91e851106a207ec1ba8267165e0aa45714dd59baa337c70ec457028937560408cbd1c3a33ac66d8e21197e375466b8e2519d53986033920a9c4b184431d8183030a4e9c46e9281084e108c03284fb198604fc0a394e501b9388604e88909c3b001c67b8dd519ae32f401a84bd19b6185470e8cf30c2a1b7c32c85eb098a32fc3b5806119de109c300879b111e1a2c90d94309c3b1b7c32c862d0f6a13143638cbf04e2027403093769bab32f40408007073a060c0c2924704ce331ca448ceb0cb2375436f8cf69bab180c253868e9b2712f47244d87894e02226b7c059010935660c181810096044a603c659256526be0c18181022516fe5d68e088103020470a89af180e384400385bf087e356466784471c12359e25384169ab3010c70484411c1a48ac6a080930ece06646c947678306144c09f45bf9c2235640408e15135e1d9c60380291c22001c6678d67010a35bc2df8e028ecf17ac2f68e09009e36f22dfc8012482486c0148d871c421d9c70485bf009635ac2528e1d0e120c3c39b45bf805206046de80510b7e071a3b3c029009e01346de8d6b038e0b9c17b87671c39361e40288e10c26190c364876b1c3a38943cd839d265a1a540e982669adf35bc3b78e209adf1dc470e92a51c49359e0c1805b00b2015c7068ddf1b26144c0a3834b067a38843b78e02980f26bc0148e110102342400385e50c0618143008e09180e014470a8ccf088e333c6de8181045608940b8956f022a364c17381c7105e20149924c079c3a36f47048399007e35ac18d84ed05ee2c424d7ce11030606144d780270b9a38440408e15000e2fbc7048185030626bc0138bf31a12301c70e84011c1a38442208d59199e016c01a818303020214400921b094a1dc46b592b71c0526be0038bef1c122e9c0408e151a1206dc6ef8d670882383491e84bd097e364c70d8d4100c626ba6b3c1b5036e08946acc4710289301e398879b1c492fce0c181850bbe4bea5f7c60308c62f96253841a810302045d38007123a38425eec31f26952e9e0c1818526cd020670880811c1200a4684839d07262e9c30786250c5618a470d8ddf053a3834aca8ccf007e35ac0c0959b1a8206241408ac2974f001c48ec5f90de2511a040c0070bf2013c021804d1c2211a448e80810ca126be30e9328923b35ac667860f0c5618a43138ddf1c1a388402c938d1b2603c427d822102d64c4c18f88eba6961c0e41d81ed912610aa078c18307260e6409f814702d60d3a040c6ef1c49001e4d780071c3234240408e091c22013c0268d6b008600a43818e151b7a07144178805199e03c40f68e0d00b6111404241eda47a23aa078ce15199e03c42228e0d0c6e0892078cdbd199e060c0788149029a07b409e8d928e07013c6de8e191a1207144178805104e46ec0268d6b0086333c014801100262e9c3818e0d0c56189c02d8ddf1c424d2c9c6808b063e364c701816b26251c0e2fe8dbd1c3207144178805104e17c40d88d6b174e383448e83f91c3215a42af85570aca467470d85e30caa186c3814ba7a62a23ae5e88d92918f20a404140f1a0920712040c0071a1238644d785690aae101c2f7848f096602041268dbd01e2384232fc807000103c60208ccf005203c42088883111646ec403804b1ad601046678183000205240a6815b1b26) (q (ReplayFast.packedGroup 6 0x2f92698c4671a221a3c3788be5a69a346a4fdc00701020e740c08393036a06dc2ee82670d1e022437a829d2b36567cab189b113f602c469844678c06010c2338be4a8a300fc08c53eda7da3442a23c5690abe155c2b28d13048e4f62a22cd5104ee37c2a1fcdb904ee34ea9f6c2471b814ece1ce8393030a03749d1c4cb05394dde133868ea69b11040a25339887e2f6a939c183030a37549238d5aa3c70dfc1104bdb8bf21b74939481183fe37a2093c15d000102de04292af0d5102ce02c93610d5101460598081024e02dc68d8ea119c6478c02893391be20164354883710222f6a99cc4011d42060c0c281b7004e01340258e511b964464413880f17b72f6c25f8d5097b701545ed4051a3c602cc05b80811a36049c750839d03060e4c0c284bf0542354413d8051248e099c6e59325848e2b6a028c081016602dc67191e3024e12fc68d8d51013a3a8413d80551afe10040158183030a4c946f881b7004e01440fd80d71c6a20440ad8803217d4c9604e80550c3a4fc28f1c0b3016e346c093800723c63a84736861b19c600acaca8e50a5f7060c0c0804b061a05c408851e38c06129c7428e4588c6105a05bce45073a049c05b826723c6300291bcd051bf237a47108d3ca3c706d40c18185080248da760cba70ca139161ce80b704ce049c1c9959b03fe0a726adc02b0062344205bc127000e02dc26786f10bf20e741c98d5b29de0a726dfc3e11c8936ae1c983ec9ab7049c00380b7099e1bc42fc959b180218a43284c018ad2157c26646538ca6300457082ab1671300615482ad15d9194e56d8653160502de00386f10bf2049c2b4839d0abe0e4c34785d1016e1944104845911ab0a74acd84cc8ca70abc57b40b7800e1bc46008185030617e434785db0bba009c01485d10ca602dc093839d072623540ff804b053a194421f846f08b2566c8f188010ffe486c9408d5b1b5639326adce791d824d746ad4dab894a35ea46ac0070de230040c281830bf21a3c2ed85dd004e00a432980b70102235421f846f1b8e11bc22c8dab23c6200492082ef1cba44646944c01830a060c00386f10bf21a3c2ed85dd004e00a43488653016e049c040839d07261e6c46a843f08de1164600959b053a07fc97d8dbf23c54bee6e98dc324e3186c96651e3810a016c7344dbf9a62200492091191cc936ae6868e2d1c5236fc02d85f71d75300646a84590abe049c2b484cc91ab001c378871f8bf21a3c2e886508ca71bc42fc84a70d1e174439a40b7824e33ac65e8081073a0e4c05b8ccb053a1874acd946d197d0bd602f93f0816f020409380070bf21bc465e8c010d221a343298185030617742ed802705ea335c05b800723c633da05bc487006a566c0ff8cbf198e027412385f728d249c405b42f599ae33ac1ce839305ea1c7c65f82a104f636aa38fc487097e336c30d820903fe334c67785f3006a0fdc1cc8cc7062e06c412382f328d22f54413882f11aa222438f84149b5733bc1cc81ff0412331c6698317048e0bcc5e042f599ae33bc2f98ceb073a0e4c1cc8ccb053a09e4acd8cbf00be36ac025821519820c6417a8cd29b57332c6639469237a1aa2600ccd719d60e741c98dab03fe0a7410a81ff199609e467b879b19a606d466b8cef25f6012c0e78cc105eb13b417a8c00a5f7060c0c2894b004d36ae6758dab1d5b247466f4dab998e183c31586291996336c13c80672232202e8de81de824f001c37081271b56202a749ce69088639326eac02f005634026d5c5f90112189426786509017001c0938d870166020468d8ce31ca200ac4058dcb223217dc41788050b863aeca3d805b1ba9170e22185c290171b84302880b0c0a36ac0444dd59cda132c6a84c41809631026d5c4cf0289049e00380b301020e741338dab1baa346c12086e10c0a202c09381850306491c25e84770289170e25e8e6c824f06140c192471ca212f4736802b024e4d347544127897a39b41fb86e1024e0f7475687b50b6a1f8a093c05b00560214093880304e207de42882b0824f00ac02d80850ffe4a0440084c51aa24b3421292c3013a170c6f887eb03ee049c6d24dd59b5602cc00386e1073a099c302880b1baa12f43128007123a345c7348e9300564d32952c39d072641263638e25898a0a6a6eac6250102001c32c86e1073a099c0c28183036a0e4c10a81ff0396009c262829b13021b1c4a587b5055a0fbc4ad4dab8166001c6718cdf1b27189448e480b830a060c923843f097a202c9398ce2901710fc405844324e639b2405c43f24e63942059c007073a060c0c280b31016359c92382671b0d359e25e8935088e11146c9493599b6110466b480b816610fc0408007101624d422384451ace21b46884d679832359c4368e589acf12fc43686cf1b82351412394292a36562260cc86d1c9124d640580b3087e02040038cbd19d6331c3678247285220ac4289589197e12fc66d844119ae21b63018d66901702cc040839d03060e4c0c29247101632f46758cd70d9e110466d84bf197e0a8413d8b03030a060c0da8401004e06042698ac315f6072c0588ada901706140c1924701020e741c98447088a344472c8e490c2212fc1508d45013a01549f88de503f6550a059c0811baa21b4712802b016624d4ac7880a926b02cc6ea808110da38940c28183248e06d48248401004e) (ReplayFast.packedGroup 6 0x111c0a2480b8b823a747568e71097a3ac43088401110a39542f58183030206140628ddb004e12fc1208df5036a35546e7805f050200ec4054ead8b823a747568144910b01244424ead888a11046738e55007a221625492d290a70e740c08185018e032c02382688b8317047568ce68b8317042858e5500624cfc6c193391b9e17dc4428df5041238e40ad885328c922162e09273267e360c99c8dcf1c32142c72a88850a1639540188e8926ee39c42219354a6ef4c545e88da8910b01642fb803110021ffc92091bb038e1aa417b8eb11d6a189444253398a1639540188183030a06d402381ff042a009c6fa8e39080201640ad9338a67f49cc2858e5500620e740c18181030a011498c8269036a07fc0e480271bea0444200805902924ce67388443267d4c660c08185018949ce2858e5500620814108821b1bea373c71c805924e6209c41791bb100a22240458eb926720b1c98c8d83008a4b4c2688bc4a63300c40ad9319010d4ce62858e5500620604065848728864c662218e8924a239c2939c5f70302061493f94650482360c02280c48b83347c00392731ce212fc25e8d551d6202747568ce700aa08142e08df4a4e7051400382051bea019c7568ce724e6110c7448e552692086c2fe81850306491c355cdcf1b060e6471c831502b6020c40087ff248246ec177808b0d563ad2953c44302893ab61ce8181030a085c10e805104d200f40624ddb830606140db807b004d371e2fb803b254e49fa405c80b24fd36fe10a8e388fcf055400045c18502187498c4125836646ec0ef81db0b8204943f34d118bce190a5e2c181178a06046884da18b020edc3cb4d9382a202ca6c6ce15088a38326b2c46700de35142208d489a63111c7264bf3824236825e2c1a103522b4a4fdd429056b546c15a4097891e2f12040c051199e020465f8073012e014c6738cbd049613146658ccf19d60d5e36689f8812f025c0288081197e01d40398ccb00e2333c1ce839313f633ac14e827906ae189c7564be5a6724cf24fdccdf1b26025a4fcc27927161aa204bc051010232fc0398ccb199e32f404b8279098a33aa04bccbf00e6333c67180970451208649a8bef19bd0d5e6618ccb19b6157c1c983990aca33cc1ab852b09fa0cbc6044097997e01cc665805300ea336c31181df106e21444fd8ce7106a4904a148cc70c0a01c4661800b0302025c12081d706fe0c34660818902962a9204bccbf00e6332c029807519b6188c0ef883710a201c40c082b107ba27e40e48359034206940d48aa515a60de45629505158e0b4c4108ad0810301440408cdb00f2025a4fdc24b0da20ad246ac93519c50206028809700ee020466540978332330a040c051199e188c65e809d00a64fc2028c0510102026404b81830302061446a8027127e277e0cf893891ab01440408099030224f40cf89428103001c028839d072623540408267039a072c33b81b504262e9c5f985e307da221a040c00700a2060c0c28081036a181402081d7004e0e4c8d288878302250c0d0895a81032354028808103020e4c4ef89fb1a62091c5f2803f012635940c48aa5034e06945698ac9110e371a5f2c1450102091c5f28d8d00a12f960288081073a0e4cacd84c5097e0a74a23820b17c9363669d8dc708ea06646c64d31830606040c289451582251c013819f01262a9a4fdc081000e0144233818127da134456081a315d5277e0a289df000e0144233839d072634c4150829d097e27ea698c00700a2119c1ce8393098a12f414d89fb841627ea4efc00700a202041c9959b19f6277c13d82771a4a341437082071a030fb432949df830606040c2894b158625240cf802701262aa246ac00700a202041ce818111aa010401f809304ce277c0448d012b3634c46928cfb04f62aa40cf8ac29a630604698824713fb27f45534d318302374c69d8d6504f606245614d01828a001c1ce805111aa010413389df0112119c040839305420a7425f820b040e27ec1f689f927da091ca238be58882372a4fcc18115c2068456049df800e277c37086f50732014446a8041007e180418d839d04ce024c040839309b20fcc69884bf246a27e46808cfd1a52349467d82f704f62bca4fcc9f917c934c61c9818107e615a41ce855f099a566c14e82071b7e34468668b3697cb060451fd43b13fb067c56049fb9a22346c2208d1293bf001c30085f9073a014446a804104ce119c04085570d22137c3d185b50fb20e741c98653246a05144d9ce4d1d0a110473448d58306061446a85cd0b9e009a46ac00700a20e740c1818513f6009c2ed88d50de2085c9bb48d597ca06140c189fb004e176c003805101020e4c46a80890d1e1bd44d9820703fa0fbc4ef89f9848e376a4efcdbf13bd26ce1ce818107260a74acd959f1366558c05889fc91ab2f940c2818313f6009c200800700a2119c0408569073a157c1c9824104ce07f41098a3f13f239246f2861500ce23542338de5098a516c6a24a3f880237c4736862300ce28fc262945b1aa128fe2008569073a157c1c988d493f310041ce8393147e0a74acd959f13f211046f48d491cea4ea436788332b1128fe200839d07261b84262829b147e11046f48d490c2e51b251fc39314b627e415683ed147d2f960c2818313f6009c2ed8401000e0144233839d1a22344c6988267042e))))) (q (q (q (ReplayFast.packedGroup 6 0x39241ff8049004e33fc029918a800706dc0038183030206140148003006200bc68486cf19fe22446828073004e0ffc994812584ca049267fc5690302157c2ab8565030a4f6467f8e489a1306040c28e5919fe374a682c181030a351467f8d3a901b02dc0038181030a347c0148d048f3b02dc0038181030a1e7430b880d1c1a33f49668d05806200bc7048dbd19ff12c413280cc901b1e7430b80b7101a39d460c8cfd80524b3260cc2f1000d203630b805904f21b3c96d86a88f3b02dc0038181030a377c6f48df90d9e4adc6dc863184ca011c092c4af019902de00380510016014c092863100e6203460c80b71bbe34140158085100a23845e08bef1bd902de028863100e620340038125183202dc03880530c2e346c6ad802b005a34246898cff0f3a349467e8e61256217a468693a51a51346e30b805100a602143ff91bb27ae346c13c92cd1c19346e30b92cd1ce902de02880531c2a346c6f88ea1005602da406c4c50c611e7668d8cff1a0a34b422288fe8c63049402880530036001c6c186050f3a39b47068d491a260274406947b0ffe46ec40793a91bd201dc6ce80d704e209ec73a86590c624acc0f586e10cb2157c2b2850f19f636fc345852b099e4fa267dc6590032006c2ab888d911a36a408d488d8abe0e4c1cc85650e2a1e6c3e1480d887e111c4e58e488f3b01440298d57088a18546ea80770f3a18542228cfb111a20326eac44500a2014c6ea802b1a1233ec9908d049bab1854a414d8d8bd610426abc05100a6002c0038e151a3635440158d57010a1ffc8dd8d8d1b4a01dc6f88dcf8c46241a6c6c0071c2a354468d80510016355c7108ea10cb2014c01580850ffe4a046c18605024a006400d807f0aae0474472807d1d5218c49598d8d04e236a408d86e11b7f1964363868b099e1d4c3a893e89b5319643da86df0d8d3636003800b1aae014c01580850ffe203c9e74d83824a014402980071baa306404288012482360c7368e0d288e234c6e14d839baa001c0928c192b1e014403f822503de01dc0298dd5000e049460c80850ffe4a044009241003238546e58d1b1aa2369488c8ebb1c42239472885f51d423aa49fd8ea4983301440058d57087e39b42238c189aaf11142218e8517de39426aacd3b26ba374a68fcd8d1c1a385470d861125990496028807f00f604941124ce788a22eb248ace15088e382234ec61d0d52077c1408d40824b014403a807b00f2014c03f8007045212f452781251c3638246ef8d411c2a342422393b6824b049434e8d571aa234f49fb8d448d3b20343ff8805237623845e089150d3a3a825e0cdf11bf24e9c6f24a4f88a2272a092c007087e272c6ad8a4f024a111c6988de51b324bec48a8d73107620145e84125949e356c68d8da51be2511404e8124949f35442238d44824b049474287ff25f62f446bf480d800251ec40649cb894e490a4ded2371bbd26be1f587de906301344d7480d82a233fa405ce6d08863942401c603082d1aae09b81788b830614a10445588aa06840d489ca88ab26f40d18a4e85e312bc969428fa4f62a9205ac181259d001e00380b51d3a11bc74440b5800e02d467384711d1102d600380b51ce2115c74440b58c2a02d472a8007087e4cc205ac00708c63a22003c007001602d472a8145051e355403a80691ce2339c22293db1d3904062fa82f702010a3e1478df5028a02d472a800700a6002c1ce8393073203440cc8da900d601e46738e71088a3a74744850b0bfa4d248df8d1f1b063ad401582f11b9e09b418d86ab05ee086c70c829b04ee55745e042f1a692142c1ce8399042208541358319260d0a3e0a280b51caa001c029807b00da01dc7388ce71b52111474e8e890a164d248df8d1f1b063ad4015814d03fe11546e740b5828a001c005801b07260e6405a8ce7088e110c0188e9d1ce23a243148ddb00f20a3c6e785f705e21bf410d82b71c720d3475a876d0ca23ae42e5883085e3001c00d800b1bb637d46e780791b5201d46aa8053073a3864134827705e2347c04e9469024a209a178c00700164c62147c00700f236a400d800b1bb637d403a8d5500a6084470c8dbf04ee055419390bf255e076a05ac00700d201ac6aa81991b51001e0c083990b823a744058d1f000e02d472a828f028a111c673803f008208646c18dcf1c720c540c482f115890a3e05a8e551016001c2e08e9d030a200c25f80dd1ce20a3c30a84411bea019c9884803816a39542e08e9d030606140a284411ce2100425e8803004d02d605a8e88900735540db8df5073a0e4c40140b5816a339c4058007043238e42e08e9d252a1dc475a40b58b823a740c2818307fe02d401381b71bea185c405800700b220346aa84bf1ce21114988480d830a060c1ff80b5004e06dc6fa85c11d3a0e741c980d123ba111473884bd10073ac41528281129102d64058d1f030a060c9238dcf0066010c0268ce71b063914243933f1ce212fc6aa809d00aa055c0c48083016a2034401533f8b823a744058d1f006606c4003818107f21854222805b2622355404e947b15962d0440080f50fd54c460c280dd04e20a3c21393111be939160268d83073a202c0c28183248e09b46e78d1f03020e647448e450c0e3ad418d82f726732b1456e80b1161d49ce3038e449017170474e88851caa202c01e8ce71d5b) (q (ReplayFast.packedGroup 6 0x366205bc007000617e437885570c5202da2abc00700060a6409285b90b7e30640288053010a1ffc8dd855700e637a435484c51ce9155e2af85b90aae15a42b2800700060a642328e491832344c2df812500a2014c0428801248244649ec87ff23761b7473a869d10211b7636e8bda8b73001c00182990b7204960178031030206142328d5b024a37022dcc299000e0bc42dc489180364b122dcc007000605142dc84c50dbb014400c85f90c4a006c32c85e30dba0e741c9889105361b1c2678cfb0d1522460ff92b5099e4e0a2dcc05b010a1ffc94091bb0b7e000c4488915259a16e430d8d251d7607fc6aa489180a201cc4484915884226f4acf8f6291234d5444848158822484c93f45bf800616fc2378e108b7f001c14c88151c1a16fc0a2446588ca2eb22dfc43f088616fa40ace110006239400342998006001c00580510092205470482990886383470888e58c52247214cc815053209fc70642998016014402288151ad6011c6de80491c1200a4003800300b6239470182091bbe2454312829904e2203248acddf1c36170c8ea8d4091cb04b40ad888da63a20ba40ac27f000e000c40a888d0726051426a8bc504120fb2446c62b00160144024891d1d25205640a827f000e000c446800b00a201246f28de9088600a4448d2711bf1205613f800b00a20124001800703b2016440a8e93111a170cacf88910ffe46ec35481df0c4639d2448c02901092236378800b00a2196431292a50d8a0a6240ac1d904fe001c3188002901b188c9c84631801615a42af891d0c4a184e26685c3873a0e4c14e959a8533004400985f90aae196436e85e30d8e223434580c10d1909fe00180cf8c52033c003412d8bee5192079c0f3155603e456240f381fe03ec55240cf8bf21bc405bc4590ca1000e03f8007073a06041c980b7000610fc9b18915019e11142238d311c9230640058029008a011c6b38d731b82396425f82a10bda351402a827b158609fc04180b310021ffc6f29241102a18dc9519221038e48f427d831f01e604b46cc427f829205349b340cf800602dc003843f26c6245403f8181030a39442218e6d080212bc0678ddb0c25033e74284431cda00c421f839d0726002c02285c31afe3a8425f8d5105420154067808301661ffc6f888150c6e4a8c910923d09f60c7c9b58da4819f05240a687671b49000e00182991be218c473680cf0c4633f2067c003053237c402c80b7019e3944018807f000e09fc0428dcb1002181413281d7243608a4186830f1afe1294752479d836a011c0134631816e0a640018df11c2a01640678e51006202143ff91bb0d5212f47504299800602dc0678e51053210046ed8045008e35fc6e585f7210a18c471a80571b4a55440b58e848c63000c05b80cf1ca20a642008ddb008e372c2fb8031030202146e388010482486c208848701950a660038181030a39b414c86311b950a6602d80cf1ca209fc0228d7f0bee016c0188007010a421440087ff1c6a486c9209281094a071c7528e8505ce180439b87091d5223946d2816b2aa109fe0678e510bee00c40c08185010a371c4008241243650c406640cf800e01d630180490531000e05b807f000e000c2008075005200c4017802d1bb622440674075800612f405b80030f3a100403a8ddb009201140238e091cb21b3c4064075816e000c3ce8075000e22446f293b300b209fc04248918c06513213fce092b3e276a03ac007095e02ac0c081850016014c03d8075019a09946738dc1010a32ec6f2827f1a891e7600180b7000e06040c284070f3a2244005805300ea12bc25e80cd048209940428dc71b7a50fc4ed4891800612f43ce85eb080e000c20080b700fe22446ef805916f6011c1124b7b800e12bc0c18181030a009c06681b50482371c6de4891a766567c4488055010a276e3ff8805237623849eb8bc0912334f44ed805924151e7605b80030802376c02380450bd622443ce8d6b274e12f46c2479d800610046ed80b7008a011c2f58891233a20043ff921b248246ec40a8413097a01ec2008ddb008e17ac3ce804500fe0e740c0839317a20a84910822b06f20cf45c28dbd1c22071c22b80ff16f52e1631b8b8500f6101c9d38d4d1ab2115c27d92a297a3108406889db274e48aa4edc5690abe155c2b294709123002c46f88e1243649044028413010a000402b81490f3a358c3b38d7a8f3b1e744ed480d9b8235cc2f68e590c22190c46f88e124822014936800117a238a40a495511b311e7607d81c68c2703341328224819f37046b9860504ca075c1868228800702dc00180cf005200c401780070302061425780cd04ca500c6e040cf819e306214cc4b1083d033e0038659053212bc0674299808e002c2b4855f0aae159412082992482234cac793d885330a6440080848533061402d805900aa37a46a4829901b9033e02380450092033c40080850002016c02c8057029239246bb8dc31bd236742f590852aa238b2067c0072482033c6b993291b821b242f681c70d1e0bdc3008e5c819f490490d80070bd6104cac78d771b8612940e38e7905ce03ec30080010e6e1a3c40287090d92238473e8613277d000e05b818303021e740db880d0006563c73a86110d9e22449d388e1100a0214000805300ae05246ce813d067a38b40ad80cf1aed22460038183030a) (ReplayFast.packedGroup 6 0x34362e585c70ec909b6136831a9a1316943df4d0584d20c0e18183a29a031d4c2f14cff846e11fa67ec0c304d52fb64228bec8d631994abc426d872e09b2357c6af0d62178a67dc1c9045533ce15f81d519df08cc1344ceb879655b2673c3c729d9338e30b8d1099b715bc2794cd7875a5502669c5912979239630388e4987b0f2c8da45f58b1e475a078c5f501e12cfe1eb8b3e926b023461e4201840224d23c2c05928c51e0e02f93468e0f1e0c38346578f0a195a23dc3fb08f51b0615d86c096f716645bd49bd878e26f25e2c5a71789333e01d9442999718b46d44cc780ce3d8a3b3c0790ecd330e2fc90ec894b00e42524cc18b0a543a65fc04d290d32f61d591ca9977479493a4c198d9a186c13d86550d4d3006960876b0ede443a462c181118918c618586308b87181c2e14bf38802376a5f2c58d0f452f6e23693f297a301ec9514bc1809e4c1a5d3c78703021e9c34186730ad6139c2f146c187b21b040f49202970b487ca6280c896f70f343d749db83ca4bf24dec595287124562cf83d70f85239620b858b27dd235631985170879223e3e89264910b1f9439d48219a32345c2b5432da34e1eb4196886a902b0ab494348118fae0fca406c3d522b51f061cb94da8f3b0a7415080a128f11bcea4f83168dbb0eaca4b46898d12498234ec3d90d6e1f021c2c385117918c6071928c8c2701649eb45c3809a107a2e0c06b01c205840a145b9830606143ce44398a221d8a1a3c60126a50bc63cd82998b6a1f7213fc19f034e2b4a100c445088e3922078c2f7038d0206301938e8067000c00380330dee33da019c0f10102338c00382010016208466d82f10066014c307827e840303c417885c70102338c0038201053224d2100c2f1000603c466d83470402183c019827f911e109a019c2f10ba2171c0408ce3000e486c920827f00661a3a100c0670402332a1a3c2f101e217442e385d50ba615a42af834708724acc266443981e2336c1a38cbf00c2334c2b4855f1996133407882f10ba2171c0408ce3000e18b4679808b106a486c92080331b0e1a3c46a827e868f334c1788ba701e2336c307808119c6000c0c280dd0b8209c4665806703be203441a8935088249040268e3d24da3302078c2f108720bc431986370b7203c466f42f185e202041a388d519be48f42dcccc3097e066465f434785e210fc436800685e3001c2dc8cf7068e33bc178879b26550d1e0408ce319ee000c3b88cdf068e334a13fc4a704fd16e60408ce30006001c3008cef0ee2334c66f8cf7068f0fac2da8bc485e3000c00386010f361a34345824104c2121c2538cc7019a335a078c51301e10a669c78cde84ff335c24384af1b1a00d465e40338102338c00180070482098c1308cbd198e00cc46940cf894e1a2a040c003000e17e437982990c4a0d1c00382f1053218940678cdb04fe332c033808110190bc66798299019e336c13f8ccb000e0bc4669832917c90bc610d8002853309fc0678cdb000615a42af84cd0532086c6798ccb0c46019c0c183930732334c1a7808b1076224c21584fb09fa330c03881468533033c2b4855f099a000c13f8ccb19b6001c37985f9030a189c14c80dd00e2330c328843f04364fac66942998c4e033c66d827f1996019c00380030de617e41388347101909fe1028002810309c46d48cf6800702040018cdf0b72001c13f82f100a109fe04880811c22020414c8051072601b41ce80690536170c13f806f0abe15940358523000e184c318808d27e918c66c782771a6d184e23389b28b8701bc2af856500d6148c57f808d17e62aa213fc29900a2001c5ed806f04fd0a662dc8c18819b17dc14c40818102033403785b9183201422dfc09b02e6088a088c351244102060018081000e333c066818111ca338c25782f1019600a40238241097a12fc66388d319d632fc41586cf04f65062066c003000e044406685bf01024d8c49a81448b7f16e40668111000e119c17880510b8601ac2df81991b39170e0348d65028916fe0358145088206646cc40cd819a000c0038ce30b720bc4028806900d635440cc8da4822311c408845b9801600f4028446580ce203214cc03b1029049603391d4822304440018081087e118c66b8007095e060417880cb0052011402382411982331c2ab943d105e13b44448cef0c0233dc3cd8124822311c4364843f019a000c00381810102336c6718615110a12bc0888cd70196011c9df8241198e237c9208556819b11bc06641258076510c2439352819b001c2fc812529de001c5ed812500060e741c9829d053211940058053019a01a4acf85b90b7e0e7456d821704cd16fe1c98241043e34022dcc00708ca002c17840cd8006001c0c08185010233ac66593630d52335c41a84af248203341208265198e155e01d85f724fd11960038631000e04942fc8ec0853315a42af8ccf0c2609fe2b4855f00d21332092c6f1000d04460c08185018a02de34080c68007001c00186f1000e02dc00181110c5610fc95c4111800e000c05b843f17b6001c14c80b704fe000c08884651d2504460038299016e09fc2dc85bf0006060c0c08465024a155c2218de900b21aa40598835029249040ab815d1aee38b448b8111042a39e41738dc30be6071a2abcc010b8601c42ab45b99cea110c72c8bef1d19155e6f28e591b26))) (q (ReplayFast.packedGroup 6 0x536e2b084cca97b0c643848d3c9ceb0d8c5564d3d9cea34f2a58c58f09fd527e1b28b1ca913177c2ea8764a90f165c095819ca3730f048dc94f6a90b177c2e68736a58b4b14aa245038a06220236ac6d5125d520e1178284a8f71cf4270852a970f067c5c35479886a14aa962d2c5107d51c6569819f157151966d482d3274a2182a31cc3d23f21ac2971c3c70e8e2dec9718da8a8b747e43cb544785a64e92a22c13303e20d4aa21c18128852e8e25b926e97232e8c5c854438b1a3612a1fc3d327e94d563208144989b18243994c4b98964d546264c4b8e46312aa1ec08d026a05d2149c293068950ee1ba837b05c950869bb94210bc5374e0348dd301352e8e08f8ba2a87302f40848190a5d30f4c9745431803a005c06e54219122008406e541f8b4a12f493254198446088404c8650a8270e04ac054038e220b929c9c3af0af64e4a9fdc72b01de53d29e2c58b02124f1295bc12f256d4fdea3f877aa55f04ac95753f586f60fc2952c13500d205f2122c3ad048a0bcc17492a4a7e702ac90753918cce4e429f8c28121294fbe1d282faa7db047446153e98cce32f29cdc1b3273607729ecc263059d4f5e1d58796a79f456c6ed40ed89d203b41cd856aa52318cc94853b7896a49ba9d9c3812a994ebe1e283cd18e14e9611783ad0fdd4e46391879299fb1a0467e4da985a60d746d4479987621e628e5c5c70c0a391265ac6091c8932a62d091ca994f003400e811697f7319ca62811697f302f40cb42ed90821fbc176825097e32fc46548bfb0cd232d25f8cbf90cca2fc25fccca717f14e3e362933e8183072c06053798c0e1cda9bbc01f003203729b5c7490eed4d9e1ae8334a6bb0f0ca0953558e5232ba625c721189503060608266a6a71c4c27482e498574d4c6158c32a6a70d9c1af8c58a68f0b841a742f985a60be299fc2bb03ca0f54901533188b6026a171c78b05c60e8a995c01d001e031a994c72b0af203eca7a53218fba326298ec4c50e014c661d886b0a56b06d40db822287170e2c16892b4a62300f406353078b8e1b1a97ec2df06a14bee3ad93a0a5df24aca7b4d9d85820f44a95472787ae367238ec3cf06ea0fba2e2c71d0e4e171296dc0ff0e520bea967c6290bc54a3638b928ca59b138c2784c2b86c630aa962d1a718794b0638494230ec10a561cb8294a57320341cb89daa56f0b7c4ed490d923e0da448652b5869e4ac60ec8284849f0e2c174824ea55f0f1c3a692e513794a9643989250f254a8eac1824ea51b06f417c527ba3f253da93ac5ff04dd49c62c080ff296149862c09247a946546291bc5fb0e6548ae00f8011018d48a602380450629484e70a83f0a4171f3439d51dd87a20b1440851d58bda071a8e5c4cd085a137a8dac65b099946ce08f9022a33b002c089518b8632012c18b515b802a002c06451198042004c06250ed88fa133c9bc92109aef073c6bb508591da1a9a653c66b194d140e2a085029ec712bc34849138cce3972433c86712253b0631a8764852b1ed414a4ebb847255d275cc1e504453ad60dc81b705393a366aa8e8c8dab1fdc36a4eb1a6161e4a754c5a30f8d3a96302868c9d4307a414f4295852a0d3a35ec6bd0d86178a74ec5d10d193a4e06595749d1b0a7ca5f81f1004d34463c58d10890b12146924e159c2a2f92744c70923fe1cc273ed33509fd360e274856a9a53043c6c141958302162c46281951a52064a73cc6a11d6539d618a8609063139c645188ad092639b62a484ee9cbb0ed4129930b0f3139660fc83169cab0ed4a4b4e518af21e42724c4ef0a921242722c223045601b49184e3d8b1219f43d3432d879621241964d5787a6355a71cc3d30fa2563271ac7d707e138b635083cb236630f2143c6a1050d38a632086da9c4318cc3b04e1b8e92138c09585029c3318d43b04d578fa2355a6a6c0b904c635340134e158622319a708c233057609a26f8c6bb1be1383631d82269c13163490782630f4d380e09995329bf31d1c3bb4df5a9360fba6c3c3c31b0d37c635f872e9bdb088c37783f49a6319c469885e29bd30b641a64de5821e02f40c84ddf8a9e154c266427d864209f26edc03d013507560ea85fb062d375631387609ba7003406e4dcb8c821b626e3c4eb0ad5370e1e594f6860f0c1c1d1427d87860ca413e941e9b83449488f850f8c5a143c3b04dbf807a099a6dec3d307e1029e03880a68de707543794db98c4a1b1a679c2c7234919ee33d8cf29b53047c19a4d998b420f5c3ad8d989b4b0eac3ca4d9d8eb61f1a6ccc6b50f8d363e39e8b7a9b0f1d1caa94d85a3be046a6c1c1cf062935fe331879b04a206f418b4d578d6a355a6bdc11d02e935de08683149ae719f49304d6b80d201c40bb4d67826a10cc2934d65881212526b1c78d046e0e8a196c32d0509356e333822f04a135660e482229aaf16943e24d5581b64eba141c28307160cda6a8c7212a2d3536111806d045535260de831483a7074c96a4d45a5e6002c9774d418e620c5a69ec7310631041e083810f004d34ee304873084770e5c1ce823a974704ac5d14c6b872e0c5a5c8cb91024231aa69bc2dd0e292fc63338bf09a63120c3304d2d85b6009a680c7591a0134a608380269a4b064c68f921e847747b411d83a29a3f01140644d1ba43e064c02292ee9a2f07241124d1387b248a2688c2dd0745) (q (ReplayFast.packedGroup 6 0xe6c1ca81fd04260d3c107839f2c3a4e8c22d8c04ac3b07f410782131c4a2f74b0e8dff04f2132c762561d87360e540fe8213069e5864b0dc76f1c652f768dd8bdd1bc15866289961582d205025eece07280236543c4876f1c46384c9e685151c1e2f743b14e258426083c10b87871c4a385c70387711c3e18243b7885d1c45389646e8213041e07f410b839507360bc471b8df31c4a39bc03396150e7a23fc194808b069e3a1c6d3883b02d2224c95f84fb0b82360471b839507da585e1f081591719585610b81fd041e084c46e82f11c4a39bcb0a84651be5585610b8eab1c4a39bc0fe8df30f161e2413c8ea3267a0c7c8fe56118f1a1e2c0da83ff0c16178a712c2171c4a3aac9e68e869c4b085c0fe820f0426100471b878d0f160e541cd81b50e7a0d3c71285e32c0f18243b68ea6ac0709dc2658d529c4b37cc194839f072a18bc14e8ea304f2301422f8e8685e31e342b383a10aba15540da82f10802389430592912c0d38963c6839f072a1e247128de31c56185c9d393bf1c7e1b2431792350d8d3896200878d0ace1e2c1d0855d0aaa06d471292910bc618bcb01876f1cc5580e9d3876f1d89389630286091c4a185c3b88dfc9c4b47bc3b88eb685e30e7c1ca96032c223894b0982f11c5e378c262939d1a85584e30a86171bd50bc63c6878923de0bc431686c70d924efc72b8ccb1ccd0bc63b891ef0f121dbc04f8ecb1d2a0bc476956118f1a1e2c0da83ff0c16178c3169606ac1f378cb06c76f1bfd581eb038e331c864a54b05c76b1c81581e3b896072c131dbc74a5607a52a1dbc7655603ac0638bc73b93a70ee2392c73d92951cd5580e30a96031c7e47bc3b88eb31d861e2474782f11d91580e30a86cf274e190c2f496032836379ab01d41b2c0558162338e8aac0737f494a8deeac0339bc729844319c957fe2f585e91cbd57f6a3984db284957ee31187832bf346f42ab551baa360acaafbc24924fd3df67bf84411ef93dd61248f74857349fca8d82b88a1b16bc28655f5abea2dc43358b52abeb19a43338b54abe7019427e842aabe30b2c1f9534f82a64d3a98fc0310c2a4c7c9df55ebabd64552af7c39907260d32af6c4c522f157ae7ae8443226d20ce03382790d5220cc15955e980d2026a95fc623257d579e01d82eeabcb4a0421555e39256246c6d0519d802e4672af0d5b307e132ee1d282af0cce32eaaefc7d90f454a163ec83f29b4b4a146d255dd8e4215f43bf84e30b1e49a446488cb115a246c27787910912227aaedc2c7282d233e3fb88ceabb30abc1f155d78fae35ca8dcc35b07c519ce1b391b888ff19cc23f55d5879a53daae9c7cd24d557463c0822f25ce30f2a9bd4b90e5654daae7c3cd0339386e2cb8e1a85e31bd41785487878a521a95bc379256d03c601b80f09d77036475d439d873a000c331826a97730ed45dc4ba78b1a2e9aaadc5852ab51e7675a879c92bb0eac4ae55238b2a548aabbc3c72aed30e61e08c38ab9b0f1c60142e383060b8a379c5fb0de5572e28995b8ab930f041de83bb181d571e18b936906294a2e8f18faf1fa209e47da51e3a516478c84755c5876a1e52ae1c1852b85266e0d4899aa8a70414a2955c381460e8aae0c07725f156fea9c8ae0ab7b0f6c1d155bb8b42148aa6dc2cd06d915662ac94daab7301e421e4d318c6e178a136c26d083108de2f182371a6156deacf95a39e76568c7a955b58b8e10f2ad9c38f062d4dc69b884ccab63007400780c8ab5f039408955a7836a569a0e9c26903a609aaad6c58d0f4d09fe2d3827eab572accad4cabf157a16444688aa6820f041c0c9557f84f255faacfd59f225a110c8a555a7837209a2ad2d59f1e76568e2208f46ab3f11142239126ab33111c5c755958cc6000aa29c4e928a556462b8856f169937a609b8de8ab1f490c20b87ed0c0e0c72ac4c58d241e02845c255838bf617fc18b557f8c3a4a82087c10f0831544e1bd87e0866f0f1ca898336aaf3409c888832f212d55be3a4904084db013c136427f84fe068c552556d8fea1deaab2c1a7157d558e39787a6821f043c0248190aabb15d42b78aceaa6706d4a995553883600442f15551845e3972aa1c2d907ae0d32aa0c5cf0bba1a4aa29c2db28a554f62b9857116a954ce0db8220aa57170c18b534782e614f23a9c3d70ea64d1aa8bc85300a1543e5998721167501ce03987d12199501e3c482d9280d5416303873084db0124026826ca9df10f42e984eaa19b06a486640738dfe01ca696c18123da34b41d140738b4a1ad403984d329de1f243e894ed238e042c2a984cd2a0a1be49108d590352543a6acc37f1ab154161bf83d92742545c150528b84f609dc85951e38502438a8e7c5d31a83171c3984c63836a06ec6a040738dfe54143e487d129da01cc0c0878918c501ce3e8950529da4f74979806900e6478a631c3d9239e19ec0e4928b06fe318aa8bc3972979478e0e491e29a8317842e78d409337069c4cd5505aa2e0f64a8255219eee093482d55178b4a1ad43e3950509a6036426b85a72a2e14f429a810b27ba1454064803d06fe05d2a8bc7d12a0a134c06c94ed02164f74064803d2a79543e2c98ae11676234459855058fa2134c6a29504909f00ac4275505a7ba53b2a77c3d70f921ad42d287c729de1f44a76c1a729d953be16c810b06e652f2a76c1a9155d) (ReplayFast.packedGroup 6 0x28c4108839b072a0d3431c8423064e369c2e3878b0f0e1dc43988dae8847183c108804103c220e441d8817100a224c21184fb18de39bc6cf8cdd02aa001468cc43f088e51cc7254c6f808210a421f8c5b088a31b6a39960098b710fc0208ce5088251cc66c4c0f9d0e11146704a3187360e541a680410aba158c11480651462183c32386250c5214ac6078c111da5303e782839507360d3462d8c0f073e0e5414e87891c1e37ac73b832904f23022607c39f072a0a743c48c0f1b2237ec19584fd181231bc3508c6c981f1e2404583291076224caf98dad181209e46ca4c0998121d146074c5b873e0e5414e839b069a381c6f18d971c5e38fc19784fd1a312966733844319f128c60da839b072a0d3402082290bfe01943c6878b2c22178c114855d0ac61004295839b072a0d3462d8a591a7228c467a8e7f0886398a518c78914620ca41978d969a7333346f584431bcd316e200839b072a0d3421f864f11fe3044700855d0ac6100429587891da60ca4518ca3d0e8a28c2608c3950f0e1e241f687de91ff378c6cb8e2f11fe390a52cc55d0ac61004295839b072a0d343c48a2d14b2298c3a68e431bfe0c9c6d8445b99c239ac2218e4e80cb1e2c3c48dd480831e2c1ca8789073607f4109804100ca116c1a68c111c42316c1cd8395069a15743c485630a461d8a62dc43f279a51cc1cd8395069a316c2208e2b0f161e1c3c487710ec2350472f4c5b87360e541a6878b0f0e1e2471787710ec2350473d4c1180ca01041098c1108be34e46bc8c5b0ede38ba62dc44118b535e673f84411cc534e694a8d391c86357e3b88eca9a731dbcb054c1188b6304425f8da30332353a68cc2791811316e731876f1c55304603280410426083c1ca806f07da155421f937f032630142da8c02980b433459b81a115a5300e723876f1da5116e020843f042607f41ca839b08b64e5c1a796190426010421f845b272e117c0324bdd89ba4bb4380445b841e07f4109804100ca10fc22d947300d60e541cd886902d214541a783ed245e300c2208e2f1c1e37ac73f8bdd1af1300e1ca83ed07360d3c7318de71c56382c6ba8bdd8652585a22dc3950736116c1a7961508bf5824719445b88b621a4b08845f1c2521a673584411c9d117e2e3862d1cd60e7c1ca829d087e11046f78e331d1e393c13c8467083a58141f6826b1a320f841258bc288b710fc9b244238f121d8a032c213041e07f410b87891c6e37cc70b80651cde019c311842308b60c7c1948eab08be18b475186a91076224ca30876288bf1e2c3c485c10ed1116e71b878b0f0e1e2422f845b23fa3aac3b68d3b1d4d116e70b8df3073e0e5414e8ea304f2116a22fcdf31cde188c033839507360d3c434862d1d46385c71b839507da0f8422f48698f161e243af85c18a2a3a1a22fc7870f1209e495086c90fbe3aba211c21703fa37cc0328e6f041e084c71b839507360d346d388db064e20e44348e171c6e1e2c1ca878707da0f849a78c5b05ce1c8c6268ea680cb083c10b8e1703fa37cc109842300ca37cc71b8da7064e0e6c1ca834d073e117c265829d08b5117e6f98e371b4e0c9c1cd8395069a0e7c2e04423842e07f46f982131c6e010421f820f073e0e541cd93971d560d3c194842308be170614d845b9c2e38dc1ca845a88bf108c10b81fd1be6084c71b8041087e4e5c755832907360e541a7820f1c2e0e7c265829d08b70fb41f08c028847083c10b8e1703fa37cc032c27900c9010610b804108b6108c737445b8082085c71281fd27fe37ca211c041042e38948dd82131c6e07f46f9820f1c2e108c6d3878b0f1212fc6a9827700be1e0c0ed808b0c1e0c7c6088eaa8847018c46d83270d5239bc0ed8065ac063a8a020ce25250246ec109820f03fa2f7402080650c2e108c6d1945f1c65108e9d486170846365c69c845b1b620ca49a581dd1b3e09e42658dac88b74f349618d9e8847185ca2f93231c864f349618e2e80cb07f40208e252502364421196131bd60194213442383fa37bc22f814485e31d846ff404183fa083c1098e2517ba0bc446f921b0846183c30b80412c25108e0fe820f042638945ee91bb0f161e24211845b2752078418f85c1180a18cc608c51f0ed1301694091bb0d52078418f878b0f1230143b4862d258639da602c4fb0a2a10a473545c19c4a46ec35482130b82350c71f84cb27fe38ba2e0ce2523761aa4940808b1abe3b1426592c31cfd116e21181fd1c4a4a0422d84271bd5116e0fe82131bc6116cb06404183fa1004020878d0f1606d4b0885e31bce18240e88dfd094a35a40b092f488473014211845b88b64e5a211cc0503fa083c1098e2517ba46ec21180672c3e58842e08279098a39da2e0c06723a60e540ee831f07da0f8460881591cd635e428a85c0ac430e7c3c583950f1209c414e81dd0c5a0c7c3b4961d8a2a39aa211c1fd041e3894940839f072a37ac0308d3f0846131414e44239bd658740308d3f00d650c4211813eac3b02640a24c11982202645c54c0583fa084c602961cac3f4ea40338d4aac3b474cb0e960c884713ec211561d80ce583e3b78e7ea3a738bc0338de2980b07f410991d318094e8e38b86630f21474e1ca839b069e58648e996192746586c72153a3ac320ca474a4c0583fa084c1078e2517ba46ec602960f2752357c3b78d42980b)))) (q (q (ReplayFast.packedGroup 6 0x18bc1f784c7898a352a1f7c02d00b24f1c067426b8c16349ca2693ff1ced033e02c86a92c22013c0168005042a0bd4067862d1d662fbc74740cf85ea016435493a92c22182c3c6878707de18bc135809f0dc2033a1f7d6110c72293c75942f58da2338a135c76b2c221e2c3c38639098a3574130c30f189900b61308005042a01046728df3041a385c02c802d1cde12f425f8ea31aa61874354883b05ea20149d8402da8364e740168ea284c3001410a804119ca37cc02c820d1c2e131c729960100623a1c25e8ea30d5220ec40284bf1aa642fc0a481991b4e01e428992f902ae3602092c29717de09aa016c4c51aa500161308785005a00143c6878b0f1206d409283ef0802178c3048ea70b82147c3af45c18eda3aaa1f7c2610f0a0494b088df3005a0104737960108ba3aacb0383ee824b23fc3c282611be601640208229000a1e2430785d50b8e0fbc319862d0b821d8c18f81e1107620140928d1d00562156020808504bf10fc63641259d4639bc020804704be075c42a8d53024a10fc20e960090ab097c0238555036a01c4050810726050fbe3c28261005a3aac3c587871a7109860168005008215741ca839b0ac606d410885ff1072098432386270c920d3c5168a630a4230441f78855147a1e2c3c3839b02ca34f2531c3950f1230441f78a6318d231845c7c7451da5298e3c4836318f21d1c7694a3da5122e3c1b18b9490ab2154629835f185928b60da85ff107251cc6088a591d0509860da85ff1072084447f802d000a1e343c596110bc60984516843f0ca21be47414a2d8f161e24516961d0ebd28b66f5839507360d3c73f8329145a11bc7354261872a0e6c62080310886343c1a7826107360e541a78789147a31bc3278a630e8e28b2637cc111c0128f61948a3d0e8a31ba130ce231bfe188c6a0864f04c2506c7624d418ca228b41b2924d1da609e43728ec49a1f3104221878b0f121d7c3b084fb0a2a0c7c6f78c6fa7764afa620ce6718131be460848ff8f0a00b40028041036a339410885ff10723374604961111fd3026666862300ce33441cf83950f120e6c3138625069e33d414e8ced01160ca413c883b1812224ca3048ff90723374666878b0f1223fc67a845d08b628c628a875e88bb188c033878b0f121d7c22e876091ff33746668329267a10fc32886f919f120e63c6878b08024b3a3c2c0410c7608a4016878b0f0e1dc469d87870f123a4476786ff05311bde3b88e9088a7182c3c587870e610bc63b88cf0805b00b471582f11c5e38cc22994728b7b1e1c3b591cf1c810bc60168e2b2c220bc471b82110c8e10a66088e4685e300b47159611008233546f180590c7611141148429278e338c71d82f10dee391a214c6c905e238ec3658e3f1c8e18b472187870f120a64b0d402d9bc600b471784291c6e17ac0208cd50886188c02c93331c661e1c3c486c90532391a214c04119aa00b471784431bc6084470384290c4a16f2214ce071bc610a42ded41b1c7d10a613086e51c8d09863c687890d8e09c4232402d8f1a1e2c0da8401005a38dc2ff92ce805b378c002804119aa00b47218621080218ec223822904c218bc71f8429277e1b2436582f11c7510a646e91bb0f0a12fc6a142618f1a1e2c0da85e303a216f2016c78b0f12147c319875e800b01043c583950f120e6c1a68a310422001466a8de31c6e365c30b802d1c86098447f8e2b107210a471786330ed2144471948398f161e249df86c905e247f441c8e3a8853185c02c88dd11c246ec9408805269610a4091842291ff010466a82111c6e098402c878d0ace0e842ae8555036a0ffc30592911c5e4f1cb08862d1c7e013c0208cd5042238dc130878b0f0e310472088ff03923132620c6170bd2190c71986cb17de38ea47fcbc10f0e0e6c62094bc84c3111c2228e2b1c5e18ccb08402d8082001466a8de300b2365c51882111c6e4c8c41d880504c200b421f844728e638aa016c76b1c8231046b8802d289116f63c587870ed631347204261946208440028e371bc6365c99188352436010466a826104be38ec68785bd1c56131c2f38de31b2e4c8c8dd88dd0e7a185c47f8643097a20e63658e3e8b7b00ac2f385bc800b28c41088005107231bc6f98da700b24b2c0aa883b100a3504729803101053506108878b0f0e182c69cc76d0e623a9a637c76f00090bc63c6878705e1316e7358e4f1d1e18bcb084839842201043b78ce485e309847524005946208441cd8395069a01043c58789000a0bc47108cf485e31e2c3c482f11bfe18cc3b485111bdd0bc602c82f10c663aac6d8940102aa20ec40284231cc60004263c43f28e5108e22384c685e310043c6878b0f1206d42f1860905e2357c3b485110f1615743c485630ec21492178c78b0f123aac3b485111d0d0016518821107360e541a6804108465844002960105e2205e22284471c950bc60208c5b19b90016782878b0f1200143b08cf4800b205c00282f0902f1e2c3c487611b6100161938155000a236ca008e6e800b1e2c3c488391076205c4028005010e13ec01887691cc50bc63c5878905e1108e0208f05146208441cd8395069a1e2430784231be633346c88deb1bfe111463787ff25024db42144c6f82aa11140004423808228c410884230c5a3aac67a8db11cfe1114a00815528de20ea211c0411e0a) (q (ReplayFast.packedGroup 6 0x1e1c3c483ef8dfe26ba19fc76b1cf50c362da83950f0e1e243ee92ed0dfe0fb217ac6ff052d0bc63c587890c6a0cfc3b042999d5e1dac76742978f0e1e2414c4273930e19944b3426b9cc6027c2478d2e841b1e343c386f10d1507fe2da87870f121be43ee41fb902e33742208cd882b71e1c3c487dc824f09fca3841118dea0fca067d4ed1572069459b404f8caa1b2c33640418ed633c2002c39f072a0e6c020800503fe07e40fd80cf087e013c31b8bd12c22049c0ad81111d0d056e21f8bd10c6e0e7c1ca839b088e04446704127887e2f4431b839f072a0e6c7278111a46a572c2888110809f033c027800503fe010466e8d191cdd033e027800503f607fc0ad8e2f1cde033c0e8826a819f09cc106800503fe013c0ad8e6f03f2383c0fd8e2f019e0a5c73b8127274d0a5e3c6878b256626043748e8284e7013c0ad800503f2383c0ff8e6f0f1a1e2c3c386c90da21b3c7398e770c0a1a2c60384cf12c109ae3c587870ee2313473d415b836a001412f860903f607e40ff815b1c2e381c3b88e1e82b706d4002825f0c1218dc10680cf03f607fc135815b000a07fc70e8e8682b709cc6cb805702b64e9c25e8e3e84e71dc46d787e7100a23849d384bd1d8509ae91e8e8704c31bdc719420d84c2013c00281fb03fe06d47258e2b1ca6097c304820c84c3013c00281fb03fe06d4305961104be18d4717960f1cdd049e4708805024d097e3c6878b080234c2106c7711cbd033e027800503f607fc020878d0f1606d46728cd519ba100431b80cf0bc5013e0278041000a07fc67281fb19aa1e2c3c3820d0ee21cc4678420d800a07fc020804f19ca07ec66a80cf8c120bc2027c421000a07fc020804f04be00140ff804f00b610840678261112a201c106802b1a3a0a5c7434261819e58443079358819f00140ff804f00b610847298031019e083600281ff10a9033e02d87ff2502033c755861f084d07861f692ec819f016c01684fb0849013e002804f2c2218d406787710ede114c76540cf800a013cb08863503f616f4721404f888a185402d800503f607e40678e2b02b6013c9df415b806234d2067c0cf000a07ec0fc815b03c23a4410681551b5e1dbc765851500590836222805b263e1b246088ece83c31e2c3c38d3a82b7033c72f81e10292056c0aa8d752472366a0f0c4450c2a016c213865f1129033e00281fb019e1dc471540cf800a07ec222861500b607e43f480ce805b1e2c3c4802c819f18549df8771009f1b24214402d8c6a1d7a002c041000a00b40278ccd019e379c22381e12c2637bc13088df24360832130c7870f124efc36482991c010836027802d008233340678de7088e00140f08deb1bde09ac6fe84a51ad2012c0b8830d022e03846c8805b11c220140a8842283c337bc1358dfd03661dac6ff41b38f161e240d940cf809e001401680cf1bd615741ff81b50c1615543c6856707424a446ff826b024b1dac6fe40cf809e0014016820d1bc201046668def0c16118c20e89cb1a0e213c6fb40858f161e24710404f810a23748dd8041000a08340278cd1005a09ac678876b19ea3384067831f06824c3c66240cf8f161e2421c91fd19ba512c676408580820014106804f0f0e1e240428cd919c233e42da9513024902160208005041a013c668802d0c2e02146788ce10f161e243b58cf519f2033c2208cdd036718cc288875e819f1e2c3c38789277e4e9c3648ced0fbe0dd48fe408584d60012027c02d019e013c22280590a51013e06791bb11ba00b4002820d009e02147098e4f088e4e9c74784bd1cd502160d99473010a114470741b3949e39aa042d473087e114417a8e72809f033c41a802d000a085410683590aaa06d4135808507fe013c305961104c204942318bef052e0dc4186837b2486065c23c81e1036612f43168e7b0ed639fa0d9c6d10c2e06cc1cf83950f0e1e2414e8bdd0b8209e432a8a05184a2eac6118c0d11ae1d1c38c956883c31e342b383a10aba155475b8e7325221dac04f4085800a09ac067883b100a016401681e10062111c04241e18f0e1e247258e5f0ed6399c73185b508720dd43f040cf80b200b4002820d019e111c22281e104d60fbc0e884c71c16392c3548272898f0ffc02c81b508f24ea435485c1097a131a2e0c78d0ace0e842ae85551d8639dc948876b1d8911e63c68567074215742aa8e0f1c3e4a4494e43ef87de049470543ef8d5204947258273897a396a092cbc1009e0e7c09242618bce17a475b8a4f1cf5078670986a918b5033e002878b0f0e0984002820d005a033c1f781e111c220141398059000a083401680cf07de237435493a91cb6351c26593ff1c9509ce0188d6e83c357fc02c86a92752185c0f0831f05ea190c2e0876b0c5e00c41fb8613055a09cc02c86a90c2e07840d98d6f1002201490d8d8d08f24cba317c78b0f12398c8fe8e5a8b833b0c2628d5c88f31e1c3c487290e421c6c45f84790cae24ac6c38c9106f631421f7c61700b2382c1358e1f0b82237c470921b100a12942118d6d0292012c186811701c205446ca426b8f161e1c13040cf805a001410680cf04d6185c2e083ef1c3d17063c387890bd2190c70986c90532389a1f7c60b0f161e1c187873884d723844028059010a00ac68582971c25033e02c86a9005a4ea4b0880cf11ba2384402947d04d6) (ReplayFast.packedGroup 6 0xa4c22083ff10aa00d42558fbf041a44bc15990690802004c0108241049a3df426980c88567185410781fd21ae42743c1883701af23c460c91310dd244da01ac4ab0526215421f85cd0802006c00983ff0042026c01a861508823efc06b8241056641a410781fd03ae435c84e946d1efa0324a1591188567035c120820d07fe0a4c01a8441225e12ac7df884d080226cc42a8013080610140108249049a435c7be820301924274256856b098244c4365865505024d7c47a8cc681af0a4c1ff84ab006a11047df8061041a44bc30a8013087e006c42a809b056641a426188d3104e4a042158293041a0ffc220912f10aa13ec06b913509fa40bc0b3876f21f9130e1ff8fbf006e3ff40b08199205d0ace14984410c2a004c21f801b10aa026c1ff8213041e07f487e90d7213a1b4413b878313da20dc6ac88510566287a06bc5df07fe209c47680d7213a080c86b8c1922624ed489b40d7904e46ec2ea85df27fa4d2a01ac4ab109a0ffc20089b3041a0a4c42a8025003644b47e6916500c217bc01a90df0432083c101910920f242bc01d862301ae49fc41391bb2502517c9a5842b207a0c7c27d814681af0ffc896803b0bde004c2018405004209041268f83019212b42b584c122ce0a0466388352482071c17782e7290a45a201ac20d22ca12ac7e680d71f06092c01a40d787fe08348b2843f109a10044d989810d9a459c8b684c10e32477c25684de806b0a9c149806122ca0ffc89688551f0600d4247809d11c6251c404826f101e07f406b8277215d12ae32f84ab098a459a255c3ff0cbe08348b284ab10aa213420089b3052610fc2ea85df0c36201c36690df22da086410782030e32442483c90af09be019c26191df095a3e0c0e2882723764a049a5808b08560c7c9a1916a900f12ac4c0465f8036008406e829308820ffc32f866d898a44c232fc271041a0ffc1498441225e185425588550d96195432f909d00ce281a32fc3ff225e080c0fe90d720d2092470889ec8957134c25542b386ce0aca2fbd1650caa184c35390af11de07f447389f926dd12ae364801b10aa083414984ab0dd21bfc2fb844121be459c8b2861b0caa184c85781fd20f227e42ab8827105623b447486a7121e09c49798f828c27186c33645f787fe2154149912d21ae44c489786150caa17dc0fe866d213917de2fb931b255609a22fbc3ff225e435c834824904de251a255c20d10aa0ffc2fb84ab0c26083c89b829308823e0c83c9165049a26ba309c20d263912ae10684aa8bef215498d84ab85924c72106c43f0cc6201c25584af041912ae30984ab0de21bd48b644ab880617dc25584050cc6201c42a8613140a15ac261865f23263e0c009843f0036215404d8161200e065c0c48942940b176c2e68787073e0014743868d043a099a309c5f709560a4c42a840107fe11047be8613140a435c101909d00ce130489884c31f7e0274140937d198d281625582930882184c1ff8a05145a13048984a2d8d9e2602502c29308820ffc37a91368bef198c403843f041b08342fb86f512c345b4149844107fe44da426c40107fe21a474345f78bb6173434587870bed08362e686f1041a17da403c85508020ffc4d9821d00050a4e21f840110aa2134853820321b6082c8a58293140917de26f8719100d0a4e20083ff224e215442690a70416452c0fe906f0bee00ec10190db00260084149942911a657dc7bf824114790a4e20091550802215442690a7040e440c10190db03fa41bc105914b00361b241f0882b10a239ac73485d50dd21bd48a7914d04920acc3b7827104f6454c91882931f8d21362008855087e006c009884d20de28b452791030136100410c90db07fe449c0b3903900c6455437486f5229e25848a64a4f945a10044268a4f21b61bfc8aa4a4f86b2100483781d907fe449c153822307c21b242fb803b0dce1bc48a7914d04f20924a8d95f6947b0324257914c945b260420086410cbe452a426c84d0802215410b914b041e436c21f8a05930210047358e690d9e1b448a79155229a1c6426f84c10956477a426c855042e083c10984012296185c426840121b61b241ff9127002600848aa86e90dea453c8a682790caa134c35380c911de3dfc473890e909b1004364910321b6452c1f086170482455437486f5229e453413c86550566421442649f9a0f209248b249cb848e3e124d7c48f13c5258612495f90d5123fe30f95f290ab0ffc20088552b3e10fc2ea85cd0ca20ffc20088552b3e1be4af5485590aa258437c88fe92c30ffc20095ea9207168c2b548ff88020ffcad148dd89da0bdc50a48558b9a175421f83ff080256943288f52900f176c2e68806909f26044c38667128d205e25782630191201ea6585850d151fa62628f568fcf17342ef87308f0b16742b54719880610142d685b30ad5184e1ff86128def46f4177466d80ce09e49c486a88cbf10fc2ea85cd0ca1195e1b98de88c5f1604a8a8da08c27393c72691de8c1f133c4b3460b8f12167c8ef45e989da10522e0c6cf13f10cee87384fd203d0ce619d83388b7b171c2e8868e8a530ca413c81dc810f015c04344c78bda190a043c02f02aa021a252c2e70e6511e61da86670ae61e5a229c5f12bed114632c93070d15104e01d841288731614aef44298c66240a213cc031d5d109602c83568847))) (q (ReplayFast.packedGroup 6 0x6ae8fc95388227044c39c40e7835625e426c80e6835706ac502426b8a9e14aa0d5c1ab01ce1bb4374890f06fa0fd20d5c90f01ce1bb437494ad01ce1b84374826b00e606ac4e281a914a628445288591193d06ae64a895b0356250a1a1cf4506863d42139c5eb00764832135c4d301cd08fea2d958681cf09ac139860b01ce0e642028a270f12184c2cf84b30b5e004c01080c5047d12ce2c2921c88ab115425991870eda4452259c76b0ee2449222ad12323361dbc8c2440581ce09ac13987b9080a16c450a8454880b1e248ef81810b6a11521ccc60b0bb6173434780e709a2176c2e6868d0d1e12bc9078454868711047af40e781ce182c13582730bb617341a18399176a1344347439981ce27b211fc5db0b9a1a3420183ff047d0d0e2ed85cd0d1a44643c4840307fe278c4bc859f0b5e08fe8ef84b3000e17bc54d89f10cd229ca073c26b0f1216944d9861309be09ac3c4818107a600842ed860b0d8a08fc1d185df004a50ec2d289b30c260e6413985cd0802006c009840508e211bc51b87b50c1e14c429580e7280e0d0c0eb8226942f4ffc41382b28c1709cc135860b0c261e242d289b309be25e41cc860f0a62243a307c4df12f2183c4c38a1712d928de309897907a61f0c4878531227a5222305c26b04e627b43058887858e5262305c8870b5e182a516c2c719f528ae48789788c370014134428b8956081c92e426b8baa176c36382730b9a130414585b509aa16bc268826b0f0e477c90e80891932221a135c5af0b6a176c2ea85cd08020ffc345861b146e477c1358651145909ae002839b0baa006c00985df07fe026c0b9816f02d214bc9048e110326276c3af91190526294c5228a2b0e8e09aa51bc5db0b9a1a2c00388871932213a145c979098217542ed86c704e600942ef8a2707a2278c4878181146e0fc41f9958d227a05c414582e52466064a51bc97913c60e643ee4a2d83f65802513ca0512f1287e002839f057a09a250bd5dd12e128563dc83990fc909ce2ea85db04e61b1c01a8979121e48245024a078b2254bcac34a058352256a4fcc2bd095527b64f1897884e700d44bc81a913c627b4010896d12b609cc2c694e7170909ce4c085db0b9a1a2c3f3898704e646b24f6c03512f2243c4f187890bb617344d9858b1036471c3dc948517ca1a34427917493c7068c4a149d787561ac2487c1a7127901ce0d48072911f521448740738802006c20180210b4a1ad4266888f09a629142b880dd0e76164c3e480730b52294450894a1119519f633e8c94938b15cc2b88a72936706042c591de935f0dbc1f848e38fae325433f95d70b1a238a4d4c747013d26862bd89618e524762473c58d192a35cc473490f8cfe1e82473c67f1709238e0108b8491bb1f5ca6148d38cfe33ba42ac6b10cca24844538494901f1d148fb8b7a90130eaca8f47c187624794a5c441389fa40fa1ccc787030216348ef431b8f82535a17bc2d906de0c620d6c2d906de0f3c1a64113835a477c74b82f707fe39940c080250026044c6c484ed138a067c4d042f787fe06b48ef8e6508023a040c0839305ee0c6c0b7817119ee0fc4221845506e314cc0a2431b87fe39940c08399063236241be84ed138a068452342f7835a477c3d183ff1cca0bdc6c484ed14fe1c8c50a42f7830200940098118835b0e6c0028e9b035a0bdc18d80051bba0ffc73388dd1b150c6e0028ddd08023a0c1ff816f02e2296472382f3028a14c440742f7863605c418b41ad8f0e1e242ea85df05ee06b43af8ed30e422a8c3a28a88835b0bdc74d84130a5a00141cd802500260ffc73384ed1b16045c18b87870f1217542ef8721152226a41b8876106de06b452843718f0e1e24551800507360c5c769874706e228da209c78710121c8452e42f787fe399c2f982f7082610fc404441387fe399c0028ddd0076513c209484d8ebe2e3a407c789144e17542ef875f171e285a404c4011d060ffc00d80130136296217bc0051bba009400982e705ee201e08b8d8a8e73100c2028ecd1d9e15aa38cc8cb0b51197e3638e788c37295452d85db0b9a100c2028a5d0d1619940038ebf0ad5184e0c085870c1500d626a80348bef47e436e45ef8bde29b433589ec8bdf199433389e28bcf13540a24035806a051219dc33b21b5130e2cd8522895b0df496444ab87a24a6a205d5db24610a4e0d08942841b161c2db40358816215401a821721060a4c25680670956102c10683ff226e45d415980d7104e3f5c8dd86a92bd912b62058855006a082c85c44ab90aa00d410f820b043a0a4c865908f00ce12ac41391bb25024d2c045831f21ce423c31180670baa177ca30876489570ffc42a8035043a435c10b905b0076083487085ef043e432c20585cd0bbe155c0e282ef038e09047bb90e505ce446464a8738881700d421f85d50b9a5102159c2490aad035e12495fa806b0834149885507fe12ac01a86c901ae44b47e691650bde258437486ff22ce437c30d865504f6306430985f711de42bc205924103fa57dc83c40d7806a12ac106829310aa0ffc30a84411f7e44bc25684c3213a080c86b80d707fe0a4c2208855006a18542558fbf041a44bc2f382b320d212b4261909d040e43f441581c305ce0bcca42913289871b241ff84c321ae09dc9c5878289870ffc37682c9058644c414089d6895b) (q (ReplayFast.packedGroup 6 0x37742f68487094e3afc126804e838b00146ee85ed00ba3a6c65f86030fda3afc243832b1a6609340e2882b11d2013c25e8ec8865720b402e41b38c0e097a0a1c0051bba00dc3c58787038e03c417392ff1d9d017602e8144813b0864713405d9cce3a6c02980051bba050c757844719f201bc0b984bd1d92376c699805d0c6e380410c8e270d9e09e42dc405d80de3a6c02981731bb634cc0388ed3000a377401d83f70362572c25f8db71ac201749bf8d8b01be02743f588352646081c7004143800a3774733803b1d36014c31493151b6e050c67c84bf123a086c6b08ebf1c4e0acc417880502a242fa0a1c21f00a501de2fe873509a6554a038c1b31d35014e0298e4700e20194769876d0bbe3b3a038ce470f0e1e24757877118063a24767405380e201dc7418bd100a63abc60185111d35014e03880771d0618dc029839507363a6c92895cb06a101de0098071036e050c72380051bba1e341cf878b073601dc757862b0bc617ec2fe85f92b0608147678a591d7e389c13482f304922f3203bce47000a37740a18cf9005e11142f680771b6e021c40092410822071a03bc0710696300a038c31f1c8e00146ee814319f200bc1ca8789073638041a7834d272e3a0c9a5883524820bbc7678e9b082214540e393e50bda3aba029ce47000a37740a18cf9005e0e543c4839b00a60c7c03880771c020d3409d80791d064d2c41a924105de3b3c9f2841123aa3aba03bc1eb00a501c61ca839b069e01dc1a840539c8e050c67c878d0f1615742b1805300f601dc7418db700e23b4c295832b09fa31840f78a59088a22442fe8eae80e31e2c3c48e1880a7014c7698071010a3a0a038ce010c46014c7698e47000a37740a18cf9005e1e2c3c48e9b084e3b3c17788272376331ca2f8db700e214546b08769050218b476444278f0e1e2474440539c02014c72380051bba050c67c802f0652022c41a924105de3b3c30a80791d06109c99e46159c8e00146ee814319f200bc7008053011620ec4028db702ab05540414427a37e29620a1ce9b0286109c10586058f160e543c4839b069e0d343138a308bbf1e2c3c385de884f050c3c58787084e177e2fd8730884f01947698e470eda3b3a0a1ce47028610460028ddd0f0e0b9c17986951d9d050e7578e9b084e4f347418615000a37742f681431c4e1e1c2ef92951cce00ec22081c7105e490444488df0822190c8f784870d920d1c75f45df9d5e391c3b88ece82873a6c302821d1d5e080c70085df1c8e00146ee839507364dfc6c5926d104e46eca008db702d211d400780431cce110474193cd0a260d3c0a14605843a3abc1018e010bbe391c0028ddd0736005c005808d00de01ac7418db70882236c7338835237e490418b926d100d177e2ef8605043a3aba302c6051d35238e01f806b02c2026a302c0051bba391c3c587870f120e6c3028d8b062a49b441391bb28021dc46db8ecf1806145498086138b8e1d7a302ce47007e4dfc23a806f1b6e4fac74145df840638022edc233101a0f541d189db000601c4331811304d117561e98ea88b9b10d48d145b9848e27ea201c07526f21e9a149c0130c0a301a089c0130b720142061c1a3034e2dda01ac10b2a19004e4b681130526030c01a852f002625c2089c2930226184c4c640138b32004c149811301862fac3a28c3912a110063a28c388527004c0d4897882270a4c00940e7915e2292009c01312b5030e009895b034a24f2012c7210af2548a010d52f1879006e2cf87be802700944bc89e3002600842c580c30225004e0098981004200944bc80e70bb617542e684010806177c4b38571121e006c2f59421129613342d2898d111f1a84503484f8fba5342307c3cf0c1d1f9e1b7924a8817164461e401ba41200842ea801b08151e867dc93f121e917ae1e882bd24050c3e4058fb680e74654863827921ed004e00d85d5061e17ac918802512f201cc2ef87610026008416580e70bb61734a1087e7130e26344aa896d0e8e1c847f3894b0f42202e849828121e51e862ea85df0ec2039c13b827b131a25543a390c28bd717ac01082cb282d0c3e01094af0bd5004e01082cb0026238c33f95d70fae1e8444792dd061e0fd23dcc2cd0e391ce61b795808c371f34932460f86de50ba010c0210bd700945154405aa4e0e6692f9268804300944bc85db0baa17342ef8381241217ac307839900e60f4c1f69421054e008490a942d0156261c2b989471296213c95495508043039c20080211bbe34921ccc5eb2412039c200801b080600842028d250a9e0e62202c5eb241217542e68013285a075c2028381059a505c1fa86f91c8910162f5860f004a25e43ee913d109e1012307c0130042483c2c68c3f019212bca4287a68c170f2cae845ef85820fb22f5c02513d916c6a608478896705cc0b38526880b26344c3896d19a625521ffc3d1058a0fb2100c66919d5044e012921f13d9009601a85b5004900ce1cf861a804b00d42d78113176a198c21c8787080a00d42e685df0b56477c1c983f126ae00d4012801b006614cc2968471027e12cc93b89908067000c10d801b002605140198173013500ce20083ff0066080440544b3833e24f2089c5cd0bbe1cc42ce8112880b064c01a85cd0bbe10141e883f126ae16ac089440581ce100400d8403004216741ccc0dd0999) (ReplayFast.packedGroup 6 0x7166a9812519ca077c0b381c483bf385c6a9812519ca00146e6839f072a081c6f9829b04ee077c0358ddb1a3a099c99241df9aa607160cc8da68383013c3c3878907de010402e804f024a339425f8d53097a3a8c1cf83950f12385c19e829d054a37cc0e081df160e2bd404287471d55070670b861d28da3472092c7870f1204941f78e16824b00146e6802f1d0e0a5c2da86c90dea4bb474f83dd049217c415c404180ba001419582a703f6010403f82248187026c01f81968083010402e832b03f60714027832b03f60a9c1cf8395097a0a7414c812501860e0421140c380de0a9c002839f0aaa1e1c3c48ddb04ce487c06182f10fbe1bd40e08a3e85e31f6c56a819f1575030e1cf82a7000a099c3c387890fba030c37a81c0853301bc1538005073e155414b85b502e61bd46ed82690382487c061c0c3170e2ea20efc06f06f2376a092c6cf1d1d0106027832b054e05140ef81fb000a01041788341024a33d46ff8dd91d2a3b140b9841100ce1702092c04f0082051419581fb054e077c178834100ba1e24092876305321454607886900d6059c021809a853315742b18523052e16d436486f525da0f749a38298824b013c0208145065607ec15381df05e20d0402e81250b6a0dd49764299999a33b414c8832824b0a9c1cf8395053a303c6f7833f1d1e09e409243418f1615743c485630dd20a5c74a91fd25b24ed2178c78b0aba1e242b18cdd1cfe0bc437491fd276a0a5c96c42f1868237ac153839f0aba0e543c48563053a39dc13c81250ec60bc45c1816702e6148a178ce6b0b6a069c5e3412586ea0de45e181a517050106027832b054e05140ef81fb2c2600141cf83950f12010409282f11b8a17b41a084270dd21bd414e8e771ce6195413c8bcb13aa1d1c39f939a884f0a5c7354341800a37143c38249048e39cc68a86f51ec50bc639e832b009e15742b182f1067e0a5c2da817306810cfe0028dc904920cfa178c04f06560a9c17881df8066077c37a829710d110462ae856304920cfc14b85b506831bd429d81c10a5601ac6ed433fac0a21a2178c441009e0cac0fd81250c821dac17882970b6a1ba497683dd10663b0c1a08e5a85e3159c2ae85550ac621a4748860726d210740c98d7d2b422082092cdeb0882379c1a0812483f70cac153804f05e2081c19e81fb19ea01040a241fb809e0cac153833d040e0bc40fd8144867b0bc41cf855d072a158c5e8923524420cf41ba85250b6a4bb20fdc44503f639fc1a0833e808307ec1a08040865701740278411084e3784195839f072a384c2da92ed028a1114707923506ea4882213c00503b2089421393471c25109e2da8e1288471e1c3c48b4b25d91046211804e869712fc6a743418f161e1ca82432b840e3342152c27b1a7e159c2ae85550ac609dcace4299800a33241248ce88383001414c81c11ba10a6612482471a45077e002839f04ce4d8c01941c5854e0014112405d841201720e0c24b1a05017602780050f1a0e7c1ca87870f12017431481430df207fc25f87df0ca20a941f5821f0bf209a470981c11d1e37246f78e8b00ef016403b41c1800a33346648ced19d209e436682491791050e31484cb0dca1b1c3ef82c1053501de124835680bb013c0ff804f0f1a0e7c1ca878904360174372862520910176027805d04361e243c3821f1d1e1be43ee84d124ae116c6f7941b1c25017602e8deb1cfe18840028dc50f1a0e7c3c38789043e086c66e8e0f005e016403b8e730be2092493f88272376077c35482711cee1b946dc40778bf21bbc346868b095e099a02ec55d0ac601940a1834103fe148a029c62300ce23aa027c05d1d5e013c74180530aba158c0e281c105e201940a18e010682188c03b85228383071402e8eaf009e3a0c029855d0ac63b4c30f8299041214847008077809e3a0c033807700ba3abc02980051bba087c10d8cf914b2389c01785fd269210746c58d33048e0704af28826838300146ee878b0f0e03c40e084a51d9d0a66769805d1d5e013c7418053053236dc74d8209043e380467c938d273e362a14cce9b275a014a0e2c05d1d5e013c741805309f6050c76984fd1d364eb46db41438f161e2404ec6270ebd01de02e8eaf00a602740098053009e3a0c02e8eaf00ee1e343c5878902863b24312821b1c4e07142f18a5f09f61e2c3c4884c838b00146ee85fd0bf2399c50b8ebe82870174757804f1d06014c10d941b1c4d01de02e8eaf009e3a0c02980771d92050c44a883d0412380403386a90436389a0a1d2bf013b0824700407780ba3abc0278e8300a618943c68789041238043118067257e225441e81df04e21b9c363405d9d36013c74180051bba17b431d8053073e1e2c3c3878900ba0bc4700807719f202742208e67252a08642338ecf1c4e3afc13486d10492050c8fe831f269620d492081c30e461ca45fb4143800a37747138ebf04920e7c1348e01072a3b2414e870104f22f2204ec07719f2014c02e82f11c0200146ee85ed009e3a0c22e862d1d92398404e4077809e01c4741405d809e3a0c02e8cf900e311140a2405d9da605140278e830c7611040388e66809f004c3c6878b00ba013c757862900ed01c694a8298809f3a6c02e80051bba17b40e28d8b028620ac47480711da612f4764832b0952013c699432b8c7649cc14c404f800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27920cec7170e0210e402883d1079e0f4c0ce87a70b1a0704139419d8e02178402883d3079e175c3b086630e2e10e41e883cf07a609cc0ce8be50383090c2c881c1034626d20e0c3ad0e5227fc0e08a2e848728943948a80833b0f4c1e783d10e2e10e413983b90bba175c0db87d707ce1eec1218a2514722a7450583ad05a60d7c1558593045e434c84690cf1c0a0e34140832f10460672121c7810b22090c51a8a0d13ee0aac61e83ad045e0bb449542438b2206d43a39527125e212c12181b713ea287411782ab10160a1a121c747075a0d7cabb90d30486418a139ca93146628041398a188c2f0eb4169860a84e70eb42cc81c1845e55da028c5cf0bc201443c48787234a1ccc327873507e61f743648701008210fc3c385dd036e06d46eb8dfd1c3e091c1248d2b1d6e55040e0848709623a9c72f861704e51cd61f9864f234a173c02887870bba1f6c346873509a2223239ac5cf0bc21e1c39987011d6d193e8d285cf0bc201443c387330bba27bc39a8ecf0c9e1f6c34689eb1d6e199426889e08c9f46942e785e100a21e1c399873513de1e244f98ecf008227644f387dd0ae616443278881256a24641ba91a7284e2772469c37b2569225644689ef13d619944f04051837206ec02883a2911b223454b866914dd2236335866714d52226239865090d343e4124908a80a3004400c801f03020314028484d837206ecad39595074520ce4198f2f02b23bda419c15d02ae3fda416c82d02a2055c7f6482d9dee052c783482182ba054481348078bba173c40d868b2b4d1fae92293708da31d3436847a5897a149a344c011003e0314344922a8f3b4054837478d92ae1dc60d0893e8bb70aec2ed4769857e234a397c1810f0e47b2380c72f0e022882397c7230e5d1cd64ec872313dd1bee0c086fa8e5f1ca453d47018e42284a37dc3cf23d91b4616993668cc319bc33087c50a9e4872330c391243a154c33044a58eae1292149c3d504660a840c083a305be0b8414980b9017a009a365c6b70f8d1af65b78747164d1aee885876d22e10ae6afa8ae515da1994577429b85420ae414d42f1800a0e7c01982670dbe0bc2063c0150016031a357c12b06be1d241e291c486330b641b983188a93124c2a484f08ce710242bb84f88ce30e94339464385524a1a24cc5770812126231bc7292a451856a5c8605a43249a22f8c6c5093517b61e882c12349178e21187c28bbf1ca427945c18eae1d4402e45b9885a56ea149c233053647ac149826681b308cc05c80d92ae914a62cf87d307a61f0a253c6c51a2512962d187be88cf1f2c3d1445f8b3e16143e184230f8911762c3958488b71afc35d805c8853189c388805c884f01540ae8082812b02540478026802702840228012884718b490e8659023500ae02a802b0105104630c852887df012403a841f0c0e1e9a009c0131f11041e0098106846f004c11b439b8026558a1cac0131a590d2e0098e8c8683004c35e433f802637c20cac01303290cf600986ae8657004c6a643158026355211dc01304750bd60098d0085e3004c3ce42b98026301a152c0132a210a660098670852f004c5d34261802652aa12fc0130e5d07fe00994fe83c3004c96841c580264aca0aac0130f49046e009811a80bb004c2f140278026009a027c05702a90106027805d05ea013c02e85b500820e540f041b3a4f61b72043c4e300cb15e4a9b405d80ba01043c68065036e021c22f826108520a5a043c1b300ca06dc02e8041009e00146e48e331c9e0a5c12f81c51002237c22f93971b46021c67082031c264e9c25e8e8e838b00146e4803b0bda1e1c90d9241199e155c0e381ff0c023a2c12486690cd6071470942978f1615743c4856324aa117a0e2c6ff194106ce020805d00ca06cc38b8260836706cc67081b7000a372474885ed038a21a4727825f097a00ec25f86011d1e353c74586110d96195414c88ef248257dc14b4299a8220a5e1018e12838b004c0db878d0f16181c2f1863508bd06ce0db8445088e3a4473581b31c9d019602e863b00820014113805d008200143c3839b00ca071447183150d2907160e28e331bde368ca008835248249b46be9369028a21a40cc834a838b00146e440658082098402ec05d038a087403241ff9c660bcc7484143828607fc5e7866517a507fe33586671889050e6238bd50cd2313a032c05d038a01040a18ce119aa177c1028cf10c0a01943b68cf48287017402781ff000a372402e81c5008208140a1829705320a9474a8299054a3a441cd8395069e001418b8e331bde0bcc1948c26854b0e541cd9397069a019214cc02f1c663a4473582ef00b6057444642978bbe01720a1c05d008200143c587870736050c22d829726d20c5491b4297805e38cc7488e6b03f70bbc02d81df82ba231a0a1c05d038a013c02082050df600143c6839f072a1e1c3c4839b0c520adc18b87df02860b0471984bf1d2237bc7478d4f05e60a0457941c580ba013c0208c08838317e4377868c80bb0104027805d072a0fb42114125918e0bba02ec04f0dfe0a5c7434041809e1e1c3c4805d008207041f78e6f024a33942ae87890ac6385c0e281df0292059c0b9816d1b4e148c6c080df040e37cc1bc88f30ec63aaa0efc069000a37346ed809b040e34740218df3048e394c0338557104e46ec35484c51d45) (q (ReplayFast.packedGroup 6 0xf9c38090f887cf173c2f0873304fa0f9c2eb87011c3d1bee13e80512b4e06dc0da8dec83731e3413e8051036a06e413486fb095e48aa37dc27d1015193e327899b034a268a32fc669013d157e1c9855f0f89193e4cd8a4a8baf06048f644b1a91a57521f2c4d5008109f649c827d0bae255c1f284b08baf09f41ac8939123a0a9c1df897d13060eac1ee83e310f2246c3c6898307561ac44b1881b128a199c49f93d684fb24e44be891d054e09f4631878d0302255c2e785e1129a1ccc38085d706ce390432745d7929a260c49e85e30afa23ac4a2427d927209f41f484b192fa24744c185dd0bae173c16082c712921a344a28667000e12c48f6865f131109f649c897d123a260c3bf85dd0bae173c0db85e107e21bec1e783d307a2254c4c4942112921a848628fe5223e09f41da82c7128924e616689390586252249cc2a7123a260c4ab83bd0756250c49c836b250e21e448d86dd12d1250e4c1872f127a24fe2bc8968927b260c4a6870110130d9c404491d8032136400c82cd0f75243e0e68e1091e716243d348ef8dea236e3cd834691a70aac93f42b588a6092415a488d81be0402444c4bf053d213615f91ea904717ec2fc879e8a770ddc3b1446f8b6a11bc29d429587ae0a521a5c3d50695201e01188068cc303fc4d045e9807217a2255c2ab095510a63e48660837706ec21446cb87b21b2a3f3c3cf0fcd1e4e2cc95ce84770e4411d46778cee33fa122c24d04891bce1af948084fb0a0413e432b817a0caa370c7871b091a063bf8bb887171e1ca214387870e0e2a196c78106590a0e1e1828286973ad41a5426d900609b211bc33d046d186e1d693908bc70abc9f444cb8bf2472a127c383049d12ae1da8d5a88bf17e43794303800a0c0a1efc3c51b510e7e1bf8d7684770e7c11d42f18b4609ce1e9813d8f9a178c30d41118f9235ca066c23319f902de3e5845e80230a9c4a280110047236c00c401182222514066801100460a9c05b8949027a326205bc949016e06764ab81a5127102de15395a70cc61a0405b82a704e61eec0ce858717d60f540c9870101de260c17883df0f26254c48c91a72a322622178ca41141e28a42be9528816f06e40da82670022007c05b95a6827b0f44178884c819b04444a282a7100e1e344a48807019904464a28111027a13643dd413d8956255a088c2a72b4e04f413881b7054e04449bb84cb0dde0f9c95a44cb8dc20702088c2a7022104f615395a70cc6000c2588019100e260c49f8da11232469cab0897d027a26220e0c2a703823f9413b90c4896306e40dd878907a60e8a255c2ad12f911963c383a2819b09c40db8011037206d42f5884d0956287c020826725aa10fc24384b1099606dc0da882308ca36ec0668de6904737140668e4a8ee30f641d1472f86fe318a37dc5dd0bae0f4c96b468985a64aba09ecd8712a5006609e895700321dc209ec019127e04f40d18974827b00643ec868910462ed4331893f0f0e175c0dc85e103761bec4c4819f1272564c4a987610e8e3b441d183d1027a252237dd23f13bd04f61e4897d0b32324a00cc97d0f0e17742eb85e10e5e006437d83d307a2254c4c489490d8e1a8409e89750fb21d84a49413d8e5e0f444a483d31312102c49888a90b3249a44b440198f76255c907872f12fa0064011888d0f96090c1ec83d711a622244a493d912a604f449c82ad236522364ab8c6701de1cbc1dc89890b32069449c8beb111225344b48729111a25241ea89530e8e237c90287ae911b26244ab897d0bba175c13882ad0d421b1c44690f091d7206c4b148e986be0bea46fc35b05a64fba46dc67f2b4d09ce0db81b904e521361e882bd1099234e64a8688911b382416748898b9e17845f58736904706e40da82a71016099c039480b837206d413380508f7725d40d4895682e7059c0b985248e6b1e6cad946d58daa561a372c50709d509ce1ec82728c9f0ee48f6438d816244fa187c59f16910bb62bc87211b490a1e169932884e71adc14e42438f962f920cec1b7037253f2094c58d032d01ce4ab8945055e25f2028c05106f606d402881bb062e173c2f087312a66014446985d70b9e5534444405180a20f3c039895281bb41848688249222d01ce06e878f033a01441e883cf07a6175c2e785e10ec21ccc121807313ea0d7c3a3912107ce466a039c2430b9e178406e878f02521ccc0ce80510bc20f4c1e785d70ec206dc3a3919b00e60f9c37292b4848701441e98988825304a406e878f033a01441e883cf07a617742eb85cf0bc21b1c3b08733048627cc50582ab1539090e2ee85cf0f1e1a3412189d31406199c4d44243836e1d1c039412981ba1e3c0ce8051079e0f4c2eb85cf0bc21d8439990f7036e424400c8023065e0ca481090d1070204f206ec05107a626240ce805107a2037409489d304862822094c0dd00a20f3c1dc89530f0225344a289390e8e519206ec051079e254c2f0805107a60f3c2eb87610b3209cc1e88019003e03743c083b907ba06dc4a689450e8e0d7c16993a5125621846c387b3066a0ccc34b81292afe0c3a139c05107a228242eb85cf036e06d41c0954d2831090e1e783d113ee27d416983b91326047c1ae824310c252da121c3cf07a227dc1ae82d3075a215c17d80ef01ee319c4d841c18d2e1e8413d82791f6506760ce89d90e52) (ReplayFast.packedGroup 6 0x1c5c4b583f707fa2644277453f917a20e44b583f707f215b42bb857909a227045388193087203bc38b84f5115622d429f48bd8f0225ac1c28701138e166445e857711d522f61c2922d01560fdc1fe83fb117a229c24988eb89a2299a380c96b0af60e1426a8a5710720fdc1fe88eb150e10e438b84ef116222744be895a827b20e44b583850fb204f44c6813d0e0220e43ec896b128a273c2bc888c928b04f4380886992d615ec446470190721f4c3ec896b09aa298455089d1130e52544bf897c827b25ac2c3819301de251409e859710d104f64a28385027a1c024a2c8390fa61f641c28a87128a2a824c9c96b07ee0ff40c980ef09e226464c188aa931b271c4758a8693070ff41fd87810b2a227a4bfc91b1131259e2688a7492bf0ff41fc8966928b0f344a2495d86d21dda4abc92d16f524ee3208772911b1e041fe83f907f616543a293aa870b22341c2852f033e24ea446c88d12820fdc1fe83fb0b0e48b40c980ab01de25ac4a9c57701cf124c07384f0911b2234458889d12ca13541fb83f912be1124320897e911b25044b588390b0e064c07783f707fa13c427a85790e2e10e44c2478d87ee0ff43c6479f90da49cc3cf462f87ee0ff41fd857d13050e162cd84d10c5e161c2db8839032626243e980ef070a29c453a859910d229921c2d22d01561f4c3ed83f707fa0fec446877f0afa124c450838512ae261a1c2c3fb07ee15f424988a707fa21541c285991315223626a814512a62a6241cc13d12b118be268883912ba04f44b28941111a18bc4c249878fb61f4c54f483992ba166c2688839027a261c4ac49898b0a1f642db49878f0213441fb83fd07f6166445e88a712ca12443318665176a26124c1c66527f120e62b685b7027a20e43ec89bb0afe290a41cc839139e15fc538491d87fa0fe448e413d827a13444b2497f89ba25fa4c0c72909e925f632083f707f211224bcc7cb17d125d6020856a92e31fb4a47933692d316144b4496d87ee0ff4a5c872b253125a63ea85b692cf1b84a4849638f9e090c64a86010cde0d24911413d827a257626c897e92b7136454249578b32227a4a6c419082e002cada484da8ae13c209ec13d0aee25aa09ec13d0b3221344c2878107ee0ff41fd889f1142124c055920f129921361fe83fb1099250e037809a827b179c09e8943129a254e53e864107ee0fe42bb89530892226c452413d8bce25341fb83fd07f20fec09e8a830c8215dc2248899114622b424884ef0cc61c5cad6413d8f0e161c0c084d507ee0fe412187cb0e5e239464a912b097a006c31987090eca04f428e495587ee0ff41fd85770922039c277494387ee0fec4a1495387ee0fec24980ab245918be332862e92a30e4c05b494d834225024a5c4bd228925261ec80b68c5f0fdc1fd862e92870eac2be8942928f161c9168013032525161fe83f90e8a53dc2ca8e7c92871994a8a86b0927f0b641b98b3e927b1544add493990de4bba48ec6e1116e1402475c58107ee0ff4a4a88958e424a62446c95902aa262a434c77f07ee0ff41fd85790e423af2426c57d0cca257241cc5810afa2702406c6651b411c065248a770fa61c042cc8a8a90170fdc1fe87210af24a6436e48078fa616da3e2c7c50a7d1c062bc87008f8b485c49695d48f77165c45683f707fa1b843bf8a7d09e2067c0779467139d1e36390857909dd1cbe1eb80b68e030fdc1fe83fb0efe1c842a6d4770a99150638b843889eb13d42a084f8839b0b240e6864b0455111611982df04d2213402380268887111489d844322ad1116223844522551bee33f87c919291b861fd83fd10dd1b661ea8b1e8a7f150429f874509fd1a4e36c91fb2b0d1a362c287a688db010c23693da8c9f0aec40645e18de248022eec3a72bb1175e2b994a32a4d173e1ea82c106ea2c7a008c3d30b1200422e0d0b9065e410a22dc38f23e1108e32c91b487cf00f403492d5033a376a1cdc2410aad076e13b805f03b504f6300865b00b90046008813c84e7004413942f180220bc2009c0110025025600880948717004422d4349802217021a0c011084502de00880b685270044149433f802220e2083c011020d08de0088236867b00441cd432b80220e2a18ac01106810bd6008833e832b00440ca42a580220cf214cc01106550a5e008831484fb004417a426180221b8212fc011053107fe00882968373004413041b78022097a0dac01103fd067600882a482ab00440aa411b8022046a02ec01100b9009e008802680c7018c9a8407386921e8a028cb3103422b32011c0371119007e41480f080330f2c8d84011837206740dc8023002200643e780510f750066028827d0b9e178440380190fca1cbc399870100e6173c2ee868d04fa0f9c87540118022007c00c40118b9e0042011c1b9004606dc2eb85cf003e00462f0872f0e6609f42ee81b50e02422c87c8011048221a412391911f1e12bc34945d780a2136432741b7804609f40db81b50bae1be411145d783720144011827d036e06d40ce801f0fc2161c0c9816d0df208920cec0510339008e0dc805100321f7c01143e789a22252011c5cf0bba09f40dc880700321a34028802321de225426887ba804709f40dc880700a201ca00fc58d04fa008c2e785e1003e30fc39b8e3d1a4901462e7827d00a2008c2f088070df60dec39982410022))) (q (ReplayFast.packedGroup 6 0x1a062cc8b6712a620444ab8beb16261c8c4468b3506ce0f041d58ae90d022c94a8c9577125624cc42b887f19ae0f8a340cae916ce254c408895717d62c4c4468b3507821a0465e866b0e311a06574888d166a2d9c4a9881112ae2fac589836707820aa457f837907aa079426e8b4f0d0254e41688919069e469c6c7495990362d3c0c98b590afa4fea4abc88d166a25560d08ad092a7223459a81a5156d253e3e08b58928b199c962488d90225264408888d16ce1f641fa8381102222345b387d9250a0f3c5928b69156e23ae0a0811f0ec652ca446c811111a519c07788eb17d6505c5ac8b13164a1cac2bc952891d72da42cc8ab711d62c4c3919561164a2506a1386f38e8e1bca475cb690b320db459294bb16b122364088ad1111a1f641fa819f07022ada446cad116d22d9c44688eb16260db448ecb252a3220e641c892a91d74984a0b8b24911b2b440cf8ab690232d8c408888c91bb319c009920e902320441e983ed070223745b1481196c6204444648e599762d92222c25f088920465b1881115fe482446ec1a7156d20465b18811111b06a459a481196c62da44088b65081624c4454859124d22d62408cb6303462b444088ae910e22d9c46e888d1625237640d8b4f0b220db459288bdaa4e310c49848718b1a2372408c1a315a21644117887116260eb44468b6710220f3cabb8b24911b175cab08b2490e321c45b387d71c2a0fd2438c3b506da2c945ac886fa92e47e4a93486981f6177a405cae90cca202a426c91b0c3520e648d949516b1202e40d8b4e8f771f4c39d478d8fb2484a38cc4d1169d1c0626780408dc30f5c3ad83848c5f170c02e46038eb6183a280c607082d04f609e81a30a01170e2738d368abf1e242af82610ad6153632d921c88531ab421443858b4a0e122a0c093256e023401344ffa3c2237a1fbc4a9083d01d61fb88e500ea04a227bc13509ed023e04784f7817e483a249c7870302163423e856b09d2139c2168435086e07fc47280bf0252484408586010e6d02fe05d80bf004d0d063da834088bb17ec2fc95ac87fb10dcadd404980924b7a1fdd29709ed0fe605081771ad600f401343f7809a4da45d695ac827b04f4280894107ee03bc2c887810a8225aa1fbc5910f020ff41fd81930ada21bc38c43df8a6205120cdc3df10c6255a03ac0752b5904f62808941027a26140cd894107f21634178898a8337066c4a0813d15162a1c1fb81a914910fde4a082738b1a09ca09ec13d0ae61dfc2c986e10e310e163e187c70d6a1f9209ec13d152a117409e83851aae2a321c2c13d070a15e453c4385827a29e409e878d0e4222bc48f95c50f2227a4332881b14d1066e0cd83f7070a22344e843858336124c4dd83d307ee04f44e4858f070a0ff41fd84ff023a04ac4dc83772b02273c3bf895f113e1cf448c942f110226da27fc19b092626ec1fb813d1392163c1c2891d0efe273c3e695811d3205ac6da4493833604f40d489c884e7169413943f7833604f44e4856f1385066e1c284ff07ee259463380ef12d64fcc0cd445d88ba29e21fbc5c3130a180c09e83f707f60644055862f14d2124c09e854d14f118be2e18191130a180c3bf862f2bba2592317c58f01560fdc1fe83fb14ca4a7c24945c3930a042c2e1896a8c0704f42b9857d14d1153645288af0f1913fe1c284ff0a99170e2e1894e8a9b180c4c2858f285a25ac2a6894e8c0704f4547813d285a286c53c85c38af225b22a6c77f07ee0ff41fd85790e5615322a0c3f707fa0fec2b7884c89ff319c07785010b1e0fdc1fe896b0ade13fa280c13d12ed0fe60d48958870b0e144c7813d134a0fe42b7899e87f304f44d2858f07fa0fe4280873d296215044d383fb07fa170c45b4541911a26ac09e89a50b1a169413985408b871dfc4374501827a269428089a7111a26ac2e187cd0a81170e09e89a518ca0f4c2a0c1a9133914062a089970efe04f44d2858f07fa0fe42e1812b0a0115063bf813d134a163c1fe83fb0a8204740d48871133a248c30788811329170e1fe83fb1171150609e89a50b1e247229fc74512b914162d28010883f16341f78129009a170c20f86032b5913fe2788491a78216a222ec13d10162932225c0fb13010e1609e81a712ed04f641c838509aa14fc27f813d1516271c2258540827b13fc29f896b027a27442c3922d032602ac077896703370fdc1fe83fb12a504f641c838509aa04f40cd844baa1614e20cdc8390a521cf40aa84ff12d613541fb83fd07f20fec4df89cf0af213446ab89c1139a199424889551142229439588b5113622bc4db8505089613c45db814d131d04f641c81550a86167c27f813d07f211742db89cf0b061dfc6ab84c5283e27044e68fc7033618ba2a0c4ff0a7e04f41c28a8b08ba271a27fc7010a7e165c27f85410f7604844d547bb907214fc27f85970a8204ac51d813d227915064b5857b10720fdc1fe83f90a02247445b877f115a2a842a084ee89ff165c4b5857b10720fdc1fe83f902aa14a439e84ff12be22dc3bf88ad0f76269c2788bb701fe288a29fc53f10d222f229fc4d10a7e22f4475894512b627042c3899292b714fc45e85950f0204f441c83f707f6260c31788a10922124c331866b015648b44e689ad059650d4af8494587ee0fec53889cf245a02ac2498983114123ae45e88390872) (q (ReplayFast.packedGroup 6 0x24762028593103624745878b170cca4aa4a749268923b164c30a48fd8b4e1ea44274405911a0b2c60a9417080a2d845af8b110bae2c8a202c88d0596505c60a859308091bce3799526880b10145ba86151635101647e885b080a2caa47ec405161123ae098810302f1239605c943d004d0e661cc840a812b14c404a43df8ae2336c27c84e108120f7cadd4095804e02545a1488da9da206ca1c888d187e471ca2993dd0aa202ac05c8027035253b409a959116622ccc59d85930e4210dcadd8531028a10249348e71119522360d4888c917f0de4891488da9da206cac8943916622ccc58585930e5222fc633920f01de040c05c8027026a22342d19269119622b427a84f30812138459788d78a6210cc291488d826a2bdc1e48b3d0b42223245fc59316162ccc30a8b3a911b10dc2c892690e52232446591a7115a1ebca3d8cda90b7164430a435d85961f72143c35d050d1a763a392e52a4d0276170809c84fb09f434e44c9803a038c26448398e521df2412c0170879093e420824e902302f4013480b8d0a19d402e4809870255623f8c3450e223b023e7c06b028d0cb6350822f065a24623d8c36310291e6632582c30a8253923a5d30b125112b615e84ac8bb7176c30c471984ae0e8a371c10b02f117163c5924e827b04f42e24009827a002230cc13d117d176e09e87f0871b15e4395879887130b1cab040cd857e03321a5c37b145909661638df4846352f430741bf8e4620220d7c34b054e176c0d78787037e2cd40d481a1077e2d8c5688181187e319c90794c516262d640778103074a0d9c394823129f2067464b825916ca1f2c1f18b6910ee21e42cc91a710ae1ec4a98958b11be1a5c39e8aff164a511414b9018846306bc2ed81bf166a06845688b59187e2c4c3948367241e02ac63380ef03522d8c1a582a715d208c45b283890cd21c62118c1af0bb606fc59a81a115a22d6461f8b130e520d9c90780ab18ce03bc0d48b6306960a9c3ea8c950cc60e220dfc34b058e06bc2ed8ae904622d8c91f95930fb22da45928763037e1d1c2688ad115d22d3c06580b11f2108c657481af0696164c0d18ad110162d940df87cd07d22da41608ae90bb606bc61f8b13075a483c05581810f0e2bfc962860b0cc60b448d0940b074506fe4058b650bb606bc61f8b1316b21ca41d6920f0156319c077834b227a3254592866305a60d7c17d885b05822114aa28afe835f176c1a582a716ce06bc0df8b35035206841df8b6315a22fac26c881b16262d94a808b4e837f06bc163834a835f2d9c2ed8ae9035e2cd40d481a1077e2d8c5688beb09b206fc58941af96ce2ba41da81af16d2176c118950b16c62d642c98605292d0bfe454926884632ba40d78b6906962b440d18b630a861f4c34b823116ca1374371838c846323f41a541bf8bc62d920d7c5db102206bc59a81a916c62fac58983cd06960a9c1b3894e835f20442ed834b16b220e45b18beb162652e448c91a7035e2ba416582bd111a2d920d7c13d0bb620445ac883916c62fac58994b91232469cac38b7b0c32247c42c89250e560ec4a3380ef245a02ac0c3814907ba06bc41283cd0b321dfc4b787cf164a0b4c3a5887305fe08c40df88d68f9f44f43ed87cf16c920e640883cd0b320d2c153883905960af440d8b6515fe2d3c35094b490732ba41a58839059a2d9241cc5db08f224648d3840b11c92046568891d10222d942ed8ad103422cd41bb88eb15d2497457f88392b1523ae56881a1166a176c4088b65118224648d3958b11cb482457f488dab162bfa408cad103422cd4405c2cd06950e365a780cb0719176e55b81a5033e069c59a8ad116c61a045b485db16ce1f6440588eb1649202e3ec95468d03519c2c381810f12167c2a18529096e55cc2b545db956e069459a834b0f52176c59281410ec6047c1b2874720a20fac81545db956e176c5b28599034e2d8c0d28b35033e2b4491680ab06961a0458987cf058e2ba23e7c3b10696199c96282c115fd1a0655b85db16ca069459a81a716c6067c568946716b215e439086811232469c5bd873d0c1e57043f34681ab8a202c3c845db834e13645b1434b8f9e2d944a986811626176c4468b35102206845688c6706ce0d2c5b487cb198225240b8953515fd0d2e2ed888d166a06845688b590d022c4c3948c6701de0d2c592874711be48145bd434b8bb6254c4468b3503422b445ac868116261ca41b38c6701de0efc3e78b65074a20441a5892b1266215c43f83010bba06f4574893503390d2e4a9888d166a068456885db18ce040ca6287cf16ca562cac38aff0d2e0d2a3e7c4d910211a064468b351022254c5f589548bb7223459a881112a6255c5f58b1306ce2d9c4a9881112ae2fac58985870bb62c94169895910222d9c4a98957111a2cd426c8b65077e2fac58985e315d1176e4468b3516ce254c408868116d20efc3c4895717d62c4c2c387230f9e2d942f18ae910362d3c0c98b590afa03bc3e094f5055a0b4457f83790bb51f3e5b389531022255c5f58b130d022da4391888d166a1f3c26e8915169e1cf42be8da48d032d9c4a9881112ae2fac5898723111a2cd41b383c112b62ba434088e492b72d9c4a9881112ae2fac5898723111a2cd41b385870756206c0ce8b4f03262d642be80ef297253d448f82d310b22c9418081bd1269) (ReplayFast.packedGroup 6 0xf1c34e43e787ce4c6a27bc37d0dc500d61bf8034826304c427b45f3879e4aea2f0c5f90bc104061e381008bd308cc327439d8be617a2181d25d04660f4415e839d06051fae2d087ea85170af414542458efe091214cc26505311b460198d048203048c3684037806e040233fc67f0f4d1b5e0718ae4836f06dc3d1440f8cca4f5a206c40f081a176a21dc6970cd210ea321c3a70c8510ee15586d683af16445d941298e8e2e32025cbfd0cca2ffa01ec03d1285011e0eb804b008e04a201ec03d087526a62d094a6934f456c91741138466044a35fc6bf1205214e0018853073926963a38af4934718a429049a1980245a24cfc3cf135d26765b8958b16e9266e22e86508f43138403246878f0e32542c68686838307043d04235846a149a343c07310150b8e311842a84530f3c2e241e9870208a2060c2330d0e03040f482e3052d11161bb8352822707c4222811307450a4e15e89f903e20a4a429c66310a5111617081f308890c0e181826692071e244814997826e1e924cac5f924e910c621886270a4d1c9e2d187269327172c8ff4991a5ea319a0e5c1cb1b7d08d62738760815308d405447a58b421c9c3ad87a4931f31243a38c28931b149c27392e093170e8c35f94030a4925f64be90e48c0f159430342e385c601724c3c5c7281d26162b286be9307060c91d4981a4424bac29348138ae615c45d046bf8ac64d4c1d1460789ce4d4c6b1805c84af001412b88128b7314c42dc44a58d7e129217ac2f517ca32542528675036d09b620b860704d915363148526867b162419e42618a9a09824bfc75b06a525f67f984ed21ad143e2a884e70f46143c90e49778b4e137a4b7c729158925b61d583a915ad25ae0c18d828ee3010c026817681ef05f4a28817881e703cc5678ab501ee2c420cbc78904661dc2084c0270e1a04240cb49679cea2aba4b2c36b293d256e09a813112b5170e33a83418b7656b217ac58d05ea1afcad6880b0682170a4afc13b0272009a4aed309186a1c84618495b8e1a483a4acc70d243d22462a894548ebb15cc2b78b5e8eab1d743aa889092af08cc15d826692a71c842794307800a0c1a31cc1e108c9110e1e083cb2b990d0e2218342887700fc09441ef887607bc31c471589ce1c5246bc5592b7522f605c83de9023139c98643df826a0f7a386c0b91021143e342873685bf0b7c23240bd8aa213a490f8193017a045a202c06f26610cce5f295ad0cfe1f8a182c5311acd038e2d380e3024e3014a7585a701c63014093920901c6068c2d38127180a101456b8333158a0df418243338346038c2028ad715b20f342c985a7180a049caed82c7070255345638ad52a4e1d1c169835f125a218c19981d90a1e339c31d864104520264565450f8e522b3a202c1a301c62b642d38c05080a2b1416385a7180a049c1be955d282e47cc563838f0722549c495891b0392535c9d18268880b068c0718ac315b255742d38127180a101456a94a32b1513e6a798026880b0b2ca0b83998bae2b1a182c2c7234a53441c7839129bd0bf628790ce81c7060440d839904660bf4a7683d124ba216c0d383050672038c55e433992aa125c55a4305834e0bf440d885b0ae20e64a76925d07a208cc0c0895310e222f4ab28abd080a175c4408aad123217148d395870d2e17ac19c81f304be287a071c78718ce531423280e3060a045a17ec39924120bf4a1c881b0352164c59c8b331662125c9348b3b1196319c9078c3f115a03bc08180ab01722c2c013872909f21c342d18b3c89f304d42b78cdb09f2138420488d702891c362b785a70f5216443f19269192a232c331957a85fb0e64904839912a608cc0c081a916662cf44ab8b3b18ce30fc3b4867f01de2c2c0de95ad0e52182439b870d08ca0f5458e952705a60d7c495885705f9255e0d48b330732254c59e8593057e08cc0c08957238e15548e88b1d29ba334a4abcb330c2a2c2a4a9c5a30d961d443ab825f111b243c11b43df8262009a1ccc88d10360e6442d891d07be22f42c981a715762ad424b9269157a2324a7391a72b16559224bc5710e421994941891f1242248c45788a7115216a42a38545092e555466d48bd9036216c1658c1506da164cab281a7117a2ab21efc399123a223420283df12a525560d38aba92a7254ca738593129f55940d38abb0816253c49849539036216c2b88593034e2af44408923129f22a49348ab4923b069c55443df911a30544388399080a0f7c47ec1a71569216e0d38ab287bf069c1ef8abe880b069c55543df90b62af21ccc88d1036169ca1c8399238e30fc085837d28a64f742a8854f0172009c04a813502ea01bc29594bd071e47cc16584de873350e440d8593080a319c90780ef020602e4013813507322bf457d8af30e5249a446588ad07bd0e6640d888d080a21c4a7385932b220e645ae802116c10e664469439080a319c081920f0172009c09a80ef29ce164c40d959107322d5c58d92690e52232c4568cdb09f2138420481450a6210ccadd4399911a1014438859311fa0e6458b48fd911a50e42028c670206483c05c8027026a03bc438859310361ca493488c91196469c456958b16a60f7e21b83de880b164c2028afd160a18545794405880a223440d959111fa2d7c5888b5d110224648d3958b29d62d8247ec405111a23f448e94eb16e9)))) (q (q (ReplayFast.packedGroup 6 0x219e5b089bd16451bae2e284ea848b0eb41e48244866f1664095874d066d140e16983c3274a5072175c7230eee242448588b51236140a128c6af10ce4daa097c12f25f9091611786670efe094417482450dd509463bf955f05d63ac412849e99e62055c7fc441b809a106a4cccc4b224522e61c8839706f20d32432c4e31172386a17cc3a50e8e0be4902953088f716841ef852a801311ec00446318c621972091c22f10d504062ca81010e9a048c432465783b2195a4a9c5310e490bf617e90d2929325240ae81531e1525267998151205124ee2cc9576926f0ecc82246eb85561baa493c4b50a551ff61c187fc915752a449748a585a245ca450c6612a3a0eba341c7b129c61aba19ec6830679011e2c6954b008d215620490fc9087386c93194868fdf215c3f7822d13d120563a294811b8519e633c8736875f0ebc96d4743a72653ec330472586fe467a34cc22d25624f52337c0ab27b9196646f8857141517861b385dc8b9f0abc421410d86ce2052082c105021a009a0f6c58d238e32540c58be480932ae402484d9156619642cc81ed156a173c55d85e1157a1994392866e8bc32ad455d8bb509aa21b40a28641081244ec2f091492a8e1d1c55645cf8cb207b43ec8abd0aee2aec33287210f2224648d385992b0e2deca8c866f0d2e1cf42e78aac8cb307b455d8abf02aa1f4c55e866525d21a620f6cab30e86196426a814528ce03bc91680ab09f62aec49b8ab503da198c3328bb515791d0e3408abe8cb3136432c8ab28e7f0f3401246e38e460ec4258466f954a19bc554467582562de232ccabb0cea06bc37186588e4b326434cc691019627c47c546598cea1a6432c856d157e2ad455e83d30a521c84332873d0f22247c3fa953b06b20fc234cc1af15761a64371cab50aee2af433287210f2224648d395d48d331f4c55f46598b3a19642db46758b3a262432cc4d50a71179e9168439176a18043ec85850f0e349434780a3014a176432c8a008933138c4a9440f879a06aa17ac4091cda12620d5c1ab29ed012602484d9157106ce1e081b2825319aca9c8bed1241012655c840f157601245cb828f245a02ac2f3804905ea2e7c55d8b97051e13540a28b990f0e0f344cc8587032603bc91680ab030215dc204849503da198c346871709ea22ac8d3958b16f62e2c39e812923a2282217ac049172e0a3c91680ab15760bd42f3cb9d0cca13540a28b990afa1c846b293270f210bd62cf87890b0e064c916818119821f2c26a8c950a721a1433a82f50a1e51741a4900f0a5501260248ab2892b53dc49392cc8093012455d8abd051e48b405583ab09aa21544fc814480932aec2f38abf051e48b42c384950cc648743468717009213542da81450c8218640d7869913f244b234cc59d08ba27d490093e7086a148429388dd0ab11866aea8745125a1fd449d44959576179c55f8937051e161c0c980ef245a02ac26a81450dc62ad40f6c6410812125445088a5234e226c4578b7b2b0e112422784f50e861cfc34c805b0e4a07b430c46e38c8257543a2892d125e1fd43fb877b07c238a22f3c28f157625244f987cb192a198c1218717036a2ab426a81450c8238a41b1924911f5103e55c8a1115762acc557857d081e24843fb89ff0f1e1b8c71485e694271a8411f4a1195662ae455e8abb155e27fc147920f01562a9c33484d5028a38a447c88a313f21252507c57712712836315899a941721e4321487399ae21ca2fbc5f72a31282663394c507aa2fec97a8ca294071d1c1af8a0305a6531a503d4030f8d281611c8d2492731e04271893894070ebcabb4a01940248b40c0859d0ad60834ad88d452afa13aa500c3d107e60fc468d8be693ff0abc55349fb896a14724fcc409156927de34285fb0f4d27d632882b70d0a1a32487c685121d0b7e11983d505bd27ce55482ad155d27c655280b1154d27be09d860e8d031f4c294859f0a861e240c085870d02083425b8c9c93db028c06449dd937a048c4ee471d858e1c72432c86523ad27ae1568b7084fb10a43e4827d0cf248724f4c269251a1e9a4f3c36f28292796163836c93c70da458549c1847227024f0c1c912ad277e97a92fd022d27763a6952c93b32ca42058af493ab4aa43bb434184ba0d024c8d4c51321274e05a885a93a319a464649cf874e0e9456e49cd8b4e4c8205ac5a7016a2734a7689b1024d27362c981a701c62a9c4688abc816b53b44e681a70ae202d4071827f2aca16346928239136e075c55649cd834e038cad549c992d62fea4e3c1e5044d2716adf8b3a938756c408b49c187aa4aea0fac1f5053d260e4c181168227001408940b5816a216a4dfd27d11010ce624b8ae6816b53b405a827f1362069c55e8d570671211e334884693771a54875484790ea211caa240b5816a216a4dcc3b510dd00661558018816b2474ab28591034e02d40718aa70402255243ac571115221d4aab49b798ce1e1c0c083cf0be6260c5fd466f876e518a05ad4ed136e1f5c2d381a704fe038c05a958911ce163464a8be5241e029433c866f036f1e1c2d089a924de15ac0db82a5086a15624dbc1a701c656a23d5c5912a5e1eaa4dac66b197126ce1e58781288d26c62c682f0935b1f4493549ab859a55824a1cb752a722bc2371c6650cd22e22242c48519511a7656c80b115e103b60c180ec8c9f) (q (ReplayFast.packedGroup 6 0x1d0459947fb89e622cc3fd88e88e8349a446687f50e81138627084e3031e16840d747418e52190441c877306b20d7c39e9445163904ae095874090eb02c456f47a38232060c9de46b391721c443af86b30539080656c8ad515822b341008ac28d3b1a745ab401995be2ca400c8af48e830f0c169858f06be1d2428183350a964f22327c35f05a6193a33ac3cb0c6d19be3ad863586f2565a1ccc39915ad17061af94d488770b4c1af88a083f307e42b788fd03f215b48e3955c83f310ec0fc81a90b261d0459888d115c110ee0fc863503522cea0fcc2e703f219d21a7c5c124d107e631a859303f2094ca168b5f15ce23445a6425383462b3a0fcc43b07a647cc1be8635069e0604085825305b2501ca0a94bd03f24f52129c34f285a042c0c880ab087638e431a82b907a647cc153866f0e720ed43cb8921108a094c11785ed12391ce6572849715d919be31a859305ce2cac93485ed1192004445a8e1a869f10ec1e991f31c720df431a81a315ae27e43908919123e22d4457866f158e0b6449f81af23b203bca0a94bd03f20d3a337c2e71c3619ba21dc635087606a459d8b3315c22cf41da87210962271221dc6350e72069c17385a70f4600f421d8abd2aca2a9c55a89b9155910ee1e8836f087626ba3d1c2e70b4e17b400884fb02160df43d187ab03ea13dc42dc17508e214d23d5c2cd282d1e8e2f6810b032250b46a287dd0d220ae489e8fe303ea412a39cc63503460b9c2f6801115b22b5c56083b509621c8456746358352069c31a87390f4630fc55747a38c6a433439cc3d32b021f341be921304fd17d609585f48c6b18d40d481a70b261ce43a08c67187e483c0778b97173e274c5cc80ab14460f3449c95d5092a24c424488748e7318d40d481a31762164c38989c48c6b0b9c31a86758bda00f231ac67506fa30fc0d1859315b257544969217159e2b6427d8c1b1c360474563860f035a0b641b68635270a396233ac2e70cdf17b400845c1919e1b6a2bac0cb1d7500161bf8575000a50522bac37f05b24adc19e8e031a52009a025c04b17e9148e04c817c88771f841ff87dc867b06144e041f5a7ba50b4ad8915b028d079e2e385c90679024635981f480fb079c048807c86731924326805c85ff1cf4ab44235a26a13f481741b9846a148a01ec0111432163c0d382ff007a0ce40dc81a30e262e0219cc03d034e0bfc1e49565156a2af401280ef281227fa01ec1a705fe00f40d18b7d03462e04aea89311152163c934403d834e0bfca7684fb06721f5c90983cf0ec600f219cc1a705fe0ce2217c12b2add0ce64aa9565156a1a843a2856f0f550bfe0d394ed07a60bfc3e883f106de09fc909833885ff53b40d181a705fe09fc4aa8abd156a125c42d881b242a284c553433989f605042d39279155a2af43a48537156a41043908d0d10ba40fa17fc3d309f6169c3e68739242614dc0a08675208506e62b9857516fd00f627d81410b4e575c3eb858d083e14dc3d1921d208645fc89b872d09fa06e48aa842f0c5200f4910916d1eba1704acc42318f1216949ca40b58e924142008c1af138a28640088339090e02d41be8e390346038c21d89010cde10ec24380b506fa042c9ee80ab0462121c05a837d1c72068c07189010f020f242b8894305fe075c56f49438ae2075c595490187922b64578810b27ba08bc05589428877121c05a837d2a990ce60d183c9090e02d41be80e3087624048e38c3f02164f742a980ab1a8a0ce45b98b7115da1e0417f433981c60f240d1833912032b5456089f315b110ee0718593090e02d41be958108762b044688ad68877121c05a837d2b02038c1e491c702164f742a980ab1a8a0ce45b88aed0efe0bfe11782fe8673038c21d874b067110ee07184870572169c57788751952240421d42ff85fe54e24a1cb7512861dfc17fc3b50cd60952008c9c5143200440d182ff129e2b3471c837d187e042c5a68b5716aa1b5c1da886f164208c616c81370461253e0d195d7285a38e40718ad90cdf2b0456b83b5159e536c4378ac685ff068c2c9894f05fe19bc5de8bbf2b1624c44549269177519be61f866e85ff50b40d1859315aa2b64ac5893105fe2b3a4a7c1a306fa56044a7866f96a62d5456686d70cde1d2a4a7c37d2b02068c2c9942d01c62b545608a1f15ad00464e989c51432134c2c9894f01c6274c2d385a30022069c0938abb154e287455e4013802605f250ed215142702ac3a5c22f05561d2c23c425592322484435884505a2352412a49c5835e06a43a085a7180a284c59880e313a6042c0c88c3f01562b8450e89c49427274c61f8b3a8e8353b4a1690cc8dab1a8436a471b8cce0ed45094707a39e0ada272c71b09ca1d0416b87069447069c5cd4a1b925a485c70d4a1995e6247648e8a1b1431287e2b985b09437286ca168afb15fa287c510c0e32bba06ba50fcafb0b26234456d4719a38e1554085818106fa0f3c16c94170e32505250ec9230cd621d250cc91d14322c1250dc1a3158528660d18c3f15851c4ea9795d480331a84117801885cb1c4c1724a17843a0fd250ad1bd259527ce15589f294231d245964a0b859a1f72504c7172a4528061b28df893ff2ad455e95dd156527e656a8ad708f22b024fac0f916c127c61b189f093e716443508669240d27c63a482ec8beb1d344de93350be9) (ReplayFast.packedGroup 6 0xd6c63380ef0cb111fe3bf872b28b1110e20481448787110c60983c318b906ee2b881ba88e30da441c44638af212621cbc59513b90bc62bc94d484c3156c130402d805a0bc2002c10b00090d462ca8c1a821b0e9408642df83060b7a172c813009100f6173803c80230b9c00840eb81d60b92060c2bb01810d3e0c0868684c3154c13042f1872e1fc2129c18309910916231879e8463157c3df40738f1601ca0c7c58f193d04aea8c874727ed048e35d809e81cf56dc0a2401980322b9c00c80e702561ca426981231aae2bc2091c12b09a61bcc3d58ade81cf039c26981230032169c0c78aef04620ec43ee8af110de44f456f423183022bbc39c858b032608c407787a081cf0064576818f0246134c90780ab18ce03bc2b7801904e61ca457883cd2a461bcc0d7824509a62b7c36b8377026e039c57185310a4509162b78729079a319c0779523035e1bcc269920f0176319c08180bf298a2b7ca0b8377054e0254571888f0c822b6c3498e0303e21a5c14b845a831f0064095c1f915b9048e00c81a315810066269801903f22c440c7812b27661d745af88811232469c3bf83ad079a1b8c2eb8b7b035e2c8c39e8137282e0ddc1e78351058a0b440918afc831f00640fc8b1109a6063c5ae82530d2a2d7c95486670702482457e82ab0e9609140559117242a1a42129c18f0032134c129827316c1094e0fc818f008e00645ae8b1109a6094c6338103241e564405f83ad0b260e04904808d15fa08bc15586a12aee1a4c591863b03d6089a129c01909a6164c5ae85a91192469c205920915f906ee2c98712831f0064129412b9aae2d8200cc01909ae0bc409581f90b26134c0dd80190b4e0d3c2988471031e57d42c593c5242a064c05d8381020602520c7c72b0d2a3a448be91710fba1a442d1858b242a064c25180ef02061e840c74471803207e409581bb0b260bc41a785310d2a2c5c95484970cce2c3c8b884af24290d3e0d786150ade2c5c72a8497123e2c3c457858b29b21262178c12b03f21a540dd801909a64aa41788531069e0e6634882b922e10d3e2c593c5242a064c05d810309f10bc60fc812b25522dc458c86950b26134c0dd80190b4e06bc1288b2b282e0ddc89e82a70fba0bc434882b9222e45c4934834f03ae23243b7847101de22d46bd91d685e30ddc0c0858b278a48540c980bb0206009c099870f046108065ab8c3d15f506ee09581f90b2613cc30a88a28257134c9d984d3003215bc0fc820118ce03bc178812b0e520e0404c92092b022c0c5b983c90de6548c59481af0a624d6a095c1f909a600641008c6701de483c05582f1075a040ca6280470ade0e641c080990e5204ac1e686f32a4606bc298809502fa02ec09b8b21108e2bd2095d20f18ce040c1c0958101320eb405594c5160e211c5ab80bb017e02540d7812b165a0f3c0f58133044e0d4c45c834d08ba06ec8f3847e8733482426942f1962e482450c83c904e62c6c4f984cf161d080600c859309a6068c1c092092b02133c10041d78ade163c2484019828a134c0fc839900320bc46ab81d688f71fd441c41d78b26075a222c73d0889075e2b7861516ea075c16694171655111621b847a85e3164c2b78b1925521814ae2401983f20e6426982f10b4e164c454801907a6137c2c984450c2a2dc2222c58b032603bc90a80ab075a164c2b78a1f0c8216a446488cb119a0e049048841115a1fd41f68b050bbe20e4153822f0792152c951401983f24aa42c9869509a6169c3ee917d0a6a137c89e858b278a485405d819307be05c482783f1224606641e8835f00322cb21ccc4d305e207e49d98c6701de483c05580e70ade141422283988b131d541a944458a0a164c63380ef241e02ac07381030ade16a446488cb119a469c45687f512c206bc2228b5316e602fc0988b7b03ae0e0439e8ab1165111163948c6701de483c05580e70ade190441c877306b20d7c39e844516ae223c9048afa888b319c081920f017e04c4904844515622762222cab116590e6658b8b0f0b2616a446491a718ce040c90780bf163623444478b7b03ae06bc50c873d161204c40f8844485e30bc42c481a309a607e45628d5715b21eac1cc458983462b543fd8ad685e3051417884d30346355c0fc84d309e61f5c56c896f0de61ee456342f189a607e42d388cf0b820bc42c484de8b8315bc2e081a315b2223c9048ac2919f06bc46785058a0a25da468d5d51635233e2e081a315b225bc30c48b396ea17d459548a99632287c58b48a383462b5a2e0c1a315a9092e2e0952104963dd22e0d07b13964382279c1a31589004e009817e89c303fc2e044d383522b840d484e11676134c4518b3089c3134c0d490cd241e163469280a518ce2cc40fc81030b262ccc07787870ae216a446588ad16161ca427084f29147164c46842518e520d7c12845498cd627422a3c6e10fc1151609b91c281cf15c420484ff119616a42a3854501cd13fe45188ad0a910eee27f83ba8b9f19a42e743858e7a0f5c1c24491892225821ddc3bb237122863338cac8e830de44e344d389a606a457044d389a606a43a08b3916761fee2c98a1e8e8311f40d481f916160eb4866878718ce483c0238b3301de040c270856f017e1d041678935163a0b4c39487fa8e8343349078c67020602fc0d481f916162ce42c984cf028a))) (q (ReplayFast.packedGroup 6 0x556c0dacc9707e9063e5f28c950c0216340c0859f284616ec39b832b24de12dc00d410980222cda071c01101c604249d98d5703690426008818f034e483ca6295b10192028c052801102121364645410989b200440848c80831f00440c78c1510e206d626c8cb6831f00440c781a789b232220c7c01129f21bec64540e381c6063c01e82e7034e556c0d4c01116dd069e3e681ec831f038c0d38c85002232040c78c86834f038c167865305ce069c3488c7f17c615244ae89ba834f483ca6295b10192028c0528b3d0212063e3e581ec821316343c384fb03021694084856b07ae1baa071c01105ce038c0c781a719661a0465741a78022319c2c694e719621f6464b94cc831f00446408c85190e135420f818f18e5068e008825118e1063e2ce84d50b1a319c0c087cb1982090c64a816f28460adc40593b706850426008825118b1038e00880e3007a539c5b782512b262cb2071c011166e2cf459d81b50183094458e403d80222dd43408b6c804300443e6959316dd00661568670802306a40d1801904fe0064010803d0182069c008881b03f22aac08482c503ae175cab08aac8023042423c81af01c60b1400885a715560db429b8b930ec63a540fc83ff058a0f440c082331bca0c0c33d8d110da202e414d80db072904263c780110b4e1f74aa4403d804200640d3818f0b16064c462803d08fa042410081ae8213063c2c5819301de042404388fc8403168408b870112d5075e0089564831f038c084c03d1555038e008847909a65382060d4ed003300840608109159e004456c80190f1e038c0d785a70bea2b1ca0b835d22790426060802103ae1e3c00c80e3035e063c1ff8359021212b440d858f0ae600442d488c9119623348d3891b0fea219ca5c95dd131e54ea0ebc0191036030401080e3035e163c2b9801103ae0b2ca0b85a91192469c43385c1143257746e18b5683af006440d802101c606bc2c785730022075c5a9952f0401075e00c80c10042038c0d7858f0022075c50c825316ba2d84588866528c61a841e5871919260e0c591833704ee46a2129c021144200620ebc01901c606bc2c78011076217045ae8b6128c62bf2060c0211592006407181af00222cf459985f5163a006407181af1666138c40d8b310b1e15cc3bf85c10b522c2c46488cb02164f7444f891b063202ac38b8e7109121e42010c1d70042030456b81d70042030412987d7034e2a94a68801884a7075c0108ac9018303041298011034e2af400c80e305962d7c0d794171165094e59d80c18f02169c06088712bae47743eb81f90032011c0d3847917ca2aa45558aa7035e1c5c29b83cb075a08bc40a90831b860ba497341bb8a7e242448591a710ae54fc3d740c198ce03bc2c68b3329da0f342b7801901c619fc50481ae8043075c01080c104fe0c54563801901c606bc2fa8ace8183075c5648021818206ec01081a7157900865b885910b62063ca9e8021160906ee59d80c181820d3c4aa81bb035e038c12983410b1a1e1c07181f9034e2aac17283ad155a0f4423c81810b2255dc116898505790d060fc8591034e0b945558aa90c2e2ab2129cd9d069e06ec0d780e304a506ee1a784fb0376206c0fc8341034e2aac55692790c9d0d066ce834f0376206c129c1f9079e319c907878717f626dc1a082528377069c0dd8ab2869f00642d88315295e006407181af2b221644a9789bd13b10c56aed8018818353b459c85910032206c0719591035e16a446491a7081626f457b80c11639075e18a801116ea2b64ab28c6701de004461f8b6103ae2c6a18ac01115b206bc23c85b12ac90b7e3c389c8857b11f49784293855e2bc20f9c041248907c61ba8eb881b3060406c86b902270afc11983d50b8a133c0f9811304be09a20c7c01900222732084c2bd282d030600c80d90b1a1e1c11980110b4e0f5416f802d0212171c06d834f05261f8a016c0d90b1a08cc0c083d505be17142328109062a07c406d845a80231e240608497031e07e400883d904662f14071802d074500460c7803d0182169c0088c05187e07e440d81a916622cecaee8b32892f063c06081a90b4e30140fc94ed187e206c59c8b3b1666125c598418f831e03040d48b0a8bbf2cac4eb8b208a470a5c9d086c50a4517062c786148b63206c00c418f831e0304866418f8352063c2c6819301de0304a768b330032038c0eb81ae8b270abc56f457181ca045a2afc2af15cd152e1bc812f0e1a04cc558447993a6038c00c418f8182063c23c82e7076206a407181af0b1e15cc4ae9524805b0f6435b84cf005a4e8223cc1a901822cea0c7c01929da03060c7854b01c60af49d086c5018217ac429802d032d063e0c781a7003207e4555418f8a96482c0d3818e85cb0064553418f8a9611e40c794af0031063e4e98abd05ca063c0d744798a96355c060801912aa09fc55e858b032603bc1d88019154e11e4391891f0582558442c8aad23b60d7c55640c187a617c436285eb0cee03022a5c54b04e6152ca09827e8a97069c2a580e3035e157c01e8abd0ae6163c64f8aaa8abf53ac2a5455b81de118a2a5cd5700322af42b98593154e16c44aa4523805a116a282c5a111ae1b0c0dc44f996ba210c59444f38c560d4a269c58f0b222e92267c2bf240513261ef8c9b004d12661ed863089231d143a48c5c86b7) (q (ReplayFast.packedGroup 6 0x6045028d250b8a0294275878484ff1f7c648869522fa18641b840db836600640ce80db0bd1094e0d9813304fa094c14e82fb077e178c2c3819304fe2d7217dc587032609fc573429d836604cc13e825316e22bbc1b383bf0bba21ec3fa829d122a1cf44ea429d836604cc13e825316e22bbc0d98133077e0d9c2ee887b0fea21e442b83a50b3e1e2400c83d50b0e06040c992a916be03bc17d8c1d05a21cf41d1925906f20a52129c253167509f60d9801903af13ec0c0819d2872065c00b852283670c5400c92090365073e3a283cd2acd06ce0d9831903661c8c0eb8109002200641b38597077e073c5b7823b8e8a559a0ebc1090366075c100c01116d60efc2f1881b15d5075e0088b6b16a2275c48c91a700221e3c00c8885077e53dc5b741cf8d6e0f6416181e506f21b643a9829d0eb208e43cc823a836706cc0848595040106ce0088b6d166e2dbc0d98047039e004457583670b1a0efc00c827d16d6178443d87f516b60044394877d0c7619041bc89c701322d120d9c0110366073e593825116b506ce9c780198032073c5f58af30253073c5f580190252519c34080ef03662c6c58883c9004906ce09481cf17d6006458c87d909b213440eb412982520d040e78beb00322c2c58d81b316210d0609481cf17d6006458c8b0b1636165c1e48b112baa24b490b835106822b7411782a9033213647168b168683319c077881b29f22c3c58b8a0f0aee0ab424a8489192504a60e78beb02660064585812909a22c3a094c1cf17d6006458c83ab06822b742be81292a7202ac48f9337115e03bc95491d916210d060e78beb00322c642c3881b03262c3c9548b1101de15f43ca82c5a52e118a0e7c01116b60b140e78011164e2dbc50d9518863307d41ae8108858b073c00c834f0f1e0b14a0b8a0b22790b1600c834f062a042c18c8717039e04241d582c4839f073c0fac01116b5073e00c84fb0682073c18a810b06b60d740fa810909ee0df442d434f80220d3a0e7c3410032060418a810b280e0dcca0a942d27ba073c4f6434180320d6c1a0835d29d604221aec01113e22c9a1adc01100320d3e18a8c3f16d90d060c0831502164f74a03837304b6505218ac011162906ae6438bdf035631ea181d4b916b502ee3ef869512ba466a00cc3150b0e006405d830306ce1c8c2cb83b1066e100425895d50afa24cc5a6887f10362bf43218ae6866f093c5b04315860600641d8872305890c0e18184d901760c0c2c3801909aa1c8c1b3824f16ba2d04320877d0fea2bf443d810c8607006405d80110f1e0f745ad836704a20bb41c28b2685d300445808b6b055a0d9c3e08b5a85cb1d1450840bb85ca136405d42e58176042400882e700321e3c62583b11aae0b160088b5b16de15e425842bd8af21cac245848d07f60e3215bc22f12250a6e2be84b084ff03bc04340bb8176006413f8af728ce1a0457e80ef0e7e2c1a13fc0bb003209fc91694670d0202ac07785970536206c1d8808716ba2d844a28ae685370ec40438b5d16c2518c5a6427f81760064129cb330b0e093ea6c80868177004458080bb0031090e0088881297215f465240bb80220ec43c78b3716d62d6c12884e329722c9c4908065079e21140778191032602ac2c5922717e255145754019802202ec00c84d91601063e5ba840116bd02ee05d84d9003102ee0088b6d0022006405d8597031e2dbc100c01108022d6a0c7c6fb08521f240088be5192a180438b8aeb0b1a0b9c0c0920f06b61cdca058b2707ae01ca00cc18f00322c120c7c0bb0032038c4f5818f0ce22dd20c7d22d16e20e943418b2b07ae043443d87f513d60d9c1ee82e725522d7c34a8c1d0e7a0de42a582cf21a1006605d801902220b9c0998b070b2a100457e41338f96063a088c0111601006605d8111026600642cb840116b904ce633922d0f0e0f741738181040204cc5f28c95031e1262099c7cb02650806397813396e62d8463380ef021a21e445689610aee13445ab411181760444008801916d5044605d8011074a2dac0888683164d04460088b6b16de004463380ef16b6483c1eb878703020d9c086872910f221ec42b87f527de3074168873d0746152c12e91a1281502ee08880bb27661364071c01116d902ee09984d10022044409980e316da00449e2858b0326040c90a80bb004e206c17380470402308460f87450e520944aea8619181624b460b83770fea023c0f58e0d0ee5080690a80ab103600442ca8b5b16d62bac61e83ad05561ca4495860b049e2052099c0e3022204cc100946701de2d7c5d78b5484030b9c3ec81d6826700440718b6d18ce03bc0088b5b160204cc5a841a78faa19f2088c11109a20422088c0e30222080400881a6840313640088c6701de31f45d78c808223038c1738109022231fc3d48c8509aa31dc4b884090fbe1a544ae914683f319b47df411198ce03bc08841a3829e56f2099c5770ce904465998baf1661038e071811103f204cc00884d1196d04ce90a858b0326040c05f881b09a20044173804709f6060465881a306ee04cca78808d03d622e4113853506a608a4324875e83f3504c01e41118022038c08884d119110446071811100221344645411180220b9c08893c5103625e49078c671902011c16780bb0206009c128893518b1075e6338103298a2f942c694cb122e) (ReplayFast.packedGroup 6 0x50e4913838907025344163838f07a64b0404884c9003a02e404486f5286d02460088087005a489c1e98389258253441c08005035e14c400b80892766312c0088b1516de2c9c2cc894081131f7490795ad0d0a480414c4087805a02440438695013a00140d780890206489c1c094d1058e0e3c3ee871529e61c3490f94370aa2153c12f84350a41027604e802d0122021c34a8005035e213c2d082cb2872489c1c0838f09921c5405c8191243e50dc0b2855128f2097a05dc13502de01bc0c9855104d501960088b1516da01945ad409d800a06bc0168091010e1a544279227070202340e6838f0e2a08dc152864703dd021e0168871103600140d7920f18ce040c043870c812353ac0164089a872064c0c888bd112101f637688d680e7004458a830316d900b6016819d2872005c039829700e608cc0168005035e166c2c3852f0b6e067409a80bb00fa0104044830f057e1ba4048809d053e01ec0dc4089800a06bc09a801703021f7c8d78089131501f609a843300f902ee039802d000a06bc297819d026a04cc21b85e90a0901ce01684d900e5022609a87a480e700b400281af0b36161c29785b700e61f7c34a819301de067409a881b245a1354a6983fd132e25c439e87b70eae1ed42b089850c0e30ec12e825b254a18341ac863b0176022495487751216215c48d88df0bbe2ca205dcb0b16762ccc1788b1c80e700140d7802d033a04d42c38193245a14bc0c087870266170ca6983fd09ce01cc0d192c104ba1a32039c005035e14bc0ce81350b0e206ca7c922d07de0ff42b0843729a613543aa845d25ee30ec03480e6805b004401680bb00e62c545b68b6f0b32030406680d916a22c9c2be94a48183004403980bb16de16640168b6d162a1c8c59b83bf06ce0e945b5820116a215f433281bf047e1b3c34b8ce7267e2c9a05dc02d00e600140d7873b110a4e843ab87510dea2232016c01102122c541b3807301760ccc5b787170b3200b43b480d9037a0be4593402d802201cc05d8b6f0b320ccc38b8005035e256c3f18b6b0a1e32542dc8685168a00b43208ce7164d02ee00281af00e61634119818107b2065c97d93a10d7e1c443ab8483121e0172039c01100e61a546258b1500222c0459b83bd16da2d6c1b387c11036090c48c82e90efe0e94a1c8005035e02ec3f08b6f224617dc1bc8b26817700445a88b5b1602366435a8b2709ae4d745a2841904ea10248a1408f8e8e559a043c30509bd01ce0088b0100222c545ad8729166e0d9c1de83a510362d446338103241e1c3407785c3000a06bc4ad843700e60ccc5b78599010e0f8c153808f0d7a30e2047c93506f207ac3048588810f004443b8879234e22b45bd86730e7a0c145a2407380220d9c1d28005035e256c37d8b6b055a04341dd887b164e1fd43ad852700330044298877d0c822d12002c08700e62fac04780e30032001418c408f987e01ce00c920900e5022691680ab16322c3c58b8b1113ae199449088a709aa35945864073836613440d984d900e6023c05d80db018206cc2c384fb03021e1c633920f2b123494081915b014a16742b594ef09d615642e5870b01121a3206dc073161503060a18b19161e2c5c56e8b0d13ae0abc8d58e288177023c03981b30b0e064c077827d01762c6c5878b0d16220f042048577092902ee6178c37185a30c42048577079a1252047c4d5036501ce0398087a4120062039c08706ce00640d9808f061e01cc2cb80c10d1202ea060c019061e165c05d825116c1021e0d9808f00e60064187824e80e7021c04780730e460d9c2cb83bf047600640d98073061e161c19b4073803206cc1ea8073061e165c0c7409d830248b405c8112810f027400c81b3011e030439186e30af20f341878587010e13740d540c1811e06cc04e8019061e036a04ec0190366023c1ea8073061e32442cb95d5079a24b490b8c910e8a0f5427d8c8512ba0d44ab3811d06b20b0c0f286350d66276a039c587030253e40d387d5140a01cc5f286791929023e047809d01820d9c13f82510d122d8213fc59701772cb42008b22811f030404e849109f61d8c0d9808f0175094e1af9566811f023c1af82510d12321a047cc67020603bc62e8c57165257541e68729125624b431b86190f8a22b43fa857718a6108427a877318aa14cc203863b011e11da127cb3d163a075e1af8688818306cc099809d04a603042c3824f077e1c8c1b38b2316ba1abc65d886115ce246c40d9319169903060d9809d0266094c00c80c11906315c0eb86af17be2134430425396be0944595409d84fe094c04e878f0d2a1f7c1b38723117d09fe0d98253013a1e3c4ae827f1906323c2bc86e284ff036c30c86e3028a15e42be84db18f5036e2c3824f190d021e1d8881b032603bc0438c87053631ea04ec09d04a6165c06d8b5d08022dca06dc09d06ce094c0d980db04fe4cdc90787df0d2a0a4c2af867119650a4e394917d02e2448a13fc09d01b6094c13f855f0ce22d8213fc09d01b60efc2cb8367074a094c394840105260f8c43d87f5183a1df439e863b053a1f7c34a837908a9027612980db013a0bec646409d81b6094c0d9827f190a0274907427f81b6094c0d9872904fe0bee907829d83660276023801909f64adc1bc829d017e02347019445013a1d0214ec019256e1e1c1ea858709f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7495484d10731017604a89a0808f0004268800118ce011c0b68161010e483c2c38005035e06042cd8787003a531424f856b09ce14bc4b481332b123494051809d03460264282851d241e319cac480ab01de0254048808f028a01f402e40958e2e2364600916a80fb01f41b18747222101764e7805d0129027600e8005035e00042cd852f12d2319c023816102da562490794c50f0e04cc2c38181093e021c05f84d5018202ac07780a5028a1cf428e84cd0d2e02744e7808f07821eb449789330fee21fc6e583e306ce2c5a05fc01d000a06bc000859b0a5e25a4633804702c205b4ac4920f298a1e1c099808709aa030438b849f015603bc04880bf011d030615392b90ca502fe00281af0a5e02441e0801d139e161c2cd8181014a1cf428e84cd0d2e1eb44958933115a21fc1f18367028a2c3c3398b10814b18d40604091965e2ce402ec6412325011e00281af030200042cd85870f0e007490794c5093e15ac273852f12d2011c22e87370d1a12bc2de84d51335011e0488005035e00042cd852f12d20174346801d241e161c25785bd0cc6011c1ac81810f0e531424f856b09ce100c0558c6701de04cc04e89cf011e0f041bc8761017e0f8c43e87f7028a38a40528b28813b2cbc5858b3916661904394916880bb02440009423000a06bc297859b0b0e16dc3cd871718ce011c0b18359241e06043c3801d298a127c2b584e7080603bc4b4813306f21d8426880ab013a01741dc89cf011e02fc1f1809510f61fd40a286410ef902fe8e6807d014b1d1c7ad916b088e44d204acb2907762c5a048c4d50001023e5788b5716e62c6c2e78b6080bb2b8459c8b3100ba197a03ec5931651017659e87471639011e000920f0b0e00140d781810b361e1c00e94c5093e15ac27384030a5e05f40d9851901cd00060008047010e017410f807c80bb0004023805d010f00140d78c6702de05840d5845d010e1bbc06d95ac810f117404c8196808f000402380110c762c54044807316b611ec48f405d8df21f92023c001003a00140d781810b1a483c22e804700ba2f94a1185bb010e266a02ec0470002483c00e805d2b5a1bbc4cd84af0b790176000804728461be44cd4047800211742c68005035e14c40238be5284616ec08d4047800a06bc298800108ba011c3f186ef0c8a4684ad6805d09ce1c249864047800a06bc2988c6700021174907801d0b461f2402395ad011e058c21880912b5a128c0ff4091ab5a1634ac493830909023e00281af0a62319c08194c5241e05f404a813111ba02949c18ca8808f14c42dd873706922042000c011008e00041ac801d18960de40088b15166e273c5758b6d00e62d6c59383bf0efe247c49287c105a6216443940018002011c03ec089022500060088047000a06bc3f08695189600043708c2b221d01d609b897e8003011c00281af0fc2168c0008099003a05bc0b48075008610642c593e1094202340764075802205a462586950fc2168c3f280750126023403e8c2b033a444c87f84410dfe44142df85110d96488203ecb3f0e4e25fc17086df0d5a18340e240758022312c34a85a3041e07f44bf8c2b033a444c87f90d10882024488285110d9500060088001000a06bc02387e5003a1a5462585471856067479a9113088e43fc37a86ff178203745754001802200140d780470fc21f94364801d029210fc298817d026e30ac34a8c4b1e6a00048894047800a06bc0c0858d18ce011c0b8816300ea2f9464a94230b7618040d3407580ea1f8c023858d00fa0efc1ac837903dd01f61ac818f06f2023a03ac01118ce011c0b68171039a01d400281af0b461f2426f8b45000a06bc24995b6808f00140d7801d008e2f9464a86010b76483c2c6818100fa021e33e88e72b1202940db407d97d207b2023c0cd0fc6319c043816102de040ca62801d008e483c3c38181011a02fc0139589014601f437f80d880fb483ca628c670206021c04680270146029400e80bf2b1203343f1816102de073403a80470b1a1e1c0f2807d077e07be62f871700222dbc35e85992acd01f600281af030201f428e863506a6024410190ca80fb149c1a2807d044507960088c8118ea215463e40cd8022319c043816102de040ca62801d241e163400281af03021f240468027014a028c48181ef03ca033461541ef87b219bc4c241e58ca60b3c8654087800a06bc00e8c670206073404387e3008e1bfc1154087808e1e1c0c085a30f92089c04382cf05120a340f28291140d046e08d88110e6d073600281af0a62319c90781cd000a06bc04c81b3a41e53146338103012a0294298858d0f0e06040be84bb036507360b6842d03670fdc23b41ab88ba2f942c68005035e0604a1185bb034f046c9c389a8833b00445a240ed81da02fa047c0111916023c62c4197933648042a6418f802230cc3948c808227004434a89988003000440288e118021ed488e8611098e4efc8308bc121fd036e39b84e70e124f0a06cc01118564ae41118091068a496a066c7e30eb619bc32980c1859e496a047d3af0b32023a04ed5b10192028c4c5409180222cdc57582a9160102260088b1506ce2cda043c221141a08aa00ec02d000a06bc00e852f29e6067200ec01d005a00140d792270702534416394f307a623ac386920f286e1bd43ee401d800a06bc0438531005a) (q (ReplayFast.packedGroup 6 0x97e0a4800904be09ac071812703363854aa64273824e319c0d48be503360c44ac0425f8292097c067426b8292033a12fc0090fae038a12ec373034d096e0a88ef884af172c3094251833e0042127c58308fa1e12121c61d277108de0a58ffa8457055c0a88ff0844f3bf40a58f0c8403199c196879683ff30fc000417b8fda1064021817a83db429c85b84fd2035044e2c289f681ff069400840f597a2550a069c1ed29ed0026089800905ce034c55d80f501fe2b54340800516e606bc5ae80250a5e2dc434a8579248e22045948919282e0ddc09b91a702fa2dec10e873d00b903fe0ff80ff16e107fe10081ff035e034c55d811301ea564c9f1822715da08acaa48b02845703d4089815516e61e040698abb2b262ca43a6800906be140a113c0f501a62aec10094d081ff16040ff81af0b2e044c0048b5d01fe138c3a1847f057a13445a9420183fe06bc07a800902261f4c3ec8b73101e2dc20ffc18701a62aec08980f50012166c012852f16e207fc2db87d316e649848f48b2912320f3c1bb81370d56469c0be820116f507fe08980f501a62aec0128b710a5e002411387d323d22dcc48c9261234e2ca45bd813703fd089e004811301ea034c55d802516e22d742c18b53103a5344576420d8b3e201a07ac0d31576002417380012525034e07a811301a6090c5b940d3841a06bc090800901a62dc4110c369044108360048113034a2ce41068b29033e2b5434092e316e5083600482e70292069459c8113033e2b54a33922d008a034c5b8872306d203f45b983cd0b320f3cab3873d01b10406274811681fb1f4c93540d381a603d60d28b3881a7034c0d7800902261f640aa8b7316ba0404aa38b2881a7044c21c87d90b0a4874300814900120b9c2cd819f15aa16ec39b942305be264419584e7124d00962cd852f1311002658b8113045608dc5b98599162e044c59c800908722dc40128b2901a62b542c391c7157652ec5ae40d396720024069892b1236044c21c822716e1009659c8113001210e45b88b17046e2dcc1e682f701de03d401281ae81eb2c5c59c836f00120b6418b918b06da267c069892b1236044c07a81850302060c4af802715aa06b40cf806d157614bc0be40f5822610e45b8825715da39545ae40d3846e2dcc58b951916f62ca439e82d906de0db472c87e680132ce411b8b73162e044c00480d301ea1f645bd873d0e8e2ca41b7860f026e04ec09c8abb033e2b540c08587245a0654083870d11b6028c15c85f3061a3a2a07acb3901a608dc5b98599162e267ca138b2881a7044c004859b0e2e2c5c495892d115a246c40c87f501a6267c5ae8b2901ea2b540cf8abb0a5e26248e08b7081eb08dc5b987470226166c58b8587238e519c1068abb01de14b408f836509ea2d1c3bc844702bd034e495891b0e2e2c5c11b8b730b32044c3ec8b7123822b540c08587238e519c9168abb06162d74a5d8e5516522bb41e7836d07ca4cea004c717046e2dcc1e68113035e00243ec95d516e224ac48d91c115aa519c0778025804a2d72004c23716e606bc3a28717079a166458b899f16524f8c3b1824f16e22d7427c8351116e485c45d88ad125a13943d98009157605040cf836515aa3854815400989c62c5c4cf8b29046e2dcc2cc8781022625ec5f5958d15aa0f442bd8b0323b2219427780d301aa1a9435180fd01ea1034004424f846e1d8c9f18b2916e606bc3a28b17022654644959051123605048e08beb15a908de58b82371672044c5db8abb04871a040cf8ad4846f044c58b822b87ba06949498beb157508a62c28466844f52545ae42218b2a1d14175420f9aa21ff448442018e7a00fc097925283ff1cf444841ef824257540f6d33506a10736160811103da0b0458282c102aa2c1c268859d176a10e43008717039a0b1c16682c10d1e26240f784d5028a2b0c0cf8aa90a5e18640d741ef8b3a262424185d90b0a2ed43c38181245a346c2b595b10dca108a0f6c2c705822b6c0e682c1054e2bf472a89210fee199c71484d515f107962ec940b045107462e38e9c839b0b341608b028097012c0e68669114107364da8caa836f0ae45da810301da19a4089419b836e038c18a81cd0222046c904954901b61f340cd41cd836e038c18a81cd01da08bc1d6811b127609cc0d441cd836e038c18a811b003a539c06d819b833606a20e2c2d3038906de0db80db03ea15e400e80ed062a0ec43bf811b05a60f1492381a91aae044c30d81c592324824435822f022106de18a811b050e07d20cdc16f033505664f4815d02b23be20d9c11301c6199408141ab9232212434c4089821202241b1811a8113068c06d808906b230140d3c2d9000a042c61f81af282a52f409b835303fa05d20d1c36b021106760e8862e832f0d0c0a2418f87564722024d5ad0cba483a008c011009105be00886bc82c700445c84131802225ca08dc011164d044e0088b6a820700445a840ed80222baa06ec01115a5036e0088ab881b30dd44ef40cd80ba08740be40c1825e046205fc7710831025604a826e814b519c3ee40a18bd2131499f409d81424c4204ad3cb0bf20892048c587238e0002047c4d10fd9021e037843c806b0074002837f006a042c0d782db27ba50e4472407da07e06647e9404787b21b1414b94be8003000426c8005035e000429780470d2a) (ReplayFast.packedGroup 6 0x641f8836d05b2060403482cb0fba056c99d920e80d30064010800106de069c02481a90b3209f413883cf06da0a9c0c080ed045e01a42c68e35136e483c00480a3281a502c0f28e2d020e174424180d103d630ec3af87e680d300841e7800106de0fc402489ab0fb9012601083cf00020dbc00c83f106da0a9c0fa8181280e56043e8822d01c600242bc8721009206bc03480ed2b8a199c72e891f015622bc2ad819080d300844f2800080930064000802106de0b640c0940724d626b4ae9875b0e4e180c14a800901c61a5c09d8139022234a40f083c903ea03b472a82ab035500860fa804901c60084084811b0af227c439086dd035e247c49088af114e01cc03a806901b501d60008019021650b49ee810301560bd44a9814480e70084084804901c6046c4f881af0112000400c806901b6514c8e3942d27ba1544081866b01da379405c870d088a0bb2034c26b004300041bd81f50236008406d811f078a012407180af0e7a01a43a481af0baa1a5c1e9877f04fa0fb4153807301da0ed472a822f123221ac424950280e701a41e99224804301a403987d1023600641e2804901c61dfc000802106fa042ca1681f501da09f49ee81b3076a395411780ab04a901ce034800100e6036c1be8dbc80e701cc39e811b078a0124071811f015e07d2039c06907a6006408d80010f86153c2d191c7035e058c0a080b480d306a403481f50092038c2cc811b284e24ac48d94bb1caa036c01080ec80d306a42cc804901c6046c0848275284d012608d800100321e3c2c681ff009201a48e386c901b604241b081a90b320f1c00c87470fc62f9438b956680d3046c02481a9078e1e3c0ff80190b1a00048e380db02de047c1b28b7b125624b40c9921f1082206443187f501de02ac19a838314021dec0af87170c7601fc3d385ed0696198c088954501d9012600c858d00021ea402491c70f9a09ca024c0010032163413591c701b5000602480190002033a032c7170b2a08ea024c069009226ac0044049862a01a40fa872900ca06a402480db079a0da42cc95670e7a01cc1c480ec80e70f3c1d6837503121664350958b0c160aac497884b070d012600c8065035216643648069079e0c540c0801d282e05d407681cd02b61f741d682710c16483c16883a3009216eca054065803201940d781f500d20c543d489b10e4e1d6c07180730d2e246448f884910b222bc3fa80fb01b60074a0b837700ea03b415381cd03b20f24a4140fb8af20ec439483cf063e0da407d8d51089621a4238932906021c1431e863f037a00ec3a7837503e224141c3924111a5019618a81f50e52006427d800509c614dc06d836901f60484032819b03521f344c890428337165c0e74175a27a01a2098c3690e8a16540dd41278c361c8c48640dd867a329a06ac4d1002103168be916d0ed645fa04bd0d72516092c04b90e0817720b400840af86ca1c841078776805b2fac01640ad83422b5a034c19b0031008600c943929a200740028c3f02164f748e3871906fa06bc05c855328a60f7c01384f702ea02ec03494bd05ba4b8461d401981ba3014093802102360064071825f015a1f340d4816f16f624ac42b80af022207341e891f307da0c541ac82d3051902be602801901c60374093802104be02b43e681a902de2dec49688630b321b2408d83c504e21a841c080af07da0e3c1c880c501da537c18a835f14060bf2062c6a104e21b241d9822f0556182c13f832105f902be0938c050042006412f811b01c6037405687cd03520e040b78b7b125621042cc8787054e0fa416380ed076608bc4d989370c160c5408182d1073e079c6bf90ed2b860312056c6c9023602b4138838129a20fd4ac080ed054e06a40b783b3045e1664350860b04fe0c846e040ad82220734a3a40198042046c0938c0501ba00641db85810efe0e04a6883f501da0a9c0e682cd045e00244608201123206a49ae943f0629006606e80210236301400c87d103520a24a8c4019824e30141c08c050f1e1f741e9800901ba0edc3bf802102360f14093813107da0a9c0e681c5062a33cc07688c10cce08bc48c891f124221ac424885f116a1fd442282d105aa0b5c49484ab015a02bc0de83170e2e4cb40fa8e1b035e006419283230642027c141828510ba035434d869f0bca176a00cc019221507161e983b70efe046c1e291e9038a489c0764021824e30141bb83cf0bde00820c4c1cd07d90086602812706ee0f3c06e82930042002471a80e30efe0444076822f07660f241f887d1035207d49c09497035e246409b91a710d622945bd4021822203b411783b307920f3c1bb82ab00420c540c480e32b0206a42cc860b187a1a84168892b125e22b4425828503b20d3409b8291035d0626155822f07660f243bf85810e36230439182b70352246448f818910d622bc1688b3f052d0086155822f0042038c14c872103e900864cf83c9079e00842cc8c3d0d4238b40fa892d125e066490b884b06a20a1432b81ae8533267c15586c90f1e160446087dd056e247c49f8189115e0a5e0d791d903e90a4e60295db024d0a4633081f4851b0ebc0fa427584ea24aa144c92b123652540fa41f1839a044431d81f084ff0f2c45587b284fb04440e692c884eb246c36e81f484bf038c0ffc25f001207fc9d980da83ff097c06d81ff1809))) (q (ReplayFast.packedGroup 6 0x240e380370c9a4a9c16185ff0bf217ec92082bd22b241c401c80f102e2400a15ec2b30d9a41ca019c1c7006e00c432692a7058617fc2628033106a20ec9208805057a16d416a82b305963e8a16ac1c7006e00c432692a70bf23f24165c039029242fa15ec0370c9a4a9c16185ff0bf20a6683b82b322b900ce0e3864d006e4a9c161821b0bf217ec32582990002131415e9163096e13042d784d1280a00cc0038fc91ce615ac0ed8509063e3432019cfcb0b8e172c0ed82b9063e00cc4298c9d0ec90af631089071f950a660e382838b6a0002113d2e10f6a089a0e3c64d006e4a9c1618209043e17fc2fc85cb0506429c83782b3104e46ec5eb914f22aa13147e381db0f060c7c31092e122a500de1618209043e17fc2fc85cb006e3c4c7908f4905aa0aca01cc64d0a7900de01b8209043e19340e380391e4605c429e825f843e08242da8f26838f00dc10f85ff0c9a209c0e38f1502e20b2c29e41c78586087c2fc864d0bca00ec2ab82b3038e51a41208f5505ce3b540b8853d01bf011426889c28073193410f82c30bfa46ec9a5831f0c461e0c03386a92502097c15a84fb0a721fa477140378586082410f85ff0bf217ec32680df007200dc14c8f4d1e4a3d8422980d7257a209c77491bb0d5213147b340df9dea3bc47778ef900ce00ec22980d7104e3b5c8dd86a9098a3bea01bc2c30412087c2ff85fd0c9a13b416b82bd02920de416d825f1e463c3c0b5803701be3c0216dc37f043e17fc325864d104e220c078839d1e2a121c26f85af0b6a208c954425f8c46019c8dd928126961aa43c182b509f6343412f84c51eae3da40b5832f1e15097e7718eeb02d60cbc12f42d78586082410f85ff0bf2172c7898f211e9203c416ac827237623b41688f4b098a3b840ed8783063e18847a792e11ea10b46366865504f2187435342bd89da00e41618209043e17fc2f282bd082a220c44591bb0fe603c478780670c461e0c3548edb098a3c6215ec64d0c96121c26f82bd043e17fc78a82cb8b6a3c7215ec4870c96193426f82c30412087c2ff85f901e2209c8dd928105960a0c791824900ce1aa43f482bc8597082410f864d0b6a14e427d8f27056b019c171414d8d9a0ad2011c4ed029a008a161c21b043e17f4325864d058612fc12e82cb04d60b441c0853c85a317e42fd82c50fc90b2e32685fd043e086c16184bf04ba16d4135425d84ba436a162c8f309bd0b0e000821b043e17f432682c30b6a09ac1619315043616d47dc819920450b0e2ff821b041e082410f85fd0bf217ec32685e521ca423c8708f2921ae00c495390db057f3ed409e84bd21c50aae325864d090e0aac26f42bd9dc63c8c78a95fb1e8d0aae25e84bf0c9a110c104821b057a16bc15542bd8412086c3268443057a0afa04bc0971eed0afe3268443020d0af625e84bf0082060404882ab056f517429c42ab853e4a2c57e42a983422cea152c5b312e90a0e1418f54853b1c8c4df429b8f96501214cd075254e3c6a14bc52f0a890a563a294f728fe1dca0e7c57d0886138c0e74293a2ca45340388f5485233d948ae92a722810a367aa8289a25e3ab48b242859eaa44bc141d2a7229909fe2de921c84fb0d8c3a38bd884b7096c0ab814b1e11096e12d8fee84eb0ea41d38ac084e70dbc16c9583059a480410287e6836f041c0db8050835b06b49cb87e684e34a9c79b426ba1b243749538f2c81ab0354000426184660f548e8898284bf3e5c7ca92a71db1097679492a721ad095686f90d7269a436a121cfbf1f8e4d347e6423b8d2a017211ac04509a24b520e2c2f3038908c68e7805c845b00140d7422b9a1a4802114c1e104d106c61838118827b06c430e81630caa20d441e813d27bd083e107905a844f0dd43f1420f800216d482e420189b200020ffc3dd159a024407f4139a9ee1cfc49580ef1236519c099949681f303e409c41f5a04e440c27e911083e341040a88f5a838b07148a841eba8d62b020f3c58703d504a62c3812903cd07ae00281e7a99e06ba09cc2c5292d04ce1db83b51581006e00d8b31016f1344000401b8aee000400d81af09c607943978b1d1c3622dc45684d5088613ba00dc13900021f2c2c2859f24d62c740f38ac90266258c64a80b7155e18041ec811f094a006c38487bd101608c432982cf0a12146c80f401b8f9625442c2859f00362e8c1c541e780021f2c2c294cf033e2aba0f2c7170e4204e459d41e3888606a40678898839f225436e41c5882645ea0ddd355001106de2219136836706cc0d0950e8367041c3908ad6835708d48934145889a05120d4c44f0289069e224814481db03b48a541918456089a0c4c663036d05d61198a048223188c08840d388d2495a023c3c101a50036006804682df15a4130416380be090a094c271025104ce5f5813282bf57241e1415b8f1a000209cc2290001046e03487a68223019c38181e2821717f420d4109962e0c6c5f04107959e06845994103963a068456340fb95b2068459e40eda07a13f48b540e384660f441d140dbabfa09ba067c57709fd02ee26885e681730dac4f140b5830202be0d280a9833e2b22044c17f1066004203ac0e501d201ce0bb80ba80d3161400040498ac213a4054802680430b940d7401992ca259a000c0210002006402480ce8033097400c4049809200841e7800106de) (q (ReplayFast.packedGroup 6 0x1aa49a5808b056a0c7c9a19176817342d482b90b305e6092436683e1021100de3da84c50d8a194c1208037017257ec85a876d216d02e67ea876d1fa500de83f876d210100b6105821d2216417c87e90cb212e0acc41388ed05a2443425e84c52206035c7dd4019800213442d9864d008200a42fe85c700323cbc7188037028605f441080108033000426885b3014a1f4c3268041005217f42fc85c7005a001c14284bd028605f4008801901721c9c07a4143a48a56e2016c00109a202943e985fb0bf20a6c014864b028600240a7802d038b014433282a915ad053e008801901720b640ea41438536134415c40a5857a050c2fd859d0bf20294003864d005217fc2fe85cb0b6a13440e39467245a01140fd849f0192456c15280a30452053cab081c4829f001c020821d07d20a141d1928f029e15140804229828617e42ff80290b6a0294003864d008217ec16181c4838f16d40a180a5005217e42fd81c7079e07120e3c4d1028617ec21c80a5005217fc2fc864b0c7607ec1f682a7039a002436d88f711f2469c48d899d026636843588acc838b264c09141438bf217ec32587e30d1a1f7a052c5f90bf6192c32680a50b6a0ac2052c5f90bf60af434680a482271ca408340a5857a134408980290bfe17e42fd864b0fbe071418e8089014a050c10e82ab038e032c063932b04510aae04983690021071632587df057a071402282ab0fbe134416242ab89a2071e4ca8188838b192c3ef82bd09a21674089864d005217fc2fc85fb0b8e172c1628dab038e050c15580e501c20a9425a84c3035e1d7c0e2879c8557046408b801d05550b161638188858731ac2f942bd8bf217ec325864d0561044e2fc85fb0c96193408982b1858a1f72089c0290bfe17e432581130fbe07ec26882ab8c96062212fc4b91b8d044e26880290bfe17f422e8113019643f482f8f7b044f123c1268ae482871f7c0a181fb858e52720efc64b0011071e08d95b3234a1f7a0d3c6cd22f10576883909920ca035c7de40398072331a0a2c15d01e104962fc85fb22b2330c9538f6081e300bc09240b381664404836912b005e07ea059c06300624a9c02c910720ee077c177405f80be3db2041c031254e3f2c883907705de20a42134063a15a4a9c793405fa28e4a9c8b040579e6e3dac7b68f451e3a058c01cc03b0ded00de79790fd254e440a019d2a722a900a601c803700520b0c10485f9097a00cc13d8277217500ce01484bf0412086c25e829f0066193402b844315f9015e00084d115f500e601982c300ae0acc4158851049200e40008037005212fc104821b097a134414f91e315f60ac41ee82aa80af00e416180290bfe192c25e829920f900e616180370052193498a805700aa018c02f8149007205240a880410b6a16bc6d982b680c700cc02b803100520b0c10485ff000216d482c80f1097a422202bc029262a00dc10f85ff00ae066477f40578c7600a4210864d028a22744889315058600cc10f83590566209c8dd80010b6a097c78680630ef500de0198037006200a425f82c3041217e402b8fb11f9e4c547cc8151016612f47ee4057806600dc0188029097e0b0c10485ff01063e7c7d782b3262a20bc7c9880500ae4e62041c033006e00c43268029097e0b0c2ff85c7097a020cadc85131f4a01dc7e8408380b203c47d380831f3503c602c86cd01660694abf408382a2017a01bc033005212fc1618209043e17fc2fc8edd1db63b94159882711da12f41688ee6806700dc01484bf058608242ff85fd0bf200cc7d08fc11f56092421284bd1f8500ce01b8029058608242ff85fd0bf2192c326803320d6427c01784210c76069c897889b262a23ec00490331b261b4a019c03700aa00cc01482c3041217fc2fe864d0b8e020c017805f08a605240a88827237603c49cb95b90a2644d484e86210f0503c680b902f0f0611bc31085112069020e83493150332404a02fc02f118e114a01bc029097e0b0c104821f0bfe17f42fc8f111e3e3cf476f824900be0d5c25e8f3e8067087c2fe8f45006600a416182090bfe17f4852906d049210944a540338bfa17e48a040298586087c2ff85fd0bf2192c2e58033006e00a483391291e7200bc02c8453105e201404180290bfa00cc326805b2866449a014c05b0bfa00cc10f81c7005216d479d4029858617e42fe821f0066071c79e85ff1e2209242fd805b0b96192c01b85e500121b3479f82271e863cec10f8f410c46131476f8783106a20ec920889301e249fc0e188ff1de600a41738f0302e24bd20e3c05b006617f42fc81c7050644ba0e3c05b0b96192c2fc85fd0bfe0b0c0198037000216d4834802f0492109422988272376373c0fc405b8066087c2fe8f45225617e42fe8033228200cc2ff85fd20da172c32585f90bfa17fc1618033006e00bc229882723762f5c6e78fc5098a451201bc209043e427c78f9053005e114c413882f2502201485282092136087c78f909d00b616d400486cd2142089c26290a31f56187c85f842b029213ec2374033858608242ff85f90c96193401b92a70062071c019905521520acc4178805053242ac85685b5007213140a490bf1f590a6636680088067071c3268037254e0b0c2ff85f900660af42da915f17ae20d49208298857b00dc02c81c700620af440080390107052404142bd8c96) (ReplayFast.packedGroup 6 0x19e2218e4880c700649f340618fa636f202fc1890d22027a01dc03b284a0b641b7952b13cd00ee00084d5007600044cf87d906da0b3413989e50d220ae402a81ad04060a3428985110c1d015602f8000807700044cf87d906da0b3416c836f006e09cc01d8055058e017e34882b90079015692195c6807b16d4014403b97a206b201bc4d5000100be0008beb002200ec01784d9001200dca33922d0b0e07bc0d784d526aa010401e805500af0dec67981c92b660d1c0fd40558002161c26a8d1b0d22456c15c922f1fb2006490086510c4a173201ec18106da0f3c16c85f32676028c692403b800213540008beb00221364004802f006e2d7c01d8b2306da0a9c5a686650b0e06049aa80410daa17cc0ba8afc807716641b28747284e135401cc92d26aa55b201bc4d90bce1f6470a81b4805f0004a33868116c22d5c5f58011245a00bc4cf84d5165a043c2218365023e0dec81294c9134d00be2bb800109b20024a3380ef0fb200f439086650f22247c45784f509aa110a014d12f22ca4d348a640198bf217fc0148019005e09642fc8037007600e432580190bf617fc014802f000213442e485c707ea578410e81cd05821b1c02a801102b2045406f922c80ab000409480cb00aa1a747c540558196015458b93390d423e1a02ad11b05e6421a01bc64b003200a401b802e80770064014802f07ea192c017800109a20b1401c864b003217ec014802f0bf219342e485c707ea087410281cd0582049485e86c7097e46241408fde80730064017941f0c9600a42fe85f90c9a00dc50b8290806f000426882c507e900be01c864d008200642ff85fd0bf217ec01791412322421c01d82ef104e20bc8dd8805006e3f8c25f84c5052245748c6821d041643bca2590c0806f00dc87780550522457410590c10c461e0a02ac007097a12d48c681632182082c5e88f65217e04248ba4037843a081414890c1097a058c8c6402f8072006401485ff0bfa17e42fd864b0c9a171c02b802f00aa019c01b80b921ba09ac4138061041646ec94090950116018c87d403780ce034402a864b003200e400084d10bf217eca0285c70c9a17f42ff802900ae00bc01b805f01063c7417983e11616117c15c403780ce015432580190072000426885f90bf650142e3864d0bfa17fc0148057005e082c0528277006e41dc66383e1106e57d40fb40378566035c41391612376076c193903b11c600da052d40520b2432417983e105720c6c58540678c960024326801900ae171c32585fb0bf217f42ff8029007200bc00084d100aa02943668067106a49041598fa9098a4222052c5ff0bfa083c7dc826b07ce26541138f7880cf015432580190072000426885c70c9a17ec2fc85fd0bfe00a402b802f0d9a019c26280f521120f9c4ca82271f19019e00c85ff0c9a3f2c7d492a705663bb4413820b25023ecc033808b00c63faa02ac64b003200042fd85f90bfa00a402b9147280a134415c831b255100be25f84bd014a082c5e880551e8a43648368fc5228a00bc13d814c80ab12d425e8041001202cc366919721123dac7f28ec700aa45e407881098a1a068a059c20f01723cb401d882f100a43a491e804f2045029614f81c10166029482c90952192431417982490d9a2f2418d8b16814b042409e861d02c602940ee939706523faa09ed0f5232e3f943b681db23320c9c9cb904c821320d441b924111e202e415982d1211102e610795e721f102ce85290d91f8a451416888f502c5015e01c8019005217fc2fe85fb0c96193410e820500ae3d148a390a520da00bc177882723764a04965914900c644ac25f84bd272e02948a240638b8e172c9a593450569015e2fd85ff0bfa015c031805f01663c747a8803b05de019c05c40f5a2be4a9c7b540b9904e46ec940808b26960ad47b7831f09f6343202bc00109a217ec2ff85fd0b8e12fc25e8057006202e48bc91972112431491e8059129203c205cc4bf0bf217ec00094050bfe171c05c805501ea416486482b901e205240a740b99fae3ea491e80b881eb058c41d8805084d015e77680571e4d02e605c80a521923ecc02a8144817320d441d9241100a0bbc2138fe8814b18740b1945f1f3900e6326864b003200a42ff85fd0bf217ec2f2912320ca440488d803b0072435410e82051e6e42649539107097e12f47de813d223d00e683282b3104e23b401c820b1e6e4a9c88384bd0532447a01cd09905a2447c25e84c502b9006600085b5003100de18e92a8805b071400440198bf617e42fe85ff00520064016820b043a179401b820f21c2439486b908f00760bbc41391bb250200e486d84bf057d00e62e385cb00ce4d2c15a808b063e13ec3b290e6806f193432585fb0bf217f42ff8029014a000400c802d0416087426885b30fa601042f281c701ea00dc8999069225e4274179824907c2188c0e18109104e1b348dd878303f100de32585fb0bf217fc01480a500021f4c00c821d0c9a17f401680410b66134410581c701ea00dc05c916f216241ec8b88279007103d607a914c838f169425f84bd096a118403782a32a2e194c28e949b0f8d03d6837915107c2092417981090d9a453c3da876d22a502e632585fb0bf217f42ff8029014a000400c802d041608743e98037017203d483e86cd03bd03d603385c70b960acc41391bb2502)))) (q (q (ReplayFast.packedGroup 6 0x5762db800082b716cc00041598b5e00020a7c5ad000105362c38000828b160c000413d82ae3d5209dc3e5000104c6000855d0742159c2b18555026104e6010805e826715c42b541318b6e1354152412fa8ce0002094c0010b0e06044fd4125897a2222087c00109aa06ac090934d2071042692292f881cf11dc0734101a45a000207ecf3b02a240ba07cc0190ca102ee05d800081ef0aec75040f589d2130a078c0f1282e04dc1bc8001052e024c078913d008216cc29784d909a2564c1c480d102f6080c1a980f700a903c6000813709b203440008091026e14bc268837902f6041c07a80f1225903de25a851d17e657ba07ac00126aa136400440f188860072068c379003201da059d13322a24d348b4407780ca13cc32840658032480202cc065002201dc059806500ee01640608b2d16c20d9417880571635030644380008167061c02b80f280ef002400e880d12461fe43328059076e15fc0c3800101b2032c34880b11f1606343e989f480cb094402dc809000101660188201001100c61db801d0afe1994018823e809f0da414e40318d421a5c00e83b70d6224648d3881f0cca1b245bd80310e8a06ba018c19f00222dec39e8001030e007426a852f008200c44d2804f023a1e4c068849b01b2032c34880b1000e3e2c2d987ea809f00040cf80110a5e061c00e8527097e126c06c80cb0d2202c47b981991ee100c61e78377026e04bc355817d007e494a00ec01d161e00c4598802f159a00040278b57176e0942027c599003a2c3c0188b31005e2b340278b5500b22c84a13892b123652545a64059803a2c3c018803b1661013e00e8b0f00622cc400087d9009e267c590404f803a2c3c0188b3100022d340178acd0e8e2dec49692171c3606bc012825080630f7400e8b0f000201440d28beb00210076000801d166206840ff401d80020074008819f159a1a045ab803125c62c82018d56100020074008819f159a06042c3922d28ce0114018859b05ce04041e7804f07120b3400480010d022d5c5aa83b10b3248b40558ae503124b140e6404f8f0e2ed4942856b04c6127a018c001003a00440cf8acd0d022d5c1e68369035e04841108b5500ca10e200ecb4d05ce00040188b212b260ddc5aa86952ab20ec4a4b8919234e013c5668681003a08b45ab81890d2214bc35d8b7a809f00040188b212b262d541d88377292e247c4578919234e0f3c17381870cc206bc07e852f026e1aac5ab817d16f600fc39e80c080630004169835f00622d542bc924716ae1a049388acc806300043ec802503ce06bc21d8acc80473d4402784dd004603c4895402382923ab4018802322ae441c00c92010ca2458c31590ad00b24d84965402382e240140b5903b1d5a455c10a907700b60dfc011865128464582027cf51009e441c078912b1d5a455c03b821b01ea4372027cf51009e4014000835901e244ac75680b322ae437400c821100ee081483b9201215a04b450a9162809f00041ac8f5102ca1fb481d912b1d5a00c40599157009e437400c80770ffe081490091bb215a4b2c8b140b3854e0fd405940f58012006410f8209042a3d4485690770ca218948af86cd17ae457441a871f24820e6a03bc0f12256137437886fd0dce457486e915f01ea087c7a88209042a42b403b907681eb4d04059c0b31662110c59940f181e2455c268925681e34b1c436947320ee3e048ae824d01b209bc9aa82c90011037ea0c8019044503660668ae101ea0002066c00101e206bc06f80cd15de1f645da802501b248b4a3394c502b60fcc653881681b3000407881af019a2bbc01289fc819b03c40d78ae7000203e456f80fd15e20f342cc87210af2042448c91a70f5e1cf40668ac101b2183c0cf8137154d0366560800115ce03e456f80fd15e20f342cc85790e42042448c91a70f5e1cf406f819f154e14bc09b8377025e03da066c0f1035e000457380f915be03f457883cd0b3215e439081091232469c3d7873d0f1e48b4a338045021e1a5409280d90a5e505c1bb80cc81b3037c06c4125826e4bd2087c02f13de0652084c0df238222045608add005e0b641b781950276542207cc10915e21664a8c91f901f104262bc80010d022b040cf8aa7176e138456e40f9800252eca5c9495154e2b745f58ac081bf2b9c1e78adf07a62bc43a38599077203e456e80df04a503e600080f909ba5564017837d13f903e61e98af10b320f3c56f83d115b60024ac5892b123603e457785790e4252eca4b8791154e04cca1682b881f30f4c57883d115b6562c49687f5079e2b7c0008439004a1c5c5008aa681e300040848ae101e22b7457384e301f22bc4092899f021e2b7c1e88adb1c36485c1bd892d2ab2361c004412581f22bc400087d915de0f3409c410f81e22b744cf958d15be0e5c55340f981e22b74000868102aa2edc5608aef154e04cc07c410980020f7407ac1a1158202440d28aa681e303c45538005158203d457791e9123e22bc3308ae681eb03c455380012b26055456f81d715e103c61b480df000203c4577815503362bc2078c36901be00040788af10d0214a417f8ac081e30ec41b481312ad607aa06fc0010e2e1c8c21c8aee81af21d456340c396aa2b5c0588aee81734454880934d220d02ce1f09106814b441c138910081171f64048401d97d60072041cddb0185) (q (ReplayFast.packedGroup 6 0x26c0c08041029a053c25a856b11aa024400880a300ea04fc0f8809b012200440a681811006010407e80a71d5a0422053cf530ed63d62051cddb0201003e0ad814f0cc601040d884b9001e15aa04dc8030dea0122043cf5b22d601c48a94063810e018c25c80f90c521c7c141814f0cc6003c1068003036202948ce809a810f018c25c80f90c52261c0a78181083e003c106406381f2261c3cd816b050606d4314862b0e3e018c2fc9201029e133407b937510da06bc04380110106382494581a515ed026e10e812c810f0a0c07c871f006a053c0078987036a17e49008521035e020e098801d020e110c89a400f8506020c2fc920100c61c7c07c85d30c56261c2ac81b502d6003c2758223014e076c043818b0251021e10e821703be099a007c00f01d201d407295e9043e05e2041c28301061a440b580e7009202449e7920e81070a0c07388ef02b6053c041898702d6026c2e980e70ac21334316808709d6149c47181930145021e0078017010d020e14180e711de1594020808302ca05ac1c4918100ae1d8407580e3260a1564a1884eb1ba612cc02e40838506039c041809b83be0404024408381360a0c0d780e702b6012404880110106005c0359571021e03b204dc561029e133414180e702b6139c274880b0fbe1ed4024852700d62562006c0f902b60a0c0ab800d10da01b600480e70482026c0368087007e024c5fc80ae8137090c12a935520f2452c89695fb215d021e04d8035009100360ab80f9001a021c5e88224801b053c0ad80410cc6000c0a184b5041a10840ab80f9050630ec27385171006202c3ef84a70f4a1f1c4c08391044a072c006840482af0994080924301f20a0c024413fa48a04fa084c01102a2055c81e9007231e039c03c8108839b2b0c0d08af68363000c15d959a833b05c490040af815e0a3a0c1d2a71ead05b69ed846d009a05fa098c74501f5029602581310dfa18ac31280b7014a05b40c181750116062e00e80fb00121d143a381070886427489391310d4204420c1c21d016e1bf44c3816d00960a140b9c0910059029610d85c7016e061c0ae8069043a105c09891cf014a1db48be404b82e61bf410e82c7009600940e88285016e0ae2025c2c7043a05cc31381d702621bf40c380b703ba261c0d782850e8a012a0b9c5c704360874933817e82db2f6c085812c8263189c10e812982523d6a096c21b011104a68a992a7226a171c05b8416824b42dc85a876d212d02ce4c695ba8147041c00493550166401c276912c811b0034042c0990126016e05b8418804f068c1ef851b030a4f42006c12d013206540068203049a12f4013805b039a12fc0dd90af22ce0a047e64027816e086404280ef032a02440988099011a024c03f802702b606da024c107001200749aa84432259009e25f84b50402068c0ae896b004e0614118820d059e01240838009003a02ac9aa81e2812f02640ca81a303ba016c1638691057200a2042c099012606540d1817907be1464094804104510036096809901e202340ca824d001a0214048809711aa147c0bc80b7040212d41bf8207024a05cc0d1816d0ca6214c0514173a58206d434a4097816e068c0ca800d010a024404c808d097a03c4049812906fe081c109817301d615942748201097e049412481b507b618e4065865302da062c04b416d92fa041a094c19501220264049817907be061428c81a3096a028e10681b6810b02640ca838107ea36ac0bc815b03e5003604284e70a2e00340d1819503ba05b404c80f1086a028c39892091969028e0ca816d00b9003604981a3010a158c2b08551032a02443d1815d0a2e13a42b281950122024c046802702c205b404c84bd01e202dc1008435097e00343ef8129024a08e415081fd0e6a028a094ce4507b60c4c0ce823d036100360138195001a3aa44c0824e810b05840b68099011a03c404981a3032a149404280b7096a04a41288027020a060c4b5820d00d20fd4124c01d020e110c1244251813203c40b08195034614940428129096a02dc0b68185041a0fd40db424f87223a4c01a8d590231015605b8054849b04b40ca8099049a016c0049355229509360968099032a0244083912722964d54221801d02c60022096c201003202640ca86510c52449c04c80190ca218a40328625032a088c0b0820b043e085c10e90db214e440c8379001229e454c09691bd0821092634a92a9226508fe314820101f108d6abc832706524102118c2bb0ae9028e10181fd1302028c75d4229828a06142404227834603e403289a2844703e4032854c80a3041c221805084431bbc4c3809901f1084628f805c8147032c051826881eb18cc118400181ea0002011c0230001083e14b80008117022c000406180c20002106c2a5000100f601e800083cf079c0004209846a0002102c20d00010246048800081b7036c00041ff849e0002012c025000107eea678000811f023c00041f992e200020fbc681000107ae3dd800083bf0f9c00041dd931200020edc9470001075e294800083ab10e400041c98a1a00020e3d5930001070e5da80008383532c00041b5998200020aac155000106b62a180008347166c000419b8b5600020cac52f000106362968000830f1674000417b8a6600020bac7cb000105c63ed800082d71f6400041658fa600020b1c4dd0001) (ReplayFast.packedGroup 6 0x1ec02881a9112e469c89d80d10052057c07d800b0b2a1eba014c06500663422013c1c1002602640148355004d00a60a2809926f6153c0098001035e079c01484bd0f7e020a014c099028a4dec0098001035e079c0144027828a02649bd8013000206bc0f38027005301440d54027828a02649bd801303ce00a41bc80268053000400981af013205142b681e700fe08040bc80ef020e002402884e309e222c444e93550351009e000820104560122009c195011a07ec210893c80030e04030800100260a0c89e4001804e000410080210ec600a405b804a805300a4009404b8d220ae404f402985065342013c3812412004c0bd800104020754013872d0f0e01a40b583f10726012c0ea81c30c020fd41638028809750c40c3825e805301a43c38187016e1a3c13f865b0846029c2b5402782d60e040ea81c30c020fd410085bb058e02dc3474013870201840c381dd016e009c000820100261d8c01082c700bd009e00081af0402004c11681c7004e02dc163801d019a1a4406581891f0a030c207869c804f059489e4013a82e00a41008013001200041c083f5035e05940b5822d0ec6008405b801d004e439c025917708a250dc04f932b0cca1f3c2178b2a80971b3c366916b0442027a014c3d123e9009e0b2876301d500969aa916a80270094a0b802703ae00a401b801300022f4404381ae804f02dc01380011a1a00dc20b4029802600940f44027804a004c00080e7005205940a7815b016e00dc25a809b004e25d40be807500f2505c0a34029806e00941fa801301ce507c013c20100260ddc0dd80010a7600848b54025806e061c0ee8001002600945e8802702ba0fac0bf817d01c24e5c03c95b9028e174c2e387e70e660172013c001030e077400984bd02b606b4013817d01ea56e2013c013030e0774000837d0a761a540624025800202dc00980e7004a056c2808417011e05fc1bb8d0d0189009605b801301ce061c000820502ba0fac0bf841b26d2095c02e4013804a004c1008037014a03e2009c025070202dc01b820100660224009402588b208fa009c00f001100060008201006e0e040ca82270aca15441118065006604ec05b87eb004a077c0094025832a00041008037044e0e040b6855103f602dc03182230a3203e40258025239e0194a1b818902450006076808d084202dc0ca8001029a04bc0f380351a36058401b80f10166235a000c0ed000202640784001806e00040768381004a025c1fa8085011a108410080b7032a000c014818900ae08ea000c0ed0702009404b83f502ca02140468421040202dc0ca81a3004e05e405981b9000200fc4c3811923e60e4401b88d703a60152013c0ed0702025c1fa815b0276024c013409781da023421080b7010a025a076c38101fa03b40a280f703f503b60ca817f02fa04d407e8105030a04ec01b958f01da008a07ec19502fa05fc01280b70d2a00dc3f6821101cd03de05b819502fe05f409a8105030a04ec01b80edab1e039c0ad924481d705ac0b881d7027103a6274853881cb4d347e240e38afa15dc5af40878ec60b9404340d3801606ba00fc831003d01f63b3807c8137337c7428ead1c990136141806c8057067c56c4007800e026c01582930506460c038915c803f05640cd87ed009a12a424e948b12ea172c00f80e5032a13aa015c02b000e0a141418290805717f406980e3016e499c015801081c7495c06980070a16058c07c80a5061205fc10a80db849609bc06c40d3816e034a04dc00701360a1407182930a163b5410d82151e56036c78b824701b1038e003809b05260a1405b80898216022204dc2831ec9007e026921f2b5d001e00f823f080e0a3404d800700fa3c2425f81991dc9026e003807d1d5a12fc7ec401f816e007c04d8e9f1cae17f419f409b803e001c25a809b129a072492b91648137080400f80172271007e00f809b1e7902be05b850080e702dc9cb87ed00e5026e7aa80e30a26026c3f6825b0145026e071850719d2001c0ff401f813602bc00f80e3816e2532064c187096a25d200fc01f0a2602dc3f6825a815f026c00f80b70fda00ae09e9008803f02bca39907b258e3e1425f80b7011e3f3c28090090056007c8b840af816e028a053c82509d5028e00881951299026e31d82890506450203ec15903364c5c25a92ad12e901ee235937a80db45248b192a71edd005e31480f8801f09740078003050a1b3400b406ba1d2069c8ba40338c4a03e2011cf5d22da3ab489b4017a29e060c8984015804600549a680711e8900567af92a72275003e89b80331eb90036af18b7a80070a0c001400b845a04c2001c00d001605c40b58691097e000c46d8057255201f2001c00d001605c40b589870d22198c020815b02860b1c001400d801605c40b5898702ca4604348880301f20e243b0800d0a4e06bc07681ab269a00848a9400d801605c4401816b130e03e40b291810d220e243b08663058e000c0ad814f01ce0104035800f08460a2c345930509961fac0b381408017200c37a80630dea200c04d80910016039c00a8691130e1f7c08081df04c6376c253800d00d6332c00493550a4e03b40d7401581360534401800b01ce1bd4048920f279e098c13281df00d9002e04d80910146005400b800b00f201bc03d8073029a487c08b80c904c6345a051c6f511b6))) (q (ReplayFast.packedGroup 6 0x6345b09355088600aca11819f01f22b6402a9030805700e405b801b00020044017802a8047080401c8009016e00743328b610e42008c72840398036059401c871d040202dc00d80010022075c01c873d03ee05540b28009019a0ae434880cb0086049c7c5803b2671010e10080b701961a4415c80c31f1500e6100801b03ae1cf40fb815507a6059405b8001002200740048039019a0ae434880cb03d6010c56b8b051656030c1d98937045e348441f935d27ea2c62021c0b701960074a9c8f8b123e035c05887f506ca54ec56740398182006e0058b3d0072002c00d8b328073080405b801d00162cec2be80090cca2ccc0f280258f22008e48f8921115e229c01b8201016e00742be80090cca019a007c201043e02dc004833904360854007841d01b5002e03982010072008c0d083dd01220024021800b01b23aec13a8599055e01bc56383790a820174107805b035e04143388ac4801700e40508201030e004c1ee800b012206840218039007e008c00480b7003a040c9e9836316f624ac48d89d715ae01a40ae802513c22b12012c201001202dc00e8b7b1256246c4eb8ad70f020e9416982bb004a0132021c3dd0122002c07d40398342080400583dd0122002456c8ac3055a1a8401b93550d25002e0d0800a804b00dc001400b8402002405b801d07ba024400981b5015a275c492887f123e216448c885f0afa25b401183bf00722b142f183670e4606fc08680d9054e07341ec86c10142040c16986af2a0e553c0d780ef037a002c08e88c306621cf40ec8ea90086009404a403984020f7404883bf001202dc00e8013036a02b44eb891f115e15f44b68107036600e4081893f035e073c8ec80ef00c500e61008009016e00744eb892510fe008c1ee809106c61ec42ee8ac313c20362011c20107ba02440098009016e007406583bf034200e40da896d015a07144eb857d124a21fc0238ac50046040c1b187b1031e2b0c153803704661cec253800303a5011e1008009016e00741ee8091002600e40da80ad13ae249443f891910be15f41df932b019606fc08682a7039a4e8425380a10e7a082403593ed020500e610081a107ba024400480fb006e011c5628367009203c40d795d5026200e2024c20107ba02440d08047158a0d9c004803726aa03ec2cc81030226339a023c20100260f7401b81a1016e0244065802304da01449e9804900ca44d2011c0b707ba0244065932b018e0b641b981072452008c96981e1023a04dca0381af008e03ea039c0b701fd01c600080f300024aa434a8115201500861b2812a803f008400f406f878e09f2035c01307f1015602a899080c7004c3924035806a02f2030c0190339017e009807c80bb004c8db400b801605da02dc01302fd008e009802280af000404840558116079a026c0690fdd010e10080de807f0f341df8b3c807b04bc7f0810080530dd41c48691222d008e005817c803f007c02a8121035d007e00081410ec641041418028802b010c00a8023003e00a40a4804d043200fc100803d097a052c8068ff520221b3c004403d829600f4802403f807e57a42028057033203947ed405783323f2a026c149002a008c00f8029009a00fc2028153017101360268028802b007c01480150086087c026c153046d010e00f800b01a9005600f801501aa007c00a821f007e57a4014815303323ef2011c01f0086016a00fc0230026007c011801301aa015c100802900be017400b80650c5601b40a88f51009a3c9a02fc02302b2004c02080290c76054402f819680af008c0ac82010026010401480f900ae065c06a815100bf33dc15b405d82a23d7a02bc0230026007e00f819101a9013619784fd00a5008e026802322da015c7ae807100e6455202bc0af0189013602b820100ba06bc026806522fd0176100822280af08fc8aa405580020352014c0b7006e00a4823904300aa40ec9a6807100ad01560ac80131b6636dc064805528ba03a403794ee80af40dc9bd8f0c8053015c2398201043e005c07c80330052019410e902d07ea40ec2e3862b209a414481183e100ee407413c84910652044202bc2011e1a00dc8218013002e004481d8191254e042c81b40559e1a00dc7569043206e015405b8191014501560098457003e3ab481b404d89fa410a022c04501ba098468f404b958e0164595403d9ffe4d34806402d8e4622049b9853e804f004c29c402582ce002a00ac1610015004e0bd80150402004c1418028802705ec00a8201002e02dc92b806500260134000819501a50056009817b0029004e0b48012802b06540008201012206ec14180b700a244ec4a68283016e05640008091040200544018245005a001a005c0990015003600080fb040200b4564800d1675002e0138421011a0d5400980b7001601bc947822d035e000c0008201001206ec0129165026205d40b940278402009c03280270026087c10580010a4e06bc0fa8353043a0cec0f683e1046a2c72013c00b002602dc001800104024dec01e802701160122013c001040205ca009c283001700dc05b800b002601ec0f38001040206ec028913a802702fc0f38001036d002e009802704021cec0f3806501f200cc10e821704160a7c04e89570e3e00040d782010012002c035804b02b209fa013c0270026026400081af03ce01fc10081bb016e) (q (ReplayFast.packedGroup 4 0x1d1c01d804a8007061c1008009000605742a8822726aa45b2001c2010036001405b800100220074004800316be038c9aa8031009e001e567802f1621000e10080b7000613ec002801b003a0024221800703124d54005912d00c203e400b87070066006489a85d30ba218ac8938747001e014c092400b800a02dc0fc925704da01c2003c0b7003a110c003937b225d0016100800b1666003405b801d0012001459d86650e420092002c201001602dc00280110036002401b935500422c74100800b016e0074599803708861e1c00280110036002405a80a918ce483c07780ab019e24acac5804515ed003600580b7003a15dc59940058402006c00580b7003a002400680051592007c0098b3b24f62032009c201030e007c05b800d0026006c004806902ba00dc0019355052a1c5c08d401f80361ea401f400d835e061c100800b00360034034803701e22c743a38b7b125a1fd40049355016e004c0ae800302361c5c3b9400d8036002c05b8057006e03c458e87a90e8e003200dc0390036007c0b58b75000202dc011802f0076016456c4023840200e400d801f02d62dd405b801d001219945b087210002004458d869506d20a1c0148b2c803f006caa38187040200e400d802316ea02dc0008011165a047c00f800903aa070c00e81dd0102) (ReplayFast.packedGroup 3 0x1b8187016e0014000801100361ea4001816b038607740408007002a017c004851500164c4c23a806d033e4f4a005c005000605acaa34009830e0014001802703b9001e1008187016e001400181dd03aa05ac0348041000206040978101005e531405d82b7201e508c0998027006a05bc29540038402000c0d780b7000a0004008801b003a0024071800b16be00c401680068017000c0d780b7000a000400881ef0035000e00182830006001400080b7002a144c28a800b025e00bc070803c8017080400493550036001405b80010022002c92b954700960d943a39125043e01b2005c01b000a000405b918700e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42892 : (runProg 6 (evenMask 217) (s42892,get4 s42892 0) p42892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h44 h60 h64 h72 h79 h80 h84 h94 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s42892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7258 u44 44),(R u1 Z3 1)⟩,⟨(R u84 Z1020 84),Z4402,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z150,Z3620,(R Z7550 u44 44),Z150⟩,⟨Z1167,(R Z4670 u106 106),Z1167,Z1167⟩,⟨(R u109 Z1906 109),(R Z5733 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,(R Z6598 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z483,Z3831,(R Z7696 u64 64),Z483⟩,⟨Z1333,(R (R Z4821 u8 8) u72 72),Z1333,Z1333⟩,⟨(R Z2211 u44 44),Z6046,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2888,Z6766,Z2888,Z2888⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4036 u8 8) u72 72),Z7835,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1456 84),Z4920,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2339 45),Z6212,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7008 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z7340,(R u65 Z30 65)⟩,⟨(R u84 Z1036 84),Z4462,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,Z5577,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6486,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3671,Z7593,(R u65 Z221 65)⟩,⟨Z1198,Z4731,Z1198,Z1198⟩,⟨Z1957,Z5784,Z1957,Z1957⟩,⟨Z2796,Z6658,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z519 15),Z3877,Z7730,(R u15 Z519 15)⟩,⟨Z1362,(R (R Z4840 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2236,Z6083,Z2236,Z2236⟩,⟨(R u60 Z2958 60),Z6809,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4096 u106 106),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1498 93),Z5027,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6266 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3206 u94 94),Z7085,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R Z7381 u44 44),(R u65 Z64 65)⟩,⟨Z1095,Z4518,Z1095,Z1095⟩,⟨Z1821,Z5615,Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z6524,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z292,Z3737,(R Z7626 u64 64),Z292⟩,⟨(R u84 Z1232 84),(R (R Z4753 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5962,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2831,Z6690,Z2831,Z2831⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z3979 u8 8) u72 72),(R Z7762 u64 64),(R Z561 u79 79)⟩,⟨Z1396,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z6122,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3003 60),Z6845,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4155,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1557 29),Z5418,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z6362,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3259,Z7132,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7519,(R u1 Z101 1)⟩,⟨Z1134,Z4587,Z1134,Z1134⟩,⟨Z1854,Z5666,Z1854,Z1854⟩,⟨Z2731,Z6562,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R Z7668 u44 44),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R (R Z4802 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z6004 u44 44),Z2083,Z2083⟩,⟨(R u104 Z2869 104),Z6739,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z593,(R (R Z4012 u8 8) u72 72),(R Z7795 u64 64),Z593⟩,⟨Z1419,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R Z6168 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3047 u124 124),Z6875,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4334,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1623 16),Z5460,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2519 113),Z6404,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3313 u124 124),Z7165,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z7273 u44 44),(R u1 Z18 1)⟩,⟨(R u84 Z1024 84),Z4414,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6454,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3639,(R Z7563 u64 64),(R (R Z166 u8 8) u20 20)⟩,⟨Z1175,Z4688,Z1175,Z1175⟩,⟨Z1930,Z5745,Z1930,Z1930⟩,⟨Z2780,(R Z6634 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z496,Z3858,(R Z7712 u44 44),Z496⟩,⟨Z1342,(R (R Z4826 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2218,Z6054,Z2218,Z2218⟩,⟨(R u113 Z2921 113),Z6774,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4046 u8 8) u72 72),Z7843,(R u16 Z682 16)⟩,⟨(R u29 Z1474 29),Z4964,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),(R Z6230 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7029,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3489,Z7349,Z35⟩,⟨(R u84 Z1040 84),Z4470,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1789,Z5589,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6494,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3677,Z7600,Z244⟩,⟨Z1203,(R (R Z4737 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u104 Z1963 104),Z5809,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2811 u39 39),Z6666,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u15 Z529 15),Z3881,Z7736,(R u15 Z529 15)⟩,⟨Z1369,(R (R Z4845 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2240,Z6090,Z2240,Z2240⟩,⟨(R u60 Z2962 60),(R Z6822 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4116,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1503 29),Z5097,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6274,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3211,(R Z7094 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7390,(R u65 Z68 65)⟩,⟨Z1108,Z4531,Z1108,Z1108⟩,⟨(R (R Z1839 u40 40) u44 44),Z5624,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u84 Z2664 84),Z6534,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3758,(R Z7631 u64 64),(R Z296 u72 72)⟩,⟨(R u84 Z1240 84),(R (R Z4757 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2020 103),Z5976,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2840,(R Z6700 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z565,(R (R Z3994 u8 8) u72 72),(R Z7768 u64 64),Z565⟩,⟨Z1404,(R (R Z4866 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z6134,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3009 60),Z6851,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4171,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5427,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2507 113),(R Z6376 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3292,Z7140,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,(R Z7524 u44 44),(R u65 Z115 65)⟩,⟨(R Z1143 u94 94),Z4603,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨Z2750,(R Z6574 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R (R Z7672 u44 44) u64 64),(R u65 Z447 65)⟩,⟨Z1309,(R (R Z4807 u8 8) u72 72),Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u104 Z2874 104),Z6745,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z600,(R (R (R Z4022 u8 8) u72 72) u106 106),(R Z7820 u44 44),Z600⟩,⟨(R u60 Z1429 60),(R (R Z4893 u8 8) u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2326 109),Z6184,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3051,Z6879,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z969 84),Z4351,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1641,Z5469,Z1641,Z1641⟩,⟨(R u49 Z2524 49),Z6414,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R Z7171 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R Z7289 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1028 84),Z4428,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1735,Z5532,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R Z6466 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3645,Z7575,(R u84 Z177 84)⟩,⟨Z1181,Z4704,Z1181,Z1181⟩,⟨(R Z1945 u40 40),Z5752,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2784,(R Z6644 u44 44),Z2784,Z2784⟩⟩,⟨⟨Z506,Z3862,(R Z7716 u44 44),Z506⟩,⟨Z1349,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1349,Z1349⟩,⟨Z2223,Z6062,Z2223,Z2223⟩,⟨(R u113 Z2934 113),Z6796,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4052,(R Z7847 u64 64),(R (R Z718 u80 80) u94 94)⟩,⟨(R u93 Z1490 93),Z4997,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6244,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3179 u64 64),(R Z7036 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7356,(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),Z4492,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1799,(R Z5601 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R Z6506 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z3712,(R Z7613 u44 44),Z267⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4741 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1969,(R Z5846 u106 106),Z1969,Z1969⟩,⟨(R u103 Z2819 103),Z6674,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z542,Z3885,(R Z7750 u44 44),Z542⟩,⟨Z1381,(R (R Z4850 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2277,(R Z6098 u64 64),Z2277,Z2277⟩,⟨(R (R Z2993 u106 106) u124 124),Z6834,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4134,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z5147,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,Z6288,Z2473,Z2473⟩,⟨(R Z3235 u64 64),Z7102,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3547,(R Z7397 u64 64),Z87⟩,⟨Z1117,Z4548,Z1117,Z1117⟩,⟨(R u104 Z1845 104),Z5652,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2675 u124 124),Z6546,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z300,Z3762,Z7640,Z300⟩,⟨Z1254,(R (R Z4762 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5984,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2853,(R Z6710 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4000 u8 8) u72 72),(R Z7779 u44 44),(R u16 Z570 16)⟩,⟨Z1409,(R (R Z4871 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z6146,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3037,(R Z6855 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u84 Z924 84),Z4187,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),(R Z5436 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3299,(R Z7154 u44 44),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z7534,(R u65 Z125 65)⟩,⟨Z1148,Z4615,Z1148,Z1148⟩,⟨(R u104 Z1862 104),Z5701,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2764,Z6582,Z2764,Z2764⟩⟩,⟨⟨Z460,Z3821,Z7682,Z460⟩,⟨Z1321,(R (R Z4812 u8 8) u72 72),Z1321,Z1321⟩,⟨(R Z2158 u44 44),Z6020,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u104 Z2878 104),Z6751,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z607,(R (R Z4028 u8 8) u72 72),(R Z7824 u44 44),Z607⟩,⟨(R u84 Z1441 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2331 45),Z6192,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3067 60),Z6896,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z979,Z4364,Z979,Z979⟩,⟨(R (R Z1655 u80 80) u94 94),Z5476,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R Z7187 u64 64),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,Z7323,(R u65 Z26 65)⟩,⟨(R u84 Z1032 84),Z4450,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1760 u106 106),Z5547,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2586 49),Z6474,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3653,(R Z7587 u64 64),(R u84 Z187 84)⟩,⟨Z1193,Z4715,Z1193,Z1193⟩,⟨Z1949,(R Z5772 u106 106),Z1949,Z1949⟩,⟨Z2789,(R (R Z6651 u44 44) u64 64),Z2789,Z2789⟩⟩,⟨⟨(R Z510 u106 106),Z3873,Z7725,(R Z510 u106 106)⟩,⟨(R Z1356 u94 94),(R (R Z4836 u8 8) u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2230,(R Z6076 u44 44),Z2230,Z2230⟩,⟨(R u60 Z2947 60),Z6802,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4077,(R Z7851 u64 64),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1494 93),(R Z5005 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6254,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3183,Z7063,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R Z7363 u44 44),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z4510,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),Z5608,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2626,Z6514,Z2626,Z2626⟩⟩,⟨⟨Z281,Z3719,(R (R Z7617 u44 44) u64 64),Z281⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4746 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5871,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u103 Z2823 103),Z6682,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z554,(R (R Z3974 u8 8) u72 72),Z7754,Z554⟩,⟨Z1388,(R (R Z4855 u8 8) u72 72),Z1388,Z1388⟩,⟨(R (R Z2292 u106 106) u124 124),Z6108,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z2997 u106 106),Z6839,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4143,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5156,Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6350,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3245,(R Z7117 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R Z7500 u64 64),(R u1 Z91 1)⟩,⟨Z1124,Z4568,Z1124,Z1124⟩,⟨(R u104 Z1850 104),Z5658,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2708 113),Z6554,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3773,(R Z7651 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1281 93),(R (R Z4767 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5992,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6732,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4007 u8 8) u72 72),Z7788,(R u16 Z577 16)⟩,⟨Z1413,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z6156,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,(R Z6866 u44 44),Z3043,Z3043⟩⟩,⟨⟨Z936,Z4318,Z936,Z936⟩,⟨(R u93 Z1594 93),Z5444,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6396,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3306,Z7158,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R Z7546 u44 44),(R u65 Z129 65)⟩,⟨Z1155,(R Z4655 u106 106),Z1155,Z1155⟩,⟨(R u45 Z1879 45),Z5716,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2771,Z6590,Z2771,Z2771⟩⟩,⟨⟨Z472,Z3827,(R Z7686 u64 64),Z472⟩,⟨Z1329,(R (R Z4816 u8 8) u72 72),Z1329,Z1329⟩,⟨(R Z2162 u44 44),(R Z6028 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u104 Z2883 104),Z6759,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4032 u8 8) u72 72),(R (R Z7829 u44 44) u64 64),(R Z614 u80 80)⟩,⟨(R u84 Z1447 84),Z4909,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2335 45),Z6200,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z6981 u64 64),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u84 Z1016 84),Z4384,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5499,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,Z7243,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7260,(R u1 Z4 1)⟩,⟨(R u84 Z1021 84),Z4406,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5521,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6450,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3632,(R (R Z7551 u44 44) u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z1169,(R Z4671 u106 106),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5734 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2777,(R Z6600 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z486,Z3840,(R Z7698 u44 44),Z486⟩,⟨Z1335,(R (R Z4822 u8 8) u72 72),Z1335,Z1335⟩,⟨(R Z2212 u44 44),Z6048,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2893,Z6769,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4042 u8 8) u72 72),(R Z7836 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z4952,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6214,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7016 u44 44),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R Z7342 u64 64),(R u65 Z31 65)⟩,⟨(R u84 Z1037 84),Z4463,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1786 u39 39),Z5582,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6488,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,Z7595,(R u65 Z226 65)⟩,⟨Z1199,Z4732,Z1199,Z1199⟩,⟨Z1960,Z5788,Z1960,Z1960⟩,⟨Z2802,Z6660,Z2802,Z2802⟩⟩,⟨⟨Z522,Z3878,(R Z7731 u64 64),Z522⟩,⟨Z1363,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1363,Z1363⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨(R u60 Z2959 60),(R Z6811 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4102,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5042,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2420 109),(R Z6268 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3207 u94 94),Z7086,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3530,(R (R Z7382 u44 44) u64 64),(R u65 Z65 65)⟩,⟨Z1096,Z4519,Z1096,Z1096⟩,⟨Z1822,Z5616,Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z6528,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z293,Z3738,Z7628,Z293⟩,⟨(R u84 Z1234 84),(R (R Z4754 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5966,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u103 Z2832 103),Z6692,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z562,(R (R Z3980 u8 8) u72 72),Z7763,Z562⟩,⟨Z1400,(R (R Z4862 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6128,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3004 60),Z6846,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4163 u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1564 29),Z5420,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),Z6366,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3260,Z7133,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7520,(R u1 Z102 1)⟩,⟨Z1137,Z4588,Z1137,Z1137⟩,⟨(R u104 Z1855 104),Z5667,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2734,Z6564,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R Z7669 u44 44),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R (R Z4803 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2870,(R Z6741 u44 44),Z2870,Z2870⟩⟩,⟨⟨Z594,(R (R Z4014 u8 8) u72 72),(R Z7796 u64 64),Z594⟩,⟨(R u60 Z1420 60),(R (R Z4889 u8 8) u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),Z6170,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3048 u124 124),Z6876,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z962,Z4336,Z962,Z962⟩,⟨(R Z1628 u64 64),Z5462,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2521 113),Z6408,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3315 u124 124),(R Z7166 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,Z7280,(R u65 Z19 65)⟩,⟨(R u84 Z1025 84),Z4418,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1725,Z5527,Z1725,Z1725⟩,⟨(R u113 Z2558 113),Z6456,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3641,(R Z7565 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1178,Z4691,Z1178,Z1178⟩,⟨Z1931,Z5746,Z1931,Z1931⟩,⟨Z2781,(R Z6636 u44 44),Z2781,Z2781⟩⟩,⟨⟨Z497,Z3859,(R Z7713 u44 44),Z497⟩,⟨Z1343,(R (R Z4827 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2219,Z6056,Z2219,Z2219⟩,⟨(R u113 Z2927 113),Z6775,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z688,(R (R Z4047 u8 8) u72 72),Z7844,Z688⟩,⟨(R u29 Z1477 29),Z4968,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),(R Z6232 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7030 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,Z7351,(R u1 Z36 1)⟩,⟨(R u84 Z1041 84),Z4472,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1791 u39 39),Z5593,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z6496,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3707,Z7601,Z247⟩,⟨Z1205,(R (R Z4738 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u104 Z1964 104),Z5813,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R Z2812 u39 39),Z6668,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u15 Z531 15),Z3882,(R Z7740 u64 64),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z4847 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2241,Z6092,Z2241,Z2241⟩,⟨Z2965,Z6824,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z793 16),Z4119,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1504 29),Z5111,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 Z2466 104),Z6278,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨(R Z3232 u64 64),Z7097,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R Z7391 u64 64),(R u65 Z69 65)⟩,⟨Z1111,Z4534,Z1111,Z1111⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5633 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u84 Z2667 84),Z6536,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3759,(R Z7636 u44 44),(R Z297 u72 72)⟩,⟨Z1242,(R (R Z4758 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u103 Z2022 103),Z5978,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2841,Z6704,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z3996 u8 8) u72 72),(R Z7776 u44 44),(R u16 Z566 16)⟩,⟨Z1406,(R (R Z4867 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u45 Z2307 45),Z6136,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3012,Z6852,Z3012,Z3012⟩⟩,⟨⟨(R u84 Z921 84),Z4172,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1568 29),Z5430,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6378,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3293,(R Z7144 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7526,(R u65 Z116 65)⟩,⟨(R Z1145 u94 94),Z4606,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1859,Z5693,Z1859,Z1859⟩,⟨Z2754,(R Z6576 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),Z3816,Z7679,(R u65 Z452 65)⟩,⟨Z1311,(R (R Z4808 u8 8) u72 72),Z1311,Z1311⟩,⟨(R Z2133 u106 106),Z6014,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2875,Z6746,Z2875,Z2875⟩⟩,⟨⟨Z601,(R (R (R Z4023 u8 8) u72 72) u106 106),(R Z7821 u44 44),Z601⟩,⟨(R u60 Z1432 60),(R (R Z4894 u8 8) u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2328 109),Z6186,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3054 60),(R Z6880 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u84 Z970 84),Z4354,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1650,Z5471,Z1650,Z1650⟩,⟨(R u49 Z2525 49),Z6416,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3319,(R Z7172 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7310,(R u65 Z23 65)⟩,⟨(R u84 Z1029 84),(R Z4442 u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1736,Z5541,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R Z6468 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3649,Z7576,(R u84 Z181 84)⟩,⟨Z1186,Z4706,Z1186,Z1186⟩,⟨(R Z1946 u40 40),Z5757,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2785,(R Z6646 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R Z507 u106 106),Z3864,Z7720,(R Z507 u106 106)⟩,⟨Z1353,(R (R Z4832 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨(R u113 Z2939 113),Z6797,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4066,(R Z7848 u64 64),(R (R Z720 u80 80) u94 94)⟩,⟨(R u93 Z1491 93),Z5001,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6246,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R Z3180 u64 64),Z7055,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7357,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),Z4494,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R Z6508 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3715,(R Z7614 u44 44),(R Z268 u8 8)⟩,⟨(R Z1223 u20 20),(R (R Z4742 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1975,(R Z5852 u106 106),Z1975,Z1975⟩,⟨Z2820,Z6676,Z2820,Z2820⟩⟩,⟨⟨Z546,Z3886,(R Z7751 u44 44),Z546⟩,⟨Z1382,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1382,Z1382⟩,⟨Z2286,(R Z6100 u64 64),Z2286,Z2286⟩,⟨(R Z2994 u124 124),Z6835,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4136,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5150 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 Z2475 104),(R Z6290 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3237,(R Z7106 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z7491,Z88⟩,⟨Z1119,Z4552,Z1119,Z1119⟩,⟨Z1846,Z5653,Z1846,Z1846⟩,⟨Z2681,Z6548,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z314 15),Z3763,Z7641,(R u15 Z314 15)⟩,⟨(R u29 Z1255 29),(R (R Z4763 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5986,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6712 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4002 u8 8) u72 72),(R Z7780 u44 44),(R u16 Z571 16)⟩,⟨Z1410,(R (R Z4872 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z6148,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R Z6863 u44 44),Z3038,Z3038⟩⟩,⟨⟨Z926,Z4314,Z926,Z926⟩,⟨(R u93 Z1583 93),Z5439,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3300,(R Z7155 u44 44),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7535,(R u65 Z126 65)⟩,⟨Z1149,Z4616,Z1149,Z1149⟩,⟨(R u104 Z1863 104),(R Z5710 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2768,Z6584,Z2768,Z2768⟩⟩,⟨⟨Z465,Z3823,Z7683,Z465⟩,⟨Z1322,(R (R Z4813 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z2159 u44 44),Z6022,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2879,Z6754,Z2879,Z2879⟩⟩,⟨⟨Z611,(R (R Z4029 u8 8) u72 72),(R Z7825 u44 44),Z611⟩,⟨Z1442,(R (R Z4900 u8 8) u72 72),Z1442,Z1442⟩,⟨(R u45 Z2332 45),Z6194,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6927,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z980,Z4366,Z980,Z980⟩,⟨(R (R Z1656 u80 80) u94 94),Z5479,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,(R Z7231 u44 44),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7325 u44 44),(R u65 Z27 65)⟩,⟨(R u84 Z1033 84),Z4451,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1761,Z5549,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6478,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3654,Z7588,(R Z189 u72 72)⟩,⟨Z1195,Z4716,Z1195,Z1195⟩,⟨(R Z1950 u40 40),Z5779,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2791,(R (R Z6652 u44 44) u64 64),Z2791,Z2791⟩⟩,⟨⟨(R Z511 u106 106),Z3874,(R Z7726 u64 64),(R Z511 u106 106)⟩,⟨(R Z1358 u94 94),(R (R Z4837 u8 8) u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2231,Z6078,Z2231,Z2231⟩,⟨(R u60 Z2949 60),Z6803,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4078,(R Z7852 u64 64),(R u16 (R u15 Z733 15) 16)⟩,⟨(R u93 Z1495 93),Z5006,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6256,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3195,Z7064,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R Z7369 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z4511,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,(R Z5610 u106 106),Z1811,Z1811⟩,⟨Z2628,Z6516,Z2628,Z2628⟩⟩,⟨⟨Z282,Z3722,Z7623,Z282⟩,⟨(R u84 Z1228 84),(R (R Z4747 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5915,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2827 103),Z6683,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z558,(R (R Z3975 u8 8) u72 72),(R Z7758 u64 64),Z558⟩,⟨Z1391,(R (R Z4857 u8 8) u72 72),Z1391,Z1391⟩,⟨(R Z2293 u124 124),Z6114,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6841 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4147,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5158 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),Z6352,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3246,(R Z7121 u44 44),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,(R Z7505 u44 44),(R u1 Z92 1)⟩,⟨Z1127,Z4576,Z1127,Z1127⟩,⟨(R u104 Z1851 104),Z5661,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2713 113),Z6556,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3774,(R Z7653 u44 44),(R u103 Z345 103)⟩,⟨(R u93 Z1286 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2067 104),Z5994,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6734,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4008 u8 8) u72 72),Z7789,Z579⟩,⟨Z1414,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6158,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,(R Z6867 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R Z957 u20 20),Z4319,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1604 u79 79),Z5445,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2516 113),(R Z6398 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3310,(R Z7162 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R Z7547 u44 44),(R u65 Z130 65)⟩,⟨Z1158,(R Z4666 u106 106),Z1158,Z1158⟩,⟨(R Z1894 u39 39),(R Z5718 u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2773,Z6592,Z2773,Z2773⟩⟩,⟨⟨Z475,Z3828,(R Z7687 u64 64),Z475⟩,⟨Z1330,(R (R Z4817 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z2884,Z6760,Z2884,Z2884⟩⟩,⟨⟨Z615,(R (R Z4033 u8 8) u72 72),(R Z7830 u44 44),Z615⟩,⟨(R u84 Z1450 84),Z4911,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2336 45),(R Z6206 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6985 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4386,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5501,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R Z7247 u64 64),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R Z7264 u64 64),(R u1 Z5 1)⟩,⟨(R u84 Z1022 84),Z4407,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5522,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6451,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3633,Z7559,(R (R Z164 u8 8) u20 20)⟩,⟨Z1170,Z4679,Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5736 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,(R Z6630 u44 44),Z2778,Z2778⟩⟩,⟨⟨Z488,Z3852,Z7702,Z488⟩,⟨Z1336,(R (R Z4824 u8 8) u72 72),Z1336,Z1336⟩,⟨(R Z2213 u44 44),Z6050,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u49 Z2907 49),Z6770,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4043 u8 8) u72 72),(R Z7841 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1472 29),Z4957,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z6218,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7017 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z7343,(R u65 Z32 65)⟩,⟨(R u84 Z1038 84),Z4466,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1787 u39 39),Z5583,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6490 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3674,(R Z7596 u64 64),(R u65 Z227 65)⟩,⟨Z1200,(R (R Z4733 u8 8) u72 72),Z1200,Z1200⟩,⟨(R u104 Z1961 104),(R Z5797 u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2805,Z6662,Z2805,Z2805⟩⟩,⟨⟨(R u15 Z524 15),Z3879,(R Z7732 u64 64),(R u15 Z524 15)⟩,⟨Z1364,(R (R Z4843 u8 8) u72 72),Z1364,Z1364⟩,⟨Z2238,Z6086,Z2238,Z2238⟩,⟨(R u60 Z2960 60),Z6815,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4103,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1501 29),Z5046,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6270,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3208 u94 94),(R Z7088 u44 44),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7383,(R u65 Z66 65)⟩,⟨Z1101,Z4520,Z1101,Z1101⟩,⟨Z1828,Z5621,Z1828,Z1828⟩,⟨Z2660,(R Z6530 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R Z294 u72 72),Z3739,(R Z7629 u64 64),(R Z294 u72 72)⟩,⟨Z1236,(R (R Z4755 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5968,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2833 103),Z6696,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z3990 u8 8) u72 72),(R Z7765 u64 64),(R Z563 u79 79)⟩,⟨Z1401,(R (R Z4863 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u45 Z2302 45),Z6130,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3005 60),(R Z6847 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4164 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5422,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3261,(R Z7136 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R Z7521 u64 64),(R u1 Z103 1)⟩,⟨Z1140,(R Z4595 u106 106),Z1140,Z1140⟩,⟨(R u104 Z1856 104),Z5668,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2748,(R Z6566 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3803,(R Z7670 u44 44),(R u65 Z441 65)⟩,⟨Z1304,(R (R Z4804 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u45 Z2089 45),Z6008,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2871,Z6743,Z2871,Z2871⟩⟩,⟨⟨Z595,(R (R Z4015 u8 8) u72 72),(R Z7818 u44 44),Z595⟩,⟨(R u60 Z1423 60),(R (R Z4890 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),Z6178,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3049 u124 124),(R Z6877 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4342 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1637,Z5464,Z1637,Z1637⟩,⟨Z2522,Z6410,Z2522,Z2522⟩,⟨(R Z3316 u124 124),(R Z7169 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7282 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z1026 84),Z4422,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1729,Z5528,Z1729,Z1729⟩,⟨Z2574,Z6458,Z2574,Z2574⟩⟩,⟨⟨(R u84 Z175 84),Z3642,Z7567,(R u84 Z175 84)⟩,⟨Z1179,Z4695,Z1179,Z1179⟩,⟨Z1934,Z5748,Z1934,Z1934⟩,⟨Z2782,(R Z6638 u44 44),Z2782,Z2782⟩⟩,⟨⟨Z499,Z3860,(R Z7714 u44 44),Z499⟩,⟨Z1347,(R (R Z4828 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2220,Z6058,Z2220,Z2220⟩,⟨(R u113 Z2928 113),(R Z6778 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4048 u8 8) u72 72),(R Z7845 u64 64),(R Z696 u13 13)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4991,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7033 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R Z7352 u64 64),(R u1 Z37 1)⟩,⟨Z1042,Z4476,Z1042,Z1042⟩,⟨(R u103 Z1796 103),Z5598,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z6498,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z3708,(R Z7604 u64 64),Z255⟩,⟨Z1210,(R (R Z4739 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u104 Z1965 104),Z5816,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2815,(R Z6670 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z536,Z3883,(R Z7748 u44 44),Z536⟩,⟨Z1375,(R (R Z4848 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2273,Z6094,Z2273,Z2273⟩,⟨Z2979,(R Z6828 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z796 16),Z4131,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),Z5117,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 Z2469 104),Z6280,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3233 u64 64),Z7098,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R Z7394 u64 64),(R u65 Z70 65)⟩,⟨Z1114,Z4535,Z1114,Z1114⟩,⟨(R (R Z1843 u40 40) u44 44),Z5645,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u84 Z2670 84),(R Z6542 u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z298,Z3760,Z7638,Z298⟩,⟨(R u84 Z1245 84),(R (R Z4759 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2029 103),Z5980,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2844,(R Z6706 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z567,(R (R Z3998 u8 8) u72 72),(R Z7777 u44 44),Z567⟩,⟨Z1407,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1407,Z1407⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6142 u44 44),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3018,Z6853,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z922 84),Z4175,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5433,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2509 113),Z6380,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3294,(R Z7152 u44 44),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z7530 u64 64),(R u65 Z117 65)⟩,⟨(R Z1146 u94 94),Z4608,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1860,Z5694,Z1860,Z1860⟩,⟨Z2757,Z6578,Z2757,Z2757⟩⟩,⟨⟨Z455,Z3818,Z7680,Z455⟩,⟨Z1316,(R (R Z4809 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2156,Z6016,Z2156,Z2156⟩,⟨(R u104 Z2876 104),(R Z6747 u64 64),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z605,(R (R (R Z4024 u8 8) u72 72) u106 106),(R (R Z7822 u44 44) u64 64),Z605⟩,⟨(R Z1434 u20 20),(R (R Z4896 u8 8) u72 72),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2329,Z6188,Z2329,Z2329⟩,⟨(R u60 Z3056 60),(R Z6882 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u84 Z971 84),Z4356,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5472,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),(R Z6422 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,(R Z7181 u44 44),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R Z7313 u44 44),(R u65 Z24 65)⟩,⟨(R u84 Z1030 84),(R Z4444 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1737,Z5542,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6470,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z3651,(R Z7577 u64 64),Z182⟩,⟨Z1187,Z4707,Z1187,Z1187⟩,⟨(R Z1947 u40 40),(R Z5769 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2786,(R Z6648 u44 44),Z2786,Z2786⟩⟩,⟨⟨(R Z508 u106 106),Z3866,(R Z7722 u64 64),(R Z508 u106 106)⟩,⟨(R Z1354 u94 94),(R (R Z4833 u8 8) u72 72),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2225,Z6068,Z2225,Z2225⟩,⟨Z2942,(R Z6799 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4071,Z7849,(R (R Z721 u80 80) u94 94)⟩,⟨(R u93 Z1492 93),Z5002,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6248,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3181 u64 64),Z7058,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7360,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),Z4498,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),Z5606,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z6510,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3716,(R Z7615 u44 44),(R Z269 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z4744 u8 8) u72 72) u106 106),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5864,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u103 Z2821 103),Z6678,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z547,Z3922,(R Z7752 u44 44),Z547⟩,⟨Z1383,(R (R Z4853 u8 8) u72 72),Z1383,Z1383⟩,⟨(R (R Z2289 u106 106) u124 124),Z6102,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6836,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4138,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),Z5152,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2478 104),(R Z6291 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3242,(R Z7111 u44 44),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3563,Z7492,(R u1 Z89 1)⟩,⟨Z1120,Z4556,Z1120,Z1120⟩,⟨Z1847,Z5654,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3765,(R Z7642 u64 64),(R u15 Z317 15)⟩,⟨(R u29 Z1266 29),(R (R Z4764 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5988,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2862 u64 64),Z6726,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z573,(R (R Z4004 u8 8) u72 72),(R (R Z7781 u44 44) u64 64),Z573⟩,⟨Z1411,(R (R Z4874 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,(R Z6864 u44 44),Z3041,Z3041⟩⟩,⟨⟨Z927,Z4315,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6390,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3304,(R Z7156 u44 44),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7536,(R u65 Z127 65)⟩,⟨Z1152,Z4619,Z1152,Z1152⟩,⟨Z1864,Z5712,Z1864,Z1864⟩,⟨Z2769,Z6586,Z2769,Z2769⟩⟩,⟨⟨Z466,Z3825,(R Z7684 u64 64),Z466⟩,⟨Z1323,(R (R Z4814 u8 8) u72 72),Z1323,Z1323⟩,⟨(R Z2160 u44 44),Z6024,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u104 Z2880 104),Z6755,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4030 u8 8) u72 72),(R (R Z7826 u44 44) u64 64),(R Z612 u80 80)⟩,⟨(R u84 Z1444 84),(R (R Z4903 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),Z6196,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6952 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z981,Z4370,Z981,Z981⟩,⟨(R (R Z1658 u80 80) u94 94),Z5480,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,(R Z7237 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7331 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z1034 84),Z4454,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1762 u106 106),Z5550,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2588 49),Z6482,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R Z7590 u44 44),(R u1 Z195 1)⟩,⟨Z1196,Z4718,Z1196,Z1196⟩,⟨(R u104 Z1951 104),Z5781,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2792,Z6654,Z2792,Z2792⟩⟩,⟨⟨Z512,Z3875,Z7727,Z512⟩,⟨(R Z1359 u94 94),(R (R Z4838 u8 8) u72 72),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2232,Z6080,Z2232,Z2232⟩,⟨(R u60 Z2950 60),(R Z6805 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4079,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1496 93),Z5010,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6258,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3196,(R Z7067 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R Z7377 u44 44),(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),Z4512,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨(R u60 Z2633 60),Z6518,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z290,Z3733,Z7624,Z290⟩,⟨Z1229,(R (R Z4749 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5954,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2829 103),Z6684,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z3976 u8 8) u72 72),Z7760,(R Z559 u79 79)⟩,⟨Z1394,(R (R Z4858 u8 8) u72 72),Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),Z6118,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z2999,Z6843,Z2999,Z2999⟩⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5161,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),Z6354,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3255,(R Z7127 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,(R Z7511 u64 64),(R u1 Z99 1)⟩,⟨Z1131,Z4584,Z1131,Z1131⟩,⟨Z1852,Z5662,Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z6558,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3793,(R Z7659 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1287 93),(R (R Z4800 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2070 104),Z5996,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2867,Z6735,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4010 u8 8) u72 72),(R Z7790 u64 64),(R u16 Z582 16)⟩,⟨Z1416,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6160,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3045,(R (R Z6868 u44 44) u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z958 u20 20),Z4322,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3311 u124 124),Z7163,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3617,(R Z7548 u44 44),Z139⟩,⟨Z1160,(R Z4667 u106 106),Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5720,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2774,Z6594,Z2774,Z2774⟩⟩,⟨⟨Z477,Z3829,(R Z7690 u44 44),Z477⟩,⟨Z1331,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1331,Z1331⟩,⟨Z2209,Z6034,Z2209,Z2209⟩,⟨(R u104 Z2885 104),(R Z6763 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4034 u8 8) u72 72),(R (R Z7831 u44 44) u64 64),(R Z616 u80 80)⟩,⟨Z1451,(R Z4914 u106 106),Z1451,Z1451⟩,⟨(R u45 Z2337 45),(R Z6208 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6994 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4388,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3341,(R Z7250 u44 44),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R Z7272 u44 44),(R u1 Z8 1)⟩,⟨(R u84 Z1023 84),Z4408,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6452,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3635,(R Z7560 u64 64),(R Z165 u20 20)⟩,⟨Z1172,Z4687,Z1172,Z1172⟩,⟨Z1924,(R Z5737 u106 106),Z1924,Z1924⟩,⟨Z2779,(R Z6632 u44 44),Z2779,Z2779⟩⟩,⟨⟨Z491,Z3854,(R Z7704 u64 64),Z491⟩,⟨Z1341,(R (R Z4825 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2217,Z6052,Z2217,Z2217⟩,⟨Z2916,(R Z6772 u44 44),Z2916,Z2916⟩⟩,⟨⟨Z671,(R (R Z4044 u8 8) u72 72),(R Z7842 u64 64),Z671⟩,⟨(R u29 Z1473 29),Z4961,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6222,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7027,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R Z7346 u44 44),(R u65 Z34 65)⟩,⟨(R u84 Z1039 84),Z4468,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1788 u39 39),Z5588,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6492 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R Z7598 u44 44),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z4736 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u104 Z1962 104),Z5807,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2810 u39 39),Z6664,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u15 Z525 15),Z3880,(R Z7734 u44 44),(R u15 Z525 15)⟩,⟨Z1368,(R (R Z4844 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2239,Z6088,Z2239,Z2239⟩,⟨(R u60 Z2961 60),(R Z6817 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4115,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1502 29),Z5093,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨(R Z3209 u94 94),Z7091,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3533,(R Z7387 u64 64),(R u65 Z67 65)⟩,⟨Z1107,(R Z4528 u106 106),Z1107,Z1107⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨(R u84 Z2661 84),(R Z6532 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z295 u72 72),Z3756,Z7630,(R Z295 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4756 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2015 103),Z5974,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2835,(R Z6698 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z3992 u8 8) u72 72),(R Z7767 u64 64),(R Z564 u79 79)⟩,⟨Z1403,(R (R Z4864 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u45 Z2303 45),Z6132,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3006 60),(R Z6849 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4167,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),Z5426,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z6374 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R Z7138 u44 44),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,Z7522,(R u1 Z104 1)⟩,⟨(R Z1142 u94 94),Z4599,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1857 104),Z5670,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2749,(R Z6568 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R Z7671 u44 44),(R u65 Z446 65)⟩,⟨Z1307,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6010,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2872 104),Z6744,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z599,(R (R Z4016 u8 8) u72 72),(R Z7819 u44 44),Z599⟩,⟨(R u60 Z1426 60),(R (R Z4892 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z6182,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3050 u124 124),Z6878,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4350,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1639,Z5468,Z1639,Z1639⟩,⟨(R u49 Z2523 49),Z6412,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,Z7170,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z7285,(R u65 Z21 65)⟩,⟨(R u84 Z1027 84),Z4426,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1730,Z5531,Z1730,Z1730⟩,⟨Z2575,Z6460,Z2575,Z2575⟩⟩,⟨⟨Z176,Z3644,(R Z7571 u44 44),Z176⟩,⟨Z1180,Z4703,Z1180,Z1180⟩,⟨Z1943,Z5749,Z1943,Z1943⟩,⟨Z2783,(R Z6640 u44 44),Z2783,Z2783⟩⟩,⟨⟨Z502,Z3861,(R Z7715 u44 44),Z502⟩,⟨Z1348,(R (R Z4829 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2222,Z6060,Z2222,Z2222⟩,⟨(R u113 Z2933 113),Z6793,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,Z4051,Z7846,Z715⟩,⟨(R u93 Z1489 93),Z4992,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6242,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3158,(R Z7035 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R Z7355 u44 44),(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R Z4486 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),Z5599,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z264,Z3710,(R Z7612 u44 44),Z264⟩,⟨Z1216,(R (R Z4740 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u104 Z1966 104),(R Z5845 u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u103 Z2816 103),(R Z6672 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z541,Z3884,(R Z7749 u44 44),Z541⟩,⟨Z1380,(R (R Z4849 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2275,Z6096,Z2275,Z2275⟩,⟨Z2990,(R Z6832 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4132,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1506 29),Z5128,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u104 Z2472 104),Z6284,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨(R Z3234 u64 64),(R Z7100 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R Z7396 u64 64),(R u65 Z71 65)⟩,⟨Z1116,Z4536,Z1116,Z1116⟩,⟨(R (R Z1844 u40 40) u44 44),Z5648,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u84 Z2673 84),(R Z6544 u44 44),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3761,Z7639,(R Z299 u72 72)⟩,⟨(R Z1251 u72 72),(R (R (R Z4761 u8 8) u72 72) u106 106),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5982,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2847,(R Z6708 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z568,(R (R Z3999 u8 8) u72 72),(R Z7778 u44 44),Z568⟩,⟨Z1408,(R (R Z4870 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R Z6144 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3025,Z6854,Z3025,Z3025⟩⟩,⟨⟨(R u84 Z923 84),Z4183,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),Z5434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3298,(R Z7153 u44 44),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R Z7532 u44 44),(R u65 Z118 65)⟩,⟨(R Z1147 u94 94),Z4614,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z1861 104),Z5697,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2762,Z6580,Z2762,Z2762⟩⟩,⟨⟨Z459,Z3820,(R Z7681 u64 64),Z459⟩,⟨Z1318,(R (R Z4811 u8 8) u72 72),Z1318,Z1318⟩,⟨(R Z2157 u44 44),Z6018,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2877,Z6750,Z2877,Z2877⟩⟩,⟨⟨Z606,(R (R Z4025 u8 8) u72 72),(R Z7823 u44 44),Z606⟩,⟨Z1440,(R (R Z4897 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6190,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3061 60),(R Z6883 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u84 Z972 84),Z4362,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1654 u94 94),(R Z5474 u106 106),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u49 Z2528 49),(R Z6424 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3321,Z7183,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7322,(R u65 Z25 65)⟩,⟨(R u84 Z1031 84),Z4448,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1759 u106 106),Z5546,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2579 49),Z6472,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3652,(R Z7581 u44 44),(R u84 Z183 84)⟩,⟨Z1192,Z4714,Z1192,Z1192⟩,⟨(R Z1948 u40 40),(R Z5770 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2787,(R (R Z6650 u44 44) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u106 106),Z3868,Z7724,(R Z509 u106 106)⟩,⟨(R Z1355 u94 94),(R (R Z4834 u8 8) u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2229,(R Z6074 u44 44),Z2229,Z2229⟩,⟨Z2946,Z6801,Z2946,Z2946⟩⟩,⟨⟨(R Z722 u94 94),Z4075,(R Z7850 u64 64),(R Z722 u94 94)⟩,⟨(R u93 Z1493 93),Z5003,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6252,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R Z3182 u64 64),Z7059,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7361 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),Z4508,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z5607,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),Z6512,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3718,(R Z7616 u44 44),(R Z270 u8 8)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4745 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5868,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2822,Z6680,Z2822,Z2822⟩⟩,⟨⟨Z548,(R (R Z3973 u8 8) u72 72),(R (R Z7753 u44 44) u64 64),Z548⟩,⟨Z1386,(R (R Z4854 u8 8) u72 72),Z1386,Z1386⟩,⟨(R (R Z2291 u106 106) u124 124),Z6106,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6838 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4139,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),Z5155,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2484 u80 80),(R Z6292 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3244,Z7116,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R Z7494 u44 44),(R u1 Z90 1)⟩,⟨Z1122,Z4567,Z1122,Z1122⟩,⟨(R u104 Z1849 104),(R Z5656 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2705,Z6552,Z2705,Z2705⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3767,(R Z7645 u44 44),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1267 29),(R (R Z4766 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5990,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6731,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4006 u8 8) u72 72),(R Z7786 u64 64),(R u16 Z576 16)⟩,⟨Z1412,(R (R Z4875 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6154,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,(R Z6865 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z934,Z4316,Z934,Z934⟩,⟨(R u93 Z1592 93),Z5442,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6392,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3305,(R (R Z7157 u44 44) u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7538 u64 64),(R u65 Z128 65)⟩,⟨Z1154,(R Z4651 u106 106),Z1154,Z1154⟩,⟨Z1868,Z5715,Z1868,Z1868⟩,⟨Z2770,Z6588,Z2770,Z2770⟩⟩,⟨⟨Z471,Z3826,Z7685,Z471⟩,⟨Z1327,(R (R Z4815 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2161,(R Z6026 u64 64),Z2161,Z2161⟩,⟨Z2881,(R Z6757 u44 44),Z2881,Z2881⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4031 u8 8) u72 72),(R Z7828 u44 44),(R Z613 u80 80)⟩,⟨Z1445,Z4906,Z1445,Z1445⟩,⟨(R u45 Z2334 45),Z6198,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6975 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z988,Z4374,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3335,(R Z7241 u44 44),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7336 u44 44),(R u65 Z29 65)⟩,⟨(R u84 Z1035 84),Z4456,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1763 u106 106),(R Z5567 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),Z6484,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3665,Z7592,(R u1 Z206 1)⟩,⟨Z1197,Z4719,Z1197,Z1197⟩,⟨(R u104 Z1954 104),Z5782,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2794,Z6656,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z518 15),Z3876,(R Z7729 u64 64),(R u15 Z518 15)⟩,⟨Z1360,(R (R Z4839 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2235,Z6082,Z2235,Z2235⟩,⟨Z2952,Z6808,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z4095 u106 106),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1497 93),Z5011,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),Z6260,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3205,Z7082,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R Z7380 u44 44),(R u65 Z63 65)⟩,⟨Z1091,Z4516,Z1091,Z1091⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R u60 Z2639 60),Z6520,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z291,Z3735,Z7625,Z291⟩,⟨Z1231,(R (R Z4750 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5958,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2830 103),(R Z6688 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z3978 u8 8) u72 72),Z7761,(R Z560 u79 79)⟩,⟨Z1395,(R (R Z4859 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6120,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3000 60),Z6844,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z901,Z4151,Z901,Z901⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5164,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2495 49),Z6358,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3258,(R Z7130 u44 44),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R Z7515 u44 44),(R u1 Z100 1)⟩,⟨Z1133,Z4586,Z1133,Z1133⟩,⟨Z1853,Z5663,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z6560,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R Z7667 u44 44),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),(R (R Z4801 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z6002 u44 44),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2868,Z6738,Z2868,Z2868⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4011 u8 8) u72 72),(R Z7793 u64 64),(R Z589 u44 44)⟩,⟨(R u60 Z1417 60),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),Z6164,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3046 u124 124),(R Z6873 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4328,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1620 16),(R Z5457 u106 106),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2518 113),Z6402,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3312 u124 124),Z7164,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7549 u44 44),Z141⟩,⟨Z1165,(R Z4668 u106 106),Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z5723,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2775,Z6596,Z2775,Z2775⟩⟩,⟨⟨Z478,Z3830,Z7694,Z478⟩,⟨Z1332,(R (R Z4820 u8 8) u72 72),Z1332,Z1332⟩,⟨(R Z2210 u44 44),Z6038,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u104 Z2886 104),Z6765,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4035 u8 8) u72 72),(R (R Z7832 u44 44) u64 64),(R Z617 u80 80)⟩,⟨(R u84 Z1453 84),Z4919,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2338 45),Z6210,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7002 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4394 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6444,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z7256 u64 64),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42892 ok42892)
