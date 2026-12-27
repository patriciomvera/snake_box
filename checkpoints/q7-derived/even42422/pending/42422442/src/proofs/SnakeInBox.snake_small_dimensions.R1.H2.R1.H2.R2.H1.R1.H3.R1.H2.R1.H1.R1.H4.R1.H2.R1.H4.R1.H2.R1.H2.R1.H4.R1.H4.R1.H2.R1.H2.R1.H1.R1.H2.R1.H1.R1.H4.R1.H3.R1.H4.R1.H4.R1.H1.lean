import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
private def s38882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 6789140487533087719438) (lf 57349)) (node (lf 22542605918217) (lf 1008911876090257472) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 1008918473160097832) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541542600) (lf 1130512367651176462) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2751537159) (lf 3375473) (lf 9002758795676143108132) (lf 2751537159)) (node (lf 12953444525) (lf 774704900767809564) (lf 12953444525) (lf 12953444525)) (node (lf 7449665551) (lf 7084369475098456277038) (lf 7449665551) (lf 7449665551)) (node (lf 16175194345) (lf 1130512370469748792) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004465171) (lf 1134996726765027356) (lf 8781695115361749106744) (lf 29139004465171)) (node (lf 135802102669479) (lf 7896161312436369653788) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 9298167918430513791028) (lf 761939) (lf 761939)) (node (lf 1693418338862825528) (lf 140754334613612) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1946329101) (lf 1008900880973979692) (lf 1153052362060709992) (lf 1946329101)) (node (lf 4094009373) (lf 8265006123018195828766) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 9298122895628379537484) (lf 1892547) (lf 1892547)) (node (lf 3277079) (lf 8707908112678497615880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3440973) (lf 936857583674245134) (lf 1597579)) (node (lf 11745468587) (lf 1008918477656555596) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 7379508371979579588652) (lf 15638012103) (lf 15638012103)) (node (lf 62129722466349) (lf 140747891441684) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 140751448342564) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 7379472334386467536924) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8265042160611307880494) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1044942876092203076) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408773) (lf 900827138461597726) (lf 1044949475913433156) (lf 14295408773)) (node (lf 3825655861) (lf 918821190502776862) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 7896161326730020814902) (lf 2056403) (lf 2056403)) (node (lf 141304224653533) (lf 1152998479547695112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459926) (lf 1008901980485607470) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 8855392005370522796062) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1130480481410842632) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 8559928838321111941132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 1153056754067488782) (lf 10000343173)) (node (lf 15906218155) (lf 1135023662652096579) (lf 15906218155) (lf 15906218155)) (node (lf 614411) (lf 7527136367765052981292) (lf 614411) (lf 614411)) (node (lf 8855504637150434525356) (lf 1130504672546062372) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 711654507528044572) (lf 9076626837863919976486) (lf 918828891447050372)) (node (lf 134702322573477) (lf 9297942725255005323292) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295802005) (lf 9298239972726016966702) (lf 14295802005) (lf 14295802005)) (node (lf 68727329169461) (lf 1130534361642156102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 1134993975838007326) (lf 1062963874557165638) (lf 12282159251)) (node (lf 499755) (lf 9297933719155262193694) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 7822338327135587500096) (lf 15101305045) (lf 15101305045)) (node (lf 141304157569216) (lf 8560027915313891016712) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 352291) (lf 963877534721294388) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 864786790262095912) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 1130512367248523272) (lf 7047274567) (lf 7047274567)) (node (lf 3440941) (lf 9076536751577721241612) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 936838892513165334) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 1135039058432458864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 8855392013067104190508) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957436268774) (lf 828753601303609382) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 95668115988614) (lf 900805692213452828) (lf 9076897053841562697766) (lf 95668115988614)) (node (lf 31339772796951) (lf 7527136358968959959068) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650887) (lf 7896107282434980642868) (lf 16577650887) (lf 16577650887)) (node (lf 974935) (lf 17181925584) (lf 974935) (lf 974935))) (node (node (lf 1237141) (lf 123151745089571) (lf 1099005866386817128) (lf 1237141)) (node (lf 2056383) (lf 7896017198347805163550) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 8265060189303468556360) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 9002839845076273135624) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 1008913531129298998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 1080963973643681832) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 698140415009931276) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 1062963870664851468) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 9002749776382260445198) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1135012667535679552) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 1080980466318344232) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1062934733740933134) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152082650513412) (lf 3482023) (lf 8707691955289546227748) (lf 9740205152082650513412)) (node (lf 12886327468) (lf 864776894657396764) (lf 12886327468) (lf 12886327468)) (node (lf 183625824387086) (lf 7896026214343152943150) (lf 183625824387086) (lf 183625824387086)) (node (lf 141303419347177) (lf 1130531062167699512) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 9076861034940148318264) (lf 46732801187861)) (node (lf 135801968418967) (lf 8265105201110486532124) (lf 135801968418967) (lf 135801968418967)) (node (lf 679963) (lf 7822284278442500816950) (lf 679963) (lf 679963)) (node (lf 2072827) (lf 1108019656671526939) (lf 2072827) (lf 2072827))) (node (node (lf 103914386137229) (lf 1135001675037114412) (lf 9076870070726705397868) (lf 103914386137229)) (node (lf 12953559213) (lf 7822320294045380313118) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 8265105231896812109908) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 9076861008551869251592) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1098992667818098702) (lf 1089541)) (node (lf 15772016811) (lf 1080976073842098252) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 8264952087519248678956) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091627) (lf 1130511268676403222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3020136461) (lf 3441021) (lf 9076843009546522525732) (lf 3020136461)) (node (lf 31339638579237) (lf 8264916049926136627228) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 7896125293534955274286) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1130534361507938372) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957683957892) (lf 954849988058832926) (lf 1107999870696734788) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 1080950779504033822) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 8265105215404137693238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513899808129212) (lf 8559928836122088685576) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362330141) (lf 1135002771931029550) (lf 4362330141) (lf 4362330141)) (node (lf 516151) (lf 9298122870339612098590) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1130484879457419272) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 6789068428839538032652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 936856484565254164) (lf 11074117765)) (node (lf 11611185293) (lf 1008923977362178134) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 8855301941074556616748) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 114360216412196) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 774708756574732316) (lf 1044949473900167206) (lf 1171471)) (node (lf 101716973625493) (lf 7896017197248293535772) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 7896026217641687826484) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 140750777180230) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429708439) (lf 95668450738216) (lf 140751448621126) (lf 14429708439)) (node (lf 516123) (lf 7379481342685233922078) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 9298077853035035983936) (lf 14832804045) (lf 14832804045)) (node (lf 1157563658807279808) (lf 7305658325498614562824) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1400995) (lf 1080962877555081268) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 1008901980485435432) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 1130531058946473992) (lf 7449927719) (lf 7449927719)) (node (lf 3359023) (lf 8707610877302113878028) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 1071971070590697494) (lf 9597689991)) (node (lf 11745452199) (lf 6346391615862070296604) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 9298122878036193493036) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436235950) (lf 138002669289510) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 122889) (lf 954852741669879836) (lf 936856486981173304) (lf 122889)) (node (lf 65424633159703) (lf 8855301932278463594524) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 7822338320538517733428) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 1130534363923857512) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416360585) (lf 138549404860456) (lf 1108015264664830060) (lf 12416360585)) (node (lf 1400987) (lf 7084369466302363254814) (lf 1400987) (lf 1400987)) (node (lf 17248821469) (lf 9298113886230101524552) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 8707745983091911983112) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 900825489529700416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 954868679756480552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161895) (lf 1130504670935449612) (lf 7584161895) (lf 7584161895)) (node (lf 3506487) (lf 140751448145932) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 8781397854696597929998) (lf 1335429)) (node (lf 57728185999369) (lf 963880284506996808) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 1135024762163740712) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 140747891392526) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 3375481) (lf 936856485638996004) (lf 1138699)) (node (lf 16107700396) (lf 963856087935942684) (lf 16107700396) (lf 16107700396)) (node (lf 132506252353741) (lf 7379562416274619760686) (lf 132506252353741) (lf 132506252353741)) (node (lf 17248952557) (lf 1130534360702631992) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537312403) (lf 810737553727979550) (lf 9076897063737167347768) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 9298167905236374257692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 9298023804341949300790) (lf 1810635) (lf 1810635)) (node (lf 1711436585663037532) (lf 140754334695542) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 990895282651873420) (lf 819750800632234030) (lf 9076897093423981297774) (lf 990895282651873420)) (node (lf 12685058205) (lf 9298059819944828796958) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 9298167936022699835476) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 1153055654153191432) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 9003056021156922195982) (lf 4630585349)) (node (lf 59926403915789) (lf 963886879429279828) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 7379517379178834346028) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091597) (lf 1130531059885998102) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293049483) (lf 3359103) (lf 9076897052742051069988) (lf 95118293049483)) (node (lf 64325255864341) (lf 6715398554930970476572) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 8265096203806836424750) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 140750642962500) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 963877533244899358) (lf 9076843027138708570180) (lf 47832447049751)) (node (lf 11511056563710617616424) (lf 6715389548831227346974) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389402717) (lf 9298167919530025418806) (lf 8389402717) (lf 8389402717)) (node (lf 25636552766) (lf 7305577260705321746440) (lf 25636552766) (lf 25636552766))) (node (node (lf 6510092319) (lf 864790088998453300) (lf 6510092319) (lf 6510092319)) (node (lf 12953575607) (lf 810742494416699432) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 747672307484549128) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 9076464693983683182604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 1107999867475509268) (lf 13221798021)) (node (lf 15906218125) (lf 1135024762163740739) (lf 15906218125) (lf 15906218125)) (node (lf 12249124504285601153092) (lf 8265042159511796252716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 925807) (lf 1130533259848810532) (lf 925807) (lf 925807))) (node (node (lf 385039) (lf 878297595318222876) (lf 8781695105466144456742) (lf 385039)) (node (lf 134702322458773) (lf 7084369465202851627036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540295949585891398) (lf 7379562419573154644020) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1135041812513849524) (lf 129756331991148) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 105564055535656) (lf 1153049061244076102) (lf 118208171532435)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 9298113881832055013440) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 9002758780282980319240) (lf 3219847) (lf 3219847))) (node (node (lf 55528357437477) (lf 864791194952532022) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 918833285130780712) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1130534357481406472) (lf 16040927463) (lf 16040927463)) (node (lf 3522863) (lf 9076626823570268815372) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 9076861016248450646038) (lf 10134610055)) (node (lf 11745419407) (lf 7084261378811794538524) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 6715425586424339398702) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171752) (lf 1130533259983028262) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 963856087936163868) (lf 8560181064089500958776) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 8265042150715703230492) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101255881) (lf 7896161325630509187124) (lf 15101255881) (lf 15101255881)) (node (lf 1112522164304265398) (lf 1130538761970434152) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165137297544) (lf 878301994438541356) (lf 140753461969006) (lf 101165137297544)) (node (lf 1548349) (lf 7896026205547059920926) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 9298167929425630068808) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391755) (lf 8707754990291166740488) (lf 3391755) (lf 3391755))) (node (node (lf 127005875364007) (lf 918841539252813888) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 918844280247222312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161833) (lf 1130531059214909452) (lf 7584161833) (lf 7584161833)) (node (lf 3391803) (lf 8781713105571002810380) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 9002839848374808018958) (lf 1335431)) (node (lf 1400875) (lf 954875276826345507) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 7527055302971760164908) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 1130511268542185492) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476770955) (lf 3473785) (lf 1062963872275464228) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 6420241642551826022428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131956429430988) (lf 8265006131814288850990) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175145169) (lf 891820488761327684) (lf 16175145169) (lf 16175145169))) (node (node (lf 10537312389) (lf 864780749256523806) (lf 8707755023276515573828) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 810734797835272222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 9298059833138968330294) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 936825697433911304) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10551816850382935736334) (lf 918829986596020270) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091037) (lf 8855355976573503766558) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 9298239994716249522262) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 6789041407241773760524) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 9003083042754686468110) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 1008922877850550356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012041) (lf 8264961094718503436332) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590573) (lf 747687700647411739) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093893) (lf 3473791) (lf 8560118003799113007142) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 8855401021365870575662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 138002669551686) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044239291965458) (lf 1080953531370700830) (lf 9076897070334237114436) (lf 10256777044239291965458)) (node (lf 12953526453) (lf 7822194193255813709854) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 7896107289032050409536) (lf 6241820701) (lf 6241820701)) (node (lf 141304224686273) (lf 6125057697579801018376) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 794689) (lf 918833285130903604) (lf 794689) (lf 794689)) (node (lf 12819292319) (lf 954857684640038952) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 1130504670667014152) (lf 15369543845) (lf 15369543845)) (node (lf 3424553) (lf 936838891842076684) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1153052356423565332) (lf 2617319431)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 7896125292435443646508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960495) (lf 1130537657895387172) (lf 7449960495) (lf 7449960495))) (node (node (lf 783713206178758790) (lf 864780749122306076) (lf 9076861025044543668262) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 7896026204447548293148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134471) (lf 8265006135112823734324) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 138005085552756) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 112163272884264) (lf 1153055658313941062) (lf 118209782145159)) (node (lf 2056381) (lf 7084360459103108497438) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 8855446067257749012544) (lf 14967038111) (lf 14967038111)) (node (lf 3326211) (lf 936849886690082824) (lf 3326211) (lf 3326211))) (node (node (lf 125906229436549) (lf 900827140072210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 900819985864507432) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 1130538755527983112) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 1153029266142167052) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 6789149506826970382372) (lf 13355901063)) (node (lf 96218744414351) (lf 7895918118056491204636) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 7822230230848925761582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107241) (lf 1130538757541249062) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 1098992670636671032) (lf 12013723795)) (node (lf 135802102669491) (lf 7896125283639350624284) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843413) (lf 8265105214304626065460) (lf 1843413) (lf 1843413)) (node (lf 7986913337) (lf 1099008061853302892) (lf 7986913337) (lf 7986913337))) (node (node (lf 1302683) (lf 918841537910636588) (lf 9076861061328427384936) (lf 1302683)) (node (lf 8389140541) (lf 7379562407478526738462) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 8855392030659290234956) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 1062963870396416008) (lf 3277077) (lf 3277077))) (node (node (lf 1035923583015338118) (lf 963875884313002048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 1080973869248479272) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 140754333827084) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 1153052355886694412) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 936838891976294414) (lf 155653)) (node (lf 57727112241189) (lf 1008913531800387648) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 1135019264605519912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957033582792) (lf 138002669092878) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 2751537157) (lf 3408241) (lf 1153012775078117412) (lf 2751537157)) (node (lf 16174669997) (lf 783712100156768284) (lf 16174669997) (lf 16174669997)) (node (lf 183625824419910) (lf 7379517380278345973806) (lf 183625824419910) (lf 183625824419910)) (node (lf 141303419363537) (lf 114361558589496) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 46731190509587) (lf 1134992876326379548) (lf 9003056044246666379320) (lf 46731190509587)) (node (lf 135802102669463) (lf 8265096193911231774748) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 9298239976024551850036) (lf 761931) (lf 761931)) (node (lf 206716105818168) (lf 1130537662861443182) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 6241361941) (lf 1008913530458210348) (lf 9076897090125446414440) (lf 6241361941)) (node (lf 8389107757) (lf 8855301933377975222302) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 8855446073854818779212) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 9003056017858387312648) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1153030365788028942) (lf 1335443)) (node (lf 11611234443) (lf 1008918473160097859) (lf 11611234443) (lf 11611234443)) (node (lf 13490512009) (lf 7527082324569524437036) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 140754333892628) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 3375485) (lf 8707908128071660404772) (lf 1155085)) (node (lf 16308953267) (lf 7527046286976412385308) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 8855337970971087274030) (lf 7718215763) (lf 7718215763)) (node (lf 7986896947) (lf 1130531062973005892) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295670933) (lf 918821190502998046) (lf 1062963874422947908) (lf 14295670933)) (node (lf 35737953558569) (lf 954849988058611742) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 8265096208204882935862) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131228) (lf 6051171642093026263048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459918) (lf 1008913530592428078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532543) (lf 9298113863140357341214) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 698136016694919176) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 8707502790911056789516) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 936838892378947604) (lf 11074084997)) (node (lf 95119232770189) (lf 1135023667417153620) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 7822284272944942678060) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 882795697320525860) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828892453707914) (lf 878288799225069596) (lf 1153022670817132582) (lf 918828892453707914)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443416725) (lf 7084369478396991160372) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576213) (lf 1098987171132375110) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 1135014319085289502) (lf 1071971073811923014) (lf 14429642899)) (node (lf 499739) (lf 6641611579735509680158) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 7896125303430559924288) (lf 15101305037) (lf 15101305037)) (node (lf 141304157438144) (lf 9002749773083725561864) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 900815587817930792) (lf 12953575609) (lf 12953575609)) (node (lf 7047274535) (lf 114359612276744) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 1153011673955860492) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 7305658333195195957270) (lf 2617434119)) (node (lf 11142328842320922066958) (lf 1135039055815114819) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 9298113870836938735660) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317913796782) (lf 1130504672680280102) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783713206178758790) (lf 900827138327379996) (lf 1153055656166457382) (lf 783713206178758790)) (node (lf 31339772698647) (lf 7822284264148849655836) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 8265042163909842763828) (lf 14430036119) (lf 14430036119)) (node (lf 974903) (lf 1062977065811017832) (lf 974903) (lf 974903))) (node (node (lf 12416376969) (lf 123156241842216) (lf 1108013065641574504) (lf 12416376969)) (node (lf 1466539) (lf 8264952079822667284510) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 7896161336625625464904) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 9076626821371245559816) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113556504708) (lf 1080963977066709046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 1135007169977434152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 747674506507804684) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 1071971069919608844) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 9076536752677232869390) (lf 1106053)) (node (lf 31338833158153) (lf 1135014321366990912) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 1135023662652096552) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 1071941932995690510) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004103) (lf 3539313) (lf 9002839860469435924516) (lf 13490004103)) (node (lf 16107552940) (lf 900805692213231644) (lf 16107552940) (lf 16107552940)) (node (lf 1504262753647902734) (lf 8264961095818015064110) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 132507057856721) (lf 1062950677531951160) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182836931262867980292) (lf 878296495940796446) (lf 1153051259327840312) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 8855401011470265925660) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558296054108602394) (lf 7896071254737473241142) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 2056435) (lf 1130538762775740532) (lf 2056435) (lf 2056435))) (node (node (lf 846763051944411276) (lf 1135001672419401772) (lf 9076897092324469669996) (lf 846763051944411276)) (node (lf 12953559197) (lf 7896107270340352737310) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 8855401042256591503444) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 1153051256106614792) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3408207) (lf 1107999867072856078) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1135019267223158860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 8855247897879028072492) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639757) (lf 1130512368188047382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167620109) (lf 3473789) (lf 1153049058962374692) (lf 5167620109)) (node (lf 31339638579221) (lf 8855211860285916020764) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 8265060175009817395246) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1130537660042870852) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 954870333990141982) (lf 140751448604740) (lf 1237015)) (node (lf 4362543157) (lf 1134993975837786142) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8855401025763917086774) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8707502788712033533960) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509813789) (lf 819754099167117364) (lf 6509813789) (lf 6509813789)) (node (lf 4228243487) (lf 8855446048566051340318) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 698140414741495816) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 7305577262904345001996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 9076680871163843870740) (lf 13221601413)) (node (lf 15906218149) (lf 1080981569252753494) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710789) (lf 9298023798844391161900) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856929839) (lf 138002669273124) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2080497675) (lf 774704902311346204) (lf 1071971071664439334) (lf 2080497675)) (node (lf 134702591025317) (lf 8264952078723155656732) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 8264961099116549947444) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 140754334302278) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159239) (lf 98966985670696) (lf 8707908146763358076998) (lf 12282159239)) (node (lf 417835) (lf 7527055295275178770462) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 7896161332227578953792) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 936839991085285384) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 1080962874132160564) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 819754091852234792) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 1062934733338279944) (lf 7986798663) (lf 7986798663)) (node (lf 3408175) (lf 9076545758776975998988) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 1107999867609726998) (lf 10134560903)) (node (lf 11745452175) (lf 6420178592157042720796) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301325) (lf 8855446056262632734764) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877742) (lf 1044926383417786406) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 106505) (lf 954848888547205148) (lf 8560172056890246201400) (lf 106505)) (node (lf 93694038668630720082395158) (lf 9298023790048298139676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 8265060178308352278580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 1099005862830047336) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1220745) (lf 138551552344104) (lf 140753327751276) (lf 1220745)) (node (lf 2056363) (lf 7379517371482252951582) (lf 2056363) (lf 2056363)) (node (lf 17248821457) (lf 8265105225299742343240) (lf 17248821457) (lf 17248821457)) (node (lf 3211529) (lf 9076680864566774104072) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 963875879145439272) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274537) (lf 1130512367516958732) (lf 7047274537) (lf 7047274537)) (node (lf 3522871) (lf 8781695091172493295628) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1153012773601722382) (lf 1597573)) (node (lf 10920724715757726105608) (lf 1008916280780783688) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1477237857281687620) (lf 1080987063388209192) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1941613) (lf 140754333843470) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 3408249) (lf 936857585150640164) (lf 1006739467)) (node (lf 1466419) (lf 1008892084880736284) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 7527136368864564609070) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177937) (lf 1130537659237564472) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147925139) (lf 810734798842003486) (lf 1153055657374416952) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 9298239962830412316700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 7822320307239519846454) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037500) (lf 5239505895649074839560) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8117414155484147122316) (lf 819750794189783086) (lf 1153055660998295662) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 7822338308443889827870) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 9298239993616737894484) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 1153056753664835592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 9003074035555431710734) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 963886874261880899) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638077641) (lf 7527091331768779194412) (lf 15638077641) (lf 15638077641)) (node (lf 139104396091565) (lf 1062934734277804054) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112710479093899) (lf 3383707) (lf 1153055656032239652) (lf 112710479093899)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 8855392014166615818286) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389566579) (lf 140754334285892) (lf 8389566579) (lf 8389566579))) (node (node (lf 47832446984199) (lf 1008895937332641822) (lf 1153049061109858372) (lf 47832446984199)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 9298239977124063477814) (lf 6510321693) (lf 6510321693)) (node (lf 25636487230) (lf 9002677715489687502856) (lf 25636487230) (lf 25636487230))) (node (node (lf 532509) (lf 878307492533633076) (lf 532509) (lf 532509)) (node (lf 12953575599) (lf 864785690750451752) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 747682759421771784) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 6125057699778824273932) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3490139) (lf 9003056024455457079316) (lf 1105927)) (node (lf 103915460010125) (lf 1135024766928781398) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052438445024641036) (lf 8855337969871575646252) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584210991) (lf 1071946881670430756) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154370575) (lf 810737553593761820) (lf 9003056034351061729318) (lf 3154370575)) (node (lf 6936804533563976614036) (lf 7379517370382741323804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540278906820018198) (lf 7527136372163099492404) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1103514964915290292) (lf 138004548681836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145171) (lf 109962102112296) (lf 9076861042636729712710) (lf 118209782145171)) (node (lf 1548467) (lf 8855220868584682405918) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 8265105220901695832128) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 1153012773199069192) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 864791188510081078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 954862082686615592) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1098963530357309448) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 1153022669072302092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 9076870023447705403414) (lf 11208351879)) (node (lf 16040452263) (lf 7379409283991684235292) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 7084360467899201519662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317723713644) (lf 1071947981182058534) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 3422740499) (lf 963877533110681628) (lf 1044949475108126776) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 8855337961075482624028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843415) (lf 8265096207105371308084) (lf 1843415) (lf 1843415)) (node (lf 135805122822326) (lf 140754334580840) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 237595) (lf 864785697394393132) (lf 1108019662711341172) (lf 237595)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 9298239987019668127816) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 9076689871766028861448) (lf 3457297) (lf 3457297))) (node (node (lf 127005875298439) (lf 954868685058244672) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 954873077803057192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 1062934733606715404) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440955) (lf 9076861010750892507148) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1153022669206519822) (lf 1597575)) (node (lf 3154485291) (lf 954875276826345539) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 7822203208151649861676) (lf 14027399367) (lf 14027399367)) (node (lf 68726792478765) (lf 1130512368053829652) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 3506553) (lf 1071971071530221604) (lf 13624254603)) (node (lf 12282405043) (lf 6641602571436743295004) (lf 12282405043) (lf 12282405043)) (node (lf 131956429430984) (lf 8855301942174068244526) (lf 131956429430984) (lf 131956429430984)) (node (lf 17248952529) (lf 1130512371275055172) (lf 17248952529) (lf 17248952529))) (node (node (lf 12147990677) (lf 864777994370547742) (lf 9002902928456405270596) (lf 12147990677)) (node (lf 1515577) (lf 819741997224230942) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 7896125297933001785398) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 8559919828922833928200) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014031999119) (lf 954858784151855150) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 9298077834343338311710) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 9298240000213807661152) (lf 7852630117) (lf 7852630117)) (node (lf 3178785) (lf 7231763265011608305676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 1153052356020912142) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 1080980469741125716) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560226109437932765320) (lf 8855256905078282829868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 747687708499165220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 3506559) (lf 8707691956389057855526) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 7895990175650529263644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 9298122879135705120814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 1044943975603830854) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777044238822162438) (lf 1080950779504255006) (lf 1153055658179723332) (lf 10256777044238822162438)) (node (lf 105565532897460) (lf 7895981169550786134046) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 8265042170506912530496) (lf 8389369933) (lf 8389369933)) (node (lf 141304224555201) (lf 6789140484234552836104) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1297089473536049180) (lf 954862087988478004) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819226783) (lf 963864884028997672) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 882790748243132424) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 8560027917512914272268) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 9076897043945958047764) (lf 4764803079)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285601103884) (lf 8265060173910305767468) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 909359) (lf 1130538757407031332) (lf 909359) (lf 909359))) (node (node (lf 86871016292486) (lf 864776894858919964) (lf 1153051258119880742) (lf 86871016292486)) (node (lf 9002857884217955877012) (lf 8264961085922410414108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 8855301945472603127860) (lf 14430134423) (lf 14430134423)) (node (lf 974963) (lf 138005219770486) (lf 974963) (lf 974963))) (node (node (lf 7896026205551422750854) (lf 116553870016547) (lf 1153056757825585222) (lf 7896026205551422750854)) (node (lf 1564851) (lf 7379508364282998194206) (lf 1564851) (lf 1564851)) (node (lf 123160269340830) (lf 9298167925027583557696) (lf 123160269340830) (lf 123160269340830)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 954863182198366262) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 954863182198259752) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 140747891343368) (lf 16040911047) (lf 16040911047)) (node (lf 3473717) (lf 8707754992490189996044) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 936839992964333604) (lf 13356032135)) (node (lf 131403384971407) (lf 8264852999531353325596) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 7896017207143898185774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194349) (lf 140748629696550) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 1107999869891428408) (lf 14161207443)) (node (lf 105015777091751) (lf 8265060165114212745244) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745097) (lf 8855401024664405458996) (lf 1745097) (lf 1745097)) (node (lf 7986815033) (lf 1108015258624950299) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269907) (lf 954857684640227372) (lf 1153051262549065832) (lf 1269907)) (node (lf 4094074925) (lf 7527136360068471586846) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 9298113888429124780108) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 1071971069651173384) (lf 3293461) (lf 3293461))) (node (node (lf 1035927981061849222) (lf 963875879145463872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839069255) (lf 1135017065582231592) (lf 5839069255) (lf 5839069255)) (node (lf 1080992019110461640) (lf 738675560569667598) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 1153055654421626892) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 8560027918612425900046) (lf 155655)) (node (lf 31338833174537) (lf 1080969474624847936) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 963886874261880872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033566408) (lf 1044920335231418382) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 4899020805) (lf 3441009) (lf 936849888569131044) (lf 4899020805)) (node (lf 16174817455) (lf 810733698323644444) (lf 16174817455) (lf 16174817455)) (node (lf 183623408467982) (lf 7527091332868290822190) (lf 183623408467982) (lf 183623408467982)) (node (lf 17248952559) (lf 138002669436984) (lf 17248952559) (lf 17248952559))) (node (node (lf 29139004465157) (lf 1135014318951071772) (lf 9076843020541638803512) (lf 29139004465157)) (node (lf 100617327796375) (lf 8855392004271011168284) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 7379562420672666271798) (lf 761883) (lf 761883)) (node (lf 206716105719864) (lf 1130538762373087342) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 6241361933) (lf 1080958476085649452) (lf 1153055660595642472) (lf 6241361933)) (node (lf 8389107741) (lf 9298023791147809767454) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 9298167931624653324364) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9076842994153359736840) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1044949472289554446) (lf 1597587)) (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 7822230229749414133804) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 1130494776001740822) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3020005387) (lf 3391869) (lf 8781695104366632828964) (lf 3020005387)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933395) (lf 9298059828740921819182) (lf 5704933395) (lf 5704933395)) (node (lf 13651122103080490516530) (lf 1062957274601717828) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 99516339626117) (lf 918841536971112478) (lf 1071971073677705284) (lf 99516339626117)) (node (lf 4362543159) (lf 963857187447570462) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 8855392018564662329398) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131196) (lf 6124958618387998687240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140077751713934) (lf 1080971124630487086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 8265105202209998159902) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1130481580922486792) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 8781289767206029213708) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 936849887495389204) (lf 13221568645)) (node (lf 130303739125901) (lf 1008923975214694486) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 7896071249239915102252) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 891802896575283236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046286980775231620) (lf 89620666974236) (lf 936856485773213734) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 7379508363183486566428) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 7379517383576880857140) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 1130537660177088582) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 94568939094056) (lf 1098992671576195142) (lf 10671546503)) (node (lf 516147) (lf 6715398556030482104350) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 8265060184905422045248) (lf 16980386013) (lf 16980386013)) (node (lf 1157563658807279808) (lf 1153011673687425032) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351843) (lf 1008905279020490804) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 918829986595848232) (lf 17248559295) (lf 17248559295)) (node (lf 7986864231) (lf 138002669043720) (lf 7986864231) (lf 7986864231)) (node (lf 3506477) (lf 6789149493632830849036) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 8560117995003019984918) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 1135039060579942512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871693) (lf 8265105209906579554348) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 1130511269750145062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1006739465) (lf 918820090991370268) (lf 1153056755678101542) (lf 1006739465)) (node (lf 65424767508519) (lf 7896071240443822080028) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 8855337974269622157364) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 1130533264412213352) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237129) (lf 123151745310760) (lf 140753059315816) (lf 1237129)) (node (lf 1466523) (lf 8855247890182446678046) (lf 1466523) (lf 1466523)) (node (lf 141302345490641) (lf 8265096218100487585864) (lf 141302345490641) (lf 141302345490641)) (node (lf 3547567) (lf 1153022668803866632) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1080963973643788342) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 900825483422728232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 747682759690207244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 1098992667683880972) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1153011674090078222) (lf 1138821)) (node (lf 57728185999397) (lf 918844288233209928) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 1008923970718318632) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 1130534357884059662) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3391859) (lf 9076626836764408348708) (lf 13490004101)) (node (lf 131954281660588) (lf 918820090991149084) (lf 131954281660588) (lf 131954281660588)) (node (lf 123709085556937) (lf 8855256906177794457646) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 1130533261190987832) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182981046450943836164) (lf 783715955963707422) (lf 9076870042139403075640) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 9298122869240100470812) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 8265006136212335362102) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 140753864188020) (lf 2056427) (lf 2056427))) (node (node (lf 990878240020267148) (lf 1135014320024813612) (lf 1153055660864077932) (lf 990878240020267148)) (node (lf 16980123837) (lf 8265042151815214858270) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 9298122900026426048596) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 9076870015751124008968) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 140751448162318) (lf 1409359877)) (node (lf 1417261) (lf 1135019264605519939) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 9297969755648862617644) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 138002669158422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167751181) (lf 3506557) (lf 9076861023945032040484) (lf 5167751181)) (node (lf 31339638464533) (lf 9297933718055750565916) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 9298077843139431333934) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1107993270875504708) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 963859941058854942) (lf 8707908145663846449220) (lf 47830836371475)) (node (lf 3825639465) (lf 6420241643651337650206) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 9298122883533751631926) (lf 6510321749) (lf 6510321749)) (node (lf 25636552814) (lf 8781289765007005958152) (lf 25636552814) (lf 25636552814))) (node (node (lf 532511) (lf 878301994975412276) (lf 532511) (lf 532511)) (node (lf 516143) (lf 9298167906335885885470) (lf 516143) (lf 516143)) (node (lf 15638241445) (lf 1130485978969063432) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 936830095748923404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 936857584076898324) (lf 11074183301)) (node (lf 12684992653) (lf 1080981565829988419) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710733) (lf 7822320301741961707564) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 1044925283906158628) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154370575) (lf 878296495806578716) (lf 140751448358950) (lf 3154370575)) (node (lf 134702591025301) (lf 8855247889082935050268) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 8855256909476329340980) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513980628) (lf 127557308735592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642887) (lf 100066497314856) (lf 9003056051943247773766) (lf 14429642887)) (node (lf 352283) (lf 7822203200455068467230) (lf 352283) (lf 352283)) (node (lf 14832803997) (lf 8265096213702441074752) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 8560036922513145774088) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 864790088797028392) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 1130533257969762312) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 936849886958518284) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 140751448227862) (lf 11208302727)) (node (lf 16040452267) (lf 6641539521041959993372) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323533) (lf 9298167914032467279916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 1130531060959739942) (lf 1974385) (lf 1974385))) (node (node (lf 149534520999944) (lf 954870333855924252) (lf 1153029269094957112) (lf 149534520999944)) (node (lf 93696104730989123407855654) (lf 7822320292945868685340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101255893) (lf 8855355988668131672116) (lf 15101255893) (lf 15101255893)) (node (lf 135805928259766) (lf 1130537662458789992) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1515669) (lf 783720904101576748) (lf 1099009164921700462) (lf 1515669)) (node (lf 2056347) (lf 7527091324072197799966) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942032) (lf 9298122893429356281928) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293449) (lf 1153029265873731592) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120685952352403462) (lf 918839888039215168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 1008911876090232872) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161893) (lf 114359612309516) (lf 7584161893) (lf 7584161893)) (node (lf 3277113) (lf 9003056020057410568204) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8560117990604973473806) (lf 1138823)) (node (lf 10920940896786378440740) (lf 1080973874818842696) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912455614661) (lf 1135030259721961512) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930667) (lf 1130494775867523092) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 80396297311661228071944203) (lf 3424633) (lf 1153030367264423972) (lf 80396297311661228071944203)) (node (lf 3691421747) (lf 1080949679992406044) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 7822284274044454305838) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303419314385) (lf 1130538758749208632) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408787) (lf 878300893987373086) (lf 1153056756886061112) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 774706000279437342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 7896107283534492270646) (lf 1810587) (lf 1810587)) (node (lf 1711436585662906428) (lf 5460866824533992112136) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1302559) (lf 864786796906020910) (lf 1153056760509939822) (lf 1302559)) (node (lf 12684992669) (lf 7896125284738862252062) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 8855446079352376918102) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 6051171644292049518604) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 9076861011850404134926) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 1008922875703066708) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027399305) (lf 7822239236948668891180) (lf 14027399305) (lf 14027399305)) (node (lf 132507057627309) (lf 1130534358420930582) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835723) (lf 3408255) (lf 1153056755543883812) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 7379481341585722294300) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544200348022960848916) (lf 9298113871936450363438) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7852679253) (lf 114362497417243) (lf 7852679253) (lf 7852679253))) (node (node (lf 10256632915856606773254) (lf 1008893184392585246) (lf 9076861041537218084932) (lf 10256632915856606773254)) (node (lf 12416639157) (lf 7379472335485979164702) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 7527172407557188288576) (lf 6241820749) (lf 6241820749)) (node (lf 210014640652350) (lf 6124994647185017716744) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794653) (lf 900827139937992756) (lf 794653) (lf 794653)) (node (lf 12953575583) (lf 900814488306286632) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 1130494775062216712) (lf 16443547845) (lf 16443547845)) (node (lf 3375401) (lf 6789140486433576091660) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9076843000750429503508) (lf 1006706695)) (node (lf 130303739076749) (lf 1080987066810892384) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 9298059827641410191404) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584210991) (lf 1130534359360454692) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 9076843010646034153510) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 7527091322972686172188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1540295949585891350) (lf 7822284277342989189172) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9298262528114529304756) (lf 130855843250203) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171532423) (lf 109964249595944) (lf 1153051260267364422) (lf 118208171532423)) (node (lf 1548459) (lf 9297942726354516951070) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 8855401031261475225664) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 7231952413996934955016) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 878307492667850806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 1008905279020367912) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 1130537656016338952) (lf 15638257863) (lf 15638257863)) (node (lf 3375413) (lf 936856484028383244) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 9076897045045469675542) (lf 13355835527)) (node (lf 12819226767) (lf 7526983236581629083676) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 7379508373079091216430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317723713640) (lf 1130534359494672422) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 1062963873617641528) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 9298059818845317169180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761481) (lf 8855392017465150701620) (lf 1761481) (lf 1761481)) (node (lf 1112522164304265398) (lf 1071986464089030764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 864785690951942188) (lf 140753864622196) (lf 253979)) (node (lf 4362575917) (lf 8855256897381701435422) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 7896161338824648720460) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 1153030365385375752) (lf 3178773) (lf 3178773))) (node (node (lf 819750800901554310) (lf 954868679756505152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 963880277192015912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047028777) (lf 1071941932861472780) (lf 7047028777) (lf 7047028777)) (node (lf 3473723) (lf 1153051256375050252) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 936856484162600974) (lf 1204363)) (node (lf 3154468875) (lf 954875284275494988) (lf 3154468875) (lf 3154468875)) (node (lf 128107132035271) (lf 8264925065921484406828) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 138002669142036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3539321) (lf 1098992669294493732) (lf 11476787339)) (node (lf 12148170899) (lf 6715389547731715719196) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 9298023799943902789678) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107210014928) (lf 114362363895876) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295474325) (lf 878307491057238046) (lf 9076689904751377694788) (lf 14295474325)) (node (lf 35737953558581) (lf 864777994169024542) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 8265060179407863906358) (lf 1826971) (lf 1826971)) (node (lf 141304224719069) (lf 8707493781512778776584) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 855771350710796430) (lf 963865983540813870) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 7896161313535881281566) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 138005084799003) (lf 7315693637) (lf 7315693637)) (node (lf 3211553) (lf 7305550241306580729868) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 9076897040647423164430) (lf 4630814725)) (node (lf 11611234469) (lf 1080980466318344259) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 9297978762848117375020) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 1130494776941264932) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 774704907278172292) (lf 3539327) (lf 8781478932684030279718) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 8264925057125391384604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509764628) (lf 8855446057362144362542) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852564533) (lf 1130531063107223622) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777044239291965446) (lf 1080971123556745246) (lf 1153056757691367492) (lf 10256777044239291965446)) (node (lf 516157) (lf 8264916051025648255006) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 8855337980866691924032) (lf 6241755165) (lf 6241755165)) (node (lf 141303419248833) (lf 7305649318299359805448) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 303139) (lf 954870335466537012) (lf 303139) (lf 303139)) (node (lf 864796144030826654) (lf 1008900880973791272) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449944167) (lf 1130511267736879112) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 8781388846397831544844) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543626759) (lf 3473761) (lf 1153055654958497812) (lf 1543626759)) (node (lf 61026049777679) (lf 1135030259721961539) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 7896161321232462676012) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192090799) (lf 140748495478820) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95667109314694) (lf 878307490923020316) (lf 9076870032243798425638) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 8855256896282189807644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038151) (lf 9298023803242437673012) (lf 14967038151) (lf 14967038151)) (node (lf 7986896983) (lf 17181573147) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659209) (lf 116559171977256) (lf 1062977069367787624) (lf 10134659209)) (node (lf 1564843) (lf 7527082316872943042590) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 9298239982621621616704) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 8707691939896383438856) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682631049378) (lf 963877534855512118) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 963870381587218472) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 140754333794312) (lf 16040911015) (lf 16040911015)) (node (lf 3506485) (lf 1153030365653811212) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 8560036937906308562980) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 8855148809891132719132) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 8264952088618760306734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419363561) (lf 140754334040102) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 1080949679992627228) (lf 140751448506424) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8855355975473992138780) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843401) (lf 9298122882434240004148) (lf 1843401) (lf 1843401)) (node (lf 7852597305) (lf 1108015261108060268) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269899) (lf 963864884029186092) (lf 9003083092232709718120) (lf 1269899)) (node (lf 4094074909) (lf 7822284265248361283614) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 8265105227498765598796) (lf 1925351) (lf 1925351)) (node (lf 3162391) (lf 1107999866670202888) (lf 3162391) (lf 3162391))) (node (node (lf 8486322024707295297670) (lf 963877535526600768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 954875276826345512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957033582820) (lf 828747553117241358) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408193) (lf 1153056753933271052) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286739) (lf 3195205) (lf 8781388847497343172622) (lf 286739)) (node (lf 57728185999399) (lf 1135012670153392192) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 1008922871206674472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 1130531059349127182) (lf 7449976939) (lf 7449976939))) (node (node (lf 4899282953) (lf 3457393) (lf 8560118002699601379364) (lf 4899282953)) (node (lf 16174817453) (lf 819740897712603164) (lf 16174817453) (lf 16174817453)) (node (lf 183625824419854) (lf 7822239238048180518958) (lf 183625824419854) (lf 183625824419854)) (node (lf 16175194321) (lf 1044936279022436408) (lf 16175194321) (lf 16175194321))) (node (node (lf 46731190509573) (lf 89620801191966) (lf 1153049060304551992) (lf 46731190509573)) (node (lf 135801968418983) (lf 9298113862040845713436) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 7527136373262611120182) (lf 680011) (lf 680011)) (node (lf 206715971502136) (lf 140754334629998) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 85837127663780156267462668) (lf 1080971124496269356) (lf 1153056760107286632) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 7527172388865490616350) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 9298239989218691383372) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 1153049057083326472) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 1071971070053826574) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1080976068271767619) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 7896017206044386557996) (lf 14027399365) (lf 14027399365)) (node (lf 110016824868412175078228012) (lf 1130504671606538262) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5167489035) (lf 3416479) (lf 9003056033251550101540) (lf 5167489035)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 7822338317239982850094) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 1130533261996294212) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 954852741804097566) (lf 1098992671441977412) (lf 117110136348821)) (node (lf 3825655849) (lf 1008893184392364062) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 9298113876334496874550) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345000124) (lf 6789041405042750504968) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253981) (lf 1135002774548742190) (lf 253981) (lf 253981)) (node (lf 4228309023) (lf 8855401012569777553438) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 698139315229851656) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 1152999579327774732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 9076626827968315326484) (lf 10000375941)) (node (lf 12684992677) (lf 1008923970718318659) (lf 12684992677) (lf 12684992677)) (node (lf 1053954476615417994) (lf 8265006130714777223212) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007367613317292) (lf 1130512369127571492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828892453707908) (lf 107212853018652) (lf 936857585284857894) (lf 918828892453707908)) (node (lf 134702859493557) (lf 7822230220953321111580) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002017000365523092) (lf 7822239241346715402292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 1130538759688732742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282224791) (lf 107213926793256) (lf 1107999870830952518) (lf 12282224791)) (node (lf 516139) (lf 7084333437505344225310) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 8855355995265201438784) (lf 15101304989) (lf 15101304989)) (node (lf 141303352131776) (lf 6789149491433807593480) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 963865983540641832) (lf 12953559225) (lf 12953559225)) (node (lf 7449927751) (lf 1044920334828765192) (lf 7449927751) (lf 7449927751)) (node (lf 3522861) (lf 936839991353720844) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 1044949472826425366) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 711654505716105244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 8855401020266358947884) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436268718) (lf 1130512369261789222) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 122893) (lf 918841536836894748) (lf 7305793459875714990136) (lf 122893)) (node (lf 65424767508503) (lf 8265006121918684200988) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 9298059832039456702516) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 1071984265065775208) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515671) (lf 123158389325864) (lf 1099008065410072684) (lf 1515671)) (node (lf 2056371) (lf 9297969747952281223198) (lf 2056371) (lf 2056371)) (node (lf 15101305041) (lf 8855392028460266979400) (lf 15101305041) (lf 15101305041)) (node (lf 3383707) (lf 936856483759947784) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 1135007172595253302) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 918839882200645672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 828747552983023628) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 1107999866938638348) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 6789149494732342476814) (lf 1204357)) (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1080981565829988392) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1130537656418992142) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960357789828) (lf 3252619) (lf 1153022670682914852) (lf 109960357789828)) (node (lf 16107700398) (lf 954848888546983964) (lf 16107700398) (lf 16107700398)) (node (lf 132505178579145) (lf 9297978763947629002798) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347153) (lf 1071957876786708536) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981059645083369476) (lf 878297595452440606) (lf 1153052358839484472) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 8855446047466539712540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 8855301946572114755638) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 140754334679156) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 810743601377476654) (lf 1153056760375722092) (lf 990895282651873428)) (node (lf 12685058221) (lf 8855337962174994251806) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 8855446078252865290324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 9076897037348888281096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 8781695092272004923406) (lf 2483101701)) (node (lf 59926403964965) (lf 1135019269370642508) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490495625) (lf 7084369473998944649260) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 1044920335768289302) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217805837) (lf 3539325) (lf 1153051257985663012) (lf 42334217805837)) (node (lf 64325255864357) (lf 6641611578635998052380) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 7896161322331974303790) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1130538759554515012) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984211) (lf 963857187447791646) (lf 9003056050843736145988) (lf 47832446984211)) (node (lf 4362543145) (lf 6641602572536254922782) (lf 4362543145) (lf 4362543145)) (node (lf 6510321741) (lf 8855446061760190873654) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652350) (lf 1152999579059339272) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794655) (lf 864790095440904244) (lf 794655) (lf 794655)) (node (lf 516127) (lf 9298239963929923944478) (lf 516127) (lf 516127)) (node (lf 16443613413) (lf 738675560167014408) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 8559955859918876213260) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1044949472692207636) (lf 13221666949)) (node (lf 15906349229) (lf 1135024764781297750) (lf 15906349229) (lf 15906349229)) (node (lf 59928551661581) (lf 7896107278036934131756) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856897071) (lf 1062939682415673380) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253967) (lf 783715955829489692) (lf 8707908129171172032550) (lf 253967)) (node (lf 134702859460773) (lf 9297969746852769595420) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 9297978767246163886132) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 138004280246376) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429905047) (lf 107214597963816) (lf 9076843028238220197958) (lf 14429905047)) (node (lf 11584834534455200006170) (lf 7895990176750040891422) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353229) (lf 8855392024062220468288) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 8707610875103090622472) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 1135014320561684532) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 900818886352863272) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1071941932593037320) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 8707691942095406694412) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 8781695096670051434518) (lf 13355786375)) (node (lf 12819226791) (lf 6715326497336932417564) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 9298239971626505338924) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 1062940781927301158) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 963859940924637212) (lf 936857586492817464) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 7896107269240841109532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761493) (lf 9298077846437966217268) (lf 1761493) (lf 1761493)) (node (lf 135805928128694) (lf 1108013062084804712) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1515657) (lf 810742501865848876) (lf 1108016364176457838) (lf 1515657)) (node (lf 9224227824150015983770) (lf 7822239229252087496734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 8855446071655795523656) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 936857583271591944) (lf 3326217) (lf 3326217))) (node (node (lf 100617059360903) (lf 918839882200670272) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 1135012667535654952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7584161865) (lf 138002669076492) (lf 7584161865) (lf 7584161865)) (node (lf 3359035) (lf 1153049057351761932) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 8781478919489890746382) (lf 1204359)) (node (lf 10920940896786378424328) (lf 1135017070347386952) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13490512069) (lf 7379481350381815316524) (lf 13490512069) (lf 13490512069)) (node (lf 62129722712141) (lf 1130504671472320532) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9597722763) (lf 3449251) (lf 1044949473765949476) (lf 9597722763)) (node (lf 7717953587) (lf 1134992876326158364) (lf 7717953587) (lf 7717953587)) (node (lf 131955422757064) (lf 7896071250339426730030) (lf 131955422757064) (lf 131955422757064)) (node (lf 17248952553) (lf 140754334187576) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516339626131) (lf 819741998096760862) (lf 936857587298123844) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 783713199668396062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 8265042165009354391606) (lf 1827027) (lf 1827027)) (node (lf 1711436585126035516) (lf 7305541231908302716936) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 2080563215) (lf 864786790463569966) (lf 1153056760912593012) (lf 2080563215)) (node (lf 16980091053) (lf 8265060166213724373022) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 9298167937122211463254) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 6124958620587021942796) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1153051256509267982) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 1008922871206674499) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035209) (lf 7896026213243641315372) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 140754333909014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049477) (lf 3441023) (lf 936849888703348774) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 7527055294175667142684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 8265105211006091182126) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679221) (lf 114362498113606) (lf 7852679221) (lf 7852679221))) (node (node (lf 10256777031044682629126) (lf 1008913529518686238) (lf 1153051260133146692) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 7527046288075924013086) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 7822320312737077985344) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686305) (lf 7305586267904576503816) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6510092317) (lf 918833290969448500) (lf 6510092317) (lf 6510092317)) (node (lf 12819292335) (lf 918828887084204072) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 828747552714588168) (lf 16443547813) (lf 16443547813)) (node (lf 3408169) (lf 7305649320498383061004) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 1080987063388209219) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 7822338316140471222316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 909419) (lf 1098968476816801819) (lf 909419) (lf 909419))) (node (node (lf 96217938911367) (lf 878301993364799516) (lf 1153049059096592422) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 7822239228152575868956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 7896071253637961613364) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1135041811574325428) (lf 138004682899566) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782210711) (lf 112155286634531) (lf 9076897071433748742214) (lf 118209782210711)) (node (lf 1548443) (lf 6715425577628246376478) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 9298122889031309770816) (lf 15101321375) (lf 15101321375)) (node (lf 3318163) (lf 7305739390291907379208) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 900819991971561526) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1135006070465789992) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1107970729612066824) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 9076680866765797359628) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 1153056754604359702) (lf 11208417415)) (node (lf 16040452239) (lf 7822131141761518780444) (lf 16040452239) (lf 16040452239)) (node (lf 8707800064226900869260) (lf 7527082325669036064814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317723697256) (lf 1130537658029604902) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 12013707411) (lf 1008892084880957468) (lf 1071971072872398904) (lf 12013707411)) (node (lf 101717107957927) (lf 7822338307344378200092) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239497) (lf 9298113875234985246772) (lf 15101239497) (lf 15101239497)) (node (lf 7986913385) (lf 1130534364192292972) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286299) (lf 900827139401121836) (lf 140753998839926) (lf 1286299)) (node (lf 4362575901) (lf 9297978755151535980574) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 8265096220299510841420) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 1044949471886901256) (lf 3195157) (lf 3195157))) (node (node (lf 1035927981531652258) (lf 954870336271843392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 1008916274136809512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807456308923179341512744) (lf 140746883817484) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 9076870017950147264524) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 9076680867865308987406) (lf 1335435)) (node (lf 7181033515) (lf 963882476215304259) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 7084360466799689891884) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 1130531059751780372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3187075) (lf 1107999868549251108) (lf 13624270987)) (node (lf 16308936883) (lf 7084324429206577840156) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 7896107279136445759534) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 138002669535300) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 900809546275553310) (lf 1153030369411907652) (lf 12147925125)) (node (lf 31339772813353) (lf 900806791724859422) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 8855355989767643299894) (lf 1728715) (lf 1728715)) (node (lf 141304224719037) (lf 8781280757807751200776) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999886538786652302) (lf 1008901984982138926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 8265096195010743402526) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 698134917183275016) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 936826797213990924) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 1153055654555844622) (lf 9463472261)) (node (lf 11611234445) (lf 1135023665269669972) (lf 11611234445) (lf 11611234445)) (node (lf 630859) (lf 7379562415175108132908) (lf 630859) (lf 630859)) (node (lf 9298240007368016167084) (lf 828752501791981604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918820095354028164) (lf 734173611149213724) (lf 9002839861568947552294) (lf 918820095354028164)) (node (lf 101716973740197) (lf 8855220867485170778140) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443416773) (lf 9298167915131978907694) (lf 16443416773) (lf 16443416773)) (node (lf 7852433461) (lf 1062958374113345606) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 1134996726899245086) (lf 1044949476047650886) (lf 10671546515)) (node (lf 499763) (lf 8855211861385427648542) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 9298059838636526469184) (lf 8389369885) (lf 8389369885)) (node (lf 141304157569248) (lf 936838891573641224) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 319523) (lf 963869282075697204) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 819750793317302312) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 891797947497889800) (lf 7986815079) (lf 7986815079)) (node (lf 3391789) (lf 9002749775282748817420) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1153056754470141972) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 1135030264486920288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082829) (lf 8265096202707324796972) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058031) (lf 140754334023716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95668115988618) (lf 900809546141335580) (lf 1153052357631524902) (lf 95668115988618)) (node (lf 1499191) (lf 7379562406379015110684) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 7822320306140008218676) (lf 16577716439) (lf 16577716439)) (node (lf 7986896951) (lf 17181573275) (lf 7986896951) (lf 7986896951))) (node (node (lf 12416376981) (lf 116561319460904) (lf 1071984268622545000) (lf 12416376981)) (node (lf 1564827) (lf 7822230222052832739358) (lf 1564827) (lf 1564827)) (node (lf 23623114844) (lf 7822338331533634011208) (lf 23623114844) (lf 23623114844)) (node (lf 3449251) (lf 8781478916191355863048) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 1008906383028650038) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1008906378532012072) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 698136016963354636) (lf 16577781959) (lf 16577781959)) (node (lf 3522869) (lf 1044949472155336716) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3285391) (lf 8707610890496253411364) (lf 1122313)) (node (lf 8781505959233624260750) (lf 9297870667660967264284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449698375) (lf 9297969756748374245422) (lf 7449698375) (lf 7449698375)) (node (lf 132507192074449) (lf 1130511270958104632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 8707908139066776682552) (lf 1220629)) (node (lf 101717107859607) (lf 9298077833243826683932) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159665344712) (lf 8855446060660679245876) (lf 123159665344712) (lf 123159665344712)) (node (lf 206716105818216) (lf 1130538762238869612) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1286173) (lf 1008900885470511148) (lf 9076870068527682142312) (lf 1286173)) (node (lf 8389107765) (lf 7896071241543333707806) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 8855401037858544992332) (lf 1990887) (lf 1990887)) (node (lf 3211543) (lf 140751448113160) (lf 3211543) (lf 3211543))) (node (node (lf 31338833174565) (lf 1008911880586788928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 963882476215304232) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080992019110461640) (lf 1130511268139532302) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473729) (lf 9076473702282449567758) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p38882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c0f5532b87b20ffa994c1bf01e20b8c0f5813b264f1ebc992c87f0f010b7603a840285b30b741a982d8a49f01ec927532389c20ffa36bc6d719ba0e0c60f46d786f20dcc1ba8c2c8da3071402481da8c8f1b5c2bb86d08c87191c2ba8642a643151424987370ad94c7e29d80ad08b6188c98ec239263722ac3e1c8890f854c6635d86bf1aa11f1e40187c6a62f086c13253158b72078a989c6510eb946d629891b4a623025c05e530f8d4e1b3a986c5b50d9d4c2e0568fe083fb0ee41dd81fca36b187c8da53098ca246d2983c3b7061d4c162b993038aea198a980c86d113e4bfe3d580d103d14bf640f88a710554bee0688655204d4bc60568afa8f7f4bc43df50c78b82170c86341d3837a00d411881d2a5f3025c06e52f7812e036297ac09701814bce38487428de7146c1b746ef8dde15fc37952f1914e22d20d1c1790a1a068a977c5e103f94bb632992968fef22f41a788030fed4bae17792e9916e1f9644b87e4a5cf1b8c8b952e587ae16d41fb854d098a466a0d1c0dd034506460bb8190a5c70ecc33152e1812e02fa96fc17d02ee02fa96ec09701b54b6e0e48223004d4b662e88660a5af0b940f552d58032163a969c2730bba1992968c5db0cc14b3e1e8806707f94b3613b80e0a5970a6c1b752c981d63f7a963c6670ed1136e07d84db09594b16450876aa587199c43648b1916222cc41952c19db21bdc76d52bf89664af64548837912e20da95dc3d7085e01141fa52b98b1e1c2c3568528a56f2a2c0da8bf6a56b2c3c0d38baaa56717442fe52b1873e0f0244ac8a90e061d7e3af8894a55f14c438852ad879e0f92955c79f2553227c40852a78a2a149c23a52a585ca2f62951c1bd03a54a861bf8712a53f1c2c3548528a53b1b2c39340c7887e14bc22940c38186003406351d58772475294dc6c70d86163a94cc6e10e59116e1c186230e2d06860bc81a088ab1154281845aa52f14ec30e91b4a52b491c3c952938a2a14340d147298a9e1ca2948c65122e14a3e38487270e521a9c2d7858ea51b071402185b7059607823a8c04f07e11d3e00487510e9d117e04d845f01814a2e8d58856a51316ac1f752678b32074a3bdc3d924cd1d5e3d3810b0eae1dea943c4e108094a160e385d703f14a0e186926ca503027413c80d8a4ff0a8c1b7527d85360c423f6c87f0fd949ae1ec926aa4f70f5c0e28051004d49e616082cf06dd49de4508776a4eb38347058528a4e716e402883f2a4e32154406526f8d320a3a3d0c8a10f4149b635386f0a4d7138c20d8400883b1074934c5d524c1499e271841b08091ea627086f08eb71d6c3d440a182fa0282932c26f04d20dba931c3d9080149861ec8402a3930f64930482da39220b2304c6090cc149862f18402a4bf071c0fe478b8a8e1e2a92ec395031d496e08a8121004d49662c286ce831f15340c7440787b2101a922c3d90bc6101a921c1772489223e0bb9242905322cc414480b90161de643f877890f3223c43c52578d4e1b3292ad2551b3618d463652558c6218ec63547df8a8611d23b2c7650fbd494e3848728a4a32284403524f8bc607ea926c879111e202241fc8b3107d1d863b0882ca497229c3df5249907e22cc451484790c2211a923c75f108548e60bb9238a48b1544921c38b0321490640688550f4d48fe2a7847aa33f15448cf523d8fb2225c3c351a3a346201291cc553247148ee0bc817d01b548e61cc8190a46f079c13352358d760dfc38a52338c1218fa918c6e3245148be90d8672a45b1f6444b88a8a457174c2fd51918dc64642302c5730dd9180e30185730c0948a62f8921ea44f15fc2c28660a44b15cc2ba8660a4471d8c45652218bb21bb23b3c8b10be21d9c4408674a43f1944905921d8cea486e45888b31101486632891e70c3e22ac90bc673110f1d8444351e78702479a90ac3a924270c848ec52118e62483e8d588a2a41b22d48d891f8a417194439651f986fa47e2903c651240d482632883a306ea0cac903d1cf0e6548161b1827ea40702e40c852018392072c1b751ff8e120e5c31d872aa3fb17c433a51fb80d2023c00680daa3f314fc35d87148f0b229c3c251f7914a0f028fac0d703451f5e45387d6a3e70f6c1ee8528a3e31a9c36851ef894212da8f6c4a109a947ae8d98676a3d3187c11c51e78a7e479630f871686ef0de41bb8af4a3c708841c7836ea34f0cac35d83c10e2622968d887fc8ebb0e0c30f86731102220c3b3875d105222948d351e194e62d6c8efc39123bb046c8cd51db8ece20fc26a51d9852a0bba8ebc53f0e2947560bc81470341474e2d485faa3a316d41fa46698f3e199e44f87aa81c3199c2be866881bf037c00a80e0a39f22f48e6c3c110031d9440047d18eca1f428e5c6530dc61cba431c6510dc61cb23a6c74d10c615c28e4c8891171471e1dd828ca38b1ccc8e1c265238322e43e6c8890f9946fe3288732a37b195439951bb84ca22043e4c8b30f9146e607a8026a36f05e40d151b58ce61c5c8d9c8832363229c45251af80d2036a3c7c8b30f1d46b645d879790c21e5a8d5c8b3116146a645888b90ece1d84451882d234f1c5c8d2c503090d468e44f8862a34322c445987faa33f05dc05d878b872a06423b1c7630f1546762c285750732154c8cd818f0e56046c369418f82ee04740c7519b82ee063a8ccc6550ce9) (ReplayFast.packedGroup 6 0x410c2e781bf07a2392c72482df066e0cd417c931125ea0a44144817f0aa21a3412c919b213207b41cc87ad0f6622843fc88650eee206408683fd095e13248f886eb213a166c966539b8b5616a49cd90908807100c79f53a586021bba9c9d39308724e329c9d09327263cfa9cfc07127314e4e8428053272601dc038907b20064db42e7820507a24cc4044825904ba1dbc3b6909b0ff2215434085d110321ec41fe842126de132484f82df0cca16143785393a6da4214029906110f6100c83d5353856212c408752c7899e0b9c9a9487b840a022496382fc880701cc9cc42fd85c64dba052d09705fa3cfc201909705fa029479f480d8d4e1bb2052d093087202941f2c16520c102960478041208603c401f8fb9008a4244014806507a2180c33680e720061a3434093a92132426c83d844f0b3a181c0df83e5101a201442a889f10f61d2c31280a50011100e1ec85d5084a100a9c5c1c7249d4dae1eb83f4a65b15340c6477d8ba617f22b7d37f213111be30085770dd5106644f877c85fb425c17e846f0baa16449c884190add4b5e17181ea8b970f5c025932c859b0b3426186d288df0bf4237939f20f603a407590031f720814842909300b6172c9c5522184d60dba2b7c56f2131172e2c885d32726180484c842d0adf1674848446fa1264db417e856f08de41ec910928488df016c9d24421837e4b5a17ec5cb084211ba17cc2f905fa08fa237c46f273e41ec1029085010203a4801936b21264e2e84f938b273b059c830538b8b9e0f440df82e9099e4d0c40b881510aa21fc3d8878103da04f412c819525ed4dae9b59092a6f70a1406e536b840a42140b393932132174c10290851c963924830937b26d60f1c1e192f904d64eaa9b5c5cf040a42147258e49067605b482180f126d609d49ce938b05214eae1b786af0dd94e762e9828323c6180c35784f50de14dae97b819526d64d1a9bdc0971c96392416f82f905fa08fc9bd83c706de09ac06e537b8ba6173c1e881bf051209640f687ad0f6622843fc886510324b349bd83fca6fb4e740fc442188424e32237c46f00b201549d5907a8b9703ac7dc446f8b96424c9be846f213e4e7c83d93af275a41829d7c5cd037e0ba499781eaa75b17541ec93aca6fb17541ec803126f94eb62109332a757400c9d4c27125094e9e2c08583004d172e02d846f213e4e7c83d93a120c24d74237909f00b64e7c83d85cb274b03a407590031f72025c04481bf0eda21543d881e92747096406e53a187a20ba49a1936f26cb4d9440b539fa50a4e76138939981d2400a237c5d308de4e062d39390a6f3007400780bca65b11c41f9446fa65a4e62231c46f08c614a2996d37920f6016484c936d01121db4996885505be4e029cdc4b121394de69bc9399a1264a1e1ec85d308424a1a9bcc1c70ba64de29cbc6ab06dd4e5645088650ae14e4e2d385d327231a342fe538f838e07ea20cc5d5083216ac300538d8c064e2e34b90a0a59b15dc34f85fd0ae21a0496653898d1a17549c3c5a70bf94b5e2e692d6a70b0c040fd5383879e00c41f353818f624dba9b3c3d726cd4d5e9ab863ca6ff1a9c38d86cca6fb424420c8402a58b4b14403537b89921baa9bcc1f9244348849bbc27126eb426c2409002a6e742749b8c6a70dd54d9e0279366a6df06fc2e781eaa6db00a4018802d2086424426083d70b564d9e21683f4a65b174c2e781bf07a21dac3b7876d265a22843fc88550d02219440c87b121364d9c303869f0ae14d9e1e881bf0b9e07ac1fe82df09921bc2996c5cf037e0f443b5876f0eda22843fc885510ca20643d883fd03d2132412c86f10b0a1a7c3328571259b181c84d522184e64a12863d221218e4b34074840f200601d484950c7a442431c966cf3f26a2427437e9366a18f426402980e9200601cc03a807120f6431c8498209265a227c43685f70cda19bc966909aa65b0f440df90610f562044996934d07fa0b7c84f936b89921bba97fc1bf25fd4da6005801b0b6a12fc1fa5221a132014c84892211e7e00c420880e9200601cc03a807120f6431c849906104124d0430b423f849a08fc1b75327a4a2204a910d221212200ec821805300da01bc863806b20c241ec00180692006065c993816921094c9e0df82e3040e04d499381eaa4434244037909300d2400c036907b00d64184863909900a64884103936782de42129b2c8550f614c0628c8472a44306fc9808617837e102c1e785f70cda19bc84d92210f5a1ecc45087f910ca201c40c83e507fa4d0c30b84c9213e15c42ec869f0dd548860df81eb269a07a416f909f04b2176491093638b0a198a9b0c25101821124238909100620f929afc00b002a164c84c859704a2424423880c0a6bb00b482180f5006242441eb93490052392c72480e92006025c01381cb039206241b7819b04ea4bda0c4c24d03124c429adc71b26b318fc9abc5850d994d5696e9002a39301ec8e45353a6864d169a2813aa6a316d425f92baa3a30f5c8e8534f80ae04ec0018088a69b0ba499a534b8b2e42429a4c02f00563ee29a3c3d107fa04dc9a2d32510294d0e2e584cf07f94d06438933f81124cf642a876c862f177c0378404862b0c541ad8316a67700fc97a53398b52180299bc6cd053e191a99ac1bf26594cce2718404a66306fc10281e9265f4b1c044532d8b86)) (q (ReplayFast.packedGroup 6 0x7e21f2c00d014b09c406e40038802424c1f2806720f60294001816310e64212450c13f004d100600180a500d60f6421184e308011dc603681c704e207e2052c8a100060294036906100ca1dc484948a18006029403683e50ee3178c2119260814b1dc4830907b210a029403183e500060c5c966487b8bb6498218bc42307b2138418b487390e602922e5c5b10b950f961f2816b00051ece3fc87b290e71bec84f85e109ca4e7a408c2071021210e2228478900f060408547818bb21baa3b8c16f00050f9e96185f687cb000c0b79085014a424c00183e5081642449a8938487cb000c1f383e48c2f142c42184d487eb003406e43e7a10a410c849800301e2185c84f83e720f601b41fa43e7814a081c1f343f5a12617841fa461787a24b1a1fac1c7273607e21f3c0a50b820f4400193a110221bf484f87ad0f66427445087f926a2201c43990910b2e00ec30b83e7213212bc9bf90a0849f147c2754003814a3cfc0018211210a093c02d93672125093e79f80a50006082483d824f038e01ec2f1937c849f029479f90930006082483d81c70422421412782ff00ee0fd21ffc1c7060217840fb424f849e41820fdc1c703f607e417b9264849f3cfc05280030422421443d9093049e1dc41ff909e8ee3029479f8003041241ec03990030016103c1e8934310262284072880726c23ee21ffc0a51e7e000c104907b038e084497f9084849f3cfc07880a52126103c1e88003041241ec0e38211210a093c84f9343099e205443f878102760b7c1fac1fb03ea17749bb424f838e1dc2001cf3f014a000c2048411081e424484983d7049e014c02c805720f641842f19332849f3cfc0528003082242441eb840f2126102412784c1009e0fd42b985b5213a0ffc2709346849f3cfc05280030822424420790930812093c27183d72719093e79f9043014a000c207909308124184078909b0992138484f824f02761e0443f87af266a472483d509b814a3cfc001840f212610448488409249e01d49b49003213a165484d524f814a3cfc001840f21261024208909107ae1002863c5df2645426e86380e50b62172c7dc4e4b90b220d645388349c934a7c29480fb09591eae13892f88adf01ec92242c7a6c61baa127c2df05d24e2c83d4003814a3cfc12784c90006138484f84e320c21bec8428e4b1c921bdc850909d058e41ec9a682e90f561ebc44f887f0ed21e049a742c7838e01ec2f1924f03f20bdc93282c70e3e13bc323424f80063cfc2b79367049e41840b3856e8edb12c42dfc3cf07cd093e2df909f1e7e15bc12780a50dee427404492d7005a15fc2b982cd208516fe12780030bbe4b5a127c0a50eda21543d8824f20f64d349a29334849f1dbc3fc88730ed62284403856f00060f6479f80a51c9639240e3807b0bc6101492781f9082e0c0417b827324ca424484f909b079e165c01883e70b7e17dc257866d0cde1bdc84c90a1213a16bc127935a8adf15bc84252d780060f6479f80a5011200c401693492122410c20b84c10ea21014238935f218d07ae0df81ea8adf15bc0014811837e170c96b456f814a1bec84f85df26e5000e79f909300b6000c05285c107a215bc264881107f94bfe18085e103f607dc03993748adf424c001939d0ade427c84980031e7e016c1e893431023204444f876925fd15be84980030ade0c0c377456fa126000c9d2907b20c215bc0018f3f00b64bfe044802d10f705b4821456f814a1db442a87b126524cd2001c0a5210a4e4c83d800320c215bc27292cc8adf4e4c83d90851e7e016c43d876d0ade215484f87b1084121ee842939320f6000c8308f3f00b602942e0935d10f601c44029003113e4bfa43dcf3f00b60f449ae808900164d849a4456f837e02942e0876f0eda1fe442a88730f6207ac0f482df014a1bf49cc909d0bb2426c32a856f0bee12fc9a540039e7e016c1e8887b05c60bf4014800326921eb43d788a110fe201c3c09361026a06540679354a727421405292cd014a17041e88f3f00b64e4c26483fd102a21fc3c08811113e1da440988a1100e071c27285e120c24d3c04482df00524d249b081faa727421405292cd272642129aec05b26b94e7e1869398a5df01dc0e3830d25dd4e6e138937584e64dd29b0cf3f014a00549af9361218d4e6605286fd0de21a9c84e53938bc24dce05286fd26e54dfe2d7937ea6bb4d74044538d80f210029c2c6fd21394d9e02c9367038e41ea9b6c50b1087210c44b884ea6cf016402b907b20c20bfc92753478dee427a9a2d09f26530b7c37747718bc24e1204ac487012a20ac4538770a59b1bec84f456f814a17dc37e85910b2642742b790a0a58b178437551f1805a02228d1d2c50111425e03c93ac89d30f6403c84e9080921de031932890cb1a042ff47ef914221da3bbc5ab0eed029684b80a508124e323bbc4c126cd0be645987ef069d029605282f900de3cfc03a939885f3029484b939302de0be22cdc5d30c0215dc37642f9a12e0be405244038afa17f217ccf3f273e424c201907b1e7e4e4c029800b00fa41841e8936d02da410c07880eb1f720be484f84cf26860ba49a242f982da410c07885cf037e0f442e982f90b36132427784f309ea4d1c30081af273635922cdc5d324da1bc484e85770c0217f4216868d2122426425885a1259a468c1f342f98ba6) (q (ReplayFast.packedGroup 6 0x7840ef82c5057f08f41b7427580123e2477f8efd208643641008205215a44242d681e103be091c11e82bf06de09d41e1926ea75b00247c493ad215a080486c820f22f200247c49043276303a481a53af890240d29d6c0091f124ec488493ad21b208249d753b180123e2410893afa2f209249cd53ad9dfe3bf4129c2530492077c36885730aea0afc0fd9265002a07dc11582fb06dd094e1628252a75700ec15681d4a753018c17181eaa74b20dc28553a38b6e07829d0c29b076e0c4a9cfc57324c14e760a180fca73716b40ef537f8f4221bc2fb475b901e1d6c0ea425384a6076a408c5b903c11d5e3fb872e80131d5c86c929d2312204481a8009273510ae022842b011d00ce2dc81de80131d5c86c806d00123fcc01f808f083e45a2004c75721b24e2c16f806d02d6415c4089035012600cc8b4841f113e023c26480450086053c89a90ad20e20f3c0de805d01e2002409d536f8492077a3abd36f0ead1dfe02181da8eaf1d5c0f28811206a05bc884816520e20c540cb82e316d606741dd80d119051d5e3bf90ad0eae44d42d2816f221207fc0b5905700760ab40ea879f0832204481a805f02ca41c40cb82e302691dfe0b590570eae44d401d83cf081205bc8848811206a017c0df8043011e0594037907122a603c41718197081604d48bc877f0b5a1d3c0ef809304923fca3abc40922d2204481a8757215a400c234939c8eaf05ac82b840922d205bc88493512316011401c85a303fe4dfc8bc85ab0eae219c7f9539d81ce3fca9cdc48122a54e663d0832103a94e4e34d918e90234e4c40880691dfe3bf49cd90ad00864e648bc820721b21dc4138857303ea077c0f0829b048e08f41b783b901bd4e669cc843722d14e6e10681ff22f2410c86c539980d220440478043215a4e648bc904321b207fc9c95399841a4e4e0b79108902301a44089135008a10bc0474811902200a40218041007e42b482b8ff30b4a1d5e0b78165221241c4156818101e21d5c0ea538d8ef21e92408c069011e10244085385808a10c40475373845a0a42408c069102245e421c808e90230f3c9b985971fe600dc0b5816f02ca415c884907101e24e1486c81bf00c620443d692510e9e029e05392aca70b4dbc432537fa6a24df637e918aa6e74dcc8b4537782360e449bac55123354dce034803f086a023a9b7c43522d14d9e20d916888fb170c10481e888ef11dc288847c9167173c0338667274607a213ec27d116504d60788134a50717849414245848a4d963069358a6c71f0c3e9536185360b4a9afc5e103f14d76114858ea6b703f401344c5898a0fda9acc09904554d563778fc0a69f489495946798ba2169c33c85fca69b154499346818d024aca9a5c25905154d261e58290a68f1514391534580c620429a1c54308e50f8e22483e2a66716842df533189824daa996c5190ad94ca62e98600a64f0e2c8cd5323876a067298fc29d01f911be2e9846ea62b1b8484652ff80da023a96bc5d326e14b3615080fca58f4c9c1fe52c38a3e11d294ec06d1c914a262ab819ea50313148e85273963e0c9c5b5526b80de498a933c06f112d09be0ce826f077207d2927c445014139167228e470a5100269928008a4070c9c1968b56a3ff47d42cb803b10de49442df51f58b2e17da8f4d3652125475e2d883f2a33b1a5c30150a18aae46da79fc5470319392613988b38bba07e2453c1a715e1227e2f18404912f1754202488da3e63922444c05926610b1e2ec82c690ff0e0c98f486b8e1a4672434c38323d1219e1eb8f3e90cb01cc04748618ba2219242fc3d126850bf603382fc90ab06f493348538e124a72428c551240507560de81d4830f05cc0c343e3879e0f8a1f4c3cf07d106660ba819883db06fc0f643fd87a20ff20f4c1bf03d1200e1dd91f48fd7200c3f5479990061e623c6c8030f191fce43087f29077218442f482f90c220ea412c861105d1fe643088248eb31fe43ac476f8ff21dba3aac8550ea9205e42a881690472224411481b9112206a3ddc8890f751dce44487728fb3225c3ec47b9912e1ee2352c8a70d491fc645387f08ea7229c3a9481f914e207a3fac8b30fe91f8645987e0853321fc14c474b913e1d2a352c88d0d4915c64358570909f21a42b8484d90ce15c2285c84f0a15212e428850a8feb212c28547f390a6142a3f8c84d0a150d3e3f9834e8fa71fd41a747538fe20d3a14cc7d3053100263a980088e971d2c00447558eaa00223acc7590011427e38d85af26b142762c2863ea13705dc99650998bb64caa849c06726dd0b761ec82dc83fb071c0fe459f838a4c520e9c59f03a5136e1ee84da8e531c24394475187ae1d42848c07924d542161eb92888ef701e43bd507b80e64a023c5c1770f1503f60bd80fc8457072411541f9838e07e20fbc1c703ed111e1ed8446831705dc0c5418d82ee06320c9c1770325078e0e281e283c307140f041dd838a07720efc1c503bd07d60e381f487e30f5c1f843f787ae0fda308c70d0c211c9e38487268e4b1c2439247238e121c8a202c3d908090a960e582a4895b0f7425641db838a076a0cfc179033d06960bc81a4833b05e40ce472b8e121caa830c38523ad0fce1eb83f287df0f5c1f744e98bbe13a2821c0732751400e1eb92729f73153c8ff4f3f88d20fca439c36306ba0c42200c0270b02) (ReplayFast.packedGroup 6 0x6420fdc07924c5066e1d883370799018e0cd806300ce019479a406383363d240318f368337015c02c805b20c504be02181de814f109493340a580e246e2016c5cf03d100ae07b82a4801302948d18277234600ac03a80091f12037404b938c805745a405380091f1200ac856802f268204bc3cf92a3045a02948d19393005904be8a980a5234609f486c85cf00123e2402c93410cce07a412c918e82171d4c3e58264814f00ac856859922f202942c88418805b09dc145402b814a00247c4802b005a102443d9153081e45e48b485d10b5a19fc2ff402d805600b48a980a50bb6101c27a887a805b02940168680812b12c4999402d812a00b40b69056805b025405291a304fa43642e780091f1201649a0802d01121dac3b4933d0cce21c40f48259014e0b2c8c58595025d029e0048f89005a4944162802b23460fd40f04095814a468c13e90d90b9e00ac0048f8900b24d0477f8efd221207ec04a9057005a0224444876b0ed2096492892770cce4aa4162909307fa0b7c26486fd23160bf42cb913500a207840ef82a705820b3c085801d014e066c0ad410b80123e2401691a31dfe3bf4071927b033603bc1b7810b048606047f942fda68202948d1827d21b2173c88480091f12016404a9057005a022499e887111120964097c5f70cda0382053c00d013a49e40f04095a06a4df2015d169014a468c13e90d900ea454c0048f8900b24d04038907126ce45e420782fd0f62424c01580950062109c89a409580123e2420785cf07a201640df93411df602243b5876924a24aa41fe812f084e1d3c89a84410b2e029c9dd402b814a468c13e90d900ea454c2e780091f1201649a0807120e24d9c8bc840f05fa1ec40f4909307a206fc06486491df600ac044876b0ed24aa41fe812f0e9e110410e80eb012900ae0048f89006200ac89a8ff30b72219a17ed34100123e2499e8089006200ac89a93c11fe507ee05291a304fa436483880091f1201649a0910903f60bf43d8933d011200c489a842722d14d9e2d680a5083310649595341a34602940048f8904fa43641009341215909f6039827ca68302940048f8904121a068bc85ad0d014cfe2c286d2a31f45a48c7868301c14cc617c87bd04714a0602481dea34700249d88f88826f16e409b51898d560a92162c5910b7216dc1629134a06b01342db82d103c122ce02583f089bb105c998447d8b7201441fb44198cfa463a17dc0310111094e2c285750da5062616581e0826f01449b540a5814a0bea087c4dd09b214a2052c8b322f202940048f89026e1024207841122d2454c89a804b08d24cfc80183f10b2215cc2da90ad095e13043bd918b005e415c83882b301e2043c0ea413780123e2409b8055206a016486c80530f5504de4599179026e42b42cc93410312454c8c485bd014a00247c480890ed64cf492887a110e221540ea85f7045a19b48b4918f2692442415693ad20ae462c023928126ce15ac89a849d08924ab209bd341014a00247c48137206a0154044813704a640d209bc049038a4d040c4915307b222cc8bc80a500123e2404b8075004e03bc96e8195234602243b48667083211f42648151026e41c28d1c0091f12015c02c907121b20544922447d80ea00247c480dd080e09642f191a284a700247c48055009222cc8bc91890ed2199c12990d904ba11f29a0c18922a600247c48031226a00bc85685b922d24cfe20a8866831300247c4805b231222cc8bc85bd014a0624014804b0092011c89a90ad20ae165c99f93410bed4cfe05280091f12016c99f88b322f2463c3368597014a1e9c9d58855221208b49a451a388fa43620c4d18903124eba129c8b322f23bfc77e824903be094c2db937d221106260048f8922d24f0c8c480091f12016c45991790b7a4f1423f83fd22d2028c0528efb031202243b592510f424f1c89a846925c24bd4116839510aa466c856854d0b720fda0c4d189116645e42de80091f12016c9e283fd08fe45a405180a51df60624940913523464f1a940c42725014f1e2cb93ba831346240048f8900b622cc8bc85bd278a11fc1fe88b322f2462c2ca916901463bec0c4886f24a24eec89a8469084e11ae2608750831322cc8bc918b0b2a46242de80a50bee19b437e918f221206242b583cb09321d24235872aa78b45a40048f8900b6029440c876f011200247c493c3805e00c48569135278316e42138866a77f16ac2148866a77b013c94048678096219a9ddc5bf255a14d425093b988ae4ede411884aa76b0b240f053ad855e4eb29d9c5a525594eb62d181d4a71b03ac7f942fb85f63fca937c6990c05110e2218610a0870a6c18948b38eda45a2087d38d021d1db634c876c84eb02244598768849b16ac216860083f707948849071062a0b8c5ec40a5a31200247c48eff1dfa09d400580a522f20bec7f98049215a080410590d92212175c0fd83c7049a45a434c82908edb10cc30142fb801203ac7c440a5801600340048f890412083c86c90ad00923fcc17d91530902029481a42fb80123e2417d9042858b1db48c54275a3124eb47f980091f120b148a982752087039481a427585f645e413a916885f701d40048f890412436413882f78bc607e2162c0091f123bfc77e9169090240d413a91790412084410790d9221242b4039827103ea07e417b82fb0ae6)))) (q (q (ReplayFast.packedGroup 6 0xae2917c3a3283131d61e087fb23564fda48fc375115222ac45787d90f8620041e08347068a08e405182431e7e0e4407f8b5b0d760ae213ec27d18ea247c0d981b914e62e341ca919f24ba151c5c38b892336478429a80ff27f62e443608373063648bca0153fb86e60c6c9fd93b18746481c5c753058eca2272490c837096d247e63a930517220e5c13e93b1171e248448f81b3037229cc5c6925d0a8e502c5c491e123360dcc19586bf01fe0e8c1e087fb0ffa46ac3e487d705720d2c149829516d6052ca1b8b490ca6098439781e50db20c52a1bc1ef260d504e3aa884ea76331d49d8930517214ec613e8c75072e4fec0dc8b8ca60b31d413e8379036606e45398b8d072a467c92e8547170e2e248f0919b0a761ae4195923501fe48be45793f510020d141e04b8b8e621b845c550d18dc242961d18730a0f70ca49584feb8cb640ea13ecc75276229cc13e81b5171909f663a8b79071209f45c8873b27f615145c792530c263fac0cd8b6a9fd70a045a4865310621b8c917872e87ff224438242bf81a240ea13ecc7516f20a1c5c782811692194c58f870f0712180c2f883ff07960f14a098b6b04fa0afc3c0829b05462d6c35d832d22064c143674781861e0c440a782c6857f3ba4773910121a20cb40ff8b5b214a0a6c15f427d98ea2de41408b1f16920a1c5c786530c0617c41e5941316d60f141c4827d065a2d6c14d87811dd23b9c11f836f1fd641ec073902e8f03177472486630296161418984f30f0109f6880827d253a40540748f5aa8270b7c0f383272172501488043ff96922c7c0cd8b6b24e61b8c0f39107230e0ffc86b53b198ea4ec45bc540386fe1b0438a4127824e2e229d8d19f02fe0e24a0182a70672046c8f0818b0a8e154c5c88287049209449d8849d05a643d414d9272a80749745c48b5b28262e443609402a8272d6c1c48553233605b48cf8389050e4fbc58f8b8f0e76467424e832d0be243caa01cb5b233e2e1c92e8b890a6a0e241bf8715115a500c41d80ff2336151c2af8b8ca80714d44548837096e12845c584f327a22e3263acc75035a5024a099402a86b1284a19c6e1096e22c43985413872a151c8cd80ff233e34d492e8d370a6a13cca198d3910661284a0984b6a86713cc69c9431a35650be1d793f6a423484493b542d872e4feaa15c8a3235650a61d791bea84f1d8424354258a3211e2a11c0ff057950862d8936a8fe71fcc456541f8eca20f28fbc37923ee1c52a0ec2950d824fd2a0dd1cf20c5506632893c2a82f1b9c17792e90e61505621f8450a82749748cd8d3702361afc66854118be21c12a05c5472815503e09886e523d950362f89400a8171e2c8cd8047016204440135409835e34ea9fac37f27e9501e1d381310dca066417787e50f254fee2a293faa80b17740fb5403834e2b7aa00c6e30e62462c380489b905e226a9ffc4a901f91e363c6883ca7fb200444e53fb8e6e4f4a9fcd1f7278d4fde370873085d70bac0cb825ea7eb0ae43ec88a90e294fce2f88676a7e347ac38848a7835e229a9f7d2390aa609449294d7382360b5a63ac2811ae631d41d781af17ee32842f88653243b48743994d7398ea35ca9f6c6bf0e050bb60f382ec9ae706bc1438d6e98eb31d46b981a7050e2bca9f5c2950dc6079c17687e527d322dc83153dd8dde191c9ee93d5232e1b843718d14a7bb34646738d6d1ad21b8c09886bf20e935ce1c493dd033631d41d781a715a61b8c39888b90f9a0a0455a8a8b0ca635ca9f3c6e30e054f7663a873d27ba4f960d38af2a7bb0ebc8df93e50ca64f729f2c28127c7069c55a53e1834e2bd29efc43f090d4f7645c8887034e47f454553db82460b5a9ecc6e3246f17c43804d73819a48da651c653278519fe2bb867e98eb151c1c4919b02360b1408c919f031e0a1c140824904a2328c929816d0c06191c63a8ce51ae6359c3608bf90c06191c2129185222642cc10781691f21328e39d83cb0c06191c9ec8d6717f210946518d730d72440c84580cd041e080c80c8f6110ca42fa9ecc73b0c8e31d663a93d78c8e339c6b48bfb1abf0cb435f85f1220531d61d78c75019a194c39988b5117246c43e682650682357c9eac6b90d76337a6afc7130e2a187429b8d5e98eb31d45e185f10d760cb488153d38c66494a9e8c8ad279f20ec2af53cd8dc64f2e8c79062a793418c35c88b523624aba9e3c53724694f1630e93c3a45e1cca9ddc55723a94ec65c7861d170d4ebe3e682608eaf1b9c14a875690630eb41d78b488f33177c99544cd81a6196c243882b10621d843f88799117206642668734a75710fc9a05393a53e1b4a9c6c65b0e654df63709210a6cf46c491a53418e6620b424353338a6e1ae438a5279887e115a93bc6b920c1049e093919aa4cf1b8c8ca51d78cb62afa8dcc6231625468e9078714a31f1c0c8c5c75f116d45e69079062a2d31fe445d51538fe622ea89ac8370965442632d8734a1b3151c99350ad8dce1cc2838d1ab20c70ea43718730a0af0a5417c4ff3a76e11427c4c37b0a6a02bc79bc109030d3cd61d486e3242248d23e8c7d110613bfe3af88a89dfb211c45d4efb8b6e0772433c8a90ebe1c1a3b4c8ab1046115a340c04f23ad19fe2c2863c884b2fe41968ce48833130c32343f5809a076a17ec6231fe90b3e2d681dc858b151c44742438a8e) (ReplayFast.packedGroup 6 0x76c162818f0182005404781610e7a066c14284f30dde4f745c7867b0d1a320e6418bcf17862fd45ec8cc5852a0c8406694069907313c6628d1519060cb4370865b2219313e19386e3220a42341078f62914f51b4453838b031e06bc6b78bf71aca0a146508c4f04364c748cd80ff023651d4671531d8aa615446b88d6107061ae4311931d0e3151d61bd81cf0d7e5154a39d43d046551c62f081f6a8df028c0c5546d835e3142a35c21b10fd4f5e36082b8986312ac07e4c17824e09f460b88a7071630c40d78d710aa648e48cd811b19c6314436893d6a8d30ecc14554678c2608ea9ebcbf7039e19b4301832d0be24f5c855544b839e0cb42f893d78796421a627c0a3015a313a618c8a70716063c0d78c511aca187c1c193331156221c6184c4fa4863582618d3f317ed305e0938c31189e09f40938c170706187c09391a9875e033c8d44c4f9ac6313c9f04d63871a1cec0cd4c4f866e19b41c5818f0a8e466c0cd811b0e76180c9eb4c31824e0ebc13e8c171862069c569838b031e151c162919b1a26028c08d8cc506f6313c68c873b18aa184c6b183b31906086c329940d819a512c13287c90f79358e39d8ce182da0f32627c37b0c3e14dc38b88ab0f8608ec0e78bd89863194413e8127182e30c40678c4e98ab0e349294c4f834e313c45a945c989f13cc8d887d7163e327c577838b031e151c8cd8d6301fe046c670837b052a313c39d93331ad9313e1bd83b3079a0c6c5fa81cf056930c6093827d182e086c0668c21875e09943e688b928b9305e0d38aa10716063c2a3919b189a046c61083af18aa066ca068c310766305c0668653163e13cc6274b1f875e1b9c58f4c558e763154a1593c6a81b066c1e68c3106362ed435f940ca8cb0e1c19c83cca8c701cc0fa54618be24602a2fc4e9113e0c42490c921115151761d78732a33317c48cc545ba60a1c1aa2cc7d9056d515e1d591bca8ab0dec0e7832d0579514640f883508ae141c25b51a98ca246a48df53e98236062a99fc5b303bd478618f9016a35b09943e884869f131cec3939253172316bc99f8640971f1cec9294b8d8a761c5a5c4d24b04712e1e3708b6b912a418259ac70323161cc258fc1310e6a46b40cc491f80ee07d2418c37b052a0c7c0e782b5287a08ea3e9c5b303b90bae0f383a702ea0d3c3e987e50f9a0baa3eec1e704bd049e0938b8f04fa2cd43ee8b910706247c5bc8b1f171a0a145a484f91062196c5c48733241e4cca58fcb6b024e2e3c13e8b350fba2e4448f8b79050a2d2458f81b5043629cc43f8b870aa20cb48f04b6b963e3e2445587c304fa247c5bc87dd1722049c5c78b6b171a2cd41c18285169206d410d8a7310fe51445c382330aa2073c8f04f89824e2e3c48f8b7904fa2cd43ee8b9116d62e342988383246a116c9998b87171215247c44b6b966a0e0c9f48339066e2d6c58f8b6b052a073c35d9071856e41c43ea53e98e7a0a145a480df01a2406a093c27d166a1f745c8891f16f2049c18d945516b60ccc5b58b1f0dc617c49f4875f0e09515618d861f07061aec38988a911561f643e18b1f28a7073c11a944f86960ada9ecc38b01fe062a939c38b0799049e3ee8b91163e09f459a861f0706247c5bc944f16b60e1c939871723ce14ac29b812714e549ce48f8b7904fa2cd43ee8b91163e513c5ad8387070622a4456875f0ec6514c539853f015250ec0c381cd01fe0b4c16c829b0d622dac93993d8a8a722ac3e188a32356247c5bc827d166a1f745c8945110d20d1c8df544f8c3e0e0c0e7943b14e6513c45587c30476514605180ad24862e1aa27c6bb254150ee30f838323ce02a4a1d54498f8a20be3b181868fbb09f459a87dd06f60e04539855323c11f7648f8b790fba153c417873b171a3e243ee891f16f220bc2a7827d28915136296855ea8930a9c39c8b8f071a2cd458f8603065a17c40e783cb210e511e0ee91098b6e16cc3954f89836a4782417c7dd123e2de41c687290c62153c13e882f171e2d2432d8b1f0c0617c40709180905f2de45c7838d0e4e1ac459a83b3079a0c6c58f882f0fae511a417c5f111261c1a3eec91f170e3e2445a88930fba2e345bc873b071a151439386b103362dac37183a9105e0f341d99109169120be0cd8b6b0dc60c6c38147dd9f122164297855e8a130ae43ea87dd05f220bc28484b69f1309f459a9449123e2de440f8f890e761ce45c68b8f0a5e188493c544b843608e27c4c91f16f20e347c4861324a615142a98b8d287306d45394f89a4961e1413e8b352892247c5bc838d2872512c39385530a9629cc5c48f8906722d6aa25c27d166a247c5bc838d24965124a1c87d70d62511aa24c0a3015e48e453954478636066c19c8b6b16b62c7c14a81cf056d50e61e683b3287208e248fc27d036606e45398b8d0a8e4784195891e8e33188c29d8718a88b0e6492954418c3e48ba9d8c53b08b5247e48f8b34971718bc22f9392923f51142a38375123e184c5c58b9107324ec49294b8b86ea0e8c1e087fb0ffa46ac8d89333171213b45c5491fa882028c91c891ea88b1aec35f8b911712510e1cc818ea883151ca1f80ff23360e6448fcb91123e4a82a1fc37527f61ff41e08347068a08e415c943d8fb21f029fdd24b0fae4feaa1dd31b047550e610d8b48a807188491753b18e6e4ec29fdc2390696)) (q (ReplayFast.packedGroup 6 0x37ee293851d0a2a148c7228dfb0902394a8d7c4e3292d37f60b7817d02f24e148d78dfca70b05bc0bb817d01ce379c01f825101794e0633c827e9df316cc12a81de835706ac0d481b111f106ae46e81ab14053bd60bb81791dc7247446181b7126d3b4672681ff1cd53afe75f820d040e38ea75fce3f04063982752c1a7035a2372745c17702f229c2737c46d25bd393e2eb93809c6723d40d389329c13010c3344df38d1a169c3204dcb82f605f4a56487b8d1a180a334c24b267d017e02f8ed11c12372c75f805b0cd23a9443d8e4f007a017c2048ed108663b8c107808910f6393c02f8ed108663b8c1078dcb1d7e17043348ea50b4a00f420483570a2a1dac99e92510f4221c42df92ad03aa17dc2578449054e1afc3368ef90932191c2b592529b97017c20d8ed090f721ec0218dcb009203ac6f9487b9da2017c43d8e09886a372a0c4c5b7031121ee07594bd1be519a6768842700bf3b4402f94990cd2382403a80691d7e372c207887a8cd319a47528ed1270a039c6f9466982f201f476886691b96104443dc76d1dc519a61ef805f1da2149c28a806900da01bc0358e091d7e102c7718669297e11ec34c84968cd338cc0cb8e6f06be0d940bc8e4f02de3a2c18781ff05c62c6a02fc05f1be648ec0738e08883b16d4a52405f883a3b8c7688179270a3a9402f803f1b96104403e405f883a3b8c76894c71d7e21ec77a85bd07b24e14752859702f605dc0be93a7017a530c01382dd045a39bc0e28e091c9e017c12e803d040619a2a63c41d1dc605e4a63807ca70b012c9c254c79da2103c2058dcb1d4a00fc9c2c46925bd10767688179083a4e1475f8dcb298e3b449c28dcb1be648ec0728e08a98f4efc752840d00f94e162938515298a1a649c2847b092d531601f808ea98705ec0be81c700f6009a334c6692545530629381770a2a05f406180bd009611caa5fc049297b05dc0be8249017952de13894b6a97713f4279932aa973164c10485f6a96f05f40bc807301c552d629f83850e2d3b7e3498ede85ef01ec17b4edf8d223b7aa4fd4a9293e370a5dfc2e3177d52cea548dc68bff169c2ff54b18b9e21daa57cb71019a3222a56c5790af6009a9bfc59926fd529621394a4a4b3496431f54ab8bae17f2334c66903d152460269490a95336fc2058dbaa94f370c2088e9ca94b12fc1f754a380b60ff21f9c5b107e5528618086eca93f16c421383f388ce0fca9d3c17b02fa4e9aa4ec5a70d1610cc2fd549b82f60d7c1b2817902b6059c188549982f201f2721ce4300a201146d74e439b76010c721549789c20c4a6f6cded089e3a72429c54b0726214a538c1b914e1525616581dca92748e402392ea82ab05440aa8026a9230b4484d548f87ae0f6c239548d8a5e49e2364c62f0c52163a362c6c50d92163aa3fc21b01a251fa0abc3b90ab2055c0d0548b8afe15cc3695489a472154c1cc919b008e0fdc972862f0e55521e1dc8147033952162ac8149033d520e2428761108952062ac8149034151fe1d6865b238951f61cc919b2472063c023811113e627dc6a080b3004d51ee318847a847716d49de936b0172064a11bc23b068208da538c1b5035e29c2a3cc3b50e8d51de0da88d8a81344847bb840d227d1da635d918c84fb0e6439341278a761da438c407d80fa049c13e81ad281151162a99444a5d7154c9755475a66e0b4aa19c11b05b1509e2a983990e4e1a44395522da45a0af29f4c8a90fb251529f0c07509d5426e2db81e2a133154c9f04c21823a426a453c39127d1116e29793d108b5117e318847284fb01f4093827d114e308422f4c5389421fd222fcc3f27c633441bd845f1a7e0ebc2798d390dc21cc445a91b118a5117e9f18547073248e4975818f01fe046422f84f31a7234dc25086e119a21afc1d780cf21321cdca1987311a7a140c45c8651284d426692987270b5e1b4c35390990c6234f491386512329426697a902a88bf158491c854725d604641cc909908be51d439b8496a8eb1c242a381770a524bac0888399031e1c9c279929f095951b60138589088d519e1b9832b23994fb6398918b06564fb2a29c6e123d94f9642091b124ed4f8e2a391dea7c3046c97553dd8d7e14d4a1a531d8dc2128421f853522a61cc2975c3992335470e051883099cb0e646729238a13315ac672c46d0e51320e32d826498a713e49998d36989f1aec1c1861f0e2622a445587d90f86514a610c1ad024d305e1e091a10e612b1683186e325d52a2e14a8953819e501a453c1a7035a2b7a03ec07d078e049c13e8c1700fa0e2c4538a8b070e2b1419684f912a52a2e0d38a8a958b069c562495380fa0e341c38647024e0e2c60b8c2127c24f544a9828501be034c80c4c2187164f9203ec127034e01f413e8127182e2a845798285156a2e3e10d80cd0cb630824ecc7e10fa9275e2a28b8e92a70a149f144258cb6470c39a407d84fa049c60b88a70a8e466c0b685472336046c08c81db01fe0b14051818f00fa314c5fc84251ace33941bd86bf039e515484587db0c8e1f0ca338b8e80fb151c8cd811b0232076c08882c5050a1cf40cd80df263a1244059856d09e605840b585190dde254c03e8c830eef1a343bb847280fb501484c807c92a72764013857b0b06254c62789d693b315e42c0895513b2313e3008c4ea63b151c8cd811b0232) (q (ReplayFast.packedGroup 6 0x390c6cf8da7294a1de46e94061806a370c02e8dbf00c216ec6f980930f5a204c1fe818924763afa0c4c5dd0bb236cc6eb86e52125024e01a857d0ae619e46e3805f24a21e847688eb70c810186033806110f636ca02ec03500ba176c6e7835f0bbe375c2f18db306d20d9403a80791b4609fc6d5831904ba0ba43288c8c80bb00d42ef85e31dbe00d42ed835f0bbe375c2f183651b560c6402e923b1b4501766d982e91b9e0da41af81790192097413f8eba806b19e46e38e7b1b9e00d420483f31b76529ca5983cf05ba368c3bd8dab031236bc0de803d0a461d2c02e840509c21e946eb405d80ba19e46e385bd1be6017c0bb817d001601ec0b68db31b4e097407881e90f5a1e843a78eb70126367c23680c48e9700d433c83f32966371ca53877b1b56102416e8da31cf6373c6f9836906be0d946db874b00f636cc13f830f04ba2efa3a5cdb707e600d433c94b31b8e102420284e10df6375a291c6791b8e374c29186fd1b6d148e1f981891be605b46e98daf1b760d5c28a83650a46369c26382db09620acc5e94189806a102433c8dc707e6529ca5982dd1b4636ec3bd8dab00ba165c1e78df300be05dc28a8523049606246e987a702da19a472e8da7098e00a46cf84b101e2024c5dc8a8f12b61d2c057880507d11e9e0c4805f049616cc1ab83651c7e0b5c0ee418980be092c2d980350cf20fcca598dc7294e1dec6d584091cf6373c2de8df306be0d94a488da70312101426484e1292a36dc1898877271636ca3d2c6791b8e1e9402f4189806a19e41f994b31b8e529c3bd8dab08120b746d18e7b1b9e0da41af8365001601ec0c48db304fe36dc187825d05c617bc64643f387e6370a3d2c6fb1bb639346db43f380be0fcc6e985b108ce52921f9c0350812017c2e58d9f07be19e46e3835706ca1ac41f98e43009e01446d3877985b60acc2f7817703022b321f9c03500be19e46e3949f07e6370a01ac0351b85164633c8dc71be6017c1258eb726fe36ba01ac05f0b223be4128824b1d6e367c6d787a50f4e1de49388ddb006a374c735871b0b0a3a0c36684bf1b7500d633c8dc7006a1bf46db816702da36ac6d382b301e2201a768c4671da13be677c8db72692376a77cc6791b8e017c0bc86fd1ba6376c84f875b89f601f22c8c6791b8e37cc02f85910b6216cc2d78dbb1b5e374c01e875b1b4e1bf40b68db69cd737cc02f85af0e3618fc31e822d049611242338daf1cd636ea76fc4e329350f9e1f381e89da336ec224846d082a00dc6cf4eb78cf2371c6f9805f045a09441258d9f1b5e00d442a46799d6e19e402f4eb79d6e370c02f85d329393ade76f8dcf1da236cc75b8dbf00be1a3428e835f06ca148c0be81791bae036c0388dab063213ac17484cf0ca234aa76fcdcf1d6e36fc2408da29da3393c02f4ebb832e2d1275bd38900bd3a7603a923a9cd716947354e879d6e102c74e4e6b807a39aa3adc09505661d6a6fdcdfb0c7d3a0e01e85a5276616fc22484af26ad39ee304805e9cdf006c96a4e6ba55a49049514e61801648ea20ac59725590fce20a83f29cbb012477c4e4d8e3639161e587409c7f01343344dfd80a219a26fdc71b1bb537ce201805e90f752dc6d147718ee221ec74347719b6e37f46e344038ee2149c28a8dfb1be639142d98669049601240288475080638fc702ce051b8e36cc1038db69c7f37ec7228df30ee238fc6e18e8304223b3271fc5b31c7d39166f987711c5e39146db8dfd1c9e371a722c7711be638bc7228e4f1d0d39163b88df31c5e393c43d4e3f8d1a52aa717ce2f1b5e36cc0ff8db69be737ec3b881791c9a39142d3868d0c0617f433c85d71cba37cc06f828109fa1d1c71f4df386d20d7c13f828f079637cc6e14e5d8b4e19e434685fd0bae180c216836902ee0d7c0be817908060a2c953827f017a002c96e4e4d8a4e0d5c28a85b30cd2092c024949500a211d472687271dbe190a726c691269139166e18003041e3b3271fcddb1be739741008e7a88071a342018df29c77393475d8dc69c0b38149224e2f9c5e082c1028e3a9c5f39841008e3e9bf73b4494e8dfb001601cc7378dde9bf74a747688e2f083610cca4c8e491cd637ec1078e449d0f3a1c1078e3e90f7084443d4ddf81d203ac6ef4e6b8d260d5c1af83650b6619a4125804d240607747358290a53b3b4471784330d263934334824b009a0a4490184331c9a16cc0ee835706be0d94735c2d7079a13ec84f4e4da53a39ac1008e4ca53b08241078e3aa48b3a1c1048e609da338bc21986930ee2371c7688db3040e080c6db8daf240716cc12581dd06720a42768ce2f0ee23b4400580731cde46be6d180e71b3d3b4620d8dbf2932392475fcda30902373a75dcdb3040636ba717c17900fa021c7174ea19d7610347504e2f82f201f43b8876d0bea371a702c211040a39aa6fec20d042236ba43dcdc7041639323b8c35706be0d940bc816f1c1237f49c2807d10f601b42ff816b05a61dc42f0949902ca0c4c90185f51c0a065c717477182de21ec036938502f201f42ff929d0ee24e3c75f85f51c893afe036835f06ca46bc92245ff8d1a175c2ff487ba70a37f4704816f1d7e21ec76853859bfa38240b793851d7e10e47685385884638246fe929d00da52647279384a93305f40bc827101b14e166fd820d1c8b381475d84811dcd) (ReplayFast.packedGroup 6 0x2ef2abfc3930d9655f62a5872aaaf717c47215579807e4bfaabbc6e3243d147e2a4847b0a3e131aabac65114b155cea4382710f4d55c6328861f278555b61c8956caadf556c02182d2aadb046c94088a6aad717c435c8e429d773aec6c15569850a1cfa7a9c2071ea5559e3118d82aacb140426a556387525062ab0c2270166493aaafc22f0e2555769ab8d44913b1fac44e4671910e19c2434c3830c3e21a498d8712aab70b4caa081deaab316cc31f55578dce1cd2445c7c71115555613c9306aaa715f431f55518dc63f428f2c70b23c9553e023804905b1553600580dca5e34bc455480ab18b5552e1da9498a5e302a497854d583ce5352aa4c6b30e99181635386050d993bf677e84d0aa8f07941875281aa824a041695545a8fe311aaa1d1b12665550616985b705ad54fe1d680d10cb610fc8d6553d903e20d4229850709653ade14d8eb6a94f39aca53553b85aa16cc9d9553987064ccaa9bc0ad0c4608da6b9cd7306b65192a9ac6b10e2554ce2a786310e5548ce2d99232aa63194ca9891ab0b4554c630f88810ce554be3e48c82aa5b086c1d282f8aa5746ac9c6c3ad271954a60549527843608ca641c3ad01a2320aa92c7390799548e1d695218ca60992a8fc3b5236d39ae1c18719263639aaa8ec5df0dd953be2f086ec9e9b53bc1894f4798da02a45884f399e8e3ce41068f4caa37079c193900eaa33154c91c82510e55545e9f38c8aaa2b0284288872aaa2709241695511829650daa87c3a5239554362c085870cc1542e1da83ccaa130d6c1e655078a3202c405055058dc64452a81c767237d54063708d289edf102c7b754ff85360c3aa7ec1a100e246daa7dc38f024a02dc0c554f9914653de8d58dbea9eb4be40ce54f38d9a0b52a66c0cd02623ffa794d4cd1ea53c9e43c86249e473c8c793820d1e5153c674b8ef3041a397aa77c5e100e607e2a76c5d30dd953ae034808f001a0362a74c06925f1539e2f78674a9cb12b429454e3875a4fdaa70d0610dfa19d2a6fc73f28c94f1632993c4a9bb0eb4a6a54dba1863d4c1059082a9ab196ca6a54d983ce535ea6591c12719535639788b90f9a532aa69c7e505e153461dd91e2a997196ca6554cf8ff646ac9c654cd9e8a080c7c354cb81a2099aa5fd4bf1a6153261bc87148c23149c30854c782460b62741c38f1d060b4aa61c6211b09192e10f864b04c953063188728a97f30540f38cbea97b418c5ef51dd82ce0682401c38f0776229c8ee80b1016e14342898803294a009aa12c50d284952e61ad82d2844b1c34112836e9143051445052f380d2023a05dc0bb25e552de09f93fea95b0fec24254a9810e17d410b54a7a6ee3512a52c17b053a478a17ac25f06960bd29f7c0d727dd527e0eb811f05b15276a4c88a6a9370c9456d52f7a5ee002c97a5499a36e025c863549580ee07e2a41c6cd05ad49369268624a69302ac9a4547b865e0c945ef546d8d2211e2a27c3eb08ed4b5622290c69d772e3462d8ebb25a9502e1928b7286d30d8c1aa8369250550061b1835505a94fbe06a8026a7670b5416b804d03bd4e9e52a8a590b1d4e2630f8c5aa70b11ec2138478a6ff2eac5c68b96a6df27841918966a6bb21ec6a653578a76188c05693b111564d264119278a5e715440c952d59aee4ec462f529d8a2a149ca608478a483466c9208190a50748049ae836e87430e841ce8b72a4f701249cd524580924c42920c0470181480e0c8919b008e4bd28f2c29f06dd46f62bb85730de1469e1b79201044a163a863c1a1236e01c406e50ad80960fda77cc06d03e93b7e1a582609da30fac2394ecd813a08aa75fcc07177a3aee29b91e49cd7188c7354eb787720dba74cc04926dd3a1e30e91eb171b18745c64e8386c6095a73dc25704420a3a735c0ad04711fe611c84570ff21f12726c11b0722064a32fc3912335197632e865f0b1d1dde34c877699470eb46514e43875250026fdc6911c99375e2e194b89ba70f6ca36423b8b6a08ea2d1c3ad237901762d1805c9b9f3a1c7664dc78a9e51ea627c32d189d018603094a89ae70e446b94299872e4fba0e1c1c3053136fe1d490ac8f5701cc3d5402d80ce00b26ddc5b72929025601d80948e330e0c38c4db789ca4a0a26ec04f09b936ce1ec90c690bf019442f4daf876a42826d5c379234d21460bb8850900705e440144c58716063a12ac5b304a90b0e16184c487e716d41f9403380a200ca4ebc38d13ad09f62a9827c913f01ec44f459f80a2167a6d3c3b52901368ea2782329b3f0644a4980c0977f0ebc398423b87de154411d495b872a502a43dc391031d21de2ab873d0ad9201e1d18ca28f4f051c1dc830e8f4b46dc03e477986f24cca3a7cadf015634d23a5c49b08e919e631d87288b23132c3f842f3a5e63b8212ac04904aa078a178c2f3068a0bc20fec1fd0341148e250948309a5131607b918887e7013c26241898e36024e2b5873e80c3103c2088e9880bb0acc0ea403580be00d43488dda806b017433c8dc700be0184005949f006a15f42b985bb012616542f68dd30b2237ea049c05d0cf2371c02f80610016527c6df80351be606240498dc28313014c2dd87ad102621bc1fe85f70312373c24086551b4607a40398db280c301746df80350ae619e46e3805f02f60d5c1b2817d274e370c03094a9081649ec025804f08ce))))) (q (q (q (ReplayFast.packedGroup 6 0x21ec30e8cb127e61ae4a8b875f11094f1618d93c51a3a300437185f12a1e462e8c58704a97b467c1bf8ebb1d7e536465595d9252d501618d83391b4e1bbca5e8ccb17aa31f437181e70ca64394a029194a97b52f46458bc90be21aec72154bd8dde194ca5e86e301c24652a5ed61115b535ceb038caa90230994140838920e20f341da83b110222eb465f94bf0ca64702408c389079a0ec41da835b050235cc408919f287652f4a9a8c7d2ad7046ca8988a6aa6b194c0f391c12bae2e5aa5ecbc92bae3002a1dcc8b2bae3472408d219171252e41938810a3830334a2e8f47a382098a6b9c28107120f341da83b106fe35cc8cf84c51d760a5475f831f102232c465585370d8218749fa910b01fe09440c54ebf97924bb46004ebb99164bb468e4d73a4322e24a5c831f1023079c133940521850996838881104ca0c6c19b83391ae62eb460a8d311a02069c2f88b111c861314af04d739e8e0e0c6b984c51d76313c665956b19e53aeea5e920f1d7d35ce90c8c4f2bb9099640890711ae631b45d681a7075e2c441c5819b079a0ecc65f86530436033413287cd117257426b9c81120e235cc59e81a7075e2aa41c584c5079a317c1d98c1d0ca603342d188b5117246c43e693c704ca30a41a09377252e3aea6b9c81120e250ec6b983b328ca0f345b1838b2b0135ce30f83832c260e2c1e6835b2a6231f408d88a71ae60b4c0519535039a4c6aa5ccadb034e2dcaa1dd4b920e2187c40882a705160ecc1e6838b2432073cafe943b063e2b6ab0ad179278d584ea988b88a97320441d8819b28ca0e2ca5c95dd96c656060d38acaa973066c1c590711022313c90c531ba63608da90cca93034e2c9a5c4cb51034e2af2408d071076a369ca3294b910221bbc5c48c6d1a0234c460a86e3039e17c485a82cf230d2e2618d8b891e8f30a435d95809713187c5c4956319952046a5c83b528ca0f341c5921918da34047a38d31182a073c4085219876a0f341c594b928ca369c8389219199633e4614960d1595486683883b5079a0e2ca5c8da7051648645de8c3918ca0c7c14a8651221e041413b95dca433187cab1921915b5584690685a2ac1b53e48f354b9866e066c1a995730515505e370921e97130dfc30f865128321d74339834701ce2e244415071a0e20e24140819b282e4ad4b068cff0672046c4539465049252e2b06ccbd182634bcb05c31f075a4faaa0bc3b51b4e5834a0b8b0ea0e3304c6cd8c6b2c160e2c0cd8d2f20e233fcb07c3390236229ca32835b250141c62628d8f0706073c360831f052a41c2b06c38b033634bc2628d8f1b360ed46d3946519fe1b8c37786470d82465ab05cc6b18264ad458783b51b4e02a4a328cff039e505c1a9828b078e55cc6978811863e2042b04c03f02e1505ea328cff1b36066c697920d2b990aae0b994170556061ab03c5f11d0d47e68cf8ceaa3672b9c6ad865123f246cc8fe5605a52e3002913d227054956b68bc95acac070eb43e494caac03304c0e78c6a8a3f3bec3e986d10b3e0fd428f55ff8d7233caa34d469079957f688587d3211d57ee77d87d30e4950f639386130d6208dca1e82b6abf309c4a4347138c3e1c4a6d5c61f1b55530e9c494c318d9063605c818cabef524c9f755cbab9633faafac3790e2d4ae62ef92b8a5ab146496a55f384360dec3a947138d761c4aaf8c65b27bd156e2ad852881770e541bf8b8d278e35146a6811d017557be8d88b8caacf4e246c28c6d0c42366a9c4d5670c3a4e22ab3d56718d519e61cb8678abdb13ec24d55eb872e0dba1f5c54908f60fac23c55e9803e006406c464f8c9e17a433a55e78dca1c0aaf2c4a706dd551e1a582932a8e097aaf1c01d002e037243ec7b310f90fae1f5849aabc31afc6c85057874a415aadcd5b905694d8eaf0936319b1578619583211a19577e14a82b6abbb04ac0ce55dba9021bba09ec5830b12198209cc6b10575001609e8005027148f6084923cabb3196c3288cbcabaf187465155d585420c4aae9c3ad0e61574665f8d312a1e366aae7c6310e4557366df8d94a8b351641a74dc787ae0f6cac18dc6a44f489c13f55cb863a34baae4c0cf1701571e30986b10e5557160f8827e8d6f1adc35e8570ab87042435f82b8ab8317542c755bf894212d29b1c32519950aae15682ab26c608caa0bc37b282d56f6353948b0dd956ee10d953eab731f641a755b78c2618843948afaab6b0eb41d48c8aab671cc43708d94895330e418e8c46894f12a425382a4a82f1e0c3c482f90f860aa2130c1e504c10aa61a582a9046504161d49416820304040828758a4b316bc92c4f4da90e051c7a687a6a6934d2445555b18b5a0782ad7c26910e556b68fc8b6284cf194c887426384ce0d1c13155aba6fa47e2a27c48f289d40161059004aa53073ca9453d782124f5a7e9c13f054920467e986d1211d01460288810ab5316a436755a780d20372ad2d5a519960ca468655a5863e0c8c66c523da47a0ae2ad1c53f27e9568602493a2ab3f007c00880beab3b54cc3a3559b8092011c16955018dc65402ac4c6cb02465624abf55998dc246ac39655979a1a558c6ac55958d2e1d1aac9c3a3237d56462cc81d4ab1f0dd411c558d8726004c362958b85ae013416a55899cba0b62ac3c01500160302ac2c6ef2229560e0108013017956066358c392af6) (ReplayFast.packedGroup 6 0x2b9c055853d1dbe34341d48c990ca6472c37188b711721f943e68a5917d91df61be877c9dbf521c8ea80c90a1a494c309865124f24bf49ef4edd875e506275dd2eb022257dca434ce1839e2fb23bec5391e6d1ca6148826581760e34132819b0e520a04ada877d05320a041c6819b171252e490c86530dc6543c45b88b90fca1f3452cc1e7064e3b7c17648a583ea3be403b81708efb02ec1c6819b0e520a04ada82650e1205e41da83cd28ca0c6c3be861304820dbc14988a50dc629648c487270a1a152c0d0812b05de1f943f088b71122574c5e48cb1246e1afc63e4a59803a005c09f80dd033922966518c8a8efb0e341da83cd0636066c6d386ef28ca0a640bc82810e123154392850d0a961ac4a4581a1236e04ac0af813f019246241b782250432198c3be8c7d1996194c933477dab6a1df414a86e305de1f9c3f087cd1122548491b8bc88efb322c56d8d230ca6042482c472981760e3439492eb0efa0ecc670480d8dc62f7a3bec0bb0e5248e413e838d03364bac161944502ee1c249b2836f078602ec1c6819b2b6a1ca43be923901465114309827d2132131413288a52916203452c8ebb18f929661909504914b30e46458ccb16e6194c10d837b28191df613e838d03364bac16181770e120ed4a85828b06de057c135819c8e5302ec1c6819b04ca2294a5c8a590e523b741d99465243257ecaee81cf0dc617c485590b5215e169c3be4edd871a2964394819b29722e2475dc6531b570ea49e14d7382e605d453d47298c2656dc3108729034e2e5a52ccaa9034e2cf2452c0bb071a066c1328da7114a1ca43098651283219cc1d488812b3234a2452d2f10186099e24c8fe884cb02ec1c6819b1a5e0ea4132831b0672304c37182670502535465e426799fe304c1c6819b1a5e31acafd960104ce511497592390c2603fc8e1426798d60dec1c6819b1a5e0a5495a8b0f1b4e02a43778fc10186153ca1e872884cb0e340cd8d2f079a0ed41d992b5175632f4a228299247242640ba861318d6028c67f821b06f60a5499840bb84ca099c18d80bb1b36356c0d981ad07462c445d688a5233e49746c28d910a6a0a3c1dd9481093246fc21f8d971dba22d425087f0914b0e8c636888586ea481a05dc2670636099405d8811110a06b41d1837917560f043fe91b126fe467c9bb8b3d1b562d8a442c26501760a446ac8811233e35145c083af10a31874a0c40bb84ce0c6c132885101760e8c1bc920681772214132826710a2229405d8a591ae60324a4348a584ca22141dd826710a252046a988a51a1a1b9c90f85f117d9229619a8bed23663362442c265051d214618d8d5907460de442883bb2902473cad9485186f20e8c18d8cbd0953533c1e0426784ca21441338a5f14b6356c0d981ad07462c445d684a9237e506445e8801114a467c4018499182a43f444295a4914b31b4a61837526ee0f046808329182912a613382651ab606cc5888851074632fc329828d233e361406893aa84cf214413284a904ce20448cf88a5035a0de45cb8651252d2296254826504ce20448cf8851170235141d795c91149099e254885104ca05e413383bb1d760de48388395233e126477090fd2402437c9b788032b4a1944b0250dfa90e09dc948507190a20e8c0d98a93237e221445e949b23993aee13383bb290221441328d5317da221468686e7245122160a394870ca209c413b90df062a443c10387f38db2487a05dc3bb2902354c4ff8a03233e49744018d450932353466c853b087e3b7425087f30175099e254888504ce06cc07095d920e25764a4d910e84cf21441328c9904ce575c6a2426784ca221464c88511a1a12a48cf8ae701c2099c329950f116a22e48d8888729c1221625481470772521c06480e12bb222140d98ebb20e3467c24c91709d770e8c39988b90f9a22d48d88379157a532c9a081e50a0653fc38a86bb159522161328147077212a44288c99075a575c2d194d71a8a22d40f2919f236253fc57390610d763362254c26510a212a444281ad074655c459e418d8aa204640c6488597020ebc4424811902206cc0d68a7a90232b9c0d38b8089530994428881114b206cc75d8379074646fca0c88bd0952473275fd1cf1b7d2966623861f2b2d204652c826510a2521c8ea80c901aa14346b981b31d763afcab983532482072c4084ebfa882260a75dd441155135ce9898c4694b3099414644a98c3e4e2425493771851229632893aa910b55c4623485184ca356452a8a59036606b41d18b0f175621446978885233e229440184992b9643f2452d25d1b1e0e546cd8d59197a229467f811b114e477c058850d2a260d6c86348a586f20c749e388a5256122166978d9b1ab20de4635828d07765204ae69357117a360c40093772b960f02428c2651ab206b45d581b3161e366c0ab91d51b2a14348ef8cff10a2467c92e8d830932363c29d843f1dba4f1c25087f290a3521c6cd8a5914aa31aca3f9357197a360cab9881186a60a8442893ee84cb09941c4828110220c6c4428cbf075a066c19c8d31182a4fac6804885902209941409071110a0cdc9e2919f067235cc1bf943b18fa54d45ea4d739d763afc6b9865303ce4a5c8e08b96a78b2e24a5c83390ca648640f391c12b5a29ea442d071102209941408337280a467cada831b297a4f1463e8bc91956)) (q (ReplayFast.packedGroup 6 0x1bdc76292f185964bc28f4c70b0dd61bb426482df23d15a1e3708f10ad0b1b848f4d1e9259d5706386870b07b25702b41c04904924bd2b35c6932cd5024e34d809289c71c2c38486cc882f01e4271841724c55a0638486f71d2612fca70567f8e12024ab3ec44f255959ee25f86ccacf30924b3bc0eb1be159ae38687092cd54b4638692d0aceb1c34384866d0cde3734b35c24b2ab10bee20882fa8f530f64386870b038a163c2db96750f5259aab3ac70b0f523bc2b39c40f08223a6ab38c6e1191159be759840d1bb9277637089dca9db1c2ca76566d89861b32b2bd6571d2a59ae37e8f0aacaf1becb2b56699db61bec742481194e22042b33ce970df63c42b32c4e303f5598e75c840b1d3d598674080671cc5597e2b986eaacbb1764335565b8e1a1c2c0e283d70b72163ab2cc6fb1e09595e37b8e92acab3af4751840d1b91594e2cb85951d5558de1c69636a0fb01b483e5651a8ca04a2b27c38b03154b0e2a492c3098d0f9e2e183e6ac9b068403e55a18aae0ed40d054cf806216742df537fa99e4dfaa6dc2cb2b410f8e27f8495095e0f8a7a2d4db040a07fc7a2564b855a0abc82e5649929a254418e894aac8f0924019527b849249ea967c5cf259d41161599044ac8b152423d5601ac0233fa7a5c1ff1e95590e22782311845590663086231af158fe0da8a7cac7b542c1c4828aac7743c4a625639aa1601f2885c04125fd436e88590af03fe436a392c38d0e4958de39d8726ac6b17c41938706a7b70a6c19a93daac672254a6456318d7214ec250944d10ae216441a91b109661c54388834308961fd2b17c88710b9481e1d19206ac5b0e3439c94c0ac570c741e05629839e000ab13c5d5265558961b99623865631d2221c62b0885588631b86c70e55587e2ae87470cf11fde10d87f70b4524869e386c1124147061d781989e473c8c8e0551983b607740058573271d1a3e1cb951883131a3c0c4549b874e526ab0ec38b2a1552de08a94b680bb00e402e4f898a8a3e226d1c37b1b4551f62a9947ca7f70dec9fd475787521d5a266c3af0999517e03c945ea7db0e8c9f6561b87523202aeec4e32bb958668d89612ac2f0b549de82d2ac270e0c38a561186a20c4a200c1c7080158163758314a73b044c9ce55ff8a5e2a32afed06316e157de47686b9120957c625f82d6abc33df4074902aabbb01e420250f1802a002c05e50ad8bc6163a168c55325d60b44ae94f5788e242b27aacf5508163d5a875d0eb081a43c2ae9c3930e55574600e800f018157362a9872aab97079c7e54eb782f23adaae4c38f04920b440c555b787ba162c2c086ed09d556d6297852d1a8156ce297852d194d56b6aa792f4a73b12ac9ce55a5a0060fbc3a885b505b1568e2a99239012e367aaccd3b30afe1b32acbc5a90b5a0b52ac0c5ab26d52bde299852f0a5a2bdaab2c6e315b12876297852d1439555e0da81af14cd53961c986c50e5504961c881250096062a14fd1e50d990a7614e8367053e5392977c55108e507f62f092ef03f955360558a68a73b0a749ce55418a6214cc2978afeaa6b06e40da8adeaa5f06e40da8a88a34f0e3c8d354b98a6214cc2968b0697672ecca5c4ded9bda017aa90c5b107dd42b62d890acaa2f0d6c1a882daa17301bc83ec043011d41e605680a914e93d0602192f29e7706d45684f399e8241e479d8203041e3ce283ccf410422081c79c4f3b9e76082483c4f419e8241f40ff820b1e7141f685c82011eb53d06843907d040a3d02a89c4052a0b15fc25654ff80e201cca7f54f38a6214bc6a454e18afe15cc36654d5838a072ca6a54d983ce42daa6bc5f50e0d53562c6857b29e5533e0dc81af16390bb61d282eca98714c4297852d1af552f616b86a729075504a4141278c460e0c0934bb397de0e0c5d954b997d24ccc5f7549b8262066263ac3a318e951062c585790da527664ec82b8a87b559491a46718ce222e211ad24b04694c0e35f8e42a56700cc3e986d108ed174695985d1260550ee35d95a2a81b1ac43935405852a57ca9f5c1ad16c54f160a581ef06294dfe5f681ad164d4dbe36883f503154d960e7908a860f0c1c93252fd831e1b4a978c5b70d9d49b635386cf0ae649b2974d2e92bc23402974c6bb2bfd0366af480d90b1d4a4e49b81ad14054a4605b811903150c2637e916481f30c2407c52199efe03ac7f451cf9f9a03ac7ac51cd91ea06cc4ff51cb91f206cc5014f338d820424799410b852a042a8e1c00d2a994016006800b01b50366737802101b13c8e7918211200947068009015041e3c8a8d9cacb03663362887cefb0fa61c8a87ec5f1210d437e2f8832d210d03e607c8ef8a0e32c440d98d5a9e6f35640d98b0e9df31abc15247298642444a132c4991fc102ee05d826505321ca2403c0d12be1115ea9787bc84cb115c1d181b304ca02ec58788110e520e5c33c880707761264328941922e2184c13b929324a5201e22b81b3161e02ec394839704ca20441d18abd100e475456d83252a1e22e445e87cd10020f041a08c82900f14349298613100d115e05d87290532115a76fc3a90dce555c97482ec88af09946ac80bb0e5219e46a2839710222b9c0b980ab0a7a3b7c68683a91df20eeca408651087e354caab88b5103e1fc422b84a10c2635342a592529df3099405d8d590e520e5c33c8d451022) (q (ReplayFast.packedGroup 6 0x4d40e285b7206a36dc0008eaf1c320f8c21a8dbd00b647c21f1c6670e1a1c2c4aa858f0bc217647328ea90cb600b2000d0350b6e170409a870b0e121b3425785bf2d1a000401d83fd1b52132421a84f907c5385e2e081ed026a1c2c28d83610e1238ac2db90351b6e17dc336967f0d9a12bc7598e23007616fc407876f1c2e4f046ee4e1780b60bea6dbd0350b6e17040f68e29026a1c2c3848db51d2a39fc70b803b0d9a12bc2df880525523b1c6db92c51c4e132403283fc9d8f17041fc813506c20d9cb308e6307fa08242648db91bb31bbc0b2830e9b6b04d428d83610422081c6ec93c11b6937662db870b0e124e7c6ec8e778d9a13bc9624e2b826a3a4c7638e258422081c6ea939f1ced07b671482e9026a4bc40f68eed1e161704b2988191cee38ac4368e251d8f17dc336967f1e1d38ae40c8e7700ce170433392a907fa132437782df21263896104816f1ba907b671481ed1c2b3c44703c69b2cfd1ece336967f1e2107b6174813503da1ecc703816d1c3d381e7638ea28f6720643d9869b1cf9206638585e129411ece336869b03ca4bc4b2985c1026a05b470392cf09921bbc16f95b1212608243d988192d224944437816f1c5520660b78dbc8f6705bc6d441ed85d204d4386870b02da52bc2e096630dd61bb426484e505be0c0470a806703da4b3c331881904b21eca70ace651c2a389404a8065258d598eb3f85e11cfa1764978813505d259fc0b694af03da0b7c37784c91c0e4b3a0f6d2f12cfe56c40f64e079c0e204aad8ce070f5907b603385c12cfe56c40f64e07a4a2381aad8c65b1e0d52be7518e1f1d8f02544028667255252bc2dd85e10bb239b47748067259e132476386eea95f1c2c37586ed09920c049678e6c9c5738ac2fb4ec785be196c0f64e299c520ba4b538ec6a78310d49dac1652c9938a676382e90d3638a29cfc43520f93b1eb3f8ec6a5a71c2439f50ad8e1a4b4a763c2e91c523bca715cddd041239f2714c6d90d164bc4b334e079e1e3accb488e2297c301349da47edacfe3c02345cef30dee3c3a174c4330d322f8424b4135881204d43f6868b20060ba470386952cdd381e6e2840d1d3d0ba617487ed1d7237fe34a8eca8d171fb42048dff0066180c124868a9bff2f843f646958ad61a525f0c8610a4a144cb35927b08f51a56384869490c3149428984751cba11ca34ac6950e7d1a2e292851310c200cc23a868b08f5218629285130c6a1a6423c47ed8fda04d417496551b923b3c9e096768fdb04d4174840906b216e402881370fda103c25f84ef1d8a4f6c3778ec68fdb16e41ac84bf09de37549ed86ef0dee37622dcd6731b82102c6de43319b8a103c75c413585d2010c5f081352b620cc475e806d00d61fb47154331826a014402195b103b62f84034806b00da0924198840b1c0e039c6f843318a360d841b38ea31cca37fc714816f066239fa09acbe100d20ba420481350b7238246d685ad10c2380c2408ed69c1337348014dadacc63b3a2dcc13505d236b42d685b92cc63af26d6c2e91c1204d402184090a4a144c0ef824908f2400cb318ebd233a3b2a09ac2e9026a42b46d68ebca15b2f8403582e91c5601b43f6ce6700d2380428d836106ce0cc40b78e808663069418d820705c60c3c0678b1a826b2f84153836100d2146c03581a500da0d9c09a840b273e0c6c18790ad06620d641b387ed1c5142b61ac83671cca1fb60b590ac86630b8c103934516361ebc3f681ad06614e7e1ac836702de05ac73f90ada6a20b5a09acbe100d201ac036805305d236b47038e6d1c6242b412c813502de3a2209ac5cf05c607b43d79325032e04d40b58e1ea15b38c47368e0706c2146c0d2870d06ce148485686870cc60a3c2ec833906323bc42758e89099e0b94a5750ad9c0e12047744dad881249ba5f0c0430812023a174c2e92b8210245f08ea3200636b46e6c5250a2637f4b2384789b5b2f84ae080938e12024c7794be185d2189638486252cb62f8437d86f72d024bc476c80931e1d2f8628d83d9038a144c386852506da16e495c87091db6024c78846258e161894b478eae8c4b1bec37b8e7f25e23aaa2e6c6070cde1892174c5cd082207146e690ad081242e46da870b0e1a0f642c785db1ba2146c289852506da4ae46ec8dc506c20d9c8488dad06320ba4b3a85f517c21a6c6ee4dcd8b9a104420485b70d42371476c816f1b4b1bf474246a18b6e16cc2b98597079e0b749cf805300f201ec0378dad1b6a37346ea8da50b865a946e8860704ba1a84b498dd88d4306fc35082e90ae21ece3d981ec8b9b57042e68dc9081242e2ae0c1c50b5a57022e6c3cf08123b3cb4e92f12d263bb477885a10d42424471880572d424e2c73682e90b9a5a94b51807524c65a9c279849aad4f1a6c77956a58e1a176c3438660ad47381c73681bf1dd209740f687ad0cae4e52b50d69306c20d9cb4fd1c906315a7620490911d121c2c1b0870906ce38c4a4b8e6d061e0814171951d1de21be43708eed17ba16dc27786cca92f4e2ca4b889ead371a0c765569980ae0bea856c70d0e160f6485656978cb6325aaf8c137098257c2b4ac4e5258b1c2c96256938e165a3aa8ec70b2a395a462058094ad1f177c27086eaad1b165c2089382ad17104474f4ec78dee3b1a782c6f71e094bc6385870925e15a2638587091d8e) (ReplayFast.packedGroup 6 0x16e0008dfd2cb617642ef80551c0e39f478381bf0002109c80180510596596c2dd8033045a016c0008427026a1c245fd82090311016e2248ecb1e1e3c041e885950c0e1734aa4887480ab00047048dcd09f611f201bd0c700f9000601b805b0002015475e80011bfd07b6384869b1c89015601b95c10126016a01bc05b000200dc02a8e9b1d524b443418eb280ab00dc02d80550e1a0bcc0f68dd10bb619843418ddc85e7000409d8dc080ab00dc02d805500023b04b4d82e9acfe3b2a02ac03700b60ba409a805525e25a9478182f30cda0beeb3f8f0685e71c241798e750412375c437925108362f84a6742f3a7160c0478242c9841201641f34055806e016cb52841b0bce04d41b083671d22084402a877b292e0c3c71a8bd905ce1ea202ac5df2cb100de02d82c900aa0fe42de82e90cde164c09a870905e60bec928841b06da08445fd8bf90d3618940188037082a188c5da82491bf10db61748593026a146c1b08e7f006200dc20a8de908925a0c3d242fb8b7a19bc2c9813510de17dc6eb821106da398a179c2e90b2604d46dc82f310de17dc37e86fb1b6a3752179cdbd05d2164c09a9251006e36841798e988593015404a96931c29025697885e71c0e1a2a02ac3f905d219bc2c98001026a3a6c6e08055012a49444378dd71cce2064b444095826a00dc6f5824929b61b4476282c9012a386a02ac0310b7a19bc2c981351d0208448fa886f10e2494499e8037082a37ac22496831c02015417d43f9800207b421a80430c9204d41b5851b06c241f4979808f1cce380413f806b04ba06940678b4886db178c03d841b24c10bce20d86a085d359ac7038f0083db107c85c405b80023ae4ae08ecf000e000475c95c11d9e0f64386852506da146c28981c50b6e4ae49789668800f3b6437b96931db50006000886103da0ba40038def0092077cb418e0309023b5c91286851dc1001e0008861000e016c1798ecf07f23b640f682e91da617041e8813508fe0fd41648da488ff165c01b9271089e3b6428987090a42387426384b118ae28646bd861b0d66213a174c22d00b600041798ecf0b2e04d476982e91dae181c33782491bde113c926803685d300041798ecf000e1c341748e690412081c6e2816f1d090fe62cb81350e1a16dc0f68e991da637bc2278037101221e423f822d0b9a3b5c1748e690412081c1fc447f8b6e077c6dd80431d0a08446e243f99b8a4a3474242f3800221842d68d9d0b5a016c00081350e1a1c2c0e28ed305e63b5c2e3860707f2163c2e985d71db639a423f927b1bdd11fe0df859d07a200dc40292a90e9a1b7496743f980023b4c1798ed70c0e016c2ce85ad026a004c9cd822d1d3237bc22780371012194479342f380020bcc33e8ee085e71c3496c42e984e6177433541ed8e1a1c242d982e880b7000474f400780023a7c17985ad03da1674003803b0002218409a81c507f2138c25785bf100a203c954876f00b6371421c8165265238b442f8eda80b7016c04443f981fe1c3438585130e1214842638ed917e612c423f8c0b12be18742c785f918110bce0f6800701fe000443081350a261c2429082f30b6e131c76785c11db212c46058bfd0c3a47fa179c0011d9e17040f6859d000221841e881350e1a1c2c38481c51d320bcc6f7866f089e00dc76b8c0312b2255c40286150b1e1d342ec86db1db50bce2ce85c10bee21bc92880371bdd07b6003800110c204d4386870b0e123b4c2d9863d0cda07b476785c123fe12bc25886cd1db10ba61258644800f20540008861026a07140038ecf0b5a36a476982e9089e3a646f742e98e1a1c2c3848bf112b213dc2c78ee10bf21cfa003c007206a000476c881510c204d41748ed305e637bc0b583f885e7113c5f884f705e63b8437e83cb1d0936a62d68d9d8e1a1c240f6863c97e71c245f98be18d722fea1fcc00110c20fe409a87091d3209242d6843b17f62fc43118bb4902b001c026800110c220546f7824903b6046c06148158002218400382e91da640d476c8709089e11fe60186b917f900de01b967c85d340d476c870d0e1216cc31e8be11d0a07b437e8ece83db1a2477040079c3a0006003800103da381c17443fd88fe1fd2174c6fd1d2d062609a851b06c24ed46ee413b826a146c1b093c0800f38a41748ef11d4600040f681350e16146c1b08367031215cc2d986eb0dda3b9426484e505be38c418780071b9210d4b264007800e3ba434390ac800f00c403285a107a204d42e3860707fa204c40a881724a24c942df813b000e1ad442741899c520ba477881ed0002062402681df02d659e46e4461789ea25520c4ce891d461ac4386870b06b2144c1b38521038a0b5c2638e1f03c20ac4258801300862f4c2c78dc90bc20814736400183da38a417481350e160d84384836700023a8c7448eed1de216dc81a8e1f0d9a00ec25781891dca16742df88052552185c6ce8e6d040a4b3c6e484c91bb1367638485b70e1639da30bc00105d23bb438485b71c52062477290351d4614941ac85131d3237c423d8193089e300c54683e38dfe3bfc830418983123bca000c0010b2e164cb298ea703123aca000c1ed1c5204d428d83611c2e21bc436887124a24aa499e80011d2636747558e2507c64f046ea43e38b8200c49c1969929464ab4250843f0a6a185a000d2a91c52)))) (q (q (ReplayFast.packedGroup 6 0x37226eacdc1079602ea6e0c41f134608ac4e385870b0215e42c58dc1274e198c32989670bfa374619685f1220137362c585790b02161c9d389670bfa073c86f4dc9833627826e0cdc114be107c4d1822b138e0df403f82872c5a259c4c18a252a5202a429e94489b8308ac4e3853f083e268c91a8937aa56228a20fc967083e0a142c385810af2162c9d385fd0be255d43309180883f08acab489c712ce0cb42bc801303c2161c2c0858b0e724e9c2fe85f107960a0484381cf130508ae4b38387054e05fc2c0801b0026069c49b83391b4e0ed4524822b083e27846da938f064e1b94860816b02c2079c7b1819d134603ac14093111fa1107e0a3841e8457069c49b8dc123aa146c1154dc180fe27846da86e5064e411a6dec3990d9d36ee00980212c5a1ce40608633288936e61cc81929b6f15342634a19870e28626dac5810b161bb222acb8d0c3a22ac41184549b433d54207841121cd01fe03f80ff1b4236d418d8a032526472c9758a5f054e15e42c583d707ba1b3c35d88152c6614ac29b84c7147120566db8559102936de8ea86e313c136d618d8a03138e0cd48e589e125d621ec32f839d14be28e46d4c52b1b4b1ae48fb4da180fe280c07f858b1b42271c94991cb25d621ec1c8865f14be520c51c852b0d720d6c14d948113c251ec52486e52c65368603f80ff14060cac15385790b16472c9758a5f0d9e1aec3a1911298131d1c05d4721819a3c8a03fc07f01fe15e4009872118120cdc6d0838705360b4c14381de9b4301fc3908c09066e297c2bc80130b16271c36786bb050e260c0f18a1312cd302652f85790b1630244e386cf0d7636764e389e10b0215e400d8013050a0a1c4d1925f1306078c4b381cf03ce4202604c9e10b02006c2c58339050a1bb44d1925f12ce1b8c5fcc32703ce43025dac6e1241a2efa509c32d26c91c8603f80ff0b02006c975838d0e7258b4142819b1346497c4f08a2511f21604009858b004202fc0558721021228e42778a490de21b947e581e712cd1c864e38339034e2ed203fc0bb0e7e0e343848bf911f2162c2bc85810b0e4e9c07f807f066e08ac0848a3909f613bc5098a490bde505a115c5870042271c14d81a705a624dc75b9573047a08aa03fc0ff0b1615e42c08587274e1c844f0807f07ae0f7427d957f0a96131c50989c70d6217bc1908e4280ff02ec1e583c50dc60ea45fc88f901fe28e40d38181126e369c52484a127ee22dc45c92470ee613540958171033a01fc06480ec8e4302ec1c68bf911f2162c2bc85810b0e4e9c07f83d707ba184c390871b098e28e408489c71432558c4f04bf981fe4bac1c5919b0aa216b42c385790a56297c2628a390b1616049d386b90e2222ac44393f312cd2fce1bf93f897c31c240bb855323e52ed6a85893691e71ae44794b49850e2372514d12b089e3fa250cc29b06660b5a4e0c859103e52324dec29b066621be1d8830e8b3b238c50680af12ed06a61eb859d23e63ac41ec8ec906ae05dc1af817910de06a40b5816d1bb60f34206809312af13f403e41a987ae3ac41ab817706ca05e41ee82d71c42131c19c84b111da27dc0d4892a90df16748f983570e4e0f5c75883dd10de388426384b1148623ce35d89bc90df0f5c75883d91d9205dc1af8025002605ac0b081291bb613ec206964c8b3b0d9c1ac800110ea21bc0008e5f07ae3acc1ee8e23098e1672437c0011cbe0f64765836107ae05ac0b0816d2cde3a5c157964d09ea21ba43ac2db02da0b52437c5810b161bacb4389c090c30f6c1ee8f0d1e1e14a242fc8d71b7e23ca427c5870af20f6c1eb847308ea094431f48158dc22922407c73110134a2c2af445f87b60f5c22f45f98a8a1c241ed83dd0bf120164028f1f01d23e92402c0eb01ce3cb2266c43f09991ece07380e91e391ea679580eb1f451dee91d8ddf235d1dbe8cf863e8e9b194477b45f982f217e236dc08f1e711ace359801b0042036c36d8943034e241236dc013004202fc36d861d124a069c47346dd927a03344d246db9fea039c81b46b3927a069c47f46a18d4228a431189868d43187430f89788c4b10fc32883af019e4d0230ac7090e81181e0d981ad118517e62ab85288bc30eeca4045db8462176a2efc9f107c227da2eec50d2335176e22789788b7f290c35f89ce8b5b161c2c085790b164e9c512861d14bd167625882b31379165e1dd91b689bf150ca47441b89be106a271c5810af217ea23fc4111edd10de1dd81a0883f410c20dc5810b161baa20ad1270ad644ea1fcc5690ac647ca1f4ce6f01b90f9e25883e886db10dc93743018ae615f432042cb8812169c915405780ae0b2a179c5990bed0b2e017820b011106fe36593da82770e0c30f85310e2d04d69dd95da812b17d42f78b28812706ac771405b80b6304c2f78bf680b717c42fa8d6e80ab1514b1b4001800201441ac836700b6015421395f080b70004b2d80510596016c2f0809325820004703965b00b61784788809501270004b2d805b0bae024a02dc05b00020144165813b01264b047038135031305bc6ee41358002016c09d80932cb60f7c09a86250bc904d600080510596016c09d80932582381c73e813b01261a1c0008427026a08245fc80950f6504ee000842d0eda3822049c0012c8e3b3c6f8813b01d6372202dc0012cb6174c02d80931d9d) (q (ReplayFast.packedGroup 6 0xb3401b81a30a8a15042bc858b0d9a160414383890bfa0f341d886ed0ded068e01b85470a8615142c38579003600841e1835f050e0a0431e81a30d650d7e20a80370ace150c2a285870b0215e4166c64500c21a7427e860080c3161c2bc8645131900de01b89d70b0215e49c884fd00c200dc2fc801b002601f4071c08f1471018601b89d70c260e342fc87090ac247cc1af83cd09fa1db403e816f07b20f5c01a80611d4100de166867b092600dc00d8013011d00de166867b01c600840098491017e1584249801b006e1dec8f9403780420d841ee8285006d19ee2b68555059a16042c586eb0cf627748bb467b8b02006c1d8819b066e0d4c188828503f1177e2408e0287bb0f641eb876d0b710b362c085790b1613e427e86cd0bf606a42b085571b8e01f2071c5870af20e2c8cd85df07ba038c3b7863c81c719ec5f085550bf215e42c58055059a49cc1d885810dea038a33dc5870af2162c1d9828124e618fc166805487bb0e2c8cd82c50af2004c2c580210cf6177c20a801b07b60f7401080dd1b5e19f44d286dd0cb649d42b090268cfb006c01080dd1b5e194433e80d1019e243a33ec415207519ee1d9828124e60304166867d09bd177e14385de81c7277400d802101c610541ec919522b6120482045df82ee177c8f982c500260084060855513460e2c8cd858107b6162c3bb863507860ec437a87690ded18d60b692728bbf0b1400980210a360a1c2b68491018110562c385812a1a18d420a445fa41e4ec220ac45f00fe105427984f927c65104479867b04fa177c5058a4314a621844e745df8bbe23ce20a845f00fe4f8c27e84f909e627ac50789b51422218637093ec8bbf117c03f84f9082a4f8ca2085470cf6177c33ec561035306a4430467b882a117c03f854702ee54341ec83d70cfa0fe41ac85b902d6466a2efc45f00fe13e420a93e3288223cc8ba4415aa1a105422f807f092219ec26f4415aa1a241422f807f0026008420a89f111ba02fc05585810b160f5c27984f909fa27f437585df0dc23f5a476c0130af2077c00183d711da251c1188979089e43141019120928f3f1c1018fde91db25644b58623128d105622f807f0af2162c1eb86070bf206cc47384f909fa57dc36688ed11c60f8420a49e1864a4f3222fc1b913c2117c0da88dc88bf117c2c8c717023a4bac3b4445f93c2117c40a8d9c88bf117c50e89e108be16442af48d1836a23422efc5df13d52d26b3682d294cb44ac8a4840d1efd19261d183a913a91646324885710b246ac41487330e5a0d241d189f113fa10fc2c8848293c35434482c5870b0218d230bc58100364e3c2c586ed07b20f5c8c2913b22b2465c87190b30816277410186168e2f0f5c1ee811d1b6d1a0e1fd915a8c6b0a14335445faa1a0f6c1eb845f0c6a19ec97746358d0e543222fd50d0c6a117c34189e08c6b06d42c385810c6a29946ed95830cd606e414088dc8c6b2414298950d1bbe2d243098635119a0e0c9e887169bbf54342ae85870b02123c461866b0776520427f4b49aa1a0f5c23b958303722d22532c67b2a191bde53286f7230e1be488346f78dee1bf488a4a65a226465c37d91848b7f23cc2df4a2f91fe1884473498da2d61a863508a65131a18845174ddb87b60f5cb224dcd928e256422d896a928706bc4a14dbb80c236ea4eec6e313b9371e1ec83d71b8344ac8a4840b22c936ee75094b28b7316e4b2a4d9d837236724d6c5870af20f6c1eb958308ea11dc2a7863e918706d40d788c292e326b44a781cf12e136760d7891c94bf14cc29688ec94730f641eb8a392812102c524c40f1ecd28e61ec83d7222e11fc89f4a2590462172501c32b0d761b64b1949e18cf2371a4e3c55f26ce21624c1c631288923e606893de8b5b05dc2a891f284570ccc1e6407f80fe280c11588f90b5a02ec4c189a39b7648e24c1c5ad017601fc501822b11f2004c010828713064ddc06088a69307297c2d680bb00fe280c11588f90716066c2628a390af2162c4e386d50d8236722d6c07f140608ac47c83db07ae16b439c8a5f050e0a1434d8983134651ac34892ef144916b603f8a03045623e42628a390b0e15e44f08a4914be1da431e85ad0355292603f8a03045623e4262838b0042154c84c8d9f28821a3a4f0c07f140608ac47c857900264ddc8cf89c71306078c1e58dcc8ed315e42c586cf10f61b320d5c6b90932459a049c6cf0ed101fe0d58093138e0efc03f85790b16472c43d909902361d0c366905c835706ac52f8093138e42641df91ca902b0f642ac814902ae56da0d5c093138e0efc8e5887b1b81024e0498a5f0d7606ac47c809314be14fc03f832b28760d148fb41ab81260a9c2bc858b07ae0f740d5811d0a9a1b3c26341ab877e4a4c51c809314be1b0429b807f06561de49fa88a9052a20dc4f091ef02ae2922049c3bf01262f841cc92930ab229240c786e127da28e2049c3bf03563bd40498373065620542ac8c751491376629c8db58d7e47ba40ac709054e01fc012801323aa47cc6da854b1472510409486bf102a416a6ebc55307325114a608dc89bab0e5c9e9445f8a9e117a6e4c6331b3d36866d090eb1eb5370635c8a3892cf1ce420fc63318a908ae6e0841f134608ac4e3817f0b0215e400d8013078e0f2c6ea828712ce07840fc95831306073c0548fb303ce) (ReplayFast.packedGroup 6 0x15ac835441587ae004c00d841500fe157c298852f0a5a51f4505441580264f8c27c85f9136627dc9e38a0a87af004c46e81b51d4a01fc48e84f3277617e427c89dd0c92282c90889f683571ae429b9434806f028c11b40219012168a009c03700fe0f5c0d784c5035614348ef944100421a3c01b841b288200841c485810af2004c2df873f033617f40f0861683570084140919f098a106c01b8be10ed206ac1da81a10e7e059cb1e41ab8836161c2bc863d006e01fc4a1892b124a24f430e81aa84eb0ec413a43db866649f21ebc02105020f5c2c0801b03f20f6c36c8da7089e27721ebc03700fe0f5c46185810b16369c37543d7804200dc03f828111a200dc03f841b0b0215e42fe846d082a17c41eb4415882a194c8bf446d883600dc03f81b511fd106e143802087b32024831435f8abe4a2c94c42758666410a030cf290402083c86b40218b02006c1af8021083607e2010c35f1b4e16042c580210dd6113a010c35f1b4e1604009857903be018401b807f0036008413a84c507ae13ec30086da87af06d4463427580fe13fc21a84331e72253c4af8063a0c600c6945944c80430ce403080130af2077c2c0858b06be369c37a89dd08da137ca20803700fe0f640b7816d02ce13fc0318409004216fc9758a5f0abe215c8d581b510bd00861ec801b07ae00847c7913922ae42c48708031040209d226fc0210036037401b84fb050a126a236c1672645113e19b81470629106e2c0801b2bf24e3a1afc0130af2077c01b807f07b613141af8769080216fc4a185310836584c456883b035e5134495441b835e242a200c33928650f6e01b88c300fd0d7e262838b00c2004c01092390aa64264060846d28821caa174c3ad0fed038e29889c680c3038c03085810af20f641eb82e9135a15441c5919b02d617f421d42e9806e01fc1eb806105d2560c1ed84750a1a008446183b5050a431a174c0e300c258b42bc801307b60f5c2a892ef09f6477c0f182e9000625c42c0858b0dda15e436a85bf25cd0ba61c58691033506a69e381a3915a20eca2640e381c6068c03081a9006e26b42d6807d0ab2131427f41a381c6068c2718a388347018407189ad02d64d32071c2e901c6018400983d7004202f423b801b0026023c0d142e980c2038c1ed83d725de0e2c2a8919b02d6068e1ec83d714721a2453240e3806e01fc030801b07b60f5c0da88e30aa20e2c97784750d2201f4b1c919b050a0ed4062c15f29e9018603085810af2180403085870af2009400d8013004203143228641050a268c33480c1011e10040018a3912aa16744a340c5818a01841ec83d72282448c8ae840b141a25dc009802101824c2a062c1a300c2105430982e906be031400d801301c50d7e39c869c85d3068c030801b0026038c26f41a380c216042bc8600818b25dc5068621142901862bc801300c2077c00140618b0e15e4174864100c203142dc82e9082a068c1af915f083619444c3441b8026008411880c11fbd0d7e0d18415002600841af844f0462106a227c41507ae4494009802112f2113c20dc0c11fc50d7e0d1866f05d2261c03085870af2190401b807f00260084060923906bd068e2c3857905d219042dc915d00be01840d481a322ce1c748f983cb21ea1bec20d800880c30ba401b873f00c1068e37e83cb21e9031600983d7004251148b580c51452068c7f445b98026008406084390b0e15e417486410b721a847f080eb1ef116e600980210182161c2bc82e90c8200dc03f923906be06d4466435f86be06d4473435f815a06d45178fe085d30a1417487390042006c06e841507b245248b8848120590ba61af8439082a161c2bc86450026008417480c5004a006c2c5869d050a0f2c20084fb11da1b348ae91670dfa43d21afc2e907b20f5c21d869700260084062921885d300dc03f857907b2006c00983d713460ba421d81df000637341428697250a0bee7bf820121990ba6009802101820e2c0b5818a859b0eb432d80d1268106a628d85130b020b3417484330d2a1a648e981a885d30bec16685130e120f6c1eb82e906be11ecac183590a360d8428983d907ae466c0b585b902c25932174c2e9059a0bec38485870af2123c31f87ec85d30ba417d83590a360d84289801b07b60f5c010861308f6560c06d919b07d305840d042fb85d20b341f482fa89bf28344bb8623142d0fa600d802126f50bee2c387090af2191435087ec85d30ba428d83610a2600dc03f80130042030444791b711850ba61ec82cd05f60ba434d8eca85d30f6417442fb859a0bec1f4967f1c250fa634d8e1285f7105424082cd05f60f5c20a84811d52123c1ee840b0d323ba21eec51b06c21e921afc5870af21a4c31f42cd882a0f6476b8eb90bbe0b341eb87090b0e15e428983db08e618fc2c0858b00420a141f442cd8e12161c2bc86451da6004c01080c100020f5c0018e9f0bb637ba0d1c23112f100de2c38579006e1cf439d85690ac615ac0d1863f09be1a8402f8ed323e5068e1ec80370ad615a439d873d0b0e16042bc801307ae213c31e85fd03460fe496f8ded1b9e13f450641a38502006c01280130042100401b85810af21cf42fe873b0b0e15a42b5884f0c7a0f2c1c4836b0002095c05f919b02d600041ec83d71e7216e421d8954806f105401b85670a8615142c385810af2))) (q (ReplayFast.packedGroup 6 0x1d04436866d05e506960ac80cb000e001400081d300b2069400141d380ba39a20d2c5bd03d6199c436870905e606263368e4482b33714003851b06c2058cb2640cb80823b3a003c0411d9e05bc00380cb2d163712003c0070661032e38587090b6a59ea03cc3cb0d0a1852035c0010b32165472c405d800a017434290ac80bb010476780412392017400080031d723b5c03c820f1b8a01ac2ef40798cb612045e182711c0501ae03683e510c9017602e91c91b5901768e4805d008a4bfa02ec3311d9d015e0678b2c80834674002402d8cb6194465c4005800a01047794005800a01ac6ee4005800a017440c8e7d00ae00b476585c10002397c28d8361005e103c8f485730bb23c1c03c94a309921bbc181964c80f3000472f870d0e12204c40b87a110e22154179822d0cda19bc31f8f0080bb015c0168ecb0a361484788806b1bba103c02e8e3709d6133c5fa405d805a3b2c0358ddd081e3c4402b805d1cfa01e416f968480f300b4765840f0002397c01785c10b3201e4b4286e50196528c95592a2819708b42f3868b081e000472f802f0b8216641e881bd0e121b9436f94a31026205c3d0939510e2075430d82f3054e3c04336925880f31c243718d1880bb00b4765800505fe103c3718bd880af00140008e5f041e0622016c0011cbe015c02e8ef3040600b202ec057089e388cb498f110002397c1ac83610a260d9c29085d526723c3c16d82b3049a3acc26384b1212e1b8cb4f8cc680af004c386870b00ae017477985d50b5639bc2c78897002213bc9b5405d9dc2015c0008e5f0b3201e4711805d0f4621e4b498f112d4a3c1c0ac8469019637e20acc5e7083a1a2a065c0011cbe166422484671e0208c42e640798002397c2cc80570a4a144c26e84c10b621d44780844900f237e423c823103a61e8c43c85cd2d4a3c1a03cc05709821d442348ee080bb000472f80390e161c240ea805d054e4c34787405780ae3b8403c90911c6d01e628d836102565932035c16f0009015e759800500823bcc208818880831db4770402da39239f2002c0051d2e00b4a768f110df2137c787402d9d2e000438583590e120d9c77986fd2cce3c3c37686050ae60ab2002c02d00823b2c44f80051de61384b334005805a010476585e3000a0d841b392872bba0c4a020c013005a071c386870b00823bcc2eb80cb0b1d010674b80011cbe01046ee820b005e103c2cc80791c6e015c3b587a100d6075203cc02d061a599a016c2df1d2e000472f80411bba082c017836106ce39f4188830f09d23b2c84987ad0f424eb4787806b09ca075496b85991de5001674b80011cbe01046ee820b005e0d841b3800505be00b40d28e7d061e056403c8ecb21261eb43d093ad1e1e4b5c03595911de5069600280411bba1c34385851b06c201cc03d81f31d9639bc0658ef3081e1e92065ce970002397c0208ddd04160d641b385a90b56565c787966f055e2f3a016c36106ce0c4403b8312800b3a5c0008e5f00823774105851b0a42001403d80771d9638dc0168f1109d60b9c2678bdc805b1c2ca774005800a3c44016951d1d9500b60028f111cfa3a5c0008e5f00823774105870d0b9e032c3d8802d2752096471b80711c260974b2e8f06819739f42e780051e223a5c0008e5f00823774105802f0e1649c40658f0f275a1e7c333802d275238dc03884e51c261bd412e85d91e0d032e384860526d253b42578eb32d1a3bca002ce7d00a63a5c0008e5f00823774105802f08421eb43d093ad1e1e001403c8ecb034a11b2002ce970002397c0208ddd041600bc73e805308421eb43d093ad1e1e1ec499e87af264a0b9471b8057034a3b2c03a8e13019613240678004834b4da4b3740cb9c6e39f402980011cbe00bc0de836b0a360d8403a8e13034a3b84b528f0704fe09744c98b45191204b4065875489bf000438583590e120d9c2d48b492b5110ae5e5832517990ab698784c305a501ae0008e5f0e120a9c15782ad1e1e1064711404189be39f42158e970a360d841b3804100d201ac7098e37061e06941718197163501062158e970002397c1ac851306ce5314020808e89bf10ac74b80011cbe0d6428983672af24bfc020cdf90082388c1698193055a0604542442b9dc23a5c0008e5f06d614941ac851306ce113ca7881ff1c460b4c73e82ad2af201b42ff8df908563c0412b847b2c863aca236c36106ce1b6418892a4889f000472f844f1d2e082c0ff8ddd221639f2227c0011cbe05a46ee820f1de649bc770441586c60d5416943f9839e08da01ec1bd0b4a00f4a09407fa3564342012c3b9028e0cd482140138b02162c01281770b2201fc279854727c6510437580132776155c2fc89dd23e616fc7854013802606b403f802527c613cc2c88013125624c4430891487af1ae48c6407f80fe06e40094025802600940dc807e804b004c30384f9277617e40d988d72bee278200dc8371041004e1eb8013004a27f400d83f900fe36748ea850d23be10544fb841b8dc20ff220ac5790b16063c6de871687fb1284296855f10ae46ac41f87310e5a13441a483fc87f3004c4fe81770b02162c9f184f90dd626cca2089f70dc21afc78583f9232d009600984f3102a367403f401b802627542c080250036162c4fe86f50dce36fc45a88bb236220ec20a8d9d123a056c03f813120ee) (q (ReplayFast.packedGroup 6 0x151438481c9039605e42ab85cf0c2e15b42c7865d06de1cac1cd86130d8a06cc34a465d817e173c1a88371072e197230bc6170b9f05e438485ce8c2f15ac2e18557017e1b240d991d509fa185c46f46c9827a281446c865102c23fe40c090588d8b5064502465d872604f42e185570cba281446c89730ca2475409a80a913a21b8c7fb465d836647540a4867d0cb9163e0bc87090392072c0e2871b0e3e095c8e3836e817f163c2b580be8c2f185c0d988fb0d6717bcabb40bf8b1e004400f80bf017a18ec3848545285a1cec7dc86b30af61634239852709f21b4c2df81cb29a20a3a359c6b30aae16fa359c011003e02fc2bd80230b1a12fc9b584f1095a118c0bc85be8d5f0f143a346a18d4224640dc89328d4306bc0d689fe8d3b233c32988fa8d2b184c46c922f11f519c6338945c8d17186c4d7464586721912342c32b137519f61958325135519ee34982568c3706cc30d464583960714322465d98ea23ba324c38f04ad186e480861b11aa0c94324865d11dd19a629b86b92c6519761bc8c748c93240430d84f311ea235432486b909de23a2324c531064a0e748fb464585a6048ca6a461b9202071c0e5861b117e1e9c9dd814707720cd447a831911a614c4501461b877e161a30bc1b311a91856a95899e8c0f04ac26945ff8aa636e22fcc61f27e117de32d80d3163d179e35d89108bc71aec4db45df891e3b42270c6e313cd137e27086bb09bd176e35d89008baf272435d8a608b9f0ed42e74595838e07142ca45cf871a48022e6c8ab115e1f0c400958f068e0f022e1c5570032007c94481a1077603722dfc5870b7e24622d6c5890af618fc0e288d311f616b446481cf215d170609581048b7f06cc45f45bd8b5a069c49f85b98c3e24222d6c9010c3e23222cec939034e23ea2ccc7b30f51165679c894a8b2305d42c0458f8022007c05e86792b3d162e18f832913a1161e0d681a711b111b629a846c8b0310fc9dc4579827a09fa290c1770e120e6490044ff81a2033c48644e98022007c05e93750181138e4b786bb131113864e686bf147d137e35c89ba89bb251405488c48853126424d842908f5133600a800b017d0e9e09883210dca0e9c8ec42d785360cd416b448188a6141c25a444387764282114c2290885106620c8d0f090206e469744c3a33e0a32009c3bb0025120620c8d0f27c613cc66696251a5511e635f94348833120469785470716466c07f841916ea0ebc2628d2508f21cec699853727c63334360943509e634aa240c419035e2dd223cc41916ea0e2c23c919b0a8e06bc697447982da0e2c1e683b3191a11e414c8d33090233341c5818f1a4a24dc9e3448187160f3423c835b2ad511e61c5946888db05d4266442183b658a220cc9e30842090e1c58547048610648cd44219a5e0e2c0c78d250a5a1084227c8590abd10868d888350716063c692852d076a278c2108d33278e33348ef9377114e143468f91b703424ec404b8c3b29f60bfa210c38b031e34946d38d2b094242649758ccd01fe1afc25b4419ab420d646d743e58cb64eaa009c5572142004c0d043dd87261c9a1b4c5d30d5e01621b3c08d0116009a1acc097008e004a198c5450aae0e648cd8243292642840d0809700250c4e03a9262862311dc2cf8002861f012c7ab83f70b6a1caa052c60b0136111a009c01301490c3600991a68607004ca7242ff80262282179c0131d750b9e00993ee85cb004c94142ad80260da212ec01310050936009895a8463004c32e4155802605520fec01324b507ce00986c882b3004c36240cb80264b6a044c013253501e6009928e80b3004c2c740278026009a017c5c300b2082c017807903d602242cc93990ed501e602c820b005e4cba020c7ff0781001e39f80ba800b00140038041019601e470381592cca05641b08367061e5474b3441ed97be06bc58d415986ce0cc42f38dad26a20d840b2830f2cae1c2c37686ef0ae613bc95d4079800e010406580790a360d84b2681ed02c2144c1ac815883db0d8428d964d00fa00041ac870906ce058427c813505a6191cb2b40cb800e07f40f981ed008208c406596952cad08c6000836706b20b4c385851b06c21c243678573292a59320fec1f303da001c00083590a360d84384836703fa0b5426194e1046201cc3d242318a36497c8ea807c83fb001c02081ed03e61c2420c851b06c201f4a7e81fd2cad07ce0f68005000e01048e481f31c0e0cc20f9c36106ce01b40b2818883db001402091c9038e179c1b5852506ce14841388e0703e601b4abc816b07ba02840f68dac83e70cc41ee41ed80260594022935a83ab12840e9c5371241069602283f083134d7c18981f482b3466c95b40798002056403c8e4082b3000410682071c79032e28d83612c9901e610682031cc5017602e80791846187461540798c46187c676405d99de30b43108d028083010402e406b97360e0c59b405d800a381c7674007800a07b400280010196001c2cc859300d637ec728400782b2001402e80070196069403c8e6900b20b7c00081d3031221b443892a9267a07cc0ea8e5a83e70164000951d0dde13249678e4703ab00bc04441898b861c240c485f683a701740658159034a1b8c03c41a5800208241078e3c80f305640658007000a017403c80010e12069472a8e750796170c02c81eb0cce) (ReplayFast.packedGroup 6 0x269c14581e70712480437584e11cf10afe049808f12d216242c1857b038e16340bb838b058a0afc4d386630ca60c341d883b513ce036449f81e7019a4042186c28b011e269c4b481cb0c2e08fa15fc17707160ecc90080bf89fa0012049c08f083e1d0426e841f011e16242c1857b0b1a072c049861b0b7e05e405f83bb0cc2161c3288f07061902fe2c485830cca265400c801f017e037415f4093811e107c26e85890af605dc1ca919f0c7a024c05d81b913da1874780865d2401024e2bd85890c7a4f8c0498547233615ec2c686cf07ae18744db85e3065605b488943d78af61634367918d031e137a049c57b0b1a27b430e83d710f6024a1ebc57b0b1a27cc36683d689bb107c047828d09ba15e42c784e312e6187c2bd85890c7e16342748093812626ba271c5ad0c3e13a42bd858d12de1b3c271832b222606b448483bb0b73155c8ee45ad8af6162431f858d09d21b3c8c684f909bd163e2bc841f017614c40dc89730706187c9844579883e1aba26ec41f011e15ec2c4863f0022007c05e84dd0e92186c4b988d90c3e02a42b58fe089bb186c2bd85890c7e25cc46c861f01523fd220fc579083e0e241c5838707920f1c1a8808f0b1215ec31f8011003e02f426e85ad0b0615ec2c681b5017604d42fe86cf0ded13764a284dd0c3e3fd22bcc08f0af6162420f83890c7e004400f838b017a0f241e381c7038a16f486d84dd1fe9107e20f85b92402146c2c78579003e431c34a469d87961eba34ac90d120e185e3d683cb0e3916e62c6857b0b12163c2c1817901b215e420f85b9079613fc70845b982f2241c3d6890c8b1f15e404785890af60a0431f858f02f216e402f458f811e15ec2c482810c7e15e420f81c72402146c2c786170d2a187c484951f04ee19443a846958ed239c40ff8e8c8c2f146c1408907128a547c30f82770e99163e047857b0b120a0431f83cb0e3a3c0430f89448af3163c20f81950032007c06d81c7039215e22c7c195083e023c2c485830af6163406c858f0b12160c33180cd034e185c90081770d3a382a30bc6531c19163e2c781af133d163e0ca81a7119e05dc86c8645023a163c90084df09fe383a20fc58d0b060ecc1d88695078a185c20f471d8b0615ec0e38e7d0e3a080c2fe8ef28f5f071c0bc92010a3639f438e81a10402058c6ee47ad8b12160c0e381c50cc6194c3a892011d1e39cc0ff8e528ea31d4474881ff1ce913a61c8811b09d2229a3d4c32b23ed1e962a7872a86171b848c593f6860b0c2c182836e8bbb17740d047a3854230c2320c5850c811e8600592628f3f14c435d889524691dde1cc95cc8edf0cdc377476daa8621622efc5490bbd162e0848dd887cf00ec1f345218b1659221b4c1cb06d10cc6290833087b70ec41ed41bf872606fa3b5c54f2c410ab61ae82ac88cb106456e40a588ca02923b4c0011ca11d460008e548e3b000472f42ab87020aaa38bc321231d1c4e1d28a588e1b0d14aa342f5874a0bd236ec38d1f110a761b2829c8db70dec38946c5870a4f5a345c0112b190aa619f82a8884b0eb4a65436b875a1092156c36b0559170e1508141260d161e34585872902173c30d85c3277627e409589d106421b122c3c5870c362462364c7092bd51b1614a81048d5f023c3a046958b12160c97146178b12160c331857b038e16340e286ed0bfa185c37190b521ca080c8c346179322194ca30441f92922534329841e8c2b0c9463a441f8dda499a047c6170a42107c047861507721a8230ac08f083e185430b85210d5e26bc34a88b50d420eec9c689948d5f426430b46958fae1b14358808f0c2a185c29086c90d2a1abca224695811e107c30a86170d2a1482364c41f13a20a5430b92eb01fe1b248cf897306f60c8415c46c9854e107c4e886170732154c0e3801f24820a0c3198995288a1a6c4a8833b06425362362c6170732154c00f872b0d8a54cc6e446c58c2a107c30b8521011e154c1cc872b0d2b184c32ec6a10776197230ac6170a42107c04786a103720eec1dc90991386267c4ef8373063a4ac430a87fa8c2f107c04785cfa39a06e4a3b441f811e007c2e78617083e1a54719441f8e7258b41c68553083e490230bc08f0b9e1b1429086c907660e6c2a9838d0af616340d7890d1272194c0c790992786184c30b46c9878a02ea362c5cf011e38cc2e78695836a06bc45f465d932a328c50246178da61caa2c5c58b135e0c8c4d5408f803e151404783990c2e50b439b94c11b3d185e30b83bf011e0e64290858f0cba0eec347828c8cbb185c32e83bf051d19760478521076e185c04793e30732063c34a865d035a249a34ac1ad1221197630b808f27c619f41cc858f0a8a1cac30992eb01fe48e405186bf035a50fc34789088c2f023c29083990c2e1cdc39d93e3031e163c4d789f30d7e197448c8695076e2744190829512a613cc4fc4695923216242c189952bd2198c05f80cd207119762c485830b1a4eec1dd89d10dda198c05f91908c2f023c1cc827d0b1f15ec2c693e325f904f63708ffc817f28143298994811f151438485890b1a007c09e8737011e16fc0bc85570b8615b424884470a5213e426d408f827a1cdc05f89d70d26004400c84fd011e486209ec13d0032007c2c780db038e072430b827f076616fa30bc58f0b7e275c309859d1dba328c486458f817e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4baca4489bf02da0cac876471d87de54842da87228deb4e9425a46ed89f213cc3668a32882717bc20946d587461a72367c7a107e11b361d186af87aa0f44350c6e11dfa4fda34ed1bf105a19722f3c7f10bcd1a568a9938c8d0b15ec42084d28cfb4ec431184599156208c22c466b906612ca332c53f079e0f5493b86b9257d198647e8287119519761e883d30ca2120a324c5570a8e15b2322c83f106518fe39d838d076a56840b383cc89af0f541e886e109ad18f632893408c3727d4a2188da8c2f4edc22945e7916a4fda2f1ca3d023a23f22edc3d507a6212c3b085d787a20f4c06784848b9f05d42858a328b7f0f3c1ea86b90a6e4afc3bc45958b2a15e22dec1750a4b0f541e883d30fe21492285c5370a1516b61ea83d10dc21654268459d879e015435884b901fe4364472962d11f9165692388b7285d163e35c85370965142e1e783d507a61ae489a850a8a4b21042924501870e4b2a25cc4b90a0212f22c6d1071f0e081486b458997fe2eec3108c0e8b0f140c1664583874a1f722bdc3d307aa1fc22bcc5010a4b1b8426845218c56016227fc67524365172274cb69035e3432271c5450e55119e233952089c314c479a44df8732568a26ecf8d221a081486e441f872a06421acc35b24090046008835886cf00441b340138022004a121c01104850c0e008830285ff004417f42f380220bca173c01105cd0976008825c846300441184155802205520fec01103f907ce00881f282b300440ac424d80220932044c011011101e6008807880b3004402c40278022009a203d3970e4d0e7e21f94ac861b073c6d141cb8a1a06820e4c54f2b9d071e1d691c4838b145c26341278d2e1a34a2240d98436548a049d12b22ca10447bf408f9e8a430c84782011ec901860ff90d68047441c8618203211d007e0308f29210608248554019810e0fec79e4011811e15ec2c6801f0126008c143801907960f241e286910d3600440bb92010a26149400292410bbe535436a84df1db100660e38011811e024c01180190b1a15ec09382870022071400f80bd01b224fc48488bf0152072448885e7039e1b3c7df41c98046023c18640d98126008c14280190392023c2c6857b0b12160c06c8127050e069c06688c9061a15ec2c681c511a6073c2ed86cf2011072646781a71219071e0498023003216342bd8589050a160c06c8127050e07141c581c712da24340d7899f27c6066c27f898f0dda26440e786e32015071e0498023003216342bd8589050a160c06c8127050e51fc48480cd071605dc0e381c52026403470981ff24020f0c80d4127850e0a144a4947f128900660118093050e0a141da81790b12160c0088019038a007c06e90c70cd6428428d9201070e0e2c05e8127133e258c4bf89c311ea196c0e780a91f79049e0da88cf28fe2322011c0930b060064011812703960e7c2e786a10372107c14183bb12a225cca40935713f2101c4f681c9038a000c84a83fb091e27a220fc5890b06006400f89950cd603740688fea873f008c1cf897f0396160c2c681c50b9e1a8427489c3083e0eec4b19481039e1bac52286e12169107e011839f12fe51fc4cf439f804627fc09380930506258c4cf839f0b9e467c92e8a21146a14ec0e9c32f1b49072e011808f0e85072627481cf135d049e0478a07004606e452d4023811e008c503861b035a24fc9dd93e309e6273433e8a4f06e631d2011c08f0af600442c681cb038a007c01193e30c3623640e9812709f21b3443a838f017a25cc0548fe4824f024c011808f27c6186c0e988d903920714248869313da567c21f80ab024e19244b941d38d7213e44f94023883e13cc01184dd09f2074a26ec07f035a24b203fc77900fe228a20fc023135e24641bf86bb09f213cc4f989f90a6e0f5e8d1942e8047023c27c84df2776008c4d789d1057f0c849e64023811e008c30d41d393e61a141bc82be80474eec2ab81790af6163404786cf0126008c2a384f909fa13cc00284ad0a52074c2b6869707ae466c1a891dd0a42137c87c43d7838e07140b0816d02d6068479c839b0a4225444ae8bf30b290afe4f98c751461074e00880190046007c2488dd28127023c0498a6103a628140dc81b3035a295447d893927c64eec4e489e30cfa0e745f984f91475074e047809314c2074c52a82bf11f616742ab95a123aa05244f18a4b1b7e22d48d890610bae0c361c38644857f024c0478a6103a6295415f90d901fe13149f18a3b139214dc35d9333115220dc8f784f31495074e0da81af11f624e40bb838b1b4e13141da8a4b147648042508513264e477c07f81d313910afe047809314c20dc41bf86451391024e049808f057e16242c1830d07ae24fc20f89a70cc6194c503857b0b1a06e452d861b27c60e540c786d50e82137c8c9441f940e16242c181c703920eec33086512b2609fc45c80c90ec24f7c515919f0c350f5e049808f057e06b4503430d85220afe049808f0b12160c0e382bf14b625a4186828b076606bc49f81790cc219440da890107161a743a89200861b023c04982bf14b625a41c48281134e0c343d681af0d3a24fa186c3b5035e24fa15fc093011e160c008858d003e0afc48081a7127e369c0bc83b51b5e4eec52789e7061a0a0413b8989017a02a437a86e70ca23fda186c08f13ce25a42c181c70b1a) (ReplayFast.packedGroup 6 0x13142c78a3687d3072cb2784c50322185c1f4861709a6135c0d7892289af4c9c28683d107a611441da91b70256032429144d3ac9e028c1e783d309650fa605183cf07aa0f441e98a1b08a6207441f87f509a605d409584d68397064430b83cf07a603fc08e83e90396028c30d86070966286a303c61b0c2e181a30dc0af146e006c51143e98236047405783e9023a03fc30b8607037227d2303c3cf07aa178e0c284b48397046c08e81910396286c2de89b88397046c08e80af03960fa62f18a368397223c286811d039606bcb18892883970ed41f44191815e0f3c1ea83d1145a2974297860701fe047452084b5003620cc05180ad107e262c2698395025606e40d781911412072c4a04607815e297430d964f0c0d186e0578a5d0a5e0f3c1ea83d107a6028c229881d107e134c09581b9035e282422889408c2f02bc298853b1445173e05785cf146e14d451145e38b7a27122ebc3cf07a619f22c7c821106e163a2e7c52d0a5e286a2d6c5ad0bae13142e786070b9e14c429245db898a02bc1e783d1031e0634610835306a202cca5b82ff004e067403a8743223e11a48a445d78b9e175c2a885db1252467c0c6897b037227d4993888f022202cc17f85bf28fe266a2edc5cf0bae178c2988551079e0f541e883d326ee06340dc85bd1362176c48945e3928229042f18607837228222f1c18d0a5a15441e783d507a20f4c2edd327111e03fc05984b505fe20cc9918829019212122ebc1af0b9f02bc52e80af26ee27142de8a37098a0fca2dfc3bb05ce06722dec5370c2d16b62df84c50aa2477c97580ff0b9e149435785ad0a5a0ea41d685bc8b9f02bc1e783d1146e271435f85250af2191425c45bf815e0fcc366861b0a5a14922dec9db12520bcc4cd459d8992178a26bc451125112ce259855e83970ed40e544b3944a114a1fbc74501750fce3668a00861f0e642a9830f0bfe013c1f983f70b621dda228c3b503964c9a0c2ce4b0abd060e05785bf1401006e1e783d507a6006a057c0af0b9e135a057c4d70b3a060c2de84fd11c202bc1e988c10bb636bc42280c90ec252b20c1c1830a86167426b818508a202ba0c1c59d09ae061405784b30bae060c472854708a3090c33241838b3a135c0578183079e0f54330817508a22074410883f106e176c2a3932701fe12d22edc0af07aa0f4446086072b41114605783cf07a61144229861d0bb519862ce80af079e0f4c3768685103a114422985db8c46028c16286608baf02bc1e783d3145a240c16282430146250422981750dda2072259c4d7015e015435889d70c26060c1e783d507a20f4c2598833107220fc376882309a605d4228812b2b42248a2cec1830a6e14d405783d107a6175c33685db11ca28b412182850b3a248c4cc883301a6196c414848a8bb702bc0c185370bae14ac1e9962d0922240c43b919f050a25044c589a9075e033c32d821b2359175e05783d107a6176c4198829090a120c06486511b5e175c49d45db830614dc29a80af07a20f4c2ed88450ec2120c328859d14c5176e26b83d10af1135e057818309e60f3c26b88f10a8e090c993892f01fe176c29b8a5100aa175c358882b106a12e22edc4f3015e090c49781750bb5135e057818309e60f441e981730a7215ec41584830ca2196c526828513390616057818309e61cec26b818509ae02bc39d81830b9e1a0448145cf830614e429244d7815e090c39184d7030612bc27985cf125d1c8e0c184d70d0314dc29244d7815e1cec27984d714a1149629283490d5d19960578183079e0f541e89327071603fc0cd84b5106620fc37684d102ea1b9c48b418591e21994528418389e602bc0c18185098a28ca0c2c0af0306061426285ad1251135e2d68940830706140c184f311e216b44604185830602bc2798daf2b42090c064812b11e2135c422876109e623c427e88e107a652b2057c0af030a246c34083a92776274a340c0af09e61abc4fd418589e602bc2d689fa830702bc0c184f913e9060e0c187230f4205cc1e88525030a165449141858e46060c3d6868103091eb60b9853f0a491a060c187230dc213f41ea83d10e760154b1686b11ac601f42688849107e1fac4488471147a24ec4f28853074e272a238c5ef0dfd0616391817307a225042ca852483071c8c37087a102e6568409586810a7e0ed4ad083cf026a06140c184f902c2290450d8fb1209611c44eb472389e61c8a3d0c53d02e613cc292872389f228ca376c3d507a61fd200dc53508a6006c25a4413879e0f4420946d5892215b22c7c3cf07aa163a20ec467083a1c8a342c3cf07aa0f4c29d861d1fe502be27980af07461abc0d988f08d030f541e886848bc71b3447840af8daa02bc2df86ec815f05fc057868114c64bac3d687a10bc51eb619593e313951e86057919f0d02261453192eb01fe0dd41d183cf07821ff49f1883513961afc25c46818d021cdc1d186af09e62942340c4910a8e15b42aa89830d9a2942057c54702ee02bc27e83cf07a2289c51683a30d5e1cdc384923925d6511450f80a50d02155429484d9223d1da602591d08e9b0014294469587aa0f4c34a4013872a1e2c058919b016e004a30bc3cf07aa4f1c36092be815f13cc36a8449079e0f541e986cd149a1bb425785350b7e2944a16897d0e9a23c40b980af0c2d1d3639b83cf27c6)) (q (ReplayFast.packedGroup 6 0x1914622432988ba0a72186c64909fa125a12ec32d0619018e12e83bf00c60a14003825d077e018c0da8329050a0a045858aa707ef19442eb432984ba0efc0da81af00c60fdc142832887ef09741df8063050a0fda2d3c6bb0d7233c21fbc25d077e018c3fb84c507660a042ed94df0b5a0d1c1d485a6865329e459284c5173a1ae42988ba7050217c42fc8b3a84bb09743f68329035a2e92194c7ed04ba181c1fb83a303662c241418c6526ae35f49bb818d19f20ca45f98d89031e30841a980b3296e1fd2194d37719f20ca460647ed8372097232ec5bf0a2e0444966425d84ba181e3f6865d03662c243038cb68fdb06e432e47a1872a4a42330c50b16c1176e1c587a08b5b16b49ab8d7f0eaa50622d6cc6710a2316212ecd530a6206bc0da8b7f15ca097462293571a8606349bb8cd7246a13844568d0b1076051ca2685bf1a960a84a5b442199ae31142108bea84bb2dfc12e925d1006335a031c65d00c632dc2ed8287000d018e0d781b500c62aec3f68a79050e0ed455d853116161cfc2d194650b5a22d2031c1af098a19840318b4f16762e741c1821b26661d64455924326ee1f0c0518b61046620560e78b2480c7198426288150aa2490c0c69377264e02cc08882ff01724c8c0398063195e06a463d40638a620eb40318337062a1b644074063a8fe018a40ac38b098a20543d0d1d50f42521a40ac06307062054311946b195e4f2464448159aea0fa468d406398ba018c61b48138172490a330d19f050e126439f80e1005a45c232ecc970cba1982401c1a91a9519766a981b515ca197464b47ff98ba4f1c61347f78aa2490c0c69327016604443fac2ff0b7d1fb6a3f8aa68fd717c419687068f67033c0688b4e8f5f08447a94247847a091c1b747ad8dc659c23d4c6e31a351e8628692028ecb1d9405680ab154d1d9662c80a915f11d665a78b9528d62cea3aac61d0c3e3162391c119016e593a01ec70b24fd004e2a380128037006c01e46b780361ada080c01b02011bd600d87588ae3006c2b846ed80362132366c01b0ea91abe0d68a788d3b032409592888d0b0a1c34246959b5e0324328843f27be18f4415833d2bdd1a0632986808d0b4d5c55346818c3a4a5c3398341067a46ea33ecb4f28fe2cea2ded3570b791996051841e8cc351fc622465da33e122c6a14645a33e350a30dc2e72ac1185e14a82ec8c0f176c8cf85e39afa122e24588068bb751fc63245d7870646d22e7cc6728fe32e22dec283188916b68d892351591169e61b8cc91a3634843608e6a8b3b1b8c5b8458f8dc60c9460b457ba38e0cc22a6c2710629149614d95728a471b8c0f390e48a171aec3d444d7864e079c25a90c089a70a6c7a644b5a8c607d403b9322896717c4a2a832d28b512ae9ac836e88b30c74a0d4453aac2009a209c65b018d0046975801124710fce2a9896687d345e499943d5a3621b6a1e9c543092221da1e7d2eb022248e4a4985bf01660bfa057c5b507dd006e00d81b5015e0f3c50081b300350f463719212879f02bc00d83cf0a7e297429e8a2307a2291c6d38935075e104a1e8c0af00360f3c29f8a5d0a7a288cb168a570dc21974416920a879f02bc00d81730af620ac32e8a57015e006c0b98695050a268211dc5d30397060c2fe404f8732013c11d83e90bfd06460459239017302cc05c8026830716a42d3877682a3063c1a89480818f086c0e3401b8036072c0c180c702a206bc0c88da729020d440c781b90a620f3c1e989f50b7a26c44539377014612cc4f741918a620f3c1e981b91236131449485bd12264ddc4538191124505461e88a1f02a226fc2de8a330a6249741ea8c2082a30f4450f887b146614c41e783d308b2157c42c881f106a114c0a883f288b306e44fd43d58146175c4be43d1835e24bc3879377137e16f42ed8a32809f013c9de94210eed031e1e881830396006c1e783d5018e2944975944301fe116451940c787a6031c07f811d023204440d784ab1b4e05242df82cd132d12ae1e783d51252116629685e2818f0f3c1ea83d325d628246d393272c9e25042958551014605d451687f5103a031a1e8c1b90307006c05783d107a6291c22c8a01035a24d4a409485077603240c189a089171d8445c938c88b302bc0e5801b148e02bc6d3893502ea131451b83cf08b22974975909901fe2714245919f13021afc25c883d0eca51544b24459815e369c49a817508b1122e05783cf07aa0f4c51b85cf0de91166262850b146d104e057962d0d3a295a1f9c3cf07aa14dc25a43e99eae1dda0a8c0a327b1045e2558151022e4c7a0e5c1cb11b6006c47880af11ee06bc6d388c0839702bc0dc88f68307196c9c6882d0915006e292801b015e23dc29688eb0a62240c0c188db0a5e2394b1688fd07aa0f4437084d1108a206c20984fb11c1060e2ce801b8b5a060c0e580af14460fcc2a980af098a4c9c4478a3701fe028c00d41cb8b5a060c0e592eb079e0f5407f811d0b9e178c50d41cb8b5a060c1e783d30a5e48e40c8c0a30965060e0c881cb07d2060c30b83cf07a606e44f7855f08b621644ba881f072a51bc229418387d2072c0c88617015e288c0578a01030628dc2a684d308b2188c92e898088b30f3c1e984592be9134e05780a3015a064c1ca898087d3072c0c88617015e0f3c1e9964f01460fa45118453015e) (q (ReplayFast.packedGroup 6 0x246cc8063161a10849dd8d2d2aee17bc27e8d6c80c7002400e802918d24f8c67e8063098a0e2c6c68c1126de191c0e7832d0d7e422c194c3cb2165018e004802918d200749f18cfd1b32355c0d68ba9277634b41ce831d11090076031801d001200a4634947f03b30a1465d40638012365c0318009005231a46cb8d9928fe32ec00e81af17521fdc6c085db0ca218846d58d2c80530ca41438329050200246cc8029065232ec0ec8b0d07a210860d38ba887a356849dd812b1a5a3044a8786e303ce0c9ca6988b683b300240ec8cba865300246ab8029065206cc0d68b0d00262ea2194c0091aae32ec0ec831183662c320ecd19f09163602014c0091b2e00a48cf8063836a2c3200ec009003900a6004801d050200246c0848b197500766cb81b91aad002621083d1050a002421083d10952018c014858909f200742c781a716762c946278b6080b315dc84e401d87660e1c19c946503b200743589061115222b43af876300b203fc0d39281174e2c9414d963516e100762a1817f2a9e02f400e817d044e11148f284ad06521154239964705b203fc02c9223062111562a18565091a1d32194c6131cba52d416c88ad01fe1d8c02c41d983b21ac484f9061115a1d8c02c80ff0ad611dc01985b528e907660ec8311115a1d8c02c80ff05b200cc2b584768623199493b8d8a83b3150c309953b296a22b43b181d900b203fc16c80332ab2182c23a4059870a14fc02c41d98a8615941944059830e069c3424029801212a42c78385034e2e54b038b2480131084031800907a616f2004c063277612a40048d2b20c622d48d8927709f2362a004c06309f2018c1e884210aae002427e84a92b4207ec1408005076604d46d780d505fe03240bc817f04ee09ac13886030bca47740b280291e720734922803300b2169c32387d3062215ac8c9858d0cde463202cc543070e51948f281d906de15ac02c829d0c1611da014d31317750026031842109520f44ad08daf01aa0bfc01493bb076605fc09a85890186190c3fa817f0eca032412c83850eaa52d47fa800911560f2c13b82710f521dcc7e78ff11f923a1c22a80ed0c9a1044444458988420a041e8c4a900c610842c483d107a60a1c0d3867c87a3018c1e885ce8d0b02a459d45cf81be03843d9802d204e15ac81d43d180c612a42108daf277603241e885cf09fa13e433288a3115246ac3e4875f0d0a32bc3d68c9f0d7211c2342d50f01b230da332d27723ce31721e8c0630842162427e80052b4204ac9dd8daf076a12a41c486850d2a169c83088a30fc2199465c8d2b19f60eb41e84695a776155c0bc8543218e027c04e95e50a5119962d39061114622ac3f088870cca322463d87ad2429199632991fd0cc91a162ab85431b5e13e41c483b502f2431c04f809d053a0dba332cc0517ba49dc907950e8b1312a421085890b7a0a1c0d387588b7b018c210873d095205fc1da828709f2519406187650b4e191c7fd4589895216f42c4858e8b7b108403183b51b5e4eec09a85bd197234ac3719463181e0c9c0f390e50cc30f2c86045bd80c610842548daf01924eec1c285bd005a4a5c6548d1b0f5219160f394dc8b7b2f1c3408bfe8b1f069c5d34589870a069c5a792ed172912a603184210b1e12a42c4864514f2198432880cf0eba16f2322c4c527c60b1486c8285233e169c05180ff0c8a33ec6c58c67181e0dfc9f493328c8b169c3228b3b28561ffa322c61f10d20d1ca0c45898842163c2c48af90c8a19861428b0a8c8b0a045538a910706581a2c4c0630842163c254854727c60e2c14285890502480a2c4c4c50c8e169c1408803019e190c81f9033079601742c4832d203112a61218daf019212a41e98b0b262616f61408aa68b1f018c21085bd0c8a163c55d8a79019a4e3432d88b5038e46c41a0933309f22c0227fc65309fd163e26293e30b4e191c06f87b30b1e1244814464584860f4c9dd8abb16162b6432995652a1e22dc45c87e50f9a1c4c54845bd80c6108425485bd0bf31fb455d45bd80c6108426293e30c8e4f8c26285a701be1ecc81f873d0b1f038401690388a1717bc74344a984862be434286951615108621081b30842018c254850b0b1e1abc1d193e3233e06b41bc8b6116760cac35d8bf307822e743fe8c2124961f5c05188151b45163e1bc855707764eec8db81a10746035417f818d0b1d142e28583a30d5e4f8c40b925d0bf21982285c37927760e8c285858f8b1e2b62285d3bb27c613e42fc850a8843018c2108ae50b7a175e0d38b7e8b7b4eec6859063116a46c493b84f91a9510862de806309524f8c0c6919f19ae31141bf86651aaa124421045bd8952350c2de8ae526ae175c62282831aa916f66a18063095219142de8d54902f06b4401cb9526ae2cea3facc6726ae35fa332c61f262646a4064844316fd19169f18cd706fe151c29d861d171a22ac411935724f2199462245d7870a14fc30e9349171912a62eb81b30bae0de403183a30c8a2aec35793bb15b20c9425447ed89162be2322d3e30c8a1fb492e81ad0cf91fb61d186610a6e06b45ce4661835a1982322d3e30746155c9dd86450a1614dc2fc8caf233e51fc62e450b8b4e47dc2858325199119160c78c210c0f0d44a4c45f98a6e14ec6ba45d780c6325c2eb8ae509f2352c49b92768baf325c2d6d47f0916) (ReplayFast.packedGroup 6 0x32046878d070d02344216dccd319b633743408c72822f0cec08b909923be046c453850f0162009c03a84eb0c0a092416d441d823605c416984f51e8102960bc85532472511413e80a50c724e4a151c5e105450f3e32d8f4727190a8e6d39485019254bc0ab81b9036a2b4455982558dc6418c19388b711721f943e682ed0696160a085cf470b4503de03c801d00361cec39c80f70216365458481a7174a0a8c6948337290e051c2d38271062a095460642a39b2a48c4606410b81ee007400d873900f206d41888aa71616042c19b9487028e51fc55d827115220c5412ac5f10fe5042e39c8b0b071a2b64ab29063116e22e445d875f110e20eca268b010a960f3c54840f780360a0400e801b0e721cec03c80f71b2a32dc32983ad2a06303207bc739036a2c2c55d8a9101eb194c3b385a280f3007400d838d0e1205dc2a984c523be223c975807918aa09f40cd82550b5e0b0ca4586d30d4e03d4142962d12ce091426f81f706de0f0c349868d02d63ce40ec95e081eb007403c801b071a4bac07a816d28d103d600e829900f3007400d92eb0222154c44791df098a01e40bb87090e76042c19b841d01ea02e4048c14b286e4f1415186eb095a522c048877681eb007400d8079098a154c8ef888f0e761ce407b810b066e524c07a92eb01fe028c2428d9519f230346328d891afa0cb40e786bf0c42422438d908a890b06bc2c48ba7164a2cec5b08b9d172a157c19686bf0c424fec42c441d8036007407b87390515042e00e801b0e721cec2a991df098a01e40858d9519f230346948d8907a30c842f89302847f490404c836f02bf0b0c01587770aee1902085c1af2bfa00c45ce40f7803a006c39c873b25d60444a498553111e477c262807902ee1c24058802701ee0ec419b828102961a3c128823f0492522c43586ab0cc639bc3758183062a01cc036810b035e32dc3908c0c82172e9c5928b4f16c2194c6e840f7803a006c2a9873b23be01e414080f719f232dc606960b1a5103de0d78b2516e22d3cb058b60812302942ad4079803a154c00d838d076a4c9ca49802900f205842df4079812201e414540f5a13609543bb4091803600743848553076a4c9ca49838d0052063c8ef888f02ee02c414c82ff01224c8c1e5868f047e01cca4591890d565812048c02701ea03dca7a82210d9101e600e855300364c9c1da838d2c5a1ce44b384df00cb0f340af93228037107400d83d10bae2b9200dc41d021600749759239014615ec25d87371bae260ca22827d0122025c04c86132922006c0d68b3b172a4f8ca218b61173a14d493c88270f8e0fe4592401b8e6e5114314862f0c260e6413e949313064b9491c80a302ee15143848b7f1a8605d4067843f27c6510c6a5853524f220743c7882927be12142e3948b0da65a5c03c869f080e470432b83b72772019422a84a5203e006c80544bb8af6107408584bb035a2e9c59d93e324122d8225dc01d25d603fc20e810b1aaa2dfc9f1944319ae352c35f83af0b1e033c328941928524d0430988b5087a140c2839445106a15ac25d83df25dd163e2bd841d16fe0ebc6228d430c4250622bdc01d083a042ca16857b035a2e9c9f18b6106e60cac903457b803a467c085942d083a35545bf86251a85107600e810b0a8a155c2ee857b2776163c39b93210ada13e424880c30eca1bbc20e85e30366182eab28ffc8bc71bbc6a18d391a9611541f08fd68b1f042c2bd93bb09fa163c0d98b0b0c9a2b622c7c10b09fa4eec6aa85e31a1515ee085801d2472163c059857b0e6e375a2bdc01d021617742bd458f803a042c2ee83310b1e0a322eec10b003a50b42ee93bb0c1606cc5858ad909fa19363598aee8c174eeca168d551a1613f42f1c6b31a71177600e810b233e48e4058868f05324bac2ab81790a8a1c2438d886b0222111c94f8529288612b22d6cfe51faa12c47d6458fa85a4bac26f8161251111d635f870686630eec19843cf864e128a085c01d08ea16b46a981ad02162e942c7919f079e169e2d38c648b1f007484c92eb02220e640bb949324721c242f18cb70776018c179858f0181173e92582a88b7b1b343d845ad88ea00740d78e8b037206d45bf8ae50b5a467c1e78c4528fe325a2d6c01d07324bac08890992472154c3848d430916325c03183bb05e649042c7c09906de4624a1345898a5a14bc6ba4475803a11d46a98d95035a042c5d2858918ca163c1e785a7a8fe32da2c7d4031af916268cf80631afa122c65b4565816e009a23ac01d035e06e40da8b7f1aaa2b942d68c9700c60f3c23a8c451a8622e43288621242d11d61798474894717c49f995c70e01040e08186f50ae21ad425186df0d4912a632a931681f71ab407d84ac88eb218c68544598caa4f7a22ac6e31a1510863718d2a87a306cc3574311835e06d453c41d98dc62f72085c1b903662c22031c3bb04420e543d080290b7e0b9c17f9507236d00a609f81110bb90076004802918d20074031831103b22ea408581a71619042e5d481750e7a4f8c142838b19fa32ec0cd87b306f6086c1d58d2d0cb6042a0ecc01d00c60c4439e8009005231a412183b527760f4c27c8b0d28ca34b43b28d8d19fa1df414a878303b20e040b9952c862300246ab8311035a2ea2188c009005231a41ba801d06224eec696839d27c6116467e4063803a)))) (q (q (ReplayFast.packedGroup 6 0x3c005815a909b15cc0ee42018402080c1078f508403434c1008f829097212c426820d03fe433a426d0a3040e41fa425d0ff2112080c85d48499092212c10382111e9d212e86782051f01212687f8f5d041242ea2c5c58b1679211659e858b16c501b684791070046083c0fc806d1ec920b679c882c907b4ba4889483989424db4a07402b852a00aa41bd30508e920be10d836a8eaf0dec10d87568543086c370836a822b0a8408a93fe80571d4c3f1802a905b36845fb482797aa0a545ef45fd84123d7a2e9c3330536565c2fe94ab0ba60f6a411c3af27b9031e32880c686470c8c4014821a75e22e22c5c1cf164d041e2c5941f0ffd040e08381028fe70cac3f943038c6e0c0a026c3990aa64424026481da81e4a54a4d481b8dc2463ca714819a9164dc2272c4e502e1205e21f8c528eaf196c3ab4815839e2f7a35bc3b91e9915c631786d2852f0cd41ff4101820215c435b8297056d034e1d680d285b7194c16d950e90070e8c75f48018e3654ea3e4c2630f9222048fe47ff86fa570a3fbc37d0efa1afc91e478d8efa1e342c542618432098443943ff853655b208fc6e5281e20fc1ff41138226047c01347f58aa6477ca219445172209f23f9c32f17a91fb632d8fa48fc304ac3e8c6e123da492499947a9887e196c3d447c7875e06aa3d9c6bb0f630dfc1eb47af8dc24f948f647ad8dc245da3d4c5350dc212848a987348f47151439d856c8f3f0ebc22f478f81920e7a3aec6471fc9075e0eb802688bf117c9fb475987c23f6234ec32f07810d06a7c93b085df0c94a8788bd100222e43e688b70fca1b8c9588341067e548c34e82ee8eab4fdc45895be8e9b50bc37088b70ebe11c2069c653087e034a212c8070fa21092069c0d326810b6e45c87cd116e1f9416d47338bea021c78d435586aa089c92045e78942179a394d3f311160fe2128c9d704a20b12251c8b711721d7c44384a28e4b17bc72147218dca1e7a389c8570db2476a383c65106bd1c060548c328deb0fec68246ed86664d8211ec23d08291ba611386ac8387070c37646df86960ad2154c2a92be51a5632886948d9b1ac420f460985062aca180c3010c11132e5b494f710ad0d2642b8859235620a421f8651241646fc24184cb06921fc2364cdbf29c62d1235ac5f115191ace45680ff105d16c62d885b50e491abe59f8623175d1ab61db92ca8d4f02b454e46a58c424fca34fc52f279d1a56404872c8d0b18848dc467f875a501233ec0ad2a99175e1c285d68cdf18743108b408c6702ac0568a9887cb0eb41f245a187522b1201dc03b26a514061d8850080131c3c00443e78b420f9a2e6c3750b990e5e1cb86330e551996297852d1af1198e299852f156d195e68893b1185d1936ac98abe8c83068c3bc45ff875a196c4048732809b078c02680490bfd08ae1d8822a82a33be40a845fb830617ea31cc3b1007918b615790448c531bec37e91728b1b07c42c646058d7e2e8a2f1c50d26011636374831482a7054c3d1420ba46a2e8a030c00300c23d6410090b680c3082c7a5402380460184103820d210515962c685651eca082486145dd8006177410681ff219117768798203216d018603090aa8baf0dfc56640a1844602822e3c0cf01a22d1a181c54f060516be298853315d5032e299852d15c502d606580b5004d169e80185ab1e71163e31682530eed1626640832118e5160e0678b548af74c6466e86b919a90a96152857f271d0c6614d83188197032c01345658f5e163223fd40908fe292488b44bb87460eb4b0d40cb8196493a0a1c14d028512960588564890b18e4369441f84fa1ddc3198746883b0d74a7e80ca85db14b42978b9285b71b8c389402b864e0bb2008c55d002200ac4088281005600442ae8811036a06bc535828714fa168c32988b9110e19d42f88a6682ab053c13a402b80560a040d781b905b60e540c7919f00222e0c5be8b7b02aa2e149759239213203fc0518b590d7e14b42ae8747289a511442c861328a10b6e141802a8287050c01341558a5e1ae430e93d1255d045e35f82be805700ac08b94fb10f606bc8cf83950022157426491df2132046c19c939d114e143c28680b109ea009c03e814d02e201b403784eb297a0d6ca3282870492467424e8095000644fc864906721e6413c0ff94b0822f06bc015919f0022131408b83f302aa2d2c5c980311731055626281af0a5e05545d08021169905560d7815505b62d0c018c0310b450b6e29792eb01fe1afca268859106a12f41f082a389ea01f20aac48b16a50546065836e822f467c01584c5298606bc008811716aa157c42b91ab0b460a1c5d74117805613140d7919f0022045c5ae81a91725045e01584c5035e00442458b4d03522d0a052c031271900ae00881af233e06e45bd848b168d00460bc855902ae0a8c1ca919f014a0eec11091b7034203540088155016e53ec0c5841f009a144c12b836f050619fc01540a59b4e0292050c0b10142144420f40a5a90a52041ad814905460e540dc8117083a045ca42815728c60324a40839b02a2467c2ac855d05b602943a192390d2e092497c80691e722f041f28be6814b02942424117a9020d6c3d09485029205441ca81570ab2045a242c647090a342466181a91a21121625290630062335216dd19f0e8e029432382db090a129698c8728890b) (q (ReplayFast.packedGroup 6 0x21648d881b917650ffe0188713213221ec1ff4801807e3ce2389c2a7006229c406283db00620a9c53880c50776520400d803107fb0ff4272469d8342235446b452586ea1a72272c1b91e750ffe0d781b9170a2ccc3b68b7c87b70cd429240a5836a2a92018c031054e029446581b0814b1c3c2ae88da80630ce4153855d0062426405280c52ad25872052c031035e42641ec83ff16ed00c619c8387054e00c41da80c52902542c07b8525050a1c1c0da83d908c900c64048387035e232401887392c5a066c0da80a514e900c60d7803103e206fc43541f1836a29da018c2a7006251fc0d840318e120ce40d78031062212841c3946910d60a6c471880b1002556c0b881f102560f6c389855e806306bc15384c9006221ac19c838711c6202c0a784e5274121ae0da88c690130ce41c382a711de0ed406294812a1603dc2928809036a21aa477c1af11db06d453448eba492503a3b6c3830eda157a44ac8952c25239e473944c91d30f6468843ff86720ffa46dc339070e0a1446d946891cf58bc33b48e58a6214cc55648e386720e1c14d880b2add238635c8ae28cfb19f483c8b3691b755a43a1480b8536544437481128d1713bc091957f0d9605c416c884f267d18460da8a9084e706d454741f187261c2414d81f104e6499413486110d151ba60be86e8849f4bbc2f1824e8de7229c9bb95d12b0e056a25fc4bf11b50f9e8db82270de500ee1f3880b00751eb637787ac8e0302ac38048df8776519419c838706c6089c1358801033a46dc0a282ff0a32044cacd82d3006648fa46ed62d10a50c0e2b985750605114e13881ef08a5236e01984c105b12366019847291af06740d0931128492356a12804b0bc5234eacb93b291a301dc9c748cfa2ee41b42679148919b53849b8827484570e1c11546c9974204ec59c43e9a3561b22018c3e9006121ce9e6832715010fa62458640814b14bc463406ba35621ca018c1af014a1904062801106720e1c0188b37036a086c53a9099098a046c4538b9b00d62e4c051933311561f0c11981cd07d24d845b6403180624ddcb1688cb119100c69bb963f09de06d401848cb8a6217fa464c1b514fd029600d81af03720292463c3d914dd0296062864109de02945be47dd84361f72462c5310a6629fa460c5330a5a29da44bc5310a5a2e8a338c6530ce100c60188a768d3f14cc2968b048c8306c444b445b8d3e22ea0d8c0c5118206c445f9377098a06bc5a58b4d2c622d3c008845b165906de8ef8513023605dc19c838707620a6c12393608363230406288c5036206dc535887b0c822d32462c1af168d230606288c1035e2d5245fc1af117d23060d79099117f06d45354897818a06bc5a148918a6214b465a4189831226f2407c39329810ff64048dbe818b06e4062880f07fa06d455743fd837203144078c731b4e31ec37084c507fa31e2407c8bf101e0ed4a328da701ee0ce444880b7050e134c0da8663157e2ac43728694912306d41da94651b4e03dc44b8663156e2a64370845b0d2a2b0439c8abe901f22fc649852f11220f646408335016e203a448c1b511222aca45fc8bf076a0ce49bb88c109a606d45608ab10a620f62460c1b52c5a0ed4a328da701ee4ddc55f86e10d2a14b455c84fb156a17bc90f48bfa6ee203e0da8ab28bb714bc38340c5901e03142ed88c1117e0eb43708731117206d44438acd23322a12460c011036a2b222edc0c50372203c45f85db0142467c06488c10ca6168c41dc83b117523062458cec917f031440781b9050e176a050c72301420bfc99145db8bb606d456145dba33e122c66943f795362b341fb8ace818b0a2c062880f036a230217dc69b0d2e1772062c8bf076a0e2c17d92eb0e72375c91c950b002a031217dc8bf101e23142ed838b11924dbc46384b511960f2c17d48cb82c605a422842fb803e0bec34c800291930e2cb0e869b0d2e4dbc46384b50bb9231e5d88bd728d62f42462c8bf07160ed4014880f0aa206349219327016602e40ae82ff264601cc07f8da700f213140b688c485f7007c34c82fa918b0e2cb0e869b26de01845eb8bd311870eb40d548c1a8fe2a6a45fc80f037222c6a3f8c1e915f1ae4563415d82ba22b6a7493228acb023c1678564914317cc33a489d864e5042243c0d1090d11563708454901f06e40da889d101d20ee41d8825234a157a44ec3b528ca369c44e80f684971b2cabf824b298d2276a7188bb1076161c2af4897876a477c286949c901f203c44e880f0aba225c0088ae529c622ec41d88a110a6513457148a195ca538c45d883b15d614c42af480fa1324ddca7983ad1122004400d86e1101d224608d865f0a1a475484c9377114e53cc4389485003622442af489d89162b8244bd47f153d224642b8859235646c46df86578cae341a445c6b12869221607f81aa91030c943344879a33e3092439c8571102157c8fe95fe88431b8421046698dca19a2429c3930d9656744294871a3864bd2436c7432b0921ae6df8a9c816f046c453865f016e02c428682ff033e569c0b84865a6ee56b4453483f8d761c0c4488893107e46c4a1e42f9852a0dec3fe82f90fae577a42fc3a7113a579a3fdc295074a56e217cc7fb0ffa0be48d8955e90ab4f1c360810924592146196900082830504aea420184023d0c8538209210103f61a980fc909f) (ReplayFast.packedGroup 6 0x29401c81b50a9206e432686310dc213eca9a80cb028e4754a4381150a2e146406485330b7e04841f6847b098e028c01f86b102e20c6c3818a891132021c3b980ec81970ff406588b7248e0fec2bc4089836a1a2a01cc0a50aba00e40449443098a190c3a2849901aa03bc0dc8c4881df190c06a80ef22d606e43118d5c81df06e46a340d5a2d606e406a8c410c3a312a06ad16b0c4245ac0dc861f1a9102260da80390aba126406180a501122bf429783d90abe119442b84fb290e20a43c78af2811302242ed8aa28113022437086b5243d022631080ad0ca23f841808fe28073029401c84c501fa0a3201cc1b501120a2c01c80a50a921574077814723aa521c19b81150a32035c06a85bf03fa0fb40b884fb2c761d2a077c4650dc2487c2f88a86811300e405284c90062157434587470dc213940a391d5290e045425385bf07da022427d849b2a6a0c4c8bb82cb1b8100e60da803881130fb4af685e2807300c426482df007202242ae873f0dde0294077932309f6126c18988ce81df00e407784c905be157439f86ef02ce061418f86e5222903be01883f6811313843454039851600c426482df02be1ac40e2838d03c61b9c1da80a50d8e1b0c38486ef0a9212bc0bc855d04b2511c13993230342035c06a851903fa09e400780ef017a0fac315871b011241dc85a905f0b7609c40998039021a43943ba866703d2073c1019577155509e68c4836f05ca13ec13d82790626180c2f2427380620b7c0af86b1038a0e341da8709014a05e42ae813f04e646241f6836f054a09ac8db42a5871a13ec0b3849b2a161c6c2f141e3959a55dc2f88a84838b1a2c37387171b7d057e26482df0dde0294018855d054a03140af84a7076a0e3499186e725aa07143b5931103c612fc2a484fb09821d2a25fc55d09f6126c8288003056645ca253d6250a65057e15280c505be1324377812b02be0ed41c6876b038a078c37381610aba13ec24d8167000618b48b941c58a92003409083ed038a431a152c5490aba0eec15281a1033a145c06b80d503fa13ec26383ed05ce52dc1a987270e8e4bcc1e58170854b0eec38482df02f204ac0a2813f02be0e3425382e705fe089c1b782a5244d129e1dd854902f204841f684c70a2e129c1f3d221236d057e0af868a84e70eec0bc813f05fe0b9c8c483e6830b12fc54b415f86420a542d04119863e3b7a060c37304e502960c285af0d3e061408c85af014a306c6539357196902962d780a502f200c438492eb292648e426f839902220304a4380990cba0ed40af465d830a04642d7865d0d3f122ca3f8c568cbb06e464a45af8cba02940c68119018a06142d7924301660bfc99180c90d3e32d444889c68cbb02940c68119030a48e405982ff0cba01e46d385af837216ba32ec1b90b5e58b499180c90cba1a7e9c6865b1075197665986e10ca220ec39645af992a51fc6214119830a029401880fd0836530c32e89c7030a029407e80310836530c2f080790dc20f642af8d2710ae051c2d791ab023242942288d508cbb3094674935719ed106e07e83bb02f21c24975855305e60e640889241044e057e1b7918902bd0616052869f018a061420d80791b4e055c0d4852d037223a20c2c0a5030a137ca42807925d603fc32e869f814a17843654267828e099ca434185814a03f406281850e26369c0dc869e8e270294365c41b00f11a7e29681a9096f17fc64e4185814a03f4062818d0a5a00c49759239073203fc08880b301720bfc34f80790ab2369ca42815700ea1afc14695332b7a13ac24f8185096d1a7e97580ff01fa1976062861b8a5a0ffa07ec18d01fa04fc30d82fe81fb0eec2df81a1022200a428b80fc87ff0ffc2af415f84fa1ddc348815e8b5f47540a3865c8a9b56d42ff8c9487ff392c6da42bf8d7e16ba133c3370a99032e6df8ad0814b032c13380a5036a2bdc1ff86cb160a0a14a3f8ab884cf06d40658af70372099c20d85331b4e0afa299ca9f28fe2aca18ed47f1581099e06580c30aba178420d801b01ee1d94142826684e70c7440140cb819614cc29694b907fe58b434f8da716021b849148272819706d406583ff0d962c14b168b070062271c56346cb9b4e1c1c58040cb8196369c20d82bf81ee00741c6819b07b22b62065c41b0036032ca40835102ae00c434584e5057e1386270864c857f54cc35882be8197106c00d85e101951a2e0dc8ac28c9b06e457545af8642579a25fc3210e4106c614a8321020d032e06585ff1565032e06283a30196519c45e40cba71a1932018c0310a5e14b429985310a560a9c2ae91df035e032c0d880c514ea29fc53b957f11ba184c6518a7c819700c429591df035e14bc29685330a62032c5388a7514fe29dc19c83030d9606fc091868b025e0b62065c0310a56477c0dc852f0a66032c57b954115c255fc0df82850c262b54ab18afc8197157406585af06720a1446d81230d9613ecac4849b097e4b0a2d7c0310a56477c0dc85ae819700c429591df037214b429994b901961c241c988df050a3adc547869f24622b5a2d7c55d10a616ba32bc55f10b246c41ec865687ff06d40dc8ae2811f06e45f240318e26477c28682a707fe03141dd91dd0e26426443d82a707fe03149bb88a723be14341dd91b725ea012499d803123aa15743a1958710ca53849c7808f0abe))) (q (ReplayFast.packedGroup 6 0xbfc0cf43118a0e120a123c65b0ca22d4a0ecc6e103b108ee64a83e51a81082e1b9907a82330a5408c41158a6e04520f8c3351015078e1be885483470e1c2e941918a6e5072052c3b90149061625392b482d30dcc0f1413b874a1f7208bc001048d04363208c7c814b0cd426940398ca24872010c70b080d007e0d780a5003e131401c88ed035e0082018c3fb0b29008600f84fb014a007c2628039287200c401c80a5003e13142328021118a232435d923511521d7c08b955680430084052801f098a00e4018838d0e7258b4afd80c320f23f0c0e781b514cd01b62fa832d10cd008600f80a50042131401c84a72aae313c257838d0062152ca23806d09f6180a036c5f1039e512c8554021806200e4052801f098a120200fc021003e00e40d78b38803f06bc0108039021a04ec0188b2f003e06a45a0401f814a0e2c01c802100622cbc02692eb0e72511413e828503362c54346948b065a07dc0368169003d04ee01c802111d9045e19694d6821b00e40108b3f007200c459786bf289a216c3af87eb162900860d78031022e191c052810d004200e45af88971746082c35d88a323560ff45af838b066e4dbc5098b22822f045c052810d0716008401c80310e720a140cd81af07ee2d7a08bc021007200c408b81af16be2e845d18c4f1645045e0d7810d014a00c4026802100722e845af923901462c8c39486130eee5114a4581cb289504360108039035e07c204accf7039e302a010c02109ea043404a80a5007200c400e811703520e0c0d7852d27a204ea08bc117035e1afc1428b55073e2caa08bc1af16cd04360d78039022e0e0c29681a30219045e04a80310c8e02940c88039175e2d9c35f8b6707164dbc595818506520fb204ac0a500720e3404a87392c5a08ec91c82850336028cac381f5035e09f401894452b7a184c188811713825132188cb190c82148c5ab423b835e008404a823b014a58b40618739007241e46fb84f506f61ce41c681b506220a140cd8a6b14de086c14a82bf074a1d7c1a7423b807200c424040958042029401c80310322013497580ff012a186c0f4c4f500f104e61198613069604e43bb4095835e4bac0889239292614b41ec944d16ae215c42e83372356221c0658b19012a113a0c8c039094e06bc0188039090206d435f944d10b61d7c3f58a66812b02e40c88453278a08ec79c4021807201f40d780310042029425f8039012a1afc0f480ff264e593c2a880a30a5a157c0d48859068a2e6a0f4c2eb03522caa04ac52d0eda2d9a010c1af014a12fc97580ff2472028c0f4803900620084b168b5d05d62c82010c0a5097e00c4296803908e2157c29692eb01fe48e405181e905d62c8435f885b0ebe4bac088923901720f6404a8b2916361bfc01083370db24f1458b4471a5d603fc91c80a303d204442968b6516ba17bc01083d90172239c2af864116ae184c42d81ef066e052c3bb875f062a1ac436c8470897f12fc0da81af007200c453f80e314d912fe25f803900f912fe0528039097e1ce4b1680c3098206d40d790790eb229d2260d62d0e7216c41f744bf807200c40d781b508ca14b453e85ef0abe216c3af8475065a299a25ec6a715a912be0d788c8894f06bcb1f4481835e11960da8a6c889f2d9458c86a516b90ffe1c193b1266633a21fed06316dd045e5c9811716d90fde5918b4d2c162dba1f6c32d039e17c484582cf22050fae1908a8a873f0cb440d434587c254f218ec52f07fe2d62180d13b0b3e42ca175c6bf065a17d441b945485cb1afc190885e859714bc5ac8b7f07fe2df215bc1af16f90a960d78b8484f7086c06a412186f6073c09042798dbe08ca139c325199d07f615b83450a4907a629783e1089e207c41a848083c70e74b1541c5895a156a0c2cb67039e2caa0afc1cf065a52a209dd33316cd029601c80a5037206bc59940a5835e0292090c31f2bbd02960dc803900622d6405280e31709029601c81b900622d64052855d28864bac5be80ff0a5a157c35f88590fae51549bf41158d824f1c95e84bc821b00c409d87150d921b045b240ef82e213ec09440d5852a0c7c17540cb96ca168c32040a5807229c2047c2950642501a044c1471fa500e60528039011e02242628da70186007407b8765071a066c37781b50c15023e01880890072369c07b801d071a58b414580a50a9231543e9950b098a13ec0b3816f0c22180c9918271003d0226052803909de006a01cc08f0072029461080892b0e063c1a994b706a21314a2184c90aba1d0c0658147290e53d42df933b009613ec24a926314ca06e461f40cb80720294a2184c5011215743a184c90dde1b848bb84fb0929023e0528039098a510c2ae80890e863084ac3818f06a652dc1a884c90062032c06a8147290e53d42df933b0096012427d849524c6000c53281cf011d03560dc94f30cad032e0dc8cd326ae3372044c0a50072131407e8288807306d40658089007202940188aa3153614bc06a810d138e2ab206ac1b9153d032e0da80890072029407780cb021a55044e380d4821b13242a58739071a31540cd86930f5903be04480a503722b8429783fd0abe521c42b80c910520e7c27d8ade811306d4044803900622a6c0dc8a9f2c5a2ab447289c6811306d404480390196038cb1680d5850a0c72065c28501890226018808901c6) (q (ReplayFast.packedGroup 6 0x3b45a28b1710622cb2076c4c90dde063406780ec831b321c0628c8481a74bac1c58739033648e4a22962d07e6561c08884c902b6184c05180d3031a2cc411d8b1481a70e2c39c819b09921bbc975827d05861c240bb9239288a09141b7839b0c26154cb1683f32406028c2628175019a03b4069818d86f6086c22b823881db04c43738ffe81a730cc3d48c34818f205461c40b38332131406980c7019602cc6608cb516aa1afc3a684fd194902ce1d6819901a6031c0658551264e03fc92180a3233e13140598baf174603b45a040b3819a05d41d6819901a6031c065818d0aa24c9c08892430166009c02980a3233e50bc45a88b7117222ec3f287cd0f2e0e9c8e0812b035e106463783b1066e1c34af941af810a123406f80e125f5032e2a893270e76358c67280df02d6132437780ca818f066406980110aa24c9c07f919f098a031c65e8cb1183a1afc2598bc8818f00441d68551264e03fc92180a3233e13140638b9f17562cf4076c5a30d7e11e41bd88b5103614142e782e8818f033406383ad0b0e11e2069c199098a03b486c80ff035e034c65a8b55104632b2069c19901da06bc86c80ff098a0eb40698b9b27ba2e8a069c19901da06bc86c80ff098a06e46c980d31af506e61d686bf286a206c29a832d180506be39d82990fe903b60088199098a06bc6c28d9b175a32fc6c885350ca605d41d780cd0942517427f93c3116a22e43f887730f9a11340768263041230520d7c011098a4bac07f81af19562d444118cb0835f004497580ff075a06bc5cb93dd173d06be00883ad25d603fc06681af1aee360c31e850308f1031e0088d8f018e317a0d7c3ad25d603fc9ee80111b1e13fc2f88c06833306648cf84c3035e06d45c28c9d1896033415041b58e6e260a0d7c0110332130c8cf8b811ab632646238175075e0e6491c9533014650bc358881b116a06a692582a883330a3c0d48b85193a35240cc925d2b76312a0d4d443035250b439b84df04fa51142e382a70992522c9b886e107f906a600892eb01fe2e046a288231a9906666a4846d1aa102160668653163e0212096cd4727ba353a042c0cd075e515c32988b91176071c03e87730f9a221c3cb81c1043a228407682630cea06640429335025a16f20aecd3101c7033440e40c5894214d42c8406b8022351464c8d4d188e10fc29a837b04361fe2017c0110175007e366881a802306e40da801f00d60a04035802f01c6031400f8281003e0a1c0d788bf0e1e007c008801d02ba129a071c02f03521394062c0e3018908ee32d8118835301ac263806b005e06bc00f919f24ba1c3c008801d0a6208ec5c981a90abe2d7442b81b707d108ee0d7801f24ba08ec5a695d7050e2e8211dc01f0e1e0044b18801c80d701ac260802f047614c42ae82a5102108ee387801f00220074298925d059a018c15b81af04750b3600f919f24ba1c3c16680c5097e06a42458d40859b007c8cf81af16f6122c1b942cb88961c42035c02f0e1e007c008801d0a6201ac3838ae8854b271c062406b8e1e007c008801d0a6249740d7806b00c60adc11dc1a90abe134c265406b803e467c92e870f0022007403580c50476034425f406b835e2e0c5bd95d706e500be017801f050e007c017806b0c120b3428185fe80d70a9400f828700d50a9697580ff035e007c92e9099233e0fcc0088079054a018c5bd831d056d0a9600f801100f249741f9919f25d603fc15280c50c361532152c4e106e500be01782a515d6007c1408a97162603d456042a5803e49748cf8011298601e403584c70abe215c15291ab271a3302152c55f0bfe0d24656406b803e467c92e94c3054a139425b402f859600bc00f82ed0502007c00880c500d619e47dc80f70d620d7c55f839f15290d7e370835f0902487a1afc5a30ca617fc45c85030ec2121a035c01f002201ac55f8b0b15fa116ca71406b803e00442fc86e106be168c329806a86bf198c34a42ed803e129c1768281117d0bb60d7801f002229e40aec6530b4622e4443835f29ce1d6c460402f805e0b2a065c6e12bc100be00f8281003e004403c923925d604442528483098a0c3c84c80ff0196028414c815d018a03840398075005e56cc176861b07b2321a176c01f24724bac08884a5014201cca4980b105fe4264124c4c5066e0c5440c868e805f157424c802f0cca17fa017c5a30ca622e47bd91252286432c443840d04920f2c33a8003005e43da065c01f002201e40d782ed0abe215c8d580cb29c6186c5a642cb85962ba400f801100361c1c297961f15c10b2e97580ff035e007c92e9099233e0b2c272828e8477157424c80e12b6a08ec2af85ff10ae324c1c78ed5102d0b2e00f801105962dea272c063003d13861d692eb01fe0e642a9818f056e14b400f8011072e222c03c44d380c608841ca817705022d6408d833526c2000435642ed8a5e0bb42628b7a898f0a0400f44c18506007a25fcc9d035232521c7c6511935075e1c783350dd207c414d93612a22075a257c0d114d5120e8cf801e890317c4541447181a2160a232c6e12ac9114e1c5819a83271b441fa8192889f36c43bf8e38880f03445a643fd8d2640aa1fbc70109790f9618f861686e706bc0dc8b46869f522c99c4345852a086c0e7831f28b109ee1bd827a86530d4cb0841fba4c607ec03a819c833f) (ReplayFast.packedGroup 6 0xa4ae481c684930b3412481b7836e0a5a124c011059a0e2c0cd84c5075a13245b18d0119e61b849fb80cd0e7222dc45c8cff248e1f3432991ed01b2098c0958c2903ca092215bc011056d0ba600882cd098a33cc84c8d90859b04640298011035a42645d642b784b60e44154c299054b06b40c78b9e853300449ae425b8022014c66c42458022332c0718b62838f00446238cd904361ae4a5341198022356c84c8cd8816700440d68b73281619a2032c0111702038c686405380224faa014c11900ca00a40298243033e0474b128c9480cb02cc0e38064847f590430f861d18ad02ce264805300ca00a49dd824301661c3c15386ef0dc204640cf811d0c8e15ec6848c431e121d5a11dcc4308be350208cc0530052019408c819e84730d44901419f8a8e155c79f8607233502ce02980650052151c12193bb0aae1c3c1538395049a49743d0919b002a05140cf807300ea02cc0e3c37f2c4502ce26486ef0c8e15ec37090e120ea455c27e816d0dea0b8c8884029802202cc0149625193100a600880b300ca13146588029183a071c64586e70a6e1b041908894838f004405984c519620194029814702321142014c053054e1324143802882b701a405c41158022056a076c0111a3a51ac61c40b3ac4a004403280b306fe1c3c0298195054e13240bf806b0716131432392e901da1bbc0c6919703761e6c33382870d2e0f2c25a936f2306444487090b103fe4d143e88c0681db0044262838b054e051ca43819b23aa0a1c34886970d361144286936f01fe223c90188ad0f56178c10083df022a301a035c01101d90196029806b048601940e396251939071e029806b04864eec03282a728860824b1282a7192a32042c48c9b0d7e390c2f784fd192101ae008806500a632fca218cb110c23264059873900d50196b12806500a6090c9dd82a70dc212ec0e3820901a2196c39a88b90f9a1d8498b88f91896467c6a442098a8e155c0bb94432472524c39b942d0c9209f45c59444838f014c03293bb04861b8426486ef054e07ac26181c683d71d0427c86470af6465a0e3c05304860a3497581112472510c2a387090992155c15381770b1e02c40d7c4470a5212b4354868e833300448cf925d1b0a36442508535100e54fc21f882b069a1fc20adc48b1a3903b6aa28011233e034a032d62500c902660088c0880cb014c03280b280d70a9c0bb85530732510c91c89831baa375c13e944501460264a45861303e600841da806a80cb004415380651ab6131407640658022056c032962d2a89019697580ff28860e642a99203075a06641da873900c906660088d4d27ba35120adc0110aa6467c4b380d389163512059c053054e1324014828a814348e41cc855302ee08fa014c011017651e400380e12bb20e64014949324721d1c8cf80b1094a028424c82ff00e609243778085831a45ba029d625010a034c1c580530e7a066c06f84c501661c3c15384c90c8e1bbc0ad8199080e1aec370903c833302cc042819901a5056e069808500a6131415380b30e1e191c06f80cf0d761cf481f408582b62d1c042947f16650216059815b010a034a0adc0d309f2056c0d78c95171e310a0d7c0b3035314dc3d9415b8166467c92e815b1a8214ec3d9415b816614dc92e82a70e1e15ec3d840d380a6034c00882a701660a1c262870f25d2056c5a88b9f167a086c7358b970aa20464993415b8022131415380b30e1e191c97482870352056c0088cb1198a348a0adc0cf0022056c40e8c8a82b70e2c15384c90dde06349b790b102b6031e00880c68353004426282a70e1e191c974838b066e4dbca1888a3278e317c5098c06831b0044a80415b875605d41bf8131052a1b9ca4d8b1f0f221e543c987530f9a1f9412d82f481a7004464c8b81075605d4059837f0d764fdc1eb88b50a6e3534610925d0146311c0d4881a80a702cc069805302b62d1c26290d902322d320adc05301a602cc0ad84c521b203fc0d7818d0166436407f84c5075e075460d93f7241e1b6a0c6c18d016506be3e38cb2831b467c262837f033207ac653415b80a6034c059828d24ba056c64a405381a602cc029818d098a436407f81c7035e436407f84c50166168c0ea88b507aa2ce20d7d0d901fe131405981af038f230c5d041afa33e02cc86c80ff098a0dfc1d692ed03562e4a0c6c05301a602cc5c180852a622cca042c547072a49748cd811916f9014e069818d098a0334059808500a606641508c6080a702cc04290d902220b1405181c70172014c0d741c7a1b203fc26280cd02ea0dfc0ea865325da071c62b834b05d10216262837f233e02140cc8d7903d71aec0dcc53b07ad066608c90d8810b093402982c5014613f4042418d81a602cc14683ab0a8e0e5492e919b01fe06340d58d4e831b467c92e815b2bae35020adc547072a466c08cc0ff03a9034e00880b30e1e001a059d6250165019e32a80d109521164339826323fa19d432584890c9e164c313806710fa07aa059c01103320e2c26280b301a6046465f8cb516aa1cf4067819b103a323a08cc1990166034c1c5815b0e7a066c0c68b770cb60464595418d87161cf40cd80cf050e17dc1508c3c82b7004426282a701db4ba440d832d1829034e262838b0992154cb16923925d61ce41f980a301fe0444a22819b2406561c309815b01a6))))) (q (q (q (ReplayFast.packedGroup 6 0xe5415f8c2f16d203f49ab8d0680a70afc9fe8168806f589401884f900a61c3c32387410af60dfc9dd8547023e02ec5c18b7d16661b840ea85372666187c44a80ff1156592c79f87c3006d02ee05d81a91a9d02ee9dd80ba823f0dfc1ca919f233603fc0ea8b7d03723502029d625006213e4029829081771d344ab405380624eec2a3801f072a09348cf919b01fe014c5c183af0259014e1ca919b01fe467c0298b7d16f62c7437086bf0a6a0cb491b889b1b69014e1ca919b00a635445f486e1285e0cb4251405381fe467c35f805310463522029c4c902ee0edc1ca8221007a1a3ca4586eb278a0c6c0dd4031802200c405d801f050a3364018801f00a6004403180fd083630a467593571a0102ee008803119fe007c04c84c519e62f542f880bb19960c9c372889d023e224c5b191b100c603f420d8c2907fe340205dc01119fe2f542f880bb0e7e0bcc5b18091875e00e2018c031003e0a1404840a180222f7c1a08c00812300440d78091003e00c41d984c5014203f42a89243264e028c07f81c503da04e400341ed802213240c68b73173e071e19086bf279504e600881391a46301c1968a8a82730dec264818d177e22d492587d7038e073c09c83f8838f0b940f641c58022071c59e40a1802202ec969873f01424baa0d7c01f050200c2048c01f00620244387838b2ad2066a048c0110062007c1428337050213140d792eb01fe02441798bab167a2e7c0cc8b26812300c4975811124720cdc2a9838b0336007c14292d3098a13240bb8195038a024440941c58062131400f838b0502066c0ca923925d604442a9828525a613240bb8355248218e404d81c4838f00445de8c5f0d7e0cb40ddc6e1075e2cd20d7c011182a31b46cd92e90c8e0fb20ccc6bf096505761bf83c123ee141417c4031ac4a00c208ec623015a17349d840cb8656073c0fe40318022032c1bf870f003e1aec0718283188e4d5c6a280fd17020f5c29b8d4d09f600c469d40e38e9200ba065c011003e032c031841b2c4a356a065c0d90732032c00888610549032e00880cb009a0e642648c470dc230240c792eb0022509c5f6948b065a073c9b8816d211903660088bad035a356a065c011003e00a61418c08803f00a400f93e3016e032c12184c521b22d0c63c80ff075e03640d58c7e81b3007c9f18029016e032c2628c7904862d0c6b18c71019e2072065c029003e4f8c05b8c73019631fc0d68b43023a01fc63c40cb816e007c9f1802918e60e8ca218c7901964eec6388325100606bc1a1919f263a31da065c029003e4f8c05b8c73035a2d0a05bc01f005202dc06590d901fe131412193e301b20eb49fb81ab11762d7c6638797019a526a06cd0d901fe13141c5824327c6066c39e83ad27ee06ac45c8b5f19ea1f34066868101b221e467440cb8052007c05b815d098a090c9f180cb16ce333c0718cf68197132400f80b70052057437786e121b2275c0cc80cb036a137c0dbc693033f05acaf040cb803e01544eb84c504864f8c0658b908333007c12880b682bb0e2c12193e305be358c0cd8b670e7a0ebc3708bbf1a0622e408cc7cd0ec2221c03340b7803e4f8c01480b7277604640ae8199023b04740cf419986f201fc63a8325198d057608c8029003e02dc9dd854727c612ec0ae4119823200a400f80b727764f8c0cc81af199e1b5c30a41af803e4f8c104828c833300a400f93e3233e06642458cee8333007c12680b70aae1e2c05894fd06c2005c92e919f0992151c9f181770b1e06ba08cc011003e02dc9dd8029032a4f8c0bf84bb19ba330ca2182090376335466d879d2a1e194c3f788b71172491c3e6876128a604ac94480c9262e192ca0c803927be17b431340b7803e4f8c01480b7036e04640cc41b78a8e4f8c5ac83ab02bb22c41ca925d2336221466a40b7803e00a405b815d003e4f8c0148199835a51fc597415d803e00a408cd19f27c606b42458b5c816f4f8c5ac8cdd019a1b8405b882f183d02de9f1944319aa2d641d58175233e1ea4669406ba9f21c52032c011175a06b408c401f802200a400f810d2132229c8ef887b197e1434658806516a2475464588812a963262032c011213232fc43d8cb10d72477c29593771956229c0518175035a32640db8c8b1072503c420953d23620b2a00fc011005201940e3801f0e1e0eb403583b502ba4ddc45391df28ca0ce4286873f016e547c34b946326765a0c79c8c0108be2ef20aec011098a071c3878ccb25d2206c1938bd480d700a403281c7003e0574035837905124ddc05b81150636200a0aec01119964d8c66c83791005007e008802900ca071c26483ad031a1bbc00f815d0236426419c84511a62247c5fc8c1482bb0044068815c803f00a403281c7003e42640cc8288803f004408c8ccb1a024d8c4018375003e30a20e3c011290e4754064850d23be1b841d6815d8cb61cd445c87cd0ec24c5c40391f9185101960088029038e01942628245114e0ce49bb811b02ba1c3c26486ef031a001c14386f325ee03b445294cd17f22c9a122c011048a33ca032c15d056e02cc032415d80220ba4122909902ba2eb20e3c0110052092438781c7071613140cd873f050e0a5c5b18cf325d230a429b838307ad071e00880290492096c1c8811b066a0b5c9b082a90d6200a412d83ad0a6e071c9be94c8838f) (ReplayFast.packedGroup 6 0x6b4049c09316be1ae45b340938d76181203dc01300f213cc027c04f002601e4049807b09de00bc00892e90c8e1a648ba4093809e510c0c7809304fa522c09385fa8127013c04987770d121d1a049c04f031e510ca4586970bf501eeaca804f812605bc009807909de004403d818f01260c6c02780b3002601e432392e91f224614069815729020e6c0758ffb22ea060c89d841102ba34ea069d1851f2201f4208937f041e0c0204dc011188e55746ad409380f6013c009807909de04940b4407b8e86013e975816d25d605ac059807b04fa5114309944329161ac40c7804f2472028c97580ff005e260cac3849524c2026c04980d2813700446d08d3b18a250fc671407ba886063c02792eb022202cc91c8399002601e403d8157290a05243a384df0c6254cc05c95bd00ea1a6c127407ba5d605ac009807901664bac088818f2886013ca49804d2472154c3848177024a01f46d0810f0136009c03d8f3926fd063e00981e8830711a4459415d802231446718d7102ba345a0b4c0110c8e20f209cc011188e338466c412d80222112092c0110fe633641968bec823f00446238cd92c522fb2069c0111a760cac67140b3803e0a04009807909e602ca05dc0bb18161aec5e940bb8d721afc5eb40078022001a059c011003e131405d92e90c8e004c03c84f5050e02ca062c011101902ce8cf80b28177004400f83f3233e004c03c84f5093a016c30195d901c2457a059c011093a016c301916080bb004465f94bf29b901260088c991a1a19145f64037802600a62798078803f004c03c84f3002200a40088395031e012432392e9233e004c03c80370e8606b400f815726c60cec8894049a47202c41ca818f0b1e004c03c919f006e111c02481ad003d0126008841f25d6044491c84a5233e0e540c7830f0aa605dc0ab8559290a4d8c94f807500e601a427a86d302da060c2db882c806f00448cf80d31931007e0088b5109162e5a009c013003e00c414283b328ca42649f1873e8063004c9f1801f04b21324018803700ba4ddc45383bb23be0a5c28691b725ea4cec0928049013219b40c686ef0e8645dc89e8f93216a12542d284090d3209c48c382c921c9017600880370062004c9f182a700ca4ddc43d829700ba06b414c8d45188e13a435c88eb0e3101760088b8101662e7a01bc03100264f8c00f828301c500c684c8013803e00c401b801304860a1426282c521b2028c07f80bb00ba467c0628b6716ca2cbc5af81ab0d720d1c43440c5a33e02ec86c80ff098a0a1406283af027255c40d58cf4818b340c5eb80958be2024202ec01f0062004c05d90d901fe13141428243006e0254062811f00ba04b41d78139070646a422f8cec827306ac612412d80ba340c2f8942f243619da062cb1917622f5c3cf8bd0812b007c1408013812a004c8cf801f01fa00dc0628b2f06ea31d41978b18818b06b404ac0310026467c00f80fd006e2d6404a86d719ba0ebc9fb88b523624ccc27c8cd4812b004c018919f036a0a42009c0370062004c04a80c50dae06b409686e1214a22d48d8933309f20ffc612412d96ce4eec1398c74818b007c01880370662510c97580ff09fa066204ac013006e025401b8013183e334c056801f006204b419894430e6e2d6466a94450c260312096c0370062007c09c816903521d0409684f9035a2d9c03f8b5e835300dc018801f0662510c97580ff033105a60098139006e00c400f81a90662510c97580ff02d106a636b8cdd19a6336c2858cd0802704e401b80310a8e007c009839524ba466c07f8169033306b45ae8b5f16b60e8c1f085350ea905a66698b5919a233541f08535075e1d5209cc4fd0061047e5b38b2f26ae2d7204accdd19a64d5c60f4037806e131400f80310176436407f82850486025408f837f0d7607540b4832102722e84abd8b2282d310645ed8c4f050230d209cc295064227641d3411f823e2ebc5d18b2b07a22dda08fd42f116e1f943af83a708322f8c69385f1065a11d204ac4c50176191c86c80ff050a090c1408337012a047c35d81d517422ce41f68b22823f2ebc5d18b2b03322d0205dd0d907661cec31a409582ea436408880ff058a13141428d6305020cdc04a837f0d760754a1783af116a1f5c8d892a1047e204ca88829305761d4c15c822f065a2ee204ac0a3285e22d492587d70176318c605837b012a0cb413c40bba85e22dc3af88b5106a0ebc37086bf286a12e437f8b350b2a0cb420584fd17f500deb12801f0062047c01b8139017613e45be8d0900c603f41d4823a827350bc3d988b70a6e1f941d38d0909f61bd42ca4037803e00c401b811f0dc213243778169027234445c282950642155c1dd85c1034104e600f8031006e0cc4a2192eb036a04e45be80ff16f60e6c9ee416982d20fac68841698a8e0e64a1692eb036a1cdc90181b72889047eb1280312776151c0b481a909f21b8435d811f16fa2ccc29b8895065a2c720d4c169006213e43d9853709fa16541fd8d3682d3007c0188037076e04e49dd8b85075e13e4370857b166a0cb45f741398a8e05dc1cc9443285a06d439b8355004209f42b89444825b03f41864037ac4a00dc37084c90dde00c400f81eb0662510c0968b7d038e2da2096c3eb2886342420c86bf0e9a13f468240bb86fe151c00f81d5266603fc454919b0ebe)) (q (ReplayFast.packedGroup 6 0xf340c58613050a0a04121825d0686098c12880a907521b8c11b87bf0e6109761408235846a558c17c42358be25064abb93f3068e0cf41af8235110501661d9805905860ab413f8501271d04863c487870f861f6413c410d84ba00bc14381210716583c090838b04ba066c24184c5005e0a1c254830f021a4dbc0e7831f04ee0434241841b0d7e1b8c84595bd211909de090838b04ba066c241810d098a106c0b696150945048612e812128ca0ed40d7412184ba00bc14381af0242120c11dc19b066e0d4c35b412189520aa4054810d1b4e0a943c6841b061e073c01782df0dca0484251838d2c5a57ec0619354824312a435d81210fb61eec27d815f0475097613b825d09520a1c14c830f0be206bc6d3941705490ade8f594b484ef09742548287053213a48cf84a70c4a0ada12ec3cb078a0c3c116828b0d2e1a4434d8739094609dc20284c5083654e435c88a3115222ac8d587d90f86418c12e848300de043213bc1af09460e0c1168da7003a09dc37082b725aa1a7409581470fa2120c377841b064e177c88285f50475101605180ad24860ada16ac63301522ada161c5732aa509de43f834708bd04a6551861f15fd020e3378b370c3e2e6a03ac6af17310146555868515f900d60bc803501060ce40948271050a180c13b923b00fa01d4034805082533a740bc803500fa04a404182850c060ce4161923b00160d5c27984f926d2508427180bb003a0fec76142c382de36ea094c271010600d41428603067213cc0b78e3b00a20a0403a884d0809014671d80511b75020e1ab83b301060f342b58285010600d424d4083a4760a14034807500e601c401a817701060a04878408386ca002c0bd835702ee147428a8281010609dc27c856d02e2180c094842705aa4da484f82c2884f00cc99f82c3a54e373c6f68bf084ef05dc0bc8131858a069c180403582f605f40bb827104ee0a041428e61004e4c440388035079613f4017403582fa05ec013828505020d9412c95110069020e717939b1c0900d60bd817d06ce0d5c0bc946909ea13f407b82c3006a03ac04181311bc10b0e204803501d60b0a01ac5270a2a00d46e186130932109c23d42c39bca379c6fa85c91111094e1618253095505b60b692ea89d70a1c01744e99b4e12da272c0eb1fc11386068882e89a7034418744b7802601e2252d47f07310e461e5802e86570afc245830e82ab51fc1a141538502038400890f6824b1b6437086e301ee05541ef404f824a12dc0928153009e06cc19582cc82a70c6c0a9406f853601ba092c31b024a0bd4193846d02a70a6c268881100df004c08d83912ada229c92e91df213201e40a994bd0a1e14340a784a509d601bc0b844d185360f6c35b4373901e030c7fe433385ea06cc162431984fa079c2364045886201149b5413185f204c4180424387260a6c38d87470666562a110c7092ba655fc44641f98e120e4c75b83b90aae05e42a285850afa183430786eb2ba655fc294888d095a0c6400b81f8841f0dcc1108b65041e340c121863f19b5090e1df81b300f62b32107c22116ca0dcc1218acd041e06cc66d420f86e608845b282430bae083c67a8da72b421f8467d4243848607b2110c22f0441004600895d88997004441344c98022162a02dc01100b5131e0089600898700449b144c180224ba225fc0111ae512ee008938889730044ab343a180220e8225bc01128f512ce00892548953004460e44a780222d42251c011197d12760088d9a891b00446c2448780222c42241c011191512060088ada88fb004466544798022347223ac0111a2d11b60088d0c88b70044698445980223592228c0111aed11360088b9e88970044691441f8022353220dc011196110660088d90880f00446b543ff80222c221fec0111aa50fe60088d9487e700446cb43eb802229ea1f4c011172d0f7e0088b7287b300445b143d780222eaa1eac0111ab50f460088d448783004469d439b802235621ccc01118510e560088cea871f00446794375802233621b9c01119fd0d860088d0086bf004461c4355802231b21a6c01116790d2e0088c5a869300446234343802231aa198c01118bd0cbe0088960863b0044606431180222f52187c01117910c360088bbc8603004459342f980222f7a17ac01117d90bce0088c1485db004455442e980222b9a172c01115e10b5e0088afa859b004456542cb80222c0a164c011180d0b160088a92857f004460042bb8022304a15cc01117ed0ade0088caa8553004455e42a5802232da14cc011197909f60088c9884e700446c1426380222c3a12dc0111b1d09460088d2e849f00445d6424d802235c2124c0111add09160088d60847f0044671423b8022328211cc01118a108be0088cff002613cc67d4221834e2b32107c01109f233fa0f4c65107f607a2105c4f708f9082626694c483fb00446ad81a715d607b62a391df00f507ae1fd914283d31cd445b88b9248e1d8418884d083ab477c00f41c983922a040568a8c839302a40558bb6838f004464c81b3157907160088adb036634320ddc011236506e60378404836f004483841b580223cda08ac011022a322a0d7c011171106ae00895ab1ab506a60088c390dce31920ccd38d2342082a0b4c6310392178c3b4942482bb004c03c9485047252020a4c0111b0a56ec65f40d38af6) (q (ReplayFast.packedGroup 6 0x1845348a9b012a2a9cad0812b0dc202f454e822b0e7a2aac90588b701f2491c8f68aa481f30bb42a0806114d2025455395a102560e1c6d78557116e491c26a849f01f213dc00240f982f23adc294826b0c1e3b3205ec2ed00c229a404a8aa70dc256840958dbf116e491c8f6809789f22a9204ac0611b4e29a2044c06114d20bb419093bb1539018603081ad153d01860448aab075e0bb427e8aa100c21b840f4408985da022427c809081130bb4276808881232a940488a6901130a14044409185da1cf455395a1076a18fc0959465155a2a6c1bf87d081132a641d582ed154a13f45508089155a275cb168d630c262a8c54e853507c21b8c32d941522d21cd2044caa505da1cf435c8089045621cc54e4089954a14dc1768a9b0f6601862798aa680b3155439e85430da9008e2b2877f0045011e32184b910f6229c200956d2b0e538499b85a9271e212a01fc3df034e1202000c10d00020a140034001821a0a1401783c9050200d400082f9007e4264262801306220b2418e832109ea1afc02d8e42807f0be41d4830d065e0aec1628173007e0c4409885e1063a55dc43194190bd217b445a88b70c2604bc30c8835248e1d7cabf86b10592579c29c945305c247bc2f381330882040a01fc30d058a02a417c83a906420a543fb82c909f60aec02d803880030a140178281061a1c241e4805900020ecc0ef803f06220aec02386d9243e482c02d88b50f0a0184162801309ea0c72030c0a90efa13ec1644047a78a011c16281a704ce0c02023c17f247202e40f18625057d00d6142802f0e120f2402c8001012200d402384e9065a077c107809507b1011e142800100b200bc1e48709065a077c017820f059a17c413285e1282e03da01ac091050a00bc1e4805900020a041018285005e1c241e4805900020a041d981df025a00d401f804702b6521c13882e71e72023402d8242808f01641428603008e023421991ce808f0a140178603076601641e48709007e00040ef8281008e022411380608113009c1b3814b01dd0186017870903be0ecc0be836f269e0d64173809f00c2153c04482290c6e0da418a814f045d0226214884280c3126412e8002808f09c472794ab04d207bc2d49515004d00fe0bd85c3060e050201ac285005e000402c87090792077c096828103964de4142802f0c060a04061854f0e120f2402c8001076600d401f80bd02fa089c222804706da10c42398e4f2701011e30181df01de0c149a7827e807f030c023803f02e210cc0308e4f04d24a741824035800201643848285005e0f240ef8281076609ac01a8097262218e41b78367008e05c427a808901f208be07b825d2629072e0ad948704e22004988415b8be20974843412d80b20004142828109d24bac009811100f2053c2c681cb21fa04b42f8906502b6065c80a415ba47209c426f815b1e71080e384834303be131c107820309d24bac262801301fe096c1fc82eb0545080e1a18263030a02a4a4381471f6a4c44023960881230a1402c8001050202441a18251064e1b8c1d4822f09d2178413186ef0e6202a484688b71fa21f943af90f10e0a080c17890c1025609c4137422f868606149759099098a004c11780ff04b60fe427a82eb049102462f8828500b208dc04885e10dde0634882934f0ca24432048c5f1012109b61668265834e0f6211ac34d034e0bb2048c0910469097609681a705da073c1664243893643ca11bc5f1065a0c9c23e90990902069c1ef85e1048508d6abb83de83c70b14274830083bf07c49b04059850a0e42000c28507220a1414080590fa61b4416783f50efe3bec01783c926de000409781df0686098c10780a9046a042412d851f2afa12e20efc7d31df604bc3bf83f5059e07340ef861f09760bb41cc851f0662078c3608f330212084482941df8fa63bec09782cf03be0d541cc872b0a96357c19841df8fa63bec097877f07ea0b3c368862103be0d8425c84870a3e02a420c8109046b3ebc7d482111e29077e3d2872b072a152c22886bf07d904be15d830d0c42187c15f87a505e50006142828100b21dfc16786d10fa604bc15d8285005e0a0402c86d10fa60f243bf8001059e04bc77d81df05e61e9411a82be825f04bc42440018fa6017c3bf83f5059e0004186884902e25464134830483bf1c3c9b7877f059e1f4c0e681df109208dc16241df8fa61dfc368812f84e2166202cc285000e01641c3828100660a141d982d1025e0aec1a18263030a02a40ef849901860f6c7e6832704a104be168812f0892030c11a830d05da17c40d3834d0bc20f6c121c18d243d08d62248621015a0992097c033025e077c15f85f12aee0f6c23c41df82f20004181854f0f4a3a6423d82c10a320f9a097c2d10002062c18187a51d32077c09782c1001640143bd836f0ca209b4402418b87d2069c16b4059870e0a0414283b31cba4cfc71f83cd0316097402c82430c26073411a818480b309741c38e3f1cba062c140933f001616cc3098001039a0a14919827700b20b1213bc1a7069a09dc12740599be6401402c425d870e38fc72e818b05024cfc00585b30c2600040e6828502f209749198059019209e4152830d06aa0bb42f882b6854b08dc9898486846f02a411b924b0f86220c45591e727e60bca13cc343093a098c13bc0a9263652d212ec3b3070e) (ReplayFast.packedGroup 6 0x2b61bc941a806300c40128107015a0a1c0128031020e066405680b301b200940188107015a066405983330506071405981c703ce1092056c199024e0c4418684cb05f20afc1bd80ad00821ce4000821b074a05b40bf944503c6184c0ba933082db0c3417c82c502e604c46d387570639049e0cc81df0aa601ec44792eb009a049c142958702da07d40b58f3883bf066406180e303be0364020815582aa0d220efc739071a0a1400095fb03be542c6d384b50ede06347e58fc103ce031c23e41df846a12fc12e81df07d6120413d82cc83bf086c0d3838107be0f640dac23320ae1ef20ccd09903321ce4143828528ca0ce406180e3076a000409881b5034e0f7c0f383271f8a51c4aa841b587d6120406681e7064e3e64a318fc4833342640e2833303321b8c0e282830c8a071a0ccd099038a030c071819900361b9c37781b50d363f9a0dad09906e5066640885e10511041e01880252c5a077c01280312c5a014c40840c185060122029d62d036a01ec19981bb038a041c060818500a6006c2f08199038d0306b1684ef0182006a083c1b52c5a0cec03d81bb038a0a54261810709de006c0c686ef045e0a0c09c851f2119041e03d81bb05d2061408387ff00361f542f091ab271a071a0dac6310a9e58b484c95d3038a013c35893cc830b0b2c0d9841e82ab06cc0304101819e034425340d987a206cc16b405d890e069c127403188b6009401882850dc60172040c37d052a0c9caef82b5042a084c35e85eb01020402018c03106aa05541ea81ad036e093c9bb8063091a122c251403181b205540db803126ee0fcc2f0814882ab01ec0db40e38156080c1a540958ab2165a037c34d09d20182012c099005e0f2c03783f90026009400081b4804b01bc1fc8013036a096403783f90026061401282510dce1bbc26b82ba80df01bc14c85e107ae06b4000839a80df02546d3806f000d02560718267213206d2037c3d702ea009412886e3177e22d40c290990166083c33f8342804b00940378155030901be012826704ca055ca43814707f2001c06486e10e1e0e3400083cf06d60964245947f03ca08648e1809506860c542598fb925ae4e8c15d8257115a3ce2012c26500de0a6c1328185036a1e9c01281e50db25374000415584ce02cc0aa800084cf01ec0da426587220262131c3632aa9096e12c800084930f5403d8375009e1aec1dd948107fa2e1c1744243a3aa2042117c2df0dce0122114cf4906263c9204dc52b0a2a144c28683d5045e0ba411483fd10224754236804f0dca090c20f85490136092435d837500920ff41dd91e303420a4c2e0424988da0e1403542438d722daa114c22f048615241e888110bc208a2121c2e907aa107c93b88a3235620440ab906308d908de19a806e845f154407183d101360a0c114c48b04f9089e370859c82bf1afc583411f8aee597a065c6bb0d7e364a036c6bb00da1c52020c07b0376032c03d804f023e06cc16281cf06f602b435f82cb0452057c11987bb068e0102065c07b023e06cc162837b044e1f0492587d90ffa032a113c07b023e06cc16281cf06f602b4a938227055108a63e087b9023e06cc0afc07b058a057c27d82e4844f01ec08f88110bc2589400d411f889208b403d80c3009e02b417a813905d214f40908109083e047c3bf82cf09f61ccc1e0411f845a112403d80c3027202b402782e90a7a0484084841f26e60bd427d83c1023e17d434c8fba82430dec090818684430f440d683e88417229c03d4203815a02a416b41f9a2c6103c7be40218e4e494c010848483df0e8c1d6827c83d308fc35d824c815702ac056806083bf426403d41d3956a0bbc57941cb8c6e14820bec66d013105ee253865507ad056e211926a828310e48ce41338416400a087c10f2a2504be29b81d2825b50841f891d10f490436288932c82070de419140f998a619aa05ec5732b31025e45a9062812b02f41398097041e4f8c04a8afc817b09cc04b820f27c602f204bc27301f20efc0f6809681f309cc27982731a8e040c68f8d631b0e4eec5cc8d7f01f22bf486c84c501fe1f1c6bc40f984e6351c0818d1f1ac6361c9dd80f91731040e6bf8295021a2e641908102821b0e9c3f48847281e35e426281a715f9040e13985c12b4103e65da8d7e817b351c04bc1b315f902561398339070e069c5cc95a12a16369c095873b1afe361c3d784f91af1024625086a0811315141ee4061812a0bb40488aab00c213b427b8aa7154202242f7809706160e8c54f4061954a0244555809500c229a417693bb09fa2a7455083210d7e1c92048c09500c229a417693bb09f213cc54e8aa5154e024437393ed153d025e0308a6905da5684095809509da2a9c31f80890dc220fc556409581f22ab41768095154e13b405e4095812a2a7c07c8aad05da01fc04b40f981f2025454f83a315360bb40308a690aae05e42a28737155619448df88b9110e040c1dd844303420324a0c94e70c7a184c550843d09e2088205ecaa50a6e02f2081ca9901f2025454f83a315360bb40308a690aae1c241c9873715560bbc54e83b902ae3adc0fc8ecd236d03e604a8a9f15360bb40308a69277613e454e8aa5064a1b8c85288b5116e46c43af8779155a15141c987270d624f9a05ec095153e0e8c0308a6900fe1ae455391f7064a055c54e409585da)))) (q (q (ReplayFast.packedGroup 6 0x7d417d409f804e027c9bb8297008d027e01281a7004e0184243861f0ce2000201ac08b004e0f6401a825d010900d60138085013e1ce401a828a813f13141c78027073202140ff83610a6e000410d83ab019a097c3e584c12c31022e1968085804e050c186407f86be0c341f2839880fb52940eb406d80fa01fc03684f9078101b603e807f013e34f40458d39016a2de408580851a6e14e41e093bb00da06c466881131a7e0e14035411380fa01fc69b808b1a7212841e0810b010a14e40b9854507261cdca6092531a6a1d3c3098580813f01f403f808b1a720f0405a8b79277601b422a8dbf116e1d7c44e8be4811701f403f84f3078101ae35c806a80fb022c6d3807c8117054408c808b00da0a54190815100fa18fcad085c10039022e03e81510116042c04283b50c7e568427c9465003a04ac66f87af19cd022e045873b02a1022e03e810b010a022c04f873d0cda00c429f83850226009c03683b51b4e101c1a0806b048a1ac40f486b906720a1422c869b0d224b542a488d9298d027e045806d00fa369c00e809f049a56840958dbf116e491ca2984f91ad1027e03e8da7003a022c036810b010a0e1429f81532b4204ac1d4806b0f5e05ec0c4809f09f24f520c4c4f91899027e19c83870d62568409f83b51b5e155c6d38179000a527c17f841d013e0dbc2b484f9053905ee085808527ee1ebc45a91b123ce13e46b34153821602146d3808b00da0094089960d080d044e01382388117044c08c808b080d05460138239028751fc000408b8232009c00086e1011504669dd807c8217042c03f81ed0781045637087348227055c03e410b89d201f203fc1b3010a0efc03d9099077e01fc082c87b00f501fe03e810500da055c9dd824d080e01fc22c410587460c94085824d03660214082887b23be36a422c410b821606cc042410ba7c604161df807a81df2d340d38ab8811b133c89f408b89c208e2042c07d05ca4eec036808b15ea151404684f315de1b9431f8adf064a0e740428b3506e25032046c2e501162bd431f8adf277601b4192839d0aae1cdc0e985e107762bbc0d0880302560cfc082408b816a29cc0458adf05ca5684095808d15de4eec03686e11b7e22dc92391ed09f22bb205ac19500f9023603e808b1b4e2b7a045c2e509e62bbc172807d0aae4754036870f06ee0c94042c2e500fa155c8ea880300d9007e9f1801e80db11d40368d0500fa5684274812b15a6369c68a863f1a320e1427c87d11a2501b61df81b315a607b423a4067804e08d201cc2f3065a0d82013c281004e00e4062831100ce13ac0988da701ee0f2c143830f004a194c17c86e701c20be437783212219019e01c8027061e0eb427581311b4e03dc0628311058a0b7c1438025271a22e43e68761110e56ac0334039804e03140898da700da00e419b8281290e000414380c9004a004404281e502150216a4391c32bc6051c0778315010a10d421c85dc810b047c0f04039822601b401c808d05020314045828701c2004427583cb096a050c6d383b507120214991813f016a04648f08114810b00440708751011a022c0bc95e302a210d40424039850213ac0a984830cb603441d683cf07960a1c01280e10072081c2fe4153822612d40a1831f000213ac0f383cb050e00440cc4143818a11f427581131b4e03dc3738645000101b6089806d018a08fc2758da701ee0ed4140828701c200440fd849b03d501b608984eb00da0cdc1409487050e038400891c325e6126c8ce81531ef608448af406d822613ac6d38027028611d403685f50e721bbc0c686030936458a0a1c31f000209640f384b50dde0634330406d88ea116c240837f0a7e01b2089c027018a09b4196817b07d6050c2f88113066e0a0400080cd0cda037c32a81888227009c0a1803f022600020bdc1430002009c2f8866d034e0314136832d04b2044c01f833701be04040bd8189a02a174480b411384b2079c08086550f91031601383390502044c0c481a302620be418780c509a6369c0a2865b0dde0a1c1e780e120e60b8c88641a38286009c19c828102260624336865101c2068c6d384b5028a1bbc0c6932300d213720d1c1af007e040412a41898226009c14080a502960004143813104ea009436c8171875a194c3b3872e82270004089938c823303440004113916e491c0138281067213ac08c80a500020a1c01281a302e204ac0a780f70312009c14380250502029409885f1034613ac969800105360ec419c873f0f02194ca2981bf1dce044c2264189826217c472480df02021954817417185360ec40c44159834e093c83092770d624f6c2264119804e0a0408c8da7026206bc01f82db02870a1c0124119867213ac07b86ef031a00041e282870e7e092c38780250ca60eb4013828103ea22e444388b7248e0ce4a73811917f20b1409882c9057205cc29c91ed0bce04ac21e94f503420cac286863b2709016e193830e804f1c8c274919f09d602cc009811b114e0ce4140807901624e740a184f5004e05c40348287233a126402d81012049045e1c6952482270a6c19b83b10712168c45c87cd0ca60eac2808117044a0864111823d28020984a91811302b2065c0a585d920dd077e1c386ec8333038485e416d875a208439a40cb8196083a056c2e9015a1202093c6e308d9041e24081e70551) (q (ReplayFast.packedGroup 6 0x35405580c3050a048434c868d1e32275c27c816b0142015c07786470b59048601480bd0e7a13f406a82870156030c08d8fee81eb02f407182870052035405580c3050a13f407a869901be04840668f131f4205bc1068f98824302f427c80bd050a00a414380d5018602ac07184fd01ea1a4c4eb8699050e00a406a80ab0186015c08d80930c8e3fb207acf1909f253ac0d28f9f1faa033404280f481c713f404340bd850e004c05e80d5819200dc00040c9891600a614380290696004c1ca837b057e073c090821b050a034406484e907164dbc06f83e901aa11e419b88508193048414380290696004c1ca837b057e073c10d80e308ae549a014c121050e00a40648a8d039205fc0d38b2082ff2a3414380c309fa1cf414284f91b5e568431f8da7027e0ed40fd8bfd23860074a329651012a2f440848faa8193048439e802909fa0a1c142808702fe4eec27c8daf2b4218fc6d3813f076a07ec25a80c923860074b2892f3012a030c7988f17045206040f384bc82ff0a1c090802901860a1406f817f0cfa03447cf86870fd905fe090802909fa13cc143812102fe033404a81a700c2086c0c4cc830cb61f3c412848882ff069c57c4029816e00a2090c2850002048401b8ab682430a141438c190152000439e8bc5034e2d2c9dd84f9076a321465394650a7231dc0e78109063e04820a4c3bf089a06cc0f68a7681eb02d422681ed029102d607a8ba1050e2c8c22680f5174213f408d80870e7a2ce40bf81890456519419c8b6f06b60c9c05a910683132e8c2268b5f039e0cb410b87b724961f5c04995371b462e4c05180a90a86016c53b417fac5a0a145c995bb169903d62268b230cda17c407a8b3902fe06245af81cf189e2e8c2a2805513ae443c6b1948b2b7a2dbc9c386e3215106261c3833928d105fe2f8844d0e762e8c627861f16be4f8c15b8a7681eb2c8c14080f5169901f61db807c82db196c373816c82fb39ec148416382c6299a0a1c1a7028503b60d980ec82f703b40d68a7482e32b8c0d68a7682b3056408d81a702c706b4544415982362c740d98a6682ab069c0d688e103f9054e08e912682a3046c06b8b28829329dc0a1c1b316f904e60d683ea80db17cc036412b882201b2043c08700d90496207806c82471034036411d881601b208dc5f500d901ae29b806a81230e8c04840a1885a028202dce4d00b502de12c80b681f7139c07d40458b560112044c08900cd046681280e91eed044e07b801b18aa0072079cae9034e2e0a076cb7b034e2b82062c07127c1014e3a387430cda014a05ec25d0261028627c90848107033c0688b1680eb020c03a405780264f8c06183390e7a0e1c14283cd0336542c1ad80a1017a031407681130d26015c4eb82fd0b0503b607680f3162e0c9c5a240f381e60c9c0d38ab081e7069c54140ed81be3e62062cb4b034e2ada05ec2d50156306205ac38711a616a4300868d13ae02f2050c0130e7a13f41c38339079a0d6c05a806d2a16066c14293e301da275c346869301be03cc05082f7018903ce00993e3019a19f408940ed80260e1c19c873d079a0d6c0cd828527c603b407980d10141044e00993e30186044c0b5956e822703a478c40f38e7a0e1c19c950b050a037a050c0c31f4e0fdc0e481e7014103b60fb88a5024602f2050c0c31f2e403c19381c88027019c05088a7023608dc00980f30672000412c92f701da229419581012a3503b6076845a81e70284009811b0cbe019c153809b035a0194110834d009e0472009c0670026007445394850bc221c2050c0a102aa019c05081b726ae0362050c06701e602840c58001021751ac02e40a1867203cc0338da7003a000412c8149014a12d407686ef031a2fe405040fda6960002079c0e3018608d40338da7003a000412c8da7014a0c3425a86e106be1bbcae540d78bde01b204ac3fb00d90026142800900da123c33680310e1e1d0c0c686ef22ed014e38780308013025414280d708120eec07e80090aae52042a18491026a498c00d81a10ada059434b8053228e11940d9845480a71b840fc4009812a0a1406b83bb2902014c33680310812498c004818d0dde1d0c34140958cda0eec04a90a100621c3c142804f031a1bbc3a180f3208203a40ce81631f2503ce0c6886c818b4074810840b204902d601996168033019c1ba801b0dc208b40bf878d083e02d487884fb00da58ec93186d105ea04e400c40b58036019c116804102720f44318944f0a3e01b47e083fb0f323eda04fc43b08fe01b2033c3930e12019c04f833507723adca438147013a53fc13180dc813f027c000870f0115027e387803102fa096438780310cda03141454067a13220440a18066811705f4018408587c201b202dc88f00f5011e000947f069900d6042831b039a009c01a808b069a027c84c9377052e093c1f4804707be51ac142805a813f009c1a6838700020fac1c080a9013e093c29f8327007e077c3598158813f1ce4012812502e1022e01a8027010a07fc106831b039a069c04f80610002086c1d580cd04be1f3445c808b0e72515c012408b863600d40e68085041a07fc04f8001034e009c030821b0756033412f87cd11721f3c3cb87cb03a205d404581bd090e0e0c3a991c1177e517419380f30d46171432c81c2813f009c84c9377114e0a5c04f9587050a) (ReplayFast.packedGroup 6 0x2b3a04dcf730256447204bcf8b22aa048c89b408fa29e44c40918f848107100c0ec8eee80c3155c04f95a501064772028c05100c21884094408382660fbc23585b52a2d020603e80810902020c166881101170cd4268408380fa0ba404084812c4a0ffc0ab807d02720ba2040c07d05be022c03e82e9064a01f4174839d05be02b203fd0f321d20474877407d800601e60008259004e0a2a039c095227d010624a8003031e010201fc03f00f50106249848f06662044020807300260a0c052831900f101ce040828300fe071a020c48f092603640d980730026010403040738cda124c1998811091e036403985e10036020c121851b00fa58940dd40838062040c0e24073836601ca040c34900820f4203fc48b07a101e61e8842504f901ce24582a880e3054408d80d7034e2a5201cc0f3035a00e2037d129228e048c7be4069809611a4970405d80f64ddc0094059828605c202bc6e708d900fe033809b23bd00e60d98a7c806b037c06e80712b4100ce005936a8053046c8b24003805200ac1e9873d2c5a0a1c14284fd09e600dc00e80df09f2000c05a8033006a1ae4370903f208253849b84033895e11c4041811b0d721b841f14003819e0a14014802b0e7a0f4c24884f3050e0434019800301be58b400e803709fa00e40d3803e806700cc9a18e5d0fbd00fe0e6803f070e0ce411594650dde1b841ad819f05a500fe0308aaf0436017201cc029005612441e9962d050a0a9c01c803f01be033c27c86470d7640a201fc03900520a1c0158491054e4acc1e9962d050a016400e80030d7600fc58a839f165900fe0e7947f162d00e6014802b07a61cf4b168287050a016400e8471006a069c0478039016e0a840304039991e114c560403596aa0a845a0402b80520a1c0008057054e00d4039802b0382086c10e821f007206546d380bd00de06a41af807f03ce1f8c3f387d70f76020201cc0010056086c143823500020a1c015821b069a0334142802900ae0a9c0398079006a58b42628647098201a2015c285050e00a402b82a700e600ac05e8079066e00d406f810110a100ae03980350072015c014962d050e00ac04b803e80f34acc3bf81db0d36123c8e1808702023cba01fc287005258b4000803900ae00d403c8073046a1aec1bf803f074a0d1204bc00100f20dfc2a884c5264e490c07f80a3012e0cb43fd82bd28e60d7a04bc2a7098101e615384bf0aa20e2c26281930c8e130472b402b80e600d402b82a7050e0a1427484b5005605cc083844f1c7203ac3688de28057369c039803900ae0dfc000828700f20d7c0d483a5005501e62748073006a00e402b837f00020a1403c810709020e9414a831f20ae57cc3da87bd0f96084ca9380e5027501e600083ad00ae00e41bf8001006a02a411987bd20ae1f143b1877d089614fc3e087b900e60aac27d80870236085a039c0350072015c1bf800100520a1c186821b00e6065405e81e305f205cc05481b480e700e414383010002033401a8057054e00a4b1682850d7604c42a8838b098a064c323806981be402201ac057054e00041438069061a02e42648175075600d419b80c7099657cc04b4035807201a4143830d00ae02e42648001019a0eac10d837f054e00a4b1686bb026215441c580b7098a4c9c08880790592191c07f88130a6e053401a850920320a4c265807310dd00d601a832103360be205cc001050e01a4186821b0072015c1bf8029032a02f40f180c702e614fc05490570f06228c0c382b32c2501a602b8039000200a4b168287050a01a46d3801d017202f435d80c8817b0ed42748287050a02f2064c2a7065a12d406381e70dca42fc9368bf88173073c0ca806f0a7e0cdc79a80c680d3015c0e782a700720004014962d050e132406682350aa202dc26293270222490c03c833101fe02e43608647065a01a419b8191018d01a627a9019010e01a47b0405780ae0004014937701a1015e1438001005258b4142805706220e64136821b076a369c00e80c901aa11f40a3823b0d221a7206ac21b03ce05b2068c2870949032624780d100bb02540c44057850e0004142947f06720c3411a8da709a212d40c686ef17f20d7a01cc0292c5a00e41b0937700b900e614380292c5a0d541798001054e073c1bd80572a4e1f043ec805d098a4d3401c84c1284501761428287005258b433680310762017405ed1d5290e08ec96a91c30a1a4c4434d946c80af028c0549243090d00a601480c9000100a602b83b5050e00a406a80ab01861cf431f80ef10ee150405e946501e902f602b80ef00520a1c06a80c3015602f40718f1881df015c31f873d076a519427c86470e7a0ed434c855723ba04d437b40bd82ca568202bc10b01de048408b80bd050e00a406a80ab01860a1404180571f2903be08b810b050e00a406a80ab01860a1406f808301de3c4a08bc10b0e7a0a1c01480d50156030c0718f21050e045c02bc77f050e015a090c28509fa53aa08bc0bd050e00a406a80ab0186042c39e8fc282170004143802901aa02f425f80ab046a004c10d826d06f6549c3de9057007e0ec419b8117021503d605d875c817b02f4143802901aa02ac14280df010604c414380c30e7a3e9a077c08301be02ac0618f9f0d32124c7d08495024a04ac7ce8f9b09f213cc36740bd81ea02f407182870052))) (q (ReplayFast.packedGroup 6 0x3e12060c0c1076a0e1c14f40c98c8e033c38f806302f9007e030800f018e01b4056816500d204dc0b3816105b203241f8942126d6007c2b980ed01b1032603480ad026e05840b382d900c2003c06381650016213c064803301b23ce448f80e984e202fa06cc0d90dde03a206cc0551f72018c14840c9826e1b3c1f78573237a4e3c79c81d900ef00948b14061815a0594034802f00521b3c1f883ef015e002c42785770ae6059c03086f1271e169c074400f800a02b4034800f23a2213c0bc805b1119003e056800502ce01dc0b084b702ca01a409b82d9001e015437781d901b205e402d8145027e14a4a8990fb004a10ac8c182b120a9003e0b38069015a04dc0b082d9000a01dc0b2800f0ae646f4aee80e8801f00149b5800f0016213c0bc805b0a5203eca8980e880ef059403481370ee23ce403b938f0afe15cc26d936b0a52016c427406d815a059403481370096172c459876926d615dc2b984db2bba001403380c908c601b48de80d502ce058416c80e901db234479c40e98176076407740c980d24dac0b2813702f20d940bb83571b9604b443a807702ce3ce405d80571dd502b60b29665013d025e03e81d880cb021c05d4027ac4e1e64013405f81d2027a018c06f008203ca006d165229204947bf4009801a017c01880c90012560402584e5012d00260768065001202b2076c031001a450204bc00d1ef101e6a12804880bf00340188f7922ba04948a0400d8062017c03c809701da003401b846900ce044c04a80eb1fb503e6026800d806e01ac033806907de0fc42bb8575001a003c22384ad0025025e018809700f203ac9df80411fe902b604a811280f301047c5403181f200c403c80411f1604ac020917a80f300c407c80ad22b900c68ce962700f2175416e926900be166401884d90092180c01880150026013422385750c0100c60188029099903e607c803380ce01a405492630ae600ca00bd2632656005ca8240f9a246010489b40ed81da44b47b48125223103b6076812b023a3dc207ac42f0349026e04d811d024a3daa012c025228d03ce89e915b02463e4a077d157004a460a04bc041012d03b68a581231f0103a602080e922a2447c0958f7481d303a408e81251ed9001e04a80068027004c29440e99f0e048c89940e58dc2037a06ec0dd209d038e8b081532289037e8a39163023a44a2039c0730073035c01c40d982c606cc06c40dda09a047482440d9834e2c7202bc159000601c2003c057000d0336066800681ab4d1c003406180c2001a01ac035000d0286050800681a316e400340cf8c7e001a063c10d000d03160f6800681831e8c00340bf8886001a05cc135000d02cead0800680ab015400340b19b5e001a054d4bb000d02966b180068133275c003408ba85a001a040c6dd000d01f69dd800680f74a2400340798aaa001a036c563000d01ae2b0800680d313e4003406789e6001a032c541000d018e39b800680b7155c00340538e76001a026c491000d01262b68006808315ac003403f8ad2001a01bc567000d00c62a38006805f151400340298a86001a013d1291efa04ac8b14025824a3df200fc41708ed006627e8006802702fc0034011806e001a004c4ed000f01f40088007004a004c0148019003e0024144401f8022001c00f887b010206cc0148019007d00960088041000d00460128027000e19b4018870f024e00440144025836601ec040401180f60204124801903660122003c07d0131000601b80010006001a000c001000600dc017400180221cec000825909d2037a008c73b04b61cec39c802500ce154c384838b09d205dc080865101c202cc0269007098a12dc02d800107960f149758053202e0abc81c8253031e004201ec62f076e00f40f982312b89011e076817a805702ec03680ca804f0064014401189e600640a78029004e00ac00080470936096406f801101c2031a02bc05722910176301915080af3dd401b80e901d6408c7ee8069223e04ac9379150809f128407c40198032009c02780fc80a7104c1cc404f80060066027809900a6055c8ea801b096e1434370808100ae00641a483970d620a0c0f78b3480af055c25b80810036015c0f781ab014a06ea02bc08b0491014e02981b3020a0202029c05700a6026202bc07900a700ac00fc01f00f6020401481850366014c0ab8057050609241a480198152006202bc157003601ec04081850a7206ec08481b303de09f402b88331b69015e32d80b880a701ec1998081036606ec3368031038a130c387829504921b1413e83192c061f5200fc01f030a019c0db8081070a00a404581c5036600fc035801a808300a402082830149010600f8029010206cc01f801b00ae030201fc5e1024e012200fc01f005300a403d881080532044153801f00ce21ec9bb82370026009c9bf8065007e06b41d0812f0291007e00f84e926ee01ea00fc4e90052007c2a3815c805313a402e80cf01a2467c27480b3096e018c10581d5290a08dc2ac80b10a1e0264029804101ba031427a859b00510346067919f00c60caa067c4e9003d03362a1884280eb448c8ae811d2281014602881a700e902f605e8f7a8193032489140bd817a4492064d14102463de2063d027032e41a205ec123228502e68d58114816f1b848c340b5876e227ca2f9306815b04ac7bc40a382be) (q (ReplayFast.packedGroup 6 0x2540008011000600e402e40018012006403480670006000405980b1076a051409f81650172002c020803f000a005407091c306260fc4006401580b605e496a852909b6043c2bb860323864dac04f400b80060024000800b2c79000600c80030c06000402080148003008c00e800b0002002400180e1003e457c37d90f6802b00840348001002a08ac00b86470012000c070801f2325008e010801500160004004801900d2019c00182c70c06047c92b801f0046010411580172325008e8af90f70dfa45b2010c00100ce008403386ef003b0004004800301c2007c8b780412329005600080090032019c00180a5006e005400080cf00a60024001801c804311940d38226803b038400f9180802b014c06780150dde038400f9194802b035c210400b8002002400c806900ce000c19c833702ce180c05983cb07860f1c1458015005e0264120802100e2002a00ac33900d2000c00480190002059c05986470c06038400f8071002e45f2009c02700ed003605e801500dd002603384b7006e0ecc00c806900ce000c0048709005e014c052805501320e34067828128ca522c1e68081039605bc35486ab00e2002c1b78025023201ac22e801280171bbc0414009806e0ecc00c806900ce000c004800b00825194323800d00fa0cdc01680b52a220074a62802a801b002c0208069076651943238281001200dc00c800d0166008cb1d802ba3f6005c00c800300e23fb40739030804701a4323801900ce000c00e80a91b6615bc2b981dd002e01c410081d923050076323801d08d2005c0388fed01d63e0a00ec647002e01c48a6912f02463e0a006c00b00820064b32816500d20ecca32864700ce007401b80030dde003401186e100ae460c0328f848047059c0b283b328ca0a0401b806701d200ac0118096805701a4323802b220a460c86a8f85040a02ea015c01901ad003637786470842032c8c18f8f024a455a005c00b006e00640348067001a00ac46686468057002c03e8019000a00dc034802b070e07c450c402b80ae005c8b0400b806e0ecc00c80690006002c01a803302de034401d80bb00560f2c0438f86807701c48b040378032000c3014033801600640338032806b002c033801900060ce43018033801a02cc377805722c2458c37c90f28017019c377801d003201a400194e123a6003405480b300ae419c046916280130a040018019092e019c00e83b300d2030c00480b30172059400540098c86125c028800902b603d43018074805b0d4ca84402980fa1bba012c09d04d600d2005c6e10015005e04981a701461aec45740158dc200b2005cfe701d63df2001c03b0006013402580630049000e01d801900d2019c01480030036005400b83f107de22cc00586e1023e01dc3bd80f8802f006402f401580ce006c25b801900d25994054803324c61e6418980170afa005403d86e1088e011c02c8027010a01ac01b8ead002500c604d808e8053000c033801b0dc20064b1380a1007612dc03480290dde01f40238059012a021401e8041222d00a600c8030804b00ec00c806900520094025403d8086011a01dc0670076056c034804d01ea01ac02080030036059425b8019007a068402380590087021404a911e807b019c01d815b00d2013407a8037008205bc001801b02d612dc00c835b06a200f4377811f00fa012492994bd24ae011c02c80d3010a025488d403d807a00ec0b78165003201141ae835100060a2433d804320fa4bcc18a807b07790126349803a808b0a0c1dd803d00ce00ec02680410006006c25b813d0156011a01ec0670076013425b8019041100ee024803d02de000c0b58067096e0064034803b062e1bbc08f807d2576013a01dc061007a019c0b78003003601a437090fb00764d44022807880770064033816f0006006c370806902b60594835816b20a203c487d84492252037c01d917329c24ce2030c049007a019c0b7800300360064034806100da06e405394e10dc243ec03cc62922c501b603480f500ce006c00c86e10282037a030c06901ea012401e806702de000c0b584b700320c5c377811f00fa013e92b814101ba01fc07180590dfa12c489040498032019c001801b02b602548a4403d80ce000c00d84b7003201a401780630092056c02d8169007a0224358804700b210fc04a8535010a3ad4027403d80c600bc00c8069009205a438e805b0a3a019c0ad816f0006006c0b2803d0dde0394346834f01a900f60ad808b00c600bc030831506524bfc9299005051256bc01e406188de206403f830901c5012e033801d0dc201340308067003a004400c8069004e012c377800300fa016404a8091228a055435c8b8480970134014806f00ee560434b868d009601e2013c01900ce00cc013406180320134030800300ce01a4a709371265600a400d86e100de01dc8e8806d00b61a5c024406da00a5782030c01900d201340148063004b05a4024401f848e069c32891d6801f019c006c00f029601f403480ad02ca0034012807d096e007a012d00525ba036ca1080cc801b003407b8069015a59940b283ef023e1b8403b400dacca0594006400f80ce003a00fc0570231003e03680ad02ca01a409b8061001e146429380c7003e4ef405791d10b6a1184427803302ce032420a8e8301820a2405f86ef04e23ce40ec80252592) (ReplayFast.packedGroup 3 0x8019000600dc020800e8003006400080670036002400280068013000c00c96648007006400186030002019c005801b00d6001400c800900fa01ec21b81a10dc21bbc189835106ba00c400c80690002000c09b84670306095c146400b8032019c005800100ce006c00c80050dc2004a005c029001500160b280048017000406280670036000c01c807302b60c4c08c400980820004033801b000e000400d8003018a00e43cc80b6800b0064033926b000a01040048001003603140a0800a8013016c21b8008800b0024002805b086d001600c806724d60012005c001000601ca004c00100060a3a002c0010036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38882 : (runProg 6 (evenMask 217) (s38882,get4 s38882 0) p38882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,Z7084,(R u1 Z3 1)⟩,⟨Z992,Z4535,Z992,Z992⟩,⟨(R Z1813 u103 103),(R Z5385 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6136,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z147 8),Z3826,Z7498,(R u8 Z147 8)⟩,⟨(R u88 Z1229 88),(R Z5073 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1996 39),Z5521,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u88 Z2873 88),Z6500,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z465,Z4182,Z7719,Z465⟩,⟨Z1395,Z5172,Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z5645,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6688 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4351,(R Z7839 u64 64),(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),Z5263,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),Z5805,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3427,Z6869,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,(R Z7137 u40 40),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),Z4602,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1852 108),Z5433,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2750,(R Z6230 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z244,Z3868,(R (R Z7545 u40 40) u64 64),Z244⟩,⟨(R u93 Z1292 93),Z5092,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5546,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z6546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4216,(R Z7742 u40 40),(R u76 Z500 76)⟩,⟨(R u60 Z1417 60),(R Z5199 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),Z5687,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3198,(R Z6730 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z773 u80 80),Z4403,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z5294,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),Z5956,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R Z7172 u64 64),(R u65 Z63 65)⟩,⟨(R u88 Z1125 88),Z4667,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5455,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2783,Z6360,Z2783,Z2783⟩⟩,⟨⟨(R Z296 u72 72),Z4123,Z7586,(R Z296 u72 72)⟩,⟨Z1342,Z5113,Z1342,Z1342⟩,⟨(R u108 Z2177 108),Z5582,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z541 76),Z4247,(R Z7771 u40 40),(R u76 Z541 76)⟩,⟨(R u29 Z1470 29),Z5220,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),Z5718,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6800,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4448,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5329 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2578 49),Z5996,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3530,Z6957,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7312 u40 40),(R u1 Z101 1)⟩,⟨(R Z1170 u24 24),Z4714,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,Z5490,Z1956,Z1956⟩,⟨(R (R Z2834 u103 103) u127 127),Z6406,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4151,Z7630,(R (R Z351 u72 72) u103 103)⟩,⟨Z1363,Z5139,Z1363,Z1363⟩,⟨(R u108 Z2223 108),Z5611,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6628 u40 40) u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4293 u84 84),(R Z7805 u40 40),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1492 93),Z5241,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u108 Z2466 108),Z5756,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3335,Z6836,Z3335,Z3335⟩⟩,⟨⟨(R Z933 u84 84),Z4496,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,(R Z5359 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2616 113),Z6038,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,(R Z7011 u40 40),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7092,(R u1 Z18 1)⟩,⟨Z999,Z4547,Z999,Z999⟩,⟨Z1818,(R Z5399 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6150,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3830,Z7517,(R Z165 u12 12)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5077 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),Z5526,(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨Z2877,Z6512,Z2877,Z2877⟩⟩,⟨⟨Z478,Z4194,Z7725,Z478⟩,⟨Z1402,Z5178,Z1402,Z1402⟩,⟨(R u45 Z2308 45),Z5656,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6701,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z714,Z4362,Z7844,Z714⟩,⟨(R u93 Z1528 93),Z5270,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z5838,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3455,Z6876,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7149 u40 40),Z35⟩,⟨(R u93 Z1083 93),Z4608,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z5438,Z1856,Z1856⟩,⟨Z2762,Z6256,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z261 8),Z3876,Z7555,(R u8 Z261 8)⟩,⟨Z1309,Z5097,Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z5553,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z6556,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z510,Z4227,(R Z7746 u40 40),Z510⟩,⟨Z1424,(R Z5204 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2328 109),Z5693,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3208,Z6742,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z780 16),Z4415,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5301,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2550 113),Z5964,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3496,Z6906,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R Z7249 u40 40),(R u65 Z67 65)⟩,⟨(R u88 Z1133 88),Z4676,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1924,Z5460,Z1924,Z1924⟩,⟨Z2787,(R Z6370 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z300,Z4130,(R Z7606 u40 40),Z300⟩,⟨Z1347,Z5121,Z1347,Z1347⟩,⟨Z2189,Z5592,Z2189,Z2189⟩,⟨Z2990,(R Z6598 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z545 76),(R Z4258 u84 84),(R (R Z7775 u40 40) u64 64),(R u76 Z545 76)⟩,⟨(R u29 Z1475 29),Z5225,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),Z5723,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3316 u124 124),Z6809,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4454,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1647 88),(R Z5335 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2588 49),Z6008,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3536,Z6966,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R Z7373 u40 40),(R u65 Z115 65)⟩,⟨(R u88 Z1175 88),Z5058,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1963,Z5497,Z1963,Z1963⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6420 u40 40),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4162,(R Z7689 u40 40),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1380,Z5144,Z1380,Z1380⟩,⟨Z2235,Z5618,Z2235,Z2235⟩,⟨Z3045,Z6660,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z605 76),(R Z4306 u84 84),(R Z7810 u40 40),(R u76 Z605 76)⟩,⟨(R u93 Z1496 93),Z5247,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2473 108),Z5772,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3351,Z6843,Z3351,Z3351⟩⟩,⟨⟨Z959,Z4514,Z959,Z959⟩,⟨Z1737,(R Z5366 u84 84),Z1737,Z1737⟩,⟨(R u60 Z2633 60),Z6060,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3578,(R (R Z7015 u40 40) u64 64),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7103,(R u65 Z22 65)⟩,⟨Z1009,Z4568,Z1009,Z1009⟩,⟨Z1834,(R Z5406 u84 84),Z1834,Z1834⟩,⟨Z2731,(R Z6166 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z194,Z3858,(R Z7523 u40 40),Z194⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z5082 u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z2070,Z5532,Z2070,Z2070⟩,⟨(R u88 Z2881 88),Z6520,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u76 Z486 76),Z4202,Z7730,(R u76 Z486 76)⟩,⟨Z1408,Z5185,Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z5661,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6712 u64 64),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4374,Z7849,(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5275,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,Z5845,Z2522,Z2522⟩,⟨Z3462,(R Z6882 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,Z7160,(R u1 Z39 1)⟩,⟨Z1114,Z4650,Z1114,Z1114⟩,⟨Z1860,Z5444,Z1860,Z1860⟩,⟨Z2774,Z6272,Z2774,Z2774⟩⟩,⟨⟨Z281,Z3880,Z7564,Z281⟩,⟨Z1323,Z5103,Z1323,Z1323⟩,⟨Z2156,Z5567,Z2156,Z2156⟩,⟨Z2946,(R Z6566 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z531,Z4232,Z7757,Z531⟩,⟨(R Z1434 u12 12),Z5210,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2332 45),Z5700,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6755,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z787 16),Z4427,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1580 93),(R Z5314 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),Z5977,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,Z6915,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R Z7270 u40 40),(R u65 Z71 65)⟩,⟨(R u88 Z1137 88),Z4687,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1945 u40 40),Z5468,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 (R u39 Z2795 39) 63),Z6384,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4136,Z7619,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1353,Z5127,Z1353,Z1353⟩,⟨(R (R Z2210 u44 44) u47 47),Z5598,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z2995 u124 124),(R Z6610 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z551,(R Z4270 u84 84),(R Z7786 u64 64),Z551⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z5736,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3320,Z6815,Z3320,Z3320⟩⟩,⟨⟨Z896,Z4470,Z896,Z896⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),Z6016,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3543,Z6990,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,Z7390,(R u65 Z125 65)⟩,⟨(R u88 Z1180 88),Z5062,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1969,Z5509,Z1969,Z1969⟩,⟨(R (R Z2862 u24 24) u64 64),Z6432,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4167,Z7699,(R u1 Z408 1)⟩,⟨Z1384,Z5152,Z1384,Z1384⟩,⟨(R u108 Z2273 108),Z5632,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3049 u124 124),Z6668,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4324,(R (R Z7814 u40 40) u64 64),(R (R u76 Z612 76) u80 80)⟩,⟨Z1500,Z5252,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z5781,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3363,Z6851,Z3363,Z3363⟩⟩,⟨⟨Z980,Z4520,Z980,Z980⟩,⟨Z1760,(R Z5373 u84 84),Z1760,Z1760⟩,⟨(R u60 Z2646 60),Z6080,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3591,Z7027,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z7125,(R u65 Z26 65)⟩,⟨Z1042,Z4593,Z1042,Z1042⟩,⟨Z1847,Z5422,Z1847,Z1847⟩,⟨Z2738,Z6196,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z226 65),Z3862,(R Z7541 u40 40),(R u65 Z226 65)⟩,⟨Z1278,Z5088,Z1278,Z1278⟩,⟨(R (R Z2080 u72 72) u103 103),Z5537,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2885 88),Z6534,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u76 Z496 76),Z4210,Z7736,(R u76 Z496 76)⟩,⟨Z1412,(R Z5195 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3183 u61 61),(R Z6723 u40 40),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z750 u47 47),Z4387,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1536 93),Z5281,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),Z5858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,Z6890,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z7167,(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),Z4656,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1864 108),Z5449,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2778,Z6349,Z2778,Z2778⟩⟩,⟨⟨Z291,Z3884,Z7582,Z291⟩,⟨Z1330,Z5108,Z1330,Z1330⟩,⟨(R Z2160 u44 44),Z5573,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2958 60),(R Z6572 u40 40),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z535 u12 12),Z4238,Z7766,(R Z535 u12 12)⟩,⟨(R u76 Z1451 76),Z5215,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2336 45),Z5711,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3305,Z6793,Z3305,Z3305⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4435,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1591 93),(R Z5320 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z5988,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3510,(R Z6951 u40 40),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7289 u64 64),(R u1 Z91 1)⟩,⟨Z1148,Z4696,Z1148,Z1148⟩,⟨Z1949,Z5475,Z1949,Z1949⟩,⟨(R u63 Z2802 63),Z6392,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z347 u72 72),Z4146,Z7625,(R Z347 u72 72)⟩,⟨Z1357,Z5132,Z1357,Z1357⟩,⟨(R u108 Z2217 108),Z5603,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2999,(R Z6620 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z558,(R Z4280 u84 84),(R Z7795 u64 64),Z558⟩,⟨(R u93 Z1488 93),Z5236,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z5743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3327,(R Z6831 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z929,Z4476,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z6024,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,(R Z7000 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,Z7490,(R u65 Z129 65)⟩,⟨Z1186,Z5067,Z1186,Z1186⟩,⟨Z1974,Z5514,Z1974,Z1974⟩,⟨Z2867,Z6444,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R Z7709 u40 40),(R u65 Z446 65)⟩,⟨Z1390,Z5159,Z1390,Z1390⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5638,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u60 Z3056 60),Z6678,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4336,Z7835,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5258,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z5798,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,(R Z6858 u40 40),Z3417,Z3417⟩⟩,⟨⟨(R Z985 u84 84),Z4530,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,(R Z5378 u84 84),Z1765,Z1765⟩,⟨Z2660,(R Z6100 u64 64),Z2660,Z2660⟩,⟨Z3613,(R Z7033 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7087 u40 40),(R u1 Z5 1)⟩,⟨Z993,Z4536,Z993,Z993⟩,⟨(R Z1814 u103 103),(R Z5388 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6140 u40 40),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z153 8),Z3827,(R Z7500 u64 64),(R u8 Z153 8)⟩,⟨(R u88 Z1231 88),(R Z5074 u84 84),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z5522,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨Z2874,(R Z6502 u40 40),Z2874,Z2874⟩⟩,⟨⟨Z466,Z4183,Z7720,Z466⟩,⟨Z1396,Z5173,Z1396,Z1396⟩,⟨(R u45 Z2299 45),Z5648,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6692,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z684 16),Z4352,Z7840,(R u16 Z684 16)⟩,⟨(R u29 Z1509 29),Z5264,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z5807,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3451,Z6871,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7144 u64 64),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),Z4603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1853 108),Z5434,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2754,(R Z6232 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z247,Z3873,Z7552,Z247⟩,⟨(R u93 Z1293 93),Z5093,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),Z5547,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2908 49),Z6548,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z501 76),Z4219,(R Z7743 u40 40),(R u76 Z501 76)⟩,⟨Z1418,(R Z5201 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z5688,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3205,Z6734,Z3205,Z3205⟩⟩,⟨⟨(R Z774 u80 80),Z4404,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5296,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2531 49),Z5958,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3491,Z6896,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7207 u40 40),(R u65 Z64 65)⟩,⟨Z1127,Z4668,Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5457,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,Z6362,Z2784,Z2784⟩⟩,⟨⟨(R Z297 u72 72),Z4124,(R Z7587 u64 64),(R Z297 u72 72)⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R u108 Z2178 108),Z5587,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2978,Z6590,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z542 76),Z4248,(R Z7772 u40 40),(R u76 Z542 76)⟩,⟨(R u29 Z1471 29),Z5222,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),Z5719,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6803,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1637 88),(R Z5330 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2579 49),(R Z5998 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3531,(R Z6958 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,Z7323,(R u1 Z102 1)⟩,⟨(R Z1171 u24 24),Z4715,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1957,Z5492,Z1957,Z1957⟩,⟨(R Z2835 u127 127),Z6408,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4152,(R Z7631 u64 64),(R Z352 u103 103)⟩,⟨Z1368,Z5141,Z1368,Z1368⟩,⟨(R u108 Z2224 108),Z5612,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6654,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4294 u84 84),(R Z7806 u40 40),(R u76 Z599 76)⟩,⟨(R u93 Z1493 93),Z5242,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2467 108),Z5768,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3337,Z6837,Z3337,Z3337⟩⟩,⟨⟨Z934,Z4498,Z934,Z934⟩,⟨Z1733,(R Z5361 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2617 113),Z6049,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3574,(R Z7012 u40 40),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7093,(R u65 Z19 65)⟩,⟨Z1003,Z4548,Z1003,Z1003⟩,⟨Z1821,(R Z5401 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z6154,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3832,Z7519,(R u76 Z176 76)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z5078 u84 84),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R (R u39 Z2003 39) u47 47),Z5527,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2878,Z6514,Z2878,Z2878⟩⟩,⟨⟨(R Z480 u12 12),Z4196,(R Z7726 u64 64),(R Z480 u12 12)⟩,⟨Z1403,Z5179,Z1403,Z1403⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z5657,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6704,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4363,Z7846,(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z5271,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z5839,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3456,(R Z6877 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R Z7150 u40 40),(R u1 Z36 1)⟩,⟨Z1091,Z4614,Z1091,Z1091⟩,⟨Z1857,Z5439,Z1857,Z1857⟩,⟨Z2768,Z6260,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z262 8),Z3877,(R Z7556 u64 64),(R u8 Z262 8)⟩,⟨Z1310,Z5098,Z1310,Z1310⟩,⟨(R u109 Z2122 109),Z5554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),Z6560,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4228,(R (R Z7747 u40 40) u64 64),Z512⟩,⟨(R u60 Z1426 60),(R Z5206 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,Z5694,Z2329,Z2329⟩,⟨Z3209,Z6743,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z781 16),Z4422,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1567 29),Z5303,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z5966,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z6908,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7255,(R u65 Z68 65)⟩,⟨(R u88 Z1134 88),Z4678,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1930,Z5462,Z1930,Z1930⟩,⟨Z2791,(R Z6372 u40 40),Z2791,Z2791⟩⟩,⟨⟨(R u8 Z302 8),Z4131,(R Z7608 u40 40),(R u8 Z302 8)⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z2203,Z5593,Z2203,Z2203⟩,⟨Z2991,(R Z6600 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z546 76),(R Z4262 u84 84),Z7782,(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),Z5226,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z5732,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3317,(R Z6810 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4455,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),(R Z5340 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2589 49),Z6010,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3538,Z6969,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7375 u40 40),(R u65 Z116 65)⟩,⟨(R u88 Z1177 88),Z5059,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1965,Z5499,Z1965,Z1965⟩,⟨(R (R Z2839 u103 103) u127 127),Z6426,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4163,Z7691,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨Z2241,Z5620,Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),Z6662,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4308 u84 84),(R (R Z7811 u40 40) u64 64),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1497 93),Z5248,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u108 Z2478 108),Z5774,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3352,Z6846,Z3352,Z3352⟩⟩,⟨⟨Z960,Z4516,Z960,Z960⟩,⟨Z1749,(R Z5367 u84 84),Z1749,Z1749⟩,⟨(R u60 Z2637 60),Z6068,(R u60 Z2637 60),(R u60 Z2637 60)⟩,⟨Z3579,Z7023,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7106 u64 64),(R u65 Z23 65)⟩,⟨(R Z1010 u24 24),Z4572,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5408 u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2734,(R Z6168 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R Z7531 u40 40),(R u1 Z195 1)⟩,⟨Z1254,(R Z5083 u84 84),Z1254,Z1254⟩,⟨Z2073,Z5533,Z2073,Z2073⟩,⟨(R u88 Z2882 88),Z6524,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u76 Z488 76),Z4203,(R Z7731 u64 64),(R u76 Z488 76)⟩,⟨Z1409,Z5188,Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z5665,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6713,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z722,Z4375,(R Z7850 u64 64),Z722⟩,⟨(R u93 Z1533 93),Z5278,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z5848,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z6883 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7164,(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),Z4651,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1861 108),Z5445,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2775,Z6274,Z2775,Z2775⟩⟩,⟨⟨Z282,Z3881,(R Z7565 u64 64),Z282⟩,⟨Z1327,Z5104,Z1327,Z1327⟩,⟨(R Z2157 u44 44),Z5568,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z2947 60),(R Z6568 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z532,Z4234,(R Z7758 u64 64),Z532⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨(R u45 Z2333 45),Z5703,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z6761,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4428,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1581 93),(R Z5316 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),Z5978,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,Z6946,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z7280,Z88⟩,⟨Z1138,Z4688,Z1138,Z1138⟩,⟨(R Z1946 u40 40),Z5469,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2796 63),Z6386,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u39 Z320 39),Z4138,Z7620,(R u39 Z320 39)⟩,⟨Z1354,Z5128,Z1354,Z1354⟩,⟨(R (R Z2211 u44 44) u47 47),Z5599,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z2996 u124 124),(R Z6612 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z554,(R Z4274 u84 84),Z7789,Z554⟩,⟨(R u93 Z1485 93),Z5231,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z5738,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3323,(R Z6817 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z906,Z4471,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5345 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6018,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3559,(R Z6991 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,Z7393,(R u65 Z126 65)⟩,⟨(R u88 Z1181 88),Z5063,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1971,Z5510,Z1971,Z1971⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6434,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),Z4168,(R Z7706 u40 40),(R u1 Z420 1)⟩,⟨Z1385,Z5153,Z1385,Z1385⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5633,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6672 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4326,(R Z7815 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z5784,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,Z6854,Z3395,Z3395⟩⟩,⟨⟨Z982,Z4526,Z982,Z982⟩,⟨Z1761,(R Z5375 u84 84),Z1761,Z1761⟩,⟨Z2647,Z6082,Z2647,Z2647⟩,⟨Z3593,Z7029,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R Z7127 u64 64),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z4595,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1849 108),Z5424,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2743,Z6200,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R Z7542 u40 40),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5089,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5538,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u88 Z2886 88),Z6536,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z497 76),Z4211,Z7738,(R u76 Z497 76)⟩,⟨Z1413,(R Z5196 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z5674,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z6725,Z3195,Z3195⟩⟩,⟨⟨Z767,Z4395,Z767,Z767⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z5864,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3469,Z6891,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R Z7169 u64 64),(R u1 Z44 1)⟩,⟨(R Z1121 u24 24),Z4658,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1867,Z5450,Z1867,Z1867⟩,⟨Z2780,Z6350,Z2780,Z2780⟩⟩,⟨⟨Z293,Z3885,Z7583,Z293⟩,⟨Z1332,Z5109,Z1332,Z1332⟩,⟨Z2161,Z5575,Z2161,Z2161⟩,⟨(R u60 Z2959 60),Z6578,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4239,(R Z7767 u64 64),(R Z536 u12 12)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5216,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),Z5712,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3306,Z6795,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z4442,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u93 Z1593 93),(R Z5321 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z5990,Z2575,Z2575⟩,⟨Z3512,Z6953,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7290,(R u1 Z92 1)⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨(R Z1950 u40 40),Z5476,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6396,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4147,(R Z7626 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1358,Z5133,Z1358,Z1358⟩,⟨(R u108 Z2219 108),Z5604,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6624 u40 40),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z564,(R Z4285 u84 84),(R Z7796 u64 64),Z564⟩,⟨(R u93 Z1489 93),Z5237,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5745,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3328,Z6833,Z3328,Z3328⟩⟩,⟨⟨(R Z930 u84 84),Z4487,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5356 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6026 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3568,Z7004,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R Z7493 u40 40),(R u65 Z130 65)⟩,⟨Z1190,Z5068,Z1190,Z1190⟩,⟨Z1975,Z5515,Z1975,Z1975⟩,⟨(R u88 Z2870 88),(R Z6446 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4174,(R Z7710 u40 40),(R u65 Z447 65)⟩,⟨Z1391,Z5160,Z1391,Z1391⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5639,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u60 Z3061 60),Z6681,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4343,(R Z7836 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5259,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z5800,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3418,(R Z6859 u40 40),Z3418,Z3418⟩⟩,⟨⟨(R Z986 u84 84),Z4531,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1770 39),(R Z5380 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2675 u124 124),Z6114,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3614,(R Z7035 u64 64),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7089,(R u1 Z9 1)⟩,⟨Z997,Z4538,Z997,Z997⟩,⟨Z1815,(R Z5397 u84 84),Z1815,Z1815⟩,⟨(R (R Z2680 u84 84) u124 124),Z6146,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z154 8),Z3828,(R Z7514 u40 40),(R u8 Z154 8)⟩,⟨(R u88 Z1236 88),(R Z5075 u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z5523,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u88 Z2875 88),(R Z6504 u40 40),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z476,Z4184,Z7721,Z476⟩,⟨Z1400,Z5174,Z1400,Z1400⟩,⟨(R u45 Z2301 45),Z5653,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6696,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z686 16),Z4355,(R Z7841 u64 64),(R u16 Z686 16)⟩,⟨(R u29 Z1510 29),Z5266,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z5809,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,Z6872,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7146 u40 40),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z5436,Z1854,Z1854⟩,⟨Z2757,Z6244,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z250 8),Z3874,Z7553,(R u8 Z250 8)⟩,⟨Z1304,Z5095,Z1304,Z1304⟩,⟨(R u45 Z2090 45),Z5549,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2916 u61 61),Z6550,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z502,Z4220,(R Z7744 u40 40),Z502⟩,⟨(R u60 Z1420 60),(R Z5202 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2325 109),Z5689,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3206,Z6735,Z3206,Z3206⟩⟩,⟨⟨Z776,Z4408,Z776,Z776⟩,⟨(R u29 Z1564 29),Z5298,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z5960,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3493,Z6897,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R Z7240 u40 40),(R u65 Z65 65)⟩,⟨Z1131,Z4674,Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5458,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z6366,Z2785,Z2785⟩⟩,⟨⟨Z298,(R Z4126 u84 84),(R Z7589 u40 40),Z298⟩,⟨Z1344,Z5117,Z1344,Z1344⟩,⟨Z2182,Z5588,Z2182,Z2182⟩,⟨Z2979,Z6592,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z543 76),(R Z4254 u84 84),(R Z7773 u40 40),(R u76 Z543 76)⟩,⟨(R u29 Z1473 29),Z5223,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z5720,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3314 u127 127),(R Z6805 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4451,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1641 88),(R Z5331 u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2586 49),(R Z6000 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3533,Z6960,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,Z7347,(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),Z4716,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1960,Z5494,Z1960,Z1960⟩,⟨(R Z2836 u103 103),Z6412,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z354 8),Z4155,(R Z7632 u64 64),(R u8 Z354 8)⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨(R u108 Z2225 108),Z5613,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u60 Z3009 60),Z6656,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4295 u84 84),(R (R Z7807 u40 40) u64 64),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1494 93),Z5243,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2469,Z5769,Z2469,Z2469⟩,⟨Z3339,(R Z6838 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z936,Z4499,Z936,Z936⟩,⟨Z1735,(R Z5363 u84 84),Z1735,Z1735⟩,⟨Z2626,Z6050,Z2626,Z2626⟩,⟨Z3575,(R Z7013 u40 40),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7094 u64 64),(R u65 Z20 65)⟩,⟨Z1004,Z4556,Z1004,Z1004⟩,⟨Z1822,(R Z5403 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2714 113),Z6156,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3835,Z7520,(R u76 Z182 76)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5079 u84 84),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2067,Z5528,Z2067,Z2067⟩,⟨(R u88 Z2879 88),Z6516,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z481 u12 12),Z4198,Z7728,(R Z481 u12 12)⟩,⟨Z1406,Z5181,Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z5658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6706 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4364,(R Z7847 u64 64),(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),Z5272,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z5841,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3458,Z6879,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R Z7151 u40 40) u64 64),(R u1 Z37 1)⟩,⟨Z1095,Z4615,Z1095,Z1095⟩,⟨(R u108 Z1858 108),Z5441,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2769,(R Z6264 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z263 8),Z3878,Z7559,(R u8 Z263 8)⟩,⟨Z1321,Z5100,Z1321,Z1321⟩,⟨Z2133,Z5557,Z2133,Z2133⟩,⟨(R u113 Z2933 113),Z6562,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,Z4230,Z7754,Z525⟩,⟨(R u60 Z1428 60),Z5208,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),Z5696,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6744,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4424,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5305,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2552 113),Z5968,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,(R Z6909 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7257 u40 40),(R u65 Z69 65)⟩,⟨(R u88 Z1135 88),Z4679,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1934,Z5466,Z1934,Z1934⟩,⟨(R u63 Z2792 63),Z6378,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u8 Z308 8),Z4132,(R (R Z7611 u40 40) u64 64),(R u8 Z308 8)⟩,⟨Z1349,Z5123,Z1349,Z1349⟩,⟨Z2205,Z5594,Z2205,Z2205⟩,⟨(R Z2993 u124 124),(R Z6606 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4266 u84 84),Z7784,(R u76 Z547 76)⟩,⟨(R u29 Z1480 29),Z5228,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2362 109),Z5733,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z5341 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2590 49),Z6012,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3540,(R Z6984 u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R (R Z7376 u40 40) u64 64),(R u65 Z117 65)⟩,⟨(R u88 Z1178 88),Z5060,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1966,Z5501,Z1966,Z1966⟩,⟨Z2840,Z6428,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4164,(R Z7696 u64 64),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1382,Z5150,Z1382,Z1382⟩,⟨(R u108 Z2269 108),Z5621,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6664,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4314,(R Z7812 u40 40),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1498 93),Z5249,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2485 u80 80),Z5777,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3357,(R Z6847 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z962,Z4518,Z962,Z962⟩,⟨Z1756,(R Z5368 u84 84),Z1756,Z1756⟩,⟨(R u60 Z2639 60),(R Z6070 u40 40),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3585,Z7024,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7122,(R u65 Z24 65)⟩,⟨(R Z1011 u24 24),Z4576,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1845,(R Z5410 u84 84),Z1845,Z1845⟩,⟨Z2736,Z6184,Z2736,Z2736⟩⟩,⟨⟨Z218,Z3860,(R Z7538 u64 64),Z218⟩,⟨(R u29 Z1255 29),(R Z5084 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5535,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2883,Z6528,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z489 76),Z4204,(R Z7732 u64 64),(R u76 Z489 76)⟩,⟨Z1410,(R Z5193 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z5666,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6714,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z724,Z4378,(R Z7851 u64 64),Z724⟩,⟨(R u93 Z1534 93),Z5279,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z5853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z6887,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7165,(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),Z4654,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1862 108),Z5447,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2776,Z6280,Z2776,Z2776⟩⟩,⟨⟨Z283,Z3882,(R Z7566 u64 64),Z283⟩,⟨Z1328,Z5105,Z1328,Z1328⟩,⟨(R Z2158 u44 44),Z5570,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z2949 60),(R Z6569 u40 40),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4235,Z7761,(R Z533 u12 12)⟩,⟨(R u76 Z1442 76),Z5212,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2334 45),Z5708,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6766,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4432,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1582 93),(R Z5317 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),Z5980,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3508,Z6948,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7281,(R u1 Z89 1)⟩,⟨Z1140,Z4694,Z1140,Z1140⟩,⟨(R Z1947 u40 40),Z5471,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u39 Z2797 39),Z6388,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z340,Z4142,Z7621,Z340⟩,⟨Z1355,Z5129,Z1355,Z1355⟩,⟨(R (R Z2212 u44 44) u47 47),Z5601,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z2997,(R Z6613 u40 40),Z2997,Z2997⟩⟩,⟨⟨Z556,(R Z4276 u84 84),(R Z7790 u64 64),Z556⟩,⟨(R u93 Z1486 93),Z5233,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z5739,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,Z6829,Z3325,Z3325⟩⟩,⟨⟨Z907,Z4472,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5347 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),Z6020,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3563,(R Z6993 u40 40),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,Z7395,(R u65 Z127 65)⟩,⟨(R u88 Z1182 88),Z5064,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1972,Z5511,Z1972,Z1972⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6436,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4170,(R Z7707 u40 40),(R u65 Z434 65)⟩,⟨Z1386,Z5155,Z1386,Z1386⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5634,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R Z3051 u127 127),Z6674,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4327,(R (R Z7816 u40 40) u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5254,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z5796,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R Z6855 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z983 u84 84),Z4527,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1762,(R Z5376 u84 84),Z1762,Z1762⟩,⟨(R u60 Z2648 60),Z6086,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3594,(R Z7030 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R Z7129 u40 40),(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),Z4596,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1850,Z5426,Z1850,Z1850⟩,⟨Z2748,(R Z6204 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R Z7543 u40 40),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5090,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2082 u72 72),Z5540,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2887,(R Z6538 u40 40),Z2887,Z2887⟩⟩,⟨⟨(R u76 Z498 76),Z4212,Z7739,(R u76 Z498 76)⟩,⟨Z1414,(R Z5197 u84 84),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z5675,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3196,Z6726,Z3196,Z3196⟩⟩,⟨⟨(R Z771 u80 80),Z4399,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z5292,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z5942,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3470,Z6892,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,Z7170,(R u1 Z45 1)⟩,⟨(R u88 Z1122 88),Z4659,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨Z2781,Z6352,Z2781,Z2781⟩⟩,⟨⟨(R Z294 u72 72),Z3886,Z7584,(R Z294 u72 72)⟩,⟨Z1333,Z5110,Z1333,Z1333⟩,⟨(R Z2162 u44 44),Z5577,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2961 60),Z6580,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z537 u12 12),Z4240,(R Z7768 u64 64),(R Z537 u12 12)⟩,⟨(R u29 Z1468 29),Z5217,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z5713,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3310,Z6797,Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4444,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u127 127),(R Z5322 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2576 49),Z5992,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3527,Z6955,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R Z7291 u64 64),(R u1 Z99 1)⟩,⟨Z1167,Z4703,Z1167,Z1167⟩,⟨Z1953,Z5488,Z1953,Z1953⟩,⟨Z2817,(R Z6398 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4148,Z7628,(R (R Z349 u72 72) u103 103)⟩,⟨Z1359,Z5134,Z1359,Z1359⟩,⟨(R u108 Z2220 108),Z5606,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u60 Z3002 60),(R (R Z6625 u40 40) u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4286 u84 84),(R Z7803 u40 40),(R u76 Z593 76)⟩,⟨(R u93 Z1490 93),Z5238,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z5748,Z2435,Z2435⟩,⟨Z3331,Z6834,Z3331,Z3331⟩⟩,⟨⟨(R Z931 u84 84),Z4492,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5357 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6028 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3569,(R Z7008 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z7495,Z139⟩,⟨Z1193,Z5069,Z1193,Z1193⟩,⟨Z1976,Z5516,Z1976,Z1976⟩,⟨Z2871,(R Z6448 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z455,Z4175,(R (R Z7711 u40 40) u64 64),Z455⟩,⟨Z1393,Z5161,Z1393,Z1393⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5641,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u60 Z3067 60),Z6682,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4347,Z7837,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5261,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),Z5802,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3422,(R Z6861 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z988,Z4532,Z988,Z988⟩,⟨Z1789,(R Z5383 u84 84),Z1789,Z1789⟩,⟨(R (R Z2676 u84 84) u124 124),Z6126,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3615,(R Z7036 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7091,(R u1 Z15 1)⟩,⟨Z998,Z4546,Z998,Z998⟩,⟨(R Z1817 u103 103),(R Z5398 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z6148,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3829,Z7516,(R u8 Z160 8)⟩,⟨(R u88 Z1242 88),(R Z5076 u84 84),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z5525,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u88 Z2876 88),Z6510,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z477,(R Z4190 u84 84),(R Z7722 u64 64),Z477⟩,⟨Z1401,Z5176,Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z5654,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6700 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z696,Z4356,(R Z7842 u64 64),Z696⟩,⟨(R u93 Z1527 93),Z5268,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z5812,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R Z6873 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,(R Z7148 u40 40),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z4607,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1855 108),Z5437,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2759,Z6252,Z2759,Z2759⟩⟩,⟨⟨(R u8 Z251 8),Z3875,Z7554,(R u8 Z251 8)⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z6552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,Z4226,(R Z7745 u40 40),Z504⟩,⟨(R u60 Z1422 60),(R Z5203 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),Z5691,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3207,Z6737,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4414,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1565 29),Z5299,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z5962,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3495,(R Z6900 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7246,(R u65 Z66 65)⟩,⟨(R u88 Z1132 88),Z4675,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1920 u103 103),Z5459,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2786,Z6368,Z2786,Z2786⟩⟩,⟨⟨(R Z299 u72 72),(R Z4128 u84 84),(R Z7597 u40 40),(R Z299 u72 72)⟩,⟨Z1346,Z5120,Z1346,Z1346⟩,⟨Z2187,Z5591,Z2187,Z2187⟩,⟨Z2989,Z6596,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z544 76),(R Z4256 u84 84),(R Z7774 u40 40),(R u76 Z544 76)⟩,⟨(R u29 Z1474 29),Z5224,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z5721,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6807,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4452,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1643 88),(R Z5334 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2587 49),Z6006,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3534,(R Z6963 u40 40),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R Z7371 u40 40),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),(R Z5057 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,Z5495,Z1962,Z1962⟩,⟨(R (R Z2837 u103 103) u127 127),Z6416,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4156,Z7688,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨Z2231,Z5615,Z2231,Z2231⟩,⟨(R u63 Z3018 63),Z6658,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4296 u84 84),(R Z7809 u40 40),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1495 93),Z5245,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u108 Z2472 108),Z5770,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3341,(R Z6840 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z941,Z4506,Z941,Z941⟩,⟨Z1736,(R Z5364 u84 84),Z1736,Z1736⟩,⟨Z2628,Z6058,Z2628,Z2628⟩,⟨Z3577,(R Z7014 u40 40),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7096,(R u65 Z21 65)⟩,⟨Z1005,Z4564,Z1005,Z1005⟩,⟨Z1828,(R Z5404 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z6160,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3854,(R Z7521 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z5081 u84 84),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2068,Z5530,Z2068,Z2068⟩,⟨Z2880,Z6518,Z2880,Z2880⟩⟩,⟨⟨(R Z483 u12 12),Z4200,(R Z7729 u64 64),(R Z483 u12 12)⟩,⟨Z1407,Z5183,Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z5659,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z6708 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u80 80),Z4370,(R Z7848 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5273,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z5843,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,Z6881,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,Z7159,(R u1 Z38 1)⟩,⟨Z1102,Z4616,Z1102,Z1102⟩,⟨(R u108 Z1859 108),Z5443,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2771,Z6270,Z2771,Z2771⟩⟩,⟨⟨Z267,Z3879,(R Z7560 u64 64),Z267⟩,⟨Z1322,Z5102,Z1322,Z1322⟩,⟨Z2136,Z5566,Z2136,Z2136⟩,⟨(R u113 Z2934 113),Z6564,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z528,Z4231,Z7756,Z528⟩,⟨(R u60 Z1431 60),Z5209,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2331 45),Z5698,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6747 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4426,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5308,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2553 113),Z5974,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3503,Z6911,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7266 u40 40),(R u65 Z70 65)⟩,⟨(R u88 Z1136 88),Z4686,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1943,Z5467,Z1943,Z1943⟩,⟨Z2794,Z6382,Z2794,Z2794⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4134,Z7618,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1351,Z5125,Z1351,Z1351⟩,⟨Z2209,Z5596,Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R Z6608 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4268 u84 84),Z7785,(R u76 Z548 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5229,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2363 109),Z5734,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,Z6813,Z3319,Z3319⟩⟩,⟨⟨Z894,Z4464,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z6014,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3542,Z6987,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,Z7384,(R u65 Z118 65)⟩,⟨(R u88 Z1179 88),Z5061,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1968,Z5504,Z1968,Z1968⟩,⟨Z2841,Z6430,Z2841,Z2841⟩⟩,⟨⟨Z406,Z4166,(R Z7697 u40 40),Z406⟩,⟨Z1383,Z5151,Z1383,Z1383⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5623,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6666,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4318,(R Z7813 u40 40),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1499 93),Z5251,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z5779,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3359,(R Z6848 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z979,Z4519,Z979,Z979⟩,⟨Z1759,(R Z5371 u84 84),Z1759,Z1759⟩,⟨(R u60 Z2645 60),(R Z6072 u40 40),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3589,(R Z7026 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z7124,(R u65 Z25 65)⟩,⟨(R Z1015 u24 24),Z4584,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u108 Z1846 108),Z5421,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2737,Z6192,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7540 u40 40),(R u65 Z221 65)⟩,⟨(R u29 Z1261 29),(R Z5086 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5536,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u88 Z2884 88),(R Z6532 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z491,Z4207,(R Z7733 u40 40),Z491⟩,⟨Z1411,(R Z5194 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z5667,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6722,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4379,(R Z7852 u64 64),(R u16 Z729 16)⟩,⟨(R u93 Z1535 93),Z5280,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z5855,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,Z6888,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7166 u64 64),(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),Z4655,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1863,Z5448,Z1863,Z1863⟩,⟨Z2777,(R Z6292 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z290,Z3883,(R Z7580 u40 40),Z290⟩,⟨Z1329,Z5106,Z1329,Z1329⟩,⟨(R Z2159 u44 44),Z5572,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z2950 60),(R Z6570 u40 40),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4236,(R Z7762 u64 64),(R Z534 u12 12)⟩,⟨(R u76 Z1445 76),Z5213,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2335 45),Z5710,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3304,Z6770,Z3304,Z3304⟩⟩,⟨⟨(R u16 Z793 16),Z4434,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1590 93),(R Z5318 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z5986,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3509,Z6950,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,Z7285,(R u1 Z90 1)⟩,⟨Z1146,Z4695,Z1146,Z1146⟩,⟨(R Z1948 u40 40),Z5474,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6389,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z343,Z4144,(R Z7622 u64 64),Z343⟩,⟨Z1356,Z5131,Z1356,Z1356⟩,⟨(R Z2215 u47 47),Z5602,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2998 u124 124),(R Z6616 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z557,(R Z4277 u84 84),Z7794,Z557⟩,⟨(R u93 Z1487 93),Z5235,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z5741,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3326,Z6830,Z3326,Z3326⟩⟩,⟨⟨Z926,Z4474,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5350 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),Z6022,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z6999,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R Z7397 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1184 88),Z5066,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1973,Z5512,Z1973,Z1973⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6440,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4171,(R Z7708 u40 40),(R u65 Z440 65)⟩,⟨Z1388,Z5158,Z1388,Z1388⟩,⟨(R u108 Z2279 108),Z5636,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u60 Z3054 60),Z6676,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4332,(R (R Z7817 u40 40) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5256,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),Z5797,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3413,(R Z6857 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R Z984 u84 84),Z4528,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1763,(R Z5377 u84 84),Z1763,Z1763⟩,⟨Z2651,(R Z6097 u64 64),Z2651,Z2651⟩,⟨Z3596,Z7032,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,Z7135,(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),Z4599,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,Z5432,Z1851,Z1851⟩,⟨Z2749,Z6212,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R Z7544 u40 40),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5091,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5545,Z2083,Z2083⟩,⟨Z2893,(R Z6540 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),Z4214,(R Z7740 u64 64),(R u76 Z499 76)⟩,⟨Z1415,(R Z5198 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z5676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3197,Z6727,Z3197,Z3197⟩⟩,⟨⟨(R Z772 u80 80),Z4402,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z5293,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z5954,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,(R Z6893 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7171 u64 64),(R u65 Z62 65)⟩,⟨(R u88 Z1124 88),Z4666,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5454,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2782,Z6358,Z2782,Z2782⟩⟩,⟨⟨(R Z295 u72 72),Z4122,Z7585,(R Z295 u72 72)⟩,⟨Z1335,Z5111,Z1335,Z1335⟩,⟨(R u108 Z2176 108),Z5579,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2962 60),Z6582,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4246,(R Z7770 u40 40),(R u76 Z539 76)⟩,⟨(R u29 Z1469 29),Z5218,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),Z5715,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6798 u40 40),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4447,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z5328 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2577 49),Z5994,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3528,Z6956,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7292 u64 64),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),Z4704,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1954,Z5489,Z1954,Z1954⟩,⟨Z2820,(R Z6400 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4150,(R Z7629 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1360,Z5138,Z1360,Z1360⟩,⟨(R u108 Z2221 108),Z5610,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u60 Z3003 60),(R (R Z6626 u40 40) u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4288 u84 84),(R Z7804 u40 40),(R u76 Z594 76)⟩,⟨(R u93 Z1491 93),Z5240,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R (R Z2456 u40 40) u44 44) u47 47) u64 64),Z5754,(R (R (R (R Z2456 u40 40) u44 44) u47 47) u64 64),(R (R (R (R Z2456 u40 40) u44 44) u47 47) u64 64)⟩,⟨Z3333,Z6835,Z3333,Z3333⟩⟩,⟨⟨(R Z932 u84 84),Z4494,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,(R Z5358 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2615 113),Z6030,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3570,(R Z7010 u40 40),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7496,Z141⟩,⟨Z1200,Z5071,Z1200,Z1200⟩,⟨(R u39 Z1989 39),Z5519,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2872,Z6496,Z2872,Z2872⟩⟩,⟨⟨Z459,Z4176,Z7718,Z459⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨(R (R u108 Z2289 108) u124 124),Z5643,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6684,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z671,Z4350,Z7838,Z671⟩,⟨(R u29 Z1507 29),Z5262,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z5803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3424,(R (R Z6862 u40 40) u64 64),Z3424,Z3424⟩⟩,⟨⟨Z991,Z4534,Z991,Z991⟩,⟨(R Z1812 u103 103),(R Z5384 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2677 u84 84),Z6132,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3617,Z7066,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38882 ok38882)
