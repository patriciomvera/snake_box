import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965710602275) (lf 57349) (lf 57349)) (node (lf 990878240020267148) (lf 7379481339386699038744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 738675560972320788) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118569510) (lf 129751902421006) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 13356032135) (lf 900827138327379996) (lf 13356032135) (lf 13356032135)) (node (lf 15637815433) (lf 8265096193911231774748) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 16846340214) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662517) (lf 134151425392676) (lf 16443662517) (lf 16443662517))) (node (node (lf 96217938927759) (lf 1008905279020490804) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 7896017207143898185774) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 117112149942421) (lf 114359611818040) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 9002893903664964468772) (lf 3162391) (lf 3162391))) (node (node (lf 30238650343447) (lf 783720902826508332) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161174) (lf 1130511267736879112) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778271) (lf 6493920521460625080328) (lf 778271) (lf 778271)) (lf 3244369))) (node (node (node (lf 1597575) (lf 123156242235488) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 7896071238244798824472) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 1130537656821645332) (lf 581699) (lf 581699)) (node (lf 1908937) (lf 90169885884436) (lf 1908937) (lf 1908937))) (node (node (lf 110511187370117) (lf 864777994370547742) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 7084360459103108497438) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513093) (lf 1130533259848810532) (lf 15906513093) (lf 15906513093)) (node (lf 17249001705) (lf 13153894456) (lf 17249001705) (lf 17249001705))) (node (node (lf 792713258540826760) (lf 963877535526600768) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 8265105211006091182126) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038389123694614) (lf 1098986071620747332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260709) (lf 1153018272770555942) (lf 3260709) (lf 3260709))) (node (node (lf 118207768879239) (lf 900818891184865332) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 698139315498287116) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 942147) (lf 1153012773199069192) (lf 942147) (lf 942147)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 819744752580083736) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 6420241642551826022428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 1130533258909286422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927727) (lf 6125057705276382412822) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206988890263601156) (lf 900814488306286627) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130304007577765) (lf 7896161313535881281566) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845511) (lf 936839992360697894) (lf 16040845511) (lf 16040845511)) (node (lf 210014103650366) (lf 135253218738246) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 46731190509587) (lf 1008922877850550356) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 8265006136212335362102) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272537) (lf 1130538759688732742) (lf 6510272537) (lf 6510272537)) (node (lf 3424565) (lf 8781713125362212110384) (lf 3424565) (lf 3424565))) (node (node (lf 13745439023113) (lf 1008922874427998292) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150015983770) (lf 1062934733606715404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 1153035862943596552) (lf 1876069) (lf 1876069)) (lf 3277175))) (node (node (node (lf 4764803079) (lf 711654507528044572) (lf 4764803079) (lf 4764803079)) (node (lf 12282355879) (lf 7379508363183486566428) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 13153894427) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657385143260479536) (lf 1153029266813255702) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10537246853) (lf 954858789453594670) (lf 10537246853) (lf 10537246853)) (node (lf 25841409253391) (lf 7822239236948668891180) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206729) (lf 1130512369932877872) (lf 15101206729) (lf 15101206729)) (node (lf 3547567) (lf 8560036937906308562980) (lf 3547567) (lf 3547567))) (node (node (lf 99516339658901) (lf 810733704497758236) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 8265105231896812109908) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1130537662458789992) (lf 1826971) (lf 1826971)) (node (lf 3522881) (lf 8560226107782356140102) (lf 3522881) (lf 3522881))) (node (node (lf 10268868744) (lf 7084261376612771282968) (lf 10268868744) (lf 10268868744)) (node (lf 12685058205) (lf 85221681070094) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 7305649320498383061004) (lf 15906676933) (lf 15906676933)) (lf 3473791)))) (node (node (node (node (lf 548871) (lf 105562780491840) (lf 548871) (lf 548871)) (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 1130500273425743892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257831) (lf 7231862345302922264590) (lf 15638257831) (lf 15638257831))) (node (node (lf 1188989884648439812) (lf 963856087936163868) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 127555161342088) (lf 6715389548831227346974) (lf 127555161342088) (lf 127555161342088)) (node (lf 110514274869385) (lf 747687708499165220) (lf 110514274869385) (lf 110514274869385)) (node (lf 1103514964915290292) (lf 11140530214) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671480971) (lf 900827140072210486) (lf 10671480971) (lf 10671480971)) (node (lf 3288719405) (lf 7822239238048180518958) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364932) (lf 138004682096696) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3391773) (lf 8707755005684329529380) (lf 3391773) (lf 3391773))) (node (node (lf 47830836371475) (lf 900814493138354220) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 1130517864806744072) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 7305586267904576503816) (lf 14967038111) (lf 14967038111)) (lf 3359067))) (node (node (node (lf 1597587) (lf 702645109250031640) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 8265042148516679974936) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 738675561106538518) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 108861583835156) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490069641) (lf 954852741804097566) (lf 13490069641) (lf 13490069641)) (node (lf 59926403964941) (lf 8264952079822667284510) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832672909) (lf 1130537657895387172) (lf 14832672909) (lf 14832672909)) (node (lf 17181884648) (lf 15972810808) (lf 17181884648) (lf 17181884648))) (node (node (lf 936845489248256136) (lf 954873077803057219) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3557187603) (lf 7379562419573154644020) (lf 3557187603) (lf 3557187603)) (node (lf 135804653068439) (lf 140750642962500) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211559) (lf 1153051258119880742) (lf 3211559) (lf 3211559))) (node (node (lf 118209782145171) (lf 900819990696493110) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 738675560435449868) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 8560081958509419560968) (lf 1876163) (lf 1876163)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 7379472334386467536924) (lf 12148056197) (lf 12148056197)) (node (lf 12027736542807803314182) (lf 1130538756467507222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407344877742) (lf 8560027923010472411158) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743115) (lf 963864884029186092) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 6715398563727063498796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122059750949006) (lf 1130533259983028262) (lf 122059750949006) (lf 122059750949006)) (node (lf 3162371) (lf 17181573200) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 774702708455473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 7896161326730020814902) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704851481) (lf 1130531063778312272) (lf 5704851481) (lf 5704851481)) (node (lf 3178809) (lf 1153055656837546032) (lf 3178809) (lf 3178809))) (node (node (lf 1677910025) (lf 6420169582758764707864) (lf 1677910025) (lf 1677910025)) (node (lf 4362575901) (lf 1107970729880502284) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 1152999579327774732) (lf 7047258149) (lf 7047258149)) (lf 3219847))) (node (node (node (lf 2617434119) (lf 783712101566103580) (lf 2617434119) (lf 2617434119)) (node (lf 100617059360903) (lf 7084369465202851627036) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 13288824902) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986913395) (lf 1153051257046138902) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 819754099167117364) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 7896071249239915102252) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309199059) (lf 1130531061630828592) (lf 16309199059) (lf 16309199059)) (node (lf 3260681) (lf 1153012775078117412) (lf 3260681) (lf 3260681))) (node (node (lf 117110136316053) (lf 954848892573876252) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508519) (lf 698139315229851656) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 8707908152260916215888) (lf 3227973) (lf 3227973))) (node (node (lf 221195) (lf 8264852997332330070040) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 891797947900542990) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 9002749775282748817420) (lf 15369543845) (lf 15369543845)) (lf 83572547674136)))) (node (node (node (node (lf 1106053) (lf 109960827043907) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399822) (lf 8264952076524132401176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 891797948303196180) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781959) (lf 1153011674090078222) (lf 16577781959) (lf 16577781959))) (node (node (lf 84122371432583) (lf 774708756708950046) (lf 84122371432583) (lf 84122371432583)) (node (lf 7181033515) (lf 7895981169550786134046) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 90170355810340) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880279) (lf 17181229094) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783085) (lf 7822284274044454305838) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 1130512371275055172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408159) (lf 9003056033251550101540) (lf 3408159) (lf 3408159))) (node (node (lf 84023517546404981246148614) (lf 810743600102408238) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423445291032) (lf 1071941932593037320) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 193520556818512) (lf 9127264264) (lf 193520556818512) (lf 193520556818512)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 774702701744513048) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 6346391615862070296604) (lf 1466531) (lf 1466531)) (node (lf 11953940559313576148996) (lf 792718756635082774) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893029) (lf 738671706507608084) (lf 893029) (lf 893029))) (node (node (lf 2885804043) (lf 1008893184392585246) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 8264961087021922041886) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239304844) (lf 140754334023716) (lf 120960239304844) (lf 120960239304844)) (node (lf 25502318700) (lf 114362363281476) (lf 25502318700) (lf 25502318700))) (node (node (lf 10134659219) (lf 1008916274136809507) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 7822320306140008218676) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 1044943975603830854) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326247) (lf 1153030368069730352) (lf 3326247) (lf 3326247))) (node (node (lf 118209782145159) (lf 900825488254632000) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 85221546852364) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 140746615619592) (lf 1892547) (lf 1892547)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 954846689523949592) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 6641611578635998052380) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 16845668388) (lf 13490512007) (lf 13490512007)) (node (lf 7449944145) (lf 9076536757075279380502) (lf 7449944145) (lf 7449944145))) (node (node (lf 11610988683) (lf 810743593928343587) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 7895990184446622285868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1130537658029604902) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 135255768875116) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840614172431630340) (lf 864774701003046936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 7896107289032050409536) (lf 103915996881045) (lf 103915996881045)) (node (lf 778267) (lf 1098992668690514000) (lf 778267) (lf 778267)) (node (lf 3391803) (lf 1071971067906097208) (lf 3391803) (lf 3391803))) (node (node (lf 3825410069) (lf 7379400274593406222360) (lf 3825410069) (lf 3825410069)) (node (lf 499765) (lf 1130485979371716622) (lf 499765) (lf 499765)) (node (lf 7852564549) (lf 1153003977374351372) (lf 7852564549) (lf 7852564549)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 819744752848519196) (lf 10134560903) (lf 10134560903)) (node (lf 11208532105) (lf 7379562406379015110684) (lf 11208532105) (lf 11208532105)) (node (lf 5436416069) (lf 15570526312) (lf 5436416069) (lf 5436416069)) (node (lf 16577880243) (lf 96768029491236) (lf 16577880243) (lf 16577880243))) (node (node (lf 1215988393071165446) (lf 900818892459933748) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 131403519221903) (lf 8265042159511796252716) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309182611) (lf 1130534360165761072) (lf 16309182611) (lf 16309182611)) (node (lf 3195149) (lf 1044925280483213348) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283269) (lf 783713206245113886) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 738675560167014408) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 1130538762373087342) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 1153052360450097232) (lf 3162439) (lf 3162439))) (node (node (lf 1269899) (lf 7084324427007554584600) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1071941932995690510) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 1153018271025725452) (lf 7047274567) (lf 7047274567)) (lf 89620667826204)))) (node (node (node (node (lf 1597573) (lf 116561319952468) (lf 1597573) (lf 1597573)) (node (lf 999886538786652302) (lf 7896026202248525037592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151792) (lf 1044920335634071572) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1908841) (lf 1153055654555844622) (lf 1908841) (lf 1908841))) (node (node (lf 13490004103) (lf 819744752982736926) (lf 13490004103) (lf 13490004103)) (node (lf 15772000427) (lf 7379481342685233922078) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 891802896575283236) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577650871) (lf 130853695766576) (lf 16577650871) (lf 16577650871))) (node (node (lf 97316511015049) (lf 954868679756480547) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783057) (lf 7896107279136445759534) (lf 106114751783057) (lf 106114751783057)) (node (lf 7986667591) (lf 1130531062973005892) (lf 7986667591) (lf 7986667591)) (node (lf 3522847) (lf 9076861023945032040484) (lf 3522847) (lf 3522847))) (node (node (lf 87421443301511) (lf 954858788178526254) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 1130538755527983112) (lf 499755) (lf 499755)) (node (lf 827459) (lf 130851011411976) (lf 827459) (lf 827459)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 783709902542848024) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 7379409283991684235292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 1130512368188047382) (lf 13490495621) (lf 13490495621)) (node (lf 130307833233580) (lf 1153035863748902932) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155085) (lf 810742501865848876) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8265006123018195828766) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988999) (lf 882796796832153638) (lf 14966988999) (lf 14966988999)) (node (lf 208914994790460) (lf 17181474884) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7748434236364146507923) (lf 963886874261880899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 8265096207105371308084) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510272597) (lf 1130534361642156102) (lf 6510272597) (lf 6510272597)) (node (lf 3457325) (lf 1153035865627951152) (lf 3457325) (lf 3457325))) (node (node (lf 7896026202252887867526) (lf 954873081829687368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056371) (lf 1130512367516958732) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 7674737322161552801800) (lf 1925283) (lf 1925283)) (lf 3195253))) (node (node (node (lf 1105927) (lf 1008889885857439768) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 7822203199355556839452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 16845766704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726385) (lf 792716001547780118) (lf 7315726385) (lf 7315726385))) (node (node (lf 95118293082253) (lf 900815587817930787) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189349391) (lf 7822230229749414133804) (lf 26941189349391) (lf 26941189349391)) (node (lf 1843409) (lf 138000520904752) (lf 1843409) (lf 1843409)) (node (lf 3350935) (lf 17181884534) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 1008889889079164952) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319574692) (lf 8265105220901695832128) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 140754334384208) (lf 2056413) (lf 2056413)) (node (lf 3375425) (lf 1153030369411907652) (lf 3375425) (lf 3375425))) (node (node (lf 84122707067016) (lf 6346391613663047041048) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 747682759824424974) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 17181016076) (lf 16443580645) (lf 16443580645)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 864776894858919964) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 7822320292945868685340) (lf 15637733513) (lf 15637733513)) (node (lf 4899512329) (lf 15973179502) (lf 4899512329) (lf 4899512329)) (node (lf 7852679221) (lf 114360215797796) (lf 7852679221) (lf 7852679221))) (node (node (lf 9731956875) (lf 954862082686738484) (lf 9731956875) (lf 9731956875)) (node (lf 7010555477762724118670) (lf 6715425586424339398702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7852433429) (lf 107762541953080) (lf 7852433429) (lf 7852433429)) (node (lf 3244303) (lf 1107975676205924388) (lf 3244303) (lf 3244303))) (node (node (lf 7822230218758660702340) (lf 900806796556959774) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 1130500272620437512) (lf 105015642742935) (lf 105015642742935)) (node (lf 794719) (lf 140754334679156) (lf 794719) (lf 794719)) (lf 3293511)) (node (node (lf 1279055281468424204) (lf 8264916047727113371672) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 516143) (lf 1130538755930636302) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 6051207674188580175886) (lf 7449927719) (lf 7449927719)) (lf 94568939913260))))) (node (node (node (node (node (lf 90117) (lf 98966986424372) (lf 90117) (lf 90117)) (node (lf 990895282651873428) (lf 7822203197156533583896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 1130493676355878932) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 17181032462) (lf 16040927463) (lf 16040927463))) (node (node (lf 7305658333200028598407) (lf 954852741669879836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96768164659336) (lf 8265105201110486532124) (lf 96768164659336) (lf 96768164659336)) (node (lf 7047028745) (lf 2097179) (lf 7047028745) (lf 7047028745)) (node (lf 16443547861) (lf 135250937036836) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671497359) (lf 864791194952532022) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 8264952088618760306734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 138002668585016) (lf 134705007206597) (lf 134705007206597)) (node (lf 3277079) (lf 9076680879959936892964) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 810742500590780460) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107986125593821334) (lf 891797947497889800) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 1153002877594271752) (lf 1843423) (lf 1843423)) (lf 3424597))) (node (node (node (lf 1204363) (lf 123154966773827) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 8265006119719660945432) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1130538756333289492) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 96766955749396) (lf 1925227) (lf 1925227))) (node (node (lf 13490004101) (lf 878307491057238046) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 7379508364282998194206) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366541) (lf 1071946881670430756) (lf 14027366541) (lf 14027366541)) (node (lf 17248985321) (lf 13288128568) (lf 17248985321) (lf 17248985321))) (node (node (lf 936828446616682632) (lf 1008911880586788928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 7379517383576880857140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804116164807) (lf 1130537660042870852) (lf 135804116164807) (lf 135804116164807)) (node (lf 3309861) (lf 1153029267886997542) (lf 3309861) (lf 3309861))) (node (node (lf 118209782161559) (lf 954862086713409588) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1130484879725854732) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 792708304966385672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309923))) (node (node (node (lf 78582687194285503361908741) (lf 819738699561877528) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 12148121765) (lf 6641602571436743295004) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1071941933532561430) (lf 1630279) (lf 1630279)) (node (lf 909359) (lf 738672806019235862) (lf 909359) (lf 909359))) (node (node (lf 1206988891270258698) (lf 900814494413422636) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511117) (lf 8265096195010743402526) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966907023) (lf 1130517866820010022) (lf 14966907023) (lf 14966907023)) (node (lf 1720439936224313406) (lf 17181491270) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 15944596496389) (lf 1008923970718318659) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638464533) (lf 7822320307239519846454) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839069209) (lf 140750777180230) (lf 5839069209) (lf 5839069209)) (node (lf 3359031) (lf 1153051258790969392) (lf 3359031) (lf 3359031))) (node (node (lf 31337759301653) (lf 1008923973939626070) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 1130533258238197772) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1153051256106614792) (lf 7315726437) (lf 7315726437)) (lf 3342711))) (node (node (node (lf 1543626759) (lf 878288799225069596) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 7822230220953321111580) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 13154607172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657385143260282928) (lf 1153030366324899862) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 11610988677) (lf 963865988708352046) (lf 11610988677) (lf 11610988677)) (node (lf 61026049777679) (lf 8264961094718503436332) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 936845489918836784) (lf 14027399313) (lf 14027399313)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761))) (node (node (lf 117108525703317) (lf 819740903752515612) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772796967) (lf 698134917183275016) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056403) (lf 1130538761970434152) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 1153035867104346182) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 137998239203342) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 8560027917512914272268) (lf 15906676901) (lf 15906676901)) (lf 3506559)))) (node (node (node (node (lf 155659) (lf 107215269789760) (lf 155659) (lf 155659)) (node (lf 10551816850382935736334) (lf 7379508360984463310872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 85222083723284) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 7305649321597894688782) (lf 16577847527) (lf 16577847527))) (node (node (lf 9740205143286557491204) (lf 1008895937198424092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127555161325704) (lf 7084324430306089467934) (lf 127555161325704) (lf 127555161325704)) (node (lf 128107132035271) (lf 1130494776941264932) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023543) (lf 107763280150566) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 954863187500105782) (lf 11745222795) (lf 11745222795)) (node (lf 4362477615) (lf 7896026214343152943150) (lf 4362477615) (lf 4362477615)) (node (lf 990909030104334484) (lf 138005084799032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490077) (lf 9002902910864219226148) (lf 3490077) (lf 3490077))) (node (node (lf 30238650327047) (lf 954857688666898476) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772813337) (lf 1044920334828765192) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826975) (lf 7674521149379438624776) (lf 1826975) (lf 1826975)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 734173610880778264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7896161310237346398232) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1130493676490096662) (lf 1728707) (lf 1728707)) (node (lf 1126030764565946538) (lf 127553281785876) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 13490135177) (lf 954849988058832926) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 7379517371482252951582) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906414733) (lf 1107975678689460260) (lf 15906414733) (lf 15906414733)) (node (lf 17181868264) (lf 16375513144) (lf 17181868264) (lf 17181868264))) (node (node (lf 936845489248239752) (lf 954873085252239432) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7717953587) (lf 7822284277342989189172) (lf 7717953587) (lf 7717953587)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227943) (lf 1153055656166457382) (lf 3227943) (lf 3227943))) (node (node (lf 100615985488007) (lf 954863186225037366) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 747682759690207244) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 8781442887394336833544) (lf 1876131) (lf 1876131)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 900803493190197272) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 7822194192156302082076) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821732469624815622) (lf 140747891458070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976937) (lf 8707601875600417259542) (lf 7449976937) (lf 7449976937))) (node (node (lf 9731940491) (lf 1008900880973791267) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488486564) (lf 7084333445201925619756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130855843971214) (lf 1071947981182058534) (lf 130855843971214) (lf 130855843971214)) (node (lf 3187075) (lf 129757942218856) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 783709907710230552) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337364) (lf 8265096208204882935862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510157849) (lf 1130533262801600592) (lf 6510157849) (lf 6510157849)) (node (lf 3211577) (lf 140750642249784) (lf 3211577) (lf 3211577))) (node (node (lf 3825410071) (lf 6641530511643681980440) (lf 3825410071) (lf 3825410071)) (node (lf 532541) (lf 140747891376140) (lf 532541) (lf 532541)) (node (lf 7852630117) (lf 6051198665889813790732) (lf 7852630117) (lf 7852630117)) (lf 3375485))) (node (node (node (lf 4764917767) (lf 878297595318222876) (lf 4764917767) (lf 4764917767)) (node (lf 127005875364007) (lf 7822239228152575868956) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 16845946950) (lf 7047028807) (lf 7047028807)) (node (lf 16577896691) (lf 1153052356557783062) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603750411) (lf 864790095440904244) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318524510375) (lf 8265006130714777223212) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 1062946279485440048) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 1153018272636338212) (lf 3293449) (lf 3293449))) (node (node (lf 99516339626117) (lf 963856091828633628) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 1130485978969063432) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843421) (lf 140754334613612) (lf 1843421) (lf 1843421)) (node (lf 3260741) (lf 8781695128555888640080) (lf 3260741) (lf 3260741))) (node (node (lf 1286299) (lf 6420241640352802766872) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 936833944174329870) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 9076536751577721241612) (lf 1892455) (lf 1892455)) (lf 89620399390744)))) (node (node (node (node (lf 1138821) (lf 109964250185800) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777367054) (lf 7084369463003828371480) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 1130512368053829652) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577781927) (lf 1153012773601722382) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 783715955963707422) (lf 9731907719) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 8264916051025648255006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 137999715598372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577880247) (lf 11811618864) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745353871) (lf 1008906378532118582) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 7896071250339426730030) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269653250196) (lf 936856485035114564) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3440927) (lf 9076843009546522525732) (lf 3440927) (lf 3440927))) (node (node (lf 87421443301523) (lf 819750799357165614) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937331224) (lf 1130534357481406472) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1153045214564942032) (lf 107761266884616) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 774708756306296856) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 6420178592157042720796) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 137998776074262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892973) (lf 7305649324896429572116) (lf 892973) (lf 892973))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 7379562407478526738462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129756332327052) (lf 792724804284579878) (lf 129756332327052) (lf 129756332327052)) (node (lf 208914994790460) (lf 127556503011396) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12013707411) (lf 1008916274136809539) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 7896107282434980642868) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 1130531063107223622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309867) (lf 8560226095687728234544) (lf 3309867) (lf 3309867))) (node (node (lf 6715326495144419672198) (lf 954868683783176256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056383) (lf 137998104985612) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 7674728314962298044424) (lf 1892515) (lf 1892515)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 6715398554930970476572) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 11141341222) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944113) (lf 1153011674626949142) (lf 7449944113) (lf 7449944113))) (node (node (lf 86321394720901) (lf 810743601377476654) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488437388) (lf 8264925065921484406828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223433) (lf 1130538757541249062) (lf 6510223433) (lf 6510223433)) (node (lf 3260675) (lf 17181802604) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657363) (lf 900803498022076440) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460773) (lf 8265042170506912530496) (lf 134702859460773) (lf 134702859460773)) (node (lf 1558297153620230170) (lf 1130537660848177232) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3506491) (lf 1062977062656868408) (lf 3506491) (lf 3506491))) (node (node (lf 3825410057) (lf 7822122132363240767512) (lf 3825410057) (lf 3825410057)) (node (lf 4094009373) (lf 10403037198) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517)) (lf 3473789))) (node (node (node (lf 11208302727) (lf 819740898585133084) (lf 11208302727) (lf 11208302727)) (node (lf 15637733541) (lf 7822284264148849655836) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874309) (lf 16846225512) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224480056519836713138) (lf 11006312484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1215997189164187654) (lf 900818886352986164) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 96218744414351) (lf 7896161321232462676012) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1130537658700693552) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 1062939679261130788) (lf 3244301) (lf 3244301))) (node (node (lf 6641530511650192507012) (lf 810734804009386014) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 1130493675550572552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810589) (lf 140754334629998) (lf 1810589) (lf 1810589)) (node (lf 3211591) (lf 1153055658985029712) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 7379472332187444281368) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 1130534357884059662) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 1153030365653811212) (lf 7047274535) (lf 7047274535)) (lf 85771571191836)))) (node (node (node (node (lf 1138823) (lf 117657408552995) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 8264961083723387158552) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922736) (lf 1130533258775068692) (lf 140750441922736) (lf 140750441922736)) (node (lf 1621353597059760200) (lf 82473304375316) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84122371432581) (lf 819741998096760862) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452171) (lf 7822203200455068467230) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 1130512369127571492) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1112522164304265398) (lf 134152230699056) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 114908697059465) (lf 954868679756505152) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 8265042160611307880494) (lf 12953460909) (lf 12953460909)) (node (lf 5839052823) (lf 1130533261996294212) (lf 5839052823) (lf 5839052823)) (node (lf 3178789) (lf 1153051257985663012) (lf 3178789) (lf 3178789))) (node (node (lf 100615985504407) (lf 963865987433283630) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 140747891343368) (lf 516147) (lf 516147)) (node (lf 827427) (lf 17180983304) (lf 827427) (lf 827427)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 810731499300347928) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927599370608674) (lf 7822131141761518780444) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15369674949) (lf 936833944711200790) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 10066788374) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 819749701120606252) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 7822320294045380313118) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730823) (lf 1130511269750145062) (lf 16040730823) (lf 16040730823)) (node (lf 210014640652382) (lf 114362497499206) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1220629) (lf 963886881576763476) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 8265105214304626065460) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167561) (lf 1098987171132375110) (lf 5839167561) (lf 5839167561)) (node (lf 3359023) (lf 8707908134668730171440) (lf 3359023) (lf 3359023))) (node (node (lf 7896026205551489900678) (lf 963880281084444744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1400987) (lf 936833944040112140) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 8560181037701221892104) (lf 1990851) (lf 1990851)) (lf 3277173))) (node (node (node (lf 1006706695) (lf 1008895936929988632) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 7895990175650529263644) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 458779) (lf 1646665) (lf 1646665)) (node (lf 7315529777) (lf 9076590800270807924758) (lf 7315529777) (lf 7315529777))) (node (node (lf 10537279629) (lf 900815593925050414) (lf 10537279629) (lf 10537279629)) (node (lf 26941189316623) (lf 7896017206044386557996) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712273) (lf 882802294390292528) (lf 1712273) (lf 1712273)) (node (lf 3375365) (lf 747687701855387684) (lf 3375365) (lf 3375365))) (node (node (lf 117108525670547) (lf 711654512695427100) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675319574676) (lf 7896161336625625464904) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 1130533264412213352) (lf 1810587) (lf 1810587)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193))) (node (node (lf 10268885140) (lf 6420178589958019465240) (lf 10268885140) (lf 10268885140)) (node (lf 12953559213) (lf 1130494775464869902) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 6125057699778824273932) (lf 15638241477) (lf 15638241477)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 13355835527) (lf 13355835527)) (node (lf 11879620745) (lf 7896107269240841109532) (lf 11879620745) (lf 11879620745)) (node (lf 57729259970569) (lf 16846274670) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852433461) (lf 127554355527716) (lf 7852433461) (lf 7852433461))) (node (node (lf 87420906365063) (lf 963869282075574307) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651750) (lf 7084360467899201519662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135043605) (lf 138001863180344) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293455) (lf 140748494667812) (lf 3293455) (lf 3293455))) (node (node (lf 7822230220957683957892) (lf 954849992085504030) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 85221278416904) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338079) (lf 1152998479547695112) (lf 6510338079) (lf 6510338079)) (lf 3342663)) (node (node (lf 10478020865789331144716) (lf 6641611576436974796824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516127) (lf 140747891392526) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 1153003977508569102) (lf 7986798663) (lf 7986798663)) (lf 94567664214060))))) (node (node (node (node (node (lf 155653) (lf 100066498052150) (lf 155653) (lf 155653)) (node (lf 990895282651873420) (lf 7895990173451506008088) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 1130494775867523092) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 6125057700878335901710) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122313) (lf 954848888547205148) (lf 1122313) (lf 1122313)) (node (lf 127555161342116) (lf 6420241643651337650206) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912455614661) (lf 2097307) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547829) (lf 17181212708) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745239183) (lf 900819991971561526) (lf 11745239183) (lf 11745239183)) (node (lf 1450033) (lf 7084369475098456277038) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 138004279394360) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326231) (lf 1153029267752779812) (lf 3326231) (lf 3326231))) (node (node (lf 47832447000599) (lf 819749699845537836) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 1130512367248523272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (lf 3490135))) (node (node (node (lf 1335435) (lf 123158389719136) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 7822320290746845429784) (lf 319523) (lf 319523)) (node (lf 680003) (lf 140747891441684) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 9932570644) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268844169) (lf 900806791725080606) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416811) (lf 7822230222052832739358) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906513037) (lf 1130534359360454692) (lf 15906513037) (lf 15906513037)) (node (lf 17181884660) (lf 13959299128) (lf 17181884660) (lf 17181884660))) (node (node (lf 7674638247921714299016) (lf 1008911876090257472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 7896026217641687826484) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1107993270875504708) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326245) (lf 1153030367398641702) (lf 3326245) (lf 3326245))) (node (node (lf 100615985488019) (lf 963869285968166964) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 698140415009931276) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 7231916385199915925512) (lf 1892581) (lf 1892581)) (lf 3424615))) (node (node (node (lf 9463472261) (lf 864780748853870616) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 6715389547731715719196) (lf 11611185285) (lf 11611185285)) (node (lf 12027736550504451858498) (lf 1130534358420930582) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943791) (lf 7231862349700968775702) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206988891270258692) (lf 900827139401121836) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130304812884133) (lf 8265105202209998159902) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040648847) (lf 1044926383417786406) (lf 16040648847) (lf 16040648847)) (node (lf 17248821441) (lf 127557308317776) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004497941) (lf 702645114417414168) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 7896107283534492270646) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256201) (lf 140754334302278) (lf 6510256201) (lf 6510256201)) (node (lf 3408183) (lf 9003083061446384140336) (lf 3408183) (lf 3408183))) (node (node (lf 1677910037) (lf 5829873772398985314328) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 1071941932861472780) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1153052355618258952) (lf 7852597349) (lf 7852597349)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 774708756574732316) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 7896017197248293535772) (lf 12282290311) (lf 12282290311)) (node (lf 5436416071) (lf 16845930564) (lf 5436416071) (lf 5436416071)) (node (lf 1657385142991847472) (lf 1153035863883120662) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 11611119757) (lf 1008901984982138926) (lf 11611119757) (lf 11611119757)) (node (lf 91276186993368266130636814) (lf 7379562415175108132908) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206673) (lf 1130517867491098672) (lf 15101206673) (lf 15101206673)) (node (lf 3211529) (lf 9002758795676143108132) (lf 3211529) (lf 3211529))) (node (node (lf 99516071190661) (lf 864776900026302492) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930791) (lf 698136016694919176) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728667) (lf 1071986461069115419) (lf 1728667) (lf 1728667)) (node (lf 3178821) (lf 1153051260267364422) (lf 3178821) (lf 3178821))) (node (node (lf 237595) (lf 7822131139562495524888) (lf 237595) (lf 237595)) (node (lf 864795044384964764) (lf 882790748645785614) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16443547845) (lf 8707601870102859120652) (lf 16443547845) (lf 16443547845)) (lf 3539327)))) (node (node (node (node (lf 548883) (lf 109960827043875) (lf 548883) (lf 548883)) (node (lf 10551960965571011592206) (lf 7822230218754297856024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 137998641856532) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 8560027918612425900046) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188989885655097350) (lf 1008892084880957468) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1400875) (lf 7379472335485979164702) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 792723704772952100) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986667575) (lf 129753513033766) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911367) (lf 954863182198366262) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 8264961095818015064110) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 138005219033144) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3522845) (lf 9076689887159191650340) (lf 3522845) (lf 3522845))) (node (node (lf 47830836371463) (lf 963864887921655852) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558553) (lf 1130531058946473992) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 1153003977105915912) (lf 1843297) (lf 1843297)) (lf 3490139))) (node (node (node (lf 1089541) (lf 711652308504789016) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 747682760361295894) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 17181081620) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 963857187447791646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416805) (lf 7822239229252087496734) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611341) (lf 1130538757407031332) (lf 15906611341) (lf 15906611341)) (node (lf 2056435) (lf 2097208) (lf 2056435) (lf 2056435))) (node (node (lf 1204243) (lf 963880277192015939) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 7896071253637961613364) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951430) (lf 936857584546742342) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260711) (lf 1107982273275691056) (lf 3260711) (lf 3260711))) (node (node (lf 118208171532423) (lf 963870385479794742) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 1130494775330652172) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1153018270757289992) (lf 1925351) (lf 1925351)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 900827138058944536) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 7895981168451274506268) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504384708614) (lf 140754333909014) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976913) (lf 8781388851895389683734) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293049483) (lf 1008900885470511148) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 7379481350381815316524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783577230) (lf 1130534359494672422) (lf 130856783577230) (lf 130856783577230)) (node (lf 3195139) (lf 17181769832) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509573) (lf 810731505474502680) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 8265105215404137693238) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549285556453179416) (lf 1071971070926241872) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3277113) (lf 1044949469739221048) (lf 3277113) (lf 3277113))) (node (node (lf 31337759285257) (lf 6715317487938654404632) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 140754333827084) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1153002877862707212) (lf 7315693637) (lf 7315693637)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 810737553593761820) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7896026204447548293148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 13959913552) (lf 4899528713) (lf 4899528713)) (node (lf 16443662547) (lf 1153055655092715542) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603750407) (lf 878307492533633076) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403519221927) (lf 7822320301741961707564) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 1130533260654116912) (lf 16309215443) (lf 16309215443)) (node (lf 3326217) (lf 882795691481956388) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 1008892088102420508) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258023) (lf 9127026696) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101304989) (lf 1099009161364930670) (lf 15101304989) (lf 15101304989)) (node (lf 3293509) (lf 8781713142954398154832) (lf 3293509) (lf 3293509))) (node (node (lf 1302683) (lf 6641602569237720039448) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1044920335231418382) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1153011673955860492) (lf 7449944167) (lf 7449944167)) (lf 83572547936280)))) (node (node (node (node (lf 1204357) (lf 116557896908835) (lf 1204357) (lf 1204357)) (node (lf 105014031999119) (lf 7379517368183718068248) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187618913452080) (lf 936833944576983060) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15503777959) (lf 1153029266276384782) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778631) (lf 810737553727979550) (lf 10268778631) (lf 10268778631)) (node (lf 11745468587) (lf 6641611579735509680158) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 882795697320525860) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781975) (lf 108863462883376) (lf 16577781975) (lf 16577781975))) (node (node (lf 6420178585566483398790) (lf 900825483422752832) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460911) (lf 8265006131814288850990) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 1130517868833275972) (lf 1761367) (lf 1761367)) (node (lf 3473695) (lf 1153049058962374692) (lf 3473695) (lf 3473695))) (node (node (lf 100615582834835) (lf 864786795630952494) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405158271937314840) (lf 1098963530357309448) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709958095056) (lf 108860778528776) (lf 123709958095056) (lf 123709958095056)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 774702703288090648) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 6641539521041959993372) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940565910645915652) (lf 882790749182656534) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726061) (lf 8560027921910960783380) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476787339) (lf 878297596391964716) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 7822284265248361283614) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129757137731724) (lf 1130500274633703462) (lf 129757137731724) (lf 129757137731724)) (node (lf 25502318652) (lf 134153572876356) (lf 25502318652) (lf 25502318652))) (node (node (lf 14161191059) (lf 1008916280780783688) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 8265042163909842763828) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553853078) (lf 1130533262130511942) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3375405) (lf 8707800048277673082928) (lf 3375405) (lf 3375405))) (node (node (lf 7895918115861830975622) (lf 963875883037933632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466539) (lf 882790748511567884) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 963853888912908312) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 7084333436405832597532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 16845684774) (lf 15503909063) (lf 15503909063)) (node (lf 7449747505) (lf 6494001593950499291158) (lf 7449747505) (lf 7449747505))) (node (node (lf 95117487743109) (lf 819750800632234030) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 184724396580936) (lf 140748629696550) (lf 184724396580936) (lf 184724396580936)) (node (lf 3293443) (lf 17181818990) (lf 3293443) (lf 3293443))) (node (node (lf 99516071190675) (lf 954846693550620696) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 7896161332227578953792) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1130538760359821392) (lf 1827037) (lf 1827037)) (node (lf 3522875) (lf 1071984262045827128) (lf 3522875) (lf 3522875))) (node (node (lf 84122774184073) (lf 7895909108658213191704) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 738675560569667598) (lf 499757) (lf 499757)) (node (lf 6778560549) (lf 96766418878476) (lf 6778560549) (lf 6778560549)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 878301993364799516) (lf 13355786375) (lf 13355786375)) (node (lf 11879637129) (lf 7896071240443822080028) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 15838961772) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007157) (lf 107763145932836) (lf 2007157) (lf 2007157))) (node (node (lf 87420906365067) (lf 900827139937992756) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105872015) (lf 8265096202707324796972) (lf 105015105872015) (lf 105015105872015)) (node (lf 7852433477) (lf 1130538758212337712) (lf 7852433477) (lf 7852433477)) (node (lf 3326221) (lf 1071946878650089508) (lf 3326221) (lf 3326221))) (node (node (lf 7822122132367603810436) (lf 819742003264143390) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 747682759421771784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 1130538762775740532) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 8781713156148537688168) (lf 3227975) (lf 3227975))) (node (node (lf 1279038238836817932) (lf 7822194189957278826520) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 516151) (lf 1098963530759962638) (lf 516151) (lf 516151)) (node (lf 7986864231) (lf 1153051256375050252) (lf 7986864231) (lf 7986864231)) (lf 107212853870620)))) (node (node (node (node (lf 1204359) (lf 117660831580246) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 7379562404179991855128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906352) (lf 1071941933398343700) (lf 140750441906352) (lf 140750441906352)) (node (lf 1908967) (lf 6051207677487115059220) (lf 1908967) (lf 1908967))) (node (node (lf 9731907717) (lf 878301993499017246) (lf 9731907717) (lf 9731907717)) (node (lf 15772016811) (lf 7895990176750040891422) (lf 15772016811) (lf 15772016811)) (node (lf 1486246156182241290) (lf 1044925283906158628) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 17249001717) (lf 135251742343216) (lf 17249001717) (lf 17249001717))) (node (node (lf 114908697043081) (lf 954870336271843392) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879686289) (lf 7896161322331974303790) (lf 11879686289) (lf 11879686289)) (node (lf 7986667543) (lf 1071964473856475204) (lf 7986667543) (lf 7986667543)) (node (lf 3195173) (lf 792724797640802342) (lf 3195173) (lf 3195173))) (node (node (lf 118208171548823) (lf 1008901983707070510) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 140754333794312) (lf 516139) (lf 516139)) (node (lf 942183) (lf 1153011673687425032) (lf 942183) (lf 942183)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 810737553325326360) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 7895918118056491204636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295801989) (lf 1044920335768289302) (lf 14295801989) (lf 14295801989)) (node (lf 909419) (lf 130851950936086) (lf 909419) (lf 909419))) (node (node (lf 24740957888517) (lf 864785690750451747) (lf 24740957888517) (lf 24740957888517)) (node (lf 103915728511141) (lf 7896107270340352737310) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027382927) (lf 891803996086911014) (lf 14027382927) (lf 14027382927)) (node (lf 210014640652350) (lf 127556637229126) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15944596496403) (lf 1008922875703066708) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864371) (lf 7379562420672666271798) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167513) (lf 1130537660177088582) (lf 5839167513) (lf 5839167513)) (node (lf 3408175) (lf 8781695110963702595632) (lf 3408175) (lf 3408175))) (node (node (lf 7896026205551422750854) (lf 1008916277358231624) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 1044920335097200652) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 1153030365385375752) (lf 1990819) (lf 1990819)) (lf 3162487))) (node (node (node (lf 1543577607) (lf 1008889885857701912) (lf 1543577607) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 8264925057125391384604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1269816) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047094321) (lf 1153018271696814102) (lf 7047094321) (lf 7047094321))) (node (node (lf 11611021453) (lf 900815587818102830) (lf 11611021453) (lf 11611021453)) (node (lf 61026184060967) (lf 8264952087519248678956) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399313) (lf 1130511270421233712) (lf 14027399313) (lf 14027399313)) (node (lf 3482023) (lf 7231871364596804927524) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283283) (lf 774704907478728732) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 8265096218100487585864) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 1071984265065775208) (lf 1827027) (lf 1827027)) (node (lf 3473729) (lf 1153035866970128452) (lf 3473729) (lf 3473729))) (node (node (lf 84122707067016) (lf 6641539518842936737816) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559197) (lf 792718756098211854) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 738667308461096972) (lf 15638241445) (lf 15638241445)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 900809546141335580) (lf 11208417415) (lf 11208417415)) (node (lf 15637815461) (lf 8265042150715703230492) (lf 15637815461) (lf 15637815461)) (node (lf 7047094345) (lf 16846323828) (lf 7047094345) (lf 7047094345)) (node (lf 13724904574675183108148) (lf 129753378816036) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96216999387271) (lf 963869287243235380) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781442908838841073806) (lf 7379508373079091216430) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 108862053597240) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178773) (lf 7305793448880598712356) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957885309060) (lf 963857191340261406) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855784546461073558) (lf 137997836550152) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778327) (lf 1152999579059339272) (lf 778327) (lf 778327)) (lf 3244363)) (node (node (lf 121506572181645) (lf 6715398552731947221016) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 140754333843470) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 90169483231246) (lf 7986798631) (lf 7986798631)) (lf 95668451541038))))) (node (node (node (node (node (lf 90119) (lf 105564056191040) (lf 90119) (lf 90119)) (node (lf 8117414155484147122316) (lf 8264925054926368129048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 792718756500865044) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 738668407972724750) (lf 15638257863) (lf 15638257863))) (node (node (lf 1188963496369373188) (lf 963859940924637212) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127554490237064) (lf 6641602572536254922782) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147973) (lf 2097403) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443416757) (lf 96768163708966) (lf 16443416757) (lf 16443416757))) (node (node (lf 96217938911371) (lf 900819985864613942) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416622125) (lf 7379517380278345973806) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 138004547862584) (lf 134704470204565) (lf 134704470204565)) (node (lf 3375389) (lf 8560181053094384680996) (lf 3375389) (lf 3375389))) (node (node (lf 30238650327059) (lf 864785696119324716) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 936833943771676680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 6493929528659879837704) (lf 1827031) (lf 1827031)) (lf 3277145))) (node (node (node (lf 1335443) (lf 734172511369134104) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 7896107267041817853976) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 16845553686) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187435657) (lf 900827138461597726) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 7896017198347805163550) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906611397) (lf 1098968479434702884) (lf 15906611397) (lf 15906611397)) (node (lf 16510779624) (lf 15838576696) (lf 16510779624) (lf 16510779624))) (node (node (lf 936845489248256140) (lf 954873083104755784) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691421747) (lf 8264961099116549947444) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 1130538759554515012) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162407) (lf 1153035864956862502) (lf 3162407) (lf 3162407))) (node (node (lf 118208171532435) (lf 1008905282241953844) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 10403020812) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 7674638242969750470664) (lf 1925349) (lf 1925349)) (lf 3178857))) (node (node (node (lf 10000343173) (lf 864774695835664408) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 7084324429206577840156) (lf 15369347237) (lf 15369347237)) (node (lf 12027664485213765386246) (lf 1130537656955863062) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911023) (lf 7305649325995941199894) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 963864884028997667) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 6641611587432091074604) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783577286) (lf 1130531060959739942) (lf 130856783577286) (lf 130856783577286)) (node (lf 17248813248) (lf 129756331606096) (lf 17248813248) (lf 17248813248))) (node (node (lf 46731190542357) (lf 711652313672171544) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 8265042165009354391606) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510256153) (lf 1044949473161969744) (lf 6510256153) (lf 6510256153)) (node (lf 3424567) (lf 1153052358302613552) (lf 3424567) (lf 3424567))) (node (node (lf 31337759301641) (lf 6346382606463792283672) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 1130537656284774412) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1153055654153191432) (lf 7047258181) (lf 7047258181)) (lf 3187075))) (node (node (node (lf 4764852231) (lf 783715955829489692) (lf 4764852231) (lf 4764852231)) (node (lf 15503646887) (lf 8264952078723155656732) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 13288128539) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657384043480219696) (lf 1153049058022850582) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 6346382602072256233604) (lf 1008901980485607470) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 7822284272944942678060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430150867) (lf 1044931880975925296) (lf 14430150867) (lf 14430150867)) (node (lf 3227913) (lf 9076545771971115532324) (lf 3227913) (lf 3227913))) (node (node (lf 117108257235077) (lf 900805697045331996) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772698647) (lf 1130481580922486792) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967398977690) (lf 1130534364192292972) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3195205) (lf 1153055658313941062) (lf 3195205) (lf 3195205))) (node (node (lf 253979) (lf 7895918115857467949080) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1130511268139532302) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 8781388846397831544844) (lf 16443547813) (lf 16443547813)) (lf 98966985793588)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962102702152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 7896017195049270280216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 882790749048438804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188989885655097348) (lf 1008913529384468508) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3154485291) (lf 7822194193255813709854) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1130500274499485732) (lf 128106595147913) (lf 128106595147913)) (node (lf 13798700558169410289718) (lf 130853024677926) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10671480967) (lf 1008906378532012067) (lf 10671480967) (lf 10671480967)) (node (lf 11879702701) (lf 7379562416274619760686) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 891820488761327684) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3359007) (lf 1153030367264423972) (lf 3359007) (lf 3359007))) (node (node (lf 47832447049751) (lf 1008900884195442732) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 1130533257969762312) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338129) (lf 96766150443016) (lf 6510338129) (lf 6510338129)) (lf 3539291))) (node (node (node (lf 872488965) (lf 878288798956634136) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 8265105198911463276568) (lf 1400995) (lf 1400995)) (node (lf 11953940565910847266882) (lf 1130494776001740822) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 893035) (lf 6125057704176870785044) (lf 893035) (lf 893035))) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 7896026205547059920926) (lf 59926672416781) (lf 59926672416781)) (node (lf 129757137731780) (lf 140748495478820) (lf 129757137731780) (lf 129757137731780)) (node (lf 2056427) (lf 108864805060676) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 963880284506996808) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8265006135112823734324) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 1130517868967493702) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3309863) (lf 7674728336952530599984) (lf 3309863) (lf 3309863))) (node (node (lf 118209782210711) (lf 1008906381753581622) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 792718755963994124) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 936823494652919816) (lf 1990887) (lf 1990887)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 954852741401444376) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 8264916049926136627228) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 11007123492) (lf 14430052551) (lf 14430052551)) (node (lf 7449976881) (lf 9002749780780306956310) (lf 7449976881) (lf 7449976881))) (node (node (lf 10537246859) (lf 1008900880973979692) (lf 10537246859) (lf 10537246859)) (node (lf 8707709976289488486540) (lf 7822203208151649861676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783495310) (lf 1098969578946330662) (lf 130856783495310) (lf 130856783495310)) (node (lf 3219847) (lf 134156257230956) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 819738704729260056) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 7822320312737077985344) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549291054011318296) (lf 1130534362313244752) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3359035) (lf 1062963868517138488) (lf 3359035) (lf 3359035))) (node (node (lf 1677893641) (lf 7084252369413516525592) (lf 1677893641) (lf 1677893641)) (node (lf 4094074909) (lf 698140415144149006) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 6051207673089068548108) (lf 7315693605) (lf 7315693605)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 810733699330375708) (lf 9597689991) (lf 9597689991)) (node (lf 11879637157) (lf 8264961085922410414108) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 16846028880) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961448981879698046982) (lf 900818886352863267) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 7896107278036934131756) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1071953478740197424) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 891802890870915108) (lf 3178765) (lf 3178765))) (node (node (lf 117110136348821) (lf 774706006990356510) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 10402988040) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810645) (lf 1130537662861443182) (lf 1810645) (lf 1810645)) (node (lf 3342661) (lf 1153051260938453072) (lf 3342661) (lf 3342661))) (node (node (lf 1269907) (lf 6715389545532692463640) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 1130531059349127182) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 1153012773467504652) (lf 7986815079) (lf 7986815079)) (lf 107212585435160)))) (node (node (node (node (lf 1335429) (lf 116557896908867) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 7822239225953552613400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304816) (lf 1130517865612050452) (lf 106115624304816) (lf 106115624304816)) (node (lf 9076870068535266164902) (lf 1153035863346249742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370119) (lf 810734798842003486) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 7084333437505344225310) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 1130511269615927332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781943) (lf 129754184122416) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724190736521) (lf 900827140743299136) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 7822320302841473335342) (lf 11879702673) (lf 11879702673)) (node (lf 5839151127) (lf 1044942876092203076) (lf 5839151127) (lf 5839151127)) (node (lf 3490079) (lf 9003074047650059616292) (lf 3490079) (lf 3490079))) (node (node (lf 118207768879251) (lf 900815592649981998) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 1130537656016338952) (lf 516157) (lf 516157)) (node (lf 843877) (lf 127552476479496) (lf 843877) (lf 843877)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 783715955561054232) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 7084261378811794538524) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295834821) (lf 1130511268676403222) (lf 14295834821) (lf 14295834821)) (node (lf 15906676909) (lf 792714902036152340) (lf 15906676909) (lf 15906676909))) (node (node (lf 765696608578928779) (lf 810742494416699427) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 90673421238059478307651596) (lf 7896071241543333707806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129757137633420) (lf 137999849816102) (lf 129757137633420) (lf 129757137633420)) (node (lf 25502253116) (lf 135253084520516) (lf 25502253116) (lf 25502253116))) (node (node (lf 14161207443) (lf 963886879429279828) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 7896161325630509187124) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1071965573368102982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391789) (lf 8781587024572645507120) (lf 3391789) (lf 3391789))) (node (node (lf 7896026205551489900690) (lf 1008911879311720512) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466523) (lf 891797947766325260) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 1153029265873731592) (lf 1925315) (lf 1925315)) (lf 3178869))) (node (node (node (lf 13221798021) (lf 963877532842246168) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7379481341585722294300) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 11812429872) (lf 14430036103) (lf 14430036103)) (node (lf 7315726417) (lf 7305658333195195957270) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731940485) (lf 864786796906020910) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349415) (lf 7379508371979579588652) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712329) (lf 140754334040102) (lf 1712329) (lf 1712329)) (node (lf 3326211) (lf 17181868148) (lf 3326211) (lf 3326211))) (node (node (lf 117108257235091) (lf 963853892805378072) (lf 117108257235091) (lf 117108257235091)) (node (lf 846776247694688404) (lf 8265096213702441074752) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810643) (lf 140751448268880) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 1071986461069115448) (lf 3350935) (lf 3350935))) (node (node (lf 84122707067016) (lf 8264843990133075312664) (lf 84122707067016) (lf 84122707067016)) (node (lf 499741) (lf 1130493675953225742) (lf 499741) (lf 499741)) (node (lf 15906709733) (lf 129751768203276) (lf 15906709733) (lf 15906709733)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 864780749122306076) (lf 10134610055) (lf 10134610055)) (node (lf 15637815463) (lf 8265006121918684200988) (lf 15637815463) (lf 15637815463)) (node (lf 7047028805) (lf 16846258284) (lf 7047028805) (lf 7047028805)) (node (lf 7852679253) (lf 108862657576996) (lf 7852679253) (lf 7852679253))) (node (node (lf 96216999387275) (lf 954862087988478004) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 8265105209906579554348) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704818709) (lf 140749300785200) (lf 5704818709) (lf 5704818709)) (node (lf 3162383) (lf 1098968476816965668) (lf 3162383) (lf 3162383))) (node (node (lf 7822230220957885309074) (lf 864777999537930270) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 1130494775062216712) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 140753864188020) (lf 6510338135) (lf 6510338135)) (lf 3260743)) (node (node (lf 1279055281468424212) (lf 7895981166252251250712) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4228243487) (lf 1130537656418992142) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 1153055654421626892) (lf 7449927751) (lf 7449927751)) (lf 86871082819614)))) (node (node (node (node (lf 1335431) (lf 123154966773795) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 7822284261949826400280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1130534358286712852) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 6493929535256949604372) (lf 1908965) (lf 1908965))) (node (node (lf 10268778629) (lf 864780749256523806) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 8264925058224903012382) (lf 1417261) (lf 1417261)) (node (lf 14832771269) (lf 1062939682415673380) (lf 14832771269) (lf 14832771269)) (node (lf 16577896681) (lf 17181311024) (lf 16577896681) (lf 16577896681))) (node (node (lf 114910844559497) (lf 963875879145463872) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 8265096203806836424750) (lf 106114751766673) (lf 106114751766673)) (node (lf 65426780905495) (lf 1130534361507938372) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227941) (lf 9076590809066900946982) (lf 3227941) (lf 3227941))) (node (node (lf 100615582834823) (lf 864790094165835828) (lf 100615582834823) (lf 100615582834823)) (node (lf 516123) (lf 698136016963354636) (lf 516123) (lf 516123)) (node (lf 843843) (lf 7305658325498614562824) (lf 843843) (lf 843843)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 810731500307120152) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 8264852999531353325596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15369543813) (lf 1130531059885998102) (lf 15369543813) (lf 15369543813)) (node (lf 7449960495) (lf 17181098006) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652997285959254020) (lf 864785697394393132) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 8265042151815214858270) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730767) (lf 1130512369261789222) (lf 16040730767) (lf 16040730767)) (node (lf 210014640521278) (lf 134153707094086) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 29139004465171) (lf 1008922871206674499) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412517) (lf 7822284278442500816950) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272585) (lf 1107994370387132486) (lf 6510272585) (lf 6510272585)) (node (lf 3457327) (lf 1153049059767681072) (lf 3457327) (lf 3457327))) (node (node (lf 1253401) (lf 963886878154211412) (lf 1253401) (lf 1253401)) (node (lf 2056347) (lf 1130531059214909452) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 8560226073697495678984) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 734173611149213724) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 7084360458003596869660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899528773) (lf 2056248) (lf 4899528773) (lf 4899528773)) (node (lf 1657385143260479568) (lf 936831191234314262) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95118293049477) (lf 900827139535339566) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 7084369473998944649260) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206673) (lf 891809493645049904) (lf 15101206673) (lf 15101206673)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 86321931657349) (lf 783712106733486108) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319459988) (lf 8265105225299742343240) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 3506497) (lf 1153055658179723332) (lf 3506497) (lf 3506497))) (node (node (lf 10268885128) (lf 6715326495137909162008) (lf 10268885128) (lf 10268885128)) (node (lf 12685058221) (lf 1130500273023090702) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 7231862344203410636812) (lf 16443613413) (lf 16443613413)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 900805692213452828) (lf 13355901063) (lf 13355901063)) (node (lf 15637717129) (lf 7896161312436369653788) (lf 15637717129) (lf 15637717129)) (node (lf 5436416009) (lf 16510050422) (lf 5436416009) (lf 5436416009)) (node (lf 16443662549) (lf 130852890460196) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731956871) (lf 1008905283517022260) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651726) (lf 7822230230848925761582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470319301) (lf 138001997414456) (lf 134704470319301) (lf 134704470319301)) (node (lf 3277077) (lf 8560172045895129923620) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 1008893187614048286) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 882790748243132424) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376054815) (lf 81372987424776) (lf 6376054815) (lf 6376054815)) (lf 3342667)) (node (node (lf 846763051944411276) (lf 7084333434206809341976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 16845537300) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 96766553096206) (lf 6912794663) (lf 6912794663)) (lf 107214061830190))))))
set_option maxRecDepth 524288 in
private def p30726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18486650e38b2e4152870c7570f851e7e3e4879f0b451ede3db87bd8f8e1ef2002c005032141b6112805f011f17f4836408d811a000404750df883e00d421950dd8bfe415286dc7090e21416614e83c08ecf41643b350d9806a413286bc2250bfe097a82fc225038e0d9c82f808ca1ab0b6c12e50d38ef2432c12e50d18dda433e3ab877b20d1433621085fb0a32112a856c7272159432e3c8872e8d971b2c3b245b58b6a1922864c5c30c35431e30d90c5a07a1e9a861c2dd04b9413620f85d109ea10ca29ac42909124132299c5330aba14d2860c4e70a6142fe33585e50b7d42f627b84329f3f109c7cf50bb80ba0644002808aa1730dc4856451f8bf6147c22546eba13e01843d5808b070b1e44375438387060eb41c2502d844640b2856c225215942de0dc81b7002a040c05650b58e5642ce3df86f8a163005400881b2a15f089412e905d011542b62f9806904bd42ae112812f03860d9c12f81910e5a1c0e3d6870286bf137c8174171849205c41aec35f074a0d72854c1e70af20fec35f8f8d041d429e2c3844f0a5942960ce85890a61428e0b185710a1906ee0e981cf1c4906de0dd801d036d38ee76b8e85069238b270dce3b1c4a072c70d4e3b83a2071471d50a1826205ca7d2c023019e3e923dac7d30e731ed439c509f8be2186a84ec28f05d1426e2f48254a1330ac456c50978a02159a84ac60f2127189c3245091821200aa847c63b098d4206201837c9ea316f40154f4f826206d22d3c5a50b4e19227a6cf4d1ea2192c7a747e18fc20ba239bd0810e6d42362f08fd6a11717cc03690898c36421e36587a6847b088c01c82b1047942160988178a10705bc1ad4f378166045279ac5870acd3cce79a8f370c963cca840c7cf0fb93eee0f68fbb0acd41fe116826d8c2609b20fbc3ff03ed41f62aa84c68eab1f941d087630ea941ee1ba90798fbe1d1e3e28746843b101c10e507789f22832102c1eb040941d61ff8648a0e716142ca507189d219ca3dcc7c90f7141be1178297005541560309054a0db0da412f47718dc61b2e3658771089141ae00f85bea0d317fc224c4210891419e210806d0895419639087bb8f5a1eea831c32d07814186116860f0b7d417e12f905d9f361b8a82dc0890e3b1c7482cc7c90dc9415e7cd87a6a0ab10842249053811241463b887c70dc5413e14a82f88fa3342c1a18c208f071f443e28782a09b012c220504b8b7e1ab43378566a0930244095504787421d643ed874ea08b0fac20650438792103a820c3cb0d6510c620f8430a07f1084222503d8f8e1dc281dc55b096140e600380c0a06f088c11e503592ae253c0c78946a0670f44359466d8d5a19b2818c41f0b8e11cc218502f8b061652336c66d0acd40b61a185c9007a08fa815c5c708ee186a393c3910e4e1f1c3a45029852a02d408a5027826205d2812c19d0b12087a7d0c4051f41408e2b784370961404e0f383f30302083a367c3eb202510762c884110f2e1e643af421b83da086a0fbc29506220bfa0bec1e509f207da0bbc177002a05f220dc41d0746106a366c00f0d9e1b32810c5910d82407e7c58792a03b0c447e64503870214c419684e702f513fe27f85030acd406e2b784b4a0331a1c35350178852122c3038458a02b0cb41bf501387961042808c7250e951d363d6874ca01f109c1158057005540362738566a01715bc2b34bf197e62fc42b3476d8f221db2392c7c90e391b6636c8724816f07c405b47878f5a1e1a804c24500553ffe25e84bb05fd1c3e7ff870ea00f18ec17f5005845a09b2801c131036540061f182029fff1f6c3c94ffd82da056c0154ffb82ae059c01542038ae2080a7fcc56f0a153fde0af802a9fd73fac2c8421d8b1607b4089821c9fd307ac7f44ff5845a18541364ff38ed21bce3df86f29fcf07ac7f346ff8f5a1bfa7f8c7c90ecd3fbe38487949fdb1f3c39b4feb8f9a1e523c2c7990f093fa62b98fe787ba08127f2c76d0f221c8a7f1c3db1f8d3f86310849a8e1715cc3854fdf852a3efa7eec0090002171c218861b1fb71d9c3e487a89fb30c2c4cb4fd78c4e18e27eac315082d198e3d786628e831d043e287d09fa70a5417d4aab8dbe1f523ecc0b90c5a3f1a3d7c7d90fb61eba3d9c3fb15551b7636e87b29fa30f4c7d94fcf9f161f2a7e6c3db082d3f2e07082049f9308bc11883c09f8f0a541674fc59f52103a7e1c75b0e131f3c3844fc19f5210327dfc24307be0b227dec10d04393eee09b821a9f7310ac2b3480f9026203c01547b181c6093c16846678f62199a7dbc13b0cea14327dac633056d3ece31986b69f630cb47d7c29507be0f027d6c1e503ed3eae18689889f531f343ad4fa787c2058420a4fa5840a08041f081789f4705a40f04fa183da066c10d4f9f8bca11027cec71b1f371f1c39347618fca1034370c6e10ec11e76365879d0b451f8636087e10e7f1ed439f473b8fb61cea7ccc13100553e5e0f6821c9f2b139c2864f938d6e1ec63d887cd8f9e1f327c8c7591f1f1f6c3874f8d8fc61c5e3cc87169f171f6c3ec4f8981720b3a7c3c417074a0dfa7c2c3d9082d3e0e1ef82ca9f0310447bfc7d90fb61d62385c1eb01ca0f8c10246df8dbe1c2a101c1eb02c6080a20ac1eb0405104e20a839708253df60f283c903ed3dee0f3857b07da083a7bcc0ab03c13dde1c683e90825) (ReplayFast.packedGroup 6 0x1cc404c80ab015239e42448e349d03171c12f47659c1e1d947cd86c9223e04b473fc361037138d671a91231c4207447394e359f7a1fa43f6812d026204dc73a8e7f1c5e372c71a8065015e00ec89f4e7f9cea13dc7fc89548e631cc413c8e830e6139360ae81389c97171430d4e0f807640c26fcc5d108651cc639890e122963a023e7c65d1cf11cc63988e0d0f9e438473c8df91c0a383c8af47319cfe43843e78e790e62457473b47319c8e39247208e4300ce1eb483490cf0bfe39343bd91410c161cc412e82d50cae424c7254e0f80ea44e47075151a2a203ca8b1c5f30bfe3c1a85ac2db2169458672486511c99457e70587a51c0d3a0e73c82751d05457673987a51cdd456e1ee8414a2b3101410b4e0f8ca2383a718ceed1c6219ac77850ff865e04e2870ce7921c243fa8abc3330271438673c80750f8e43828aac573040144fe89f9030a2a7165c2185151a1661b42365c5f100ce00ec36590309cff01d489c8e7e9ca339247218e451ca239042e380650f7d39fe73f8e78a29f391c7838eef1dbe3c2c03183670b8a097a8a6c5e109693e7e2838f9ea29701d43e351499932326c2b351478a0e1a9a8a2c58b0431450e72183711df145061b383691ca144fe3648764a27b019407890b30e56447c86b85f31e0d445e0329116a27717cc12e51398c1a116289bc1b70b16132289ac58b09991f3e3e78e7286770a8c19d83a09d030a0413c91348f9f01c43e78e81050209e43e391359bfa39dc7378e71216f019c85b50afa15e41a2741ce7b0cba39c2740c7cf00e239e489a91371bfa39ec7de8e7700ce17c409884491c4240f40e887a7144e1e8428c8e811d061a747425137a26a02946fe8e7b1cee019c2f88449207a1e9c3d08e851d0226ec28c869d1d0544d603884590c1a39fe73f8e7aa24704c47de51158aba1322874c40306fd39fe3288e7e8f9f01c473c90e90f9e1f1c87fc4651ced1f3e14287c90f9d43a614090e188fa39ea869c0c70055432e3ee87cd1fa142fe2c28f96a16b03cc85a825ca16f41a42ff82db215f1dec398825c9f971bfc0074fbd836a06e42028fb58b163e5a3edc6a308351f3e23e84651e0d1f2630a84588f8f181c22c4441884e11023e2c077216d1f0602f90ae8dd711bc37547bf8be6448a3d6c5f721a51c9e02f87268f4b01b486547a387aa3ed23d0c46b22291e6602d91168f2f0da4870479180be43522cdc0690b351e3e21390be8f1b01b4874451f8842147a3c5c06d21fd082e0f3820a8423079c10847898ae63f2a11dc2230475090611182408473088c11c423f844608fa0fcc1e503f107ee0f281fa83eb07940fa442f883e10ba21ac41f0869083e0f3820e841b079c1064259844a0962225c42108950976112825c84b7089412d4763880e3ef2226c42108991c663b187188e1b1d8c38647338f321cca3abc7990f2d1b5e3ab86d68deb1d5c37a46ed8eae1bb236ac7910da91de63c887788df71e4437d46018f8a180236dc7cf0db50e863e783a08ea31f6c3a847438fb61d0a3c0c7ad0f811b4e3df86d28eff1efc3c046f18f921bc2364c7c70d9118063d286008b471e8c2d1477d8f42168a2a9c78f0aa51d463c485528e671e342a946db8f16154a24ec77f09391b4e3be849c87431d441d042938e660a4a021c6db0085003e369800e8da31b4400746c98d92003a36ac6d5001d1b5e36b800ea1eb07ac87a50e780ce439a899c56d20e5435e03690d6a1cb11b4872509b8456426a838c6ad20e108f62e7823ca0d301b4834502583da409280ec3ff203904e60f781388ce71ab433941ff83d607fa100c1eb0401081e0f5820684ab08ac12a462b8d5e18aa22cc42908b108660f68218843f07b410f421783da085a885c3d70d69431e308910a9feb02047fa50bd876a0ebc1bf44458be210848638444a0af064c015466b88ee42f2169c66b0d35097e2f9822520ae097a166c2cd074e0b4a3a9c55307421d4c3c65131815e03ca897c105024d44b62f79057217144ae2aa84c89f63100c7d847538f321d4a894c33702f11cc63ab8730a24f036c2b984b48df31efc37c80f0a24b102c1ca50878be2421a85ec03f20563f6c85e5123811e415e82b861aa243171c2f890889f4b15cc7d250bd883e171c85e5119845a0a1a84bc4212231141628290968867107c219511f844a097a878c2250be643c2869c22521ce0b8c869426d80fa08b41bd826ca23b17c4224511b821600aa88cc51b0895430e11290c2a22f17cc86a51158b8a427a889c7670115444609781c50321443e82e8086a21b130c2b3510b885201fc2958458a15701a485551098ade1432220c055088214142b350e180be4382883c3ef204315e4810510587fa0e02393c3690e4e023a37bc7c70ded1d3e3ed874f0741440e30f85bea1ab089486a510181ca05d2865c51b21951c163ab8704888f108422350cb884217fc86590ff86ce435a87ec6210159433e03690cf21ad43862fe808f0cd21a3c87087308a271a641c1450f8a1e155c28950ef80da43ba867d0cf0e6143ee34c8532a1f3109c22050cba196112a87bc0f321661dd287ac57104011c063e38700a1e70dac347459b8b36165c878c36704bd43be86690cb011d43b603090d1a1a2022a047c225011d43ae2d885b3005543a621083710a3e435c865d0cb0ef1439e2fb8448a1cb)) (q (ReplayFast.packedGroup 6 0x19d41ad513f82d20d6a89ec079005544de321866283ef04140fb512d80fe400a331c6630d8142ce3468327216540462039010a2530fec35f91239f1a08423a0c1451f590d2e3a0834aa2270ed416550f7882e0ebc16541fb817207ea878c16f08291e163c286c2a1c33f3c35a50c38e661f8a859c7550d85425e1ff82fea1131a3435f5051829e07ea808c101217d3fce190841a9f7b040417f47858f0a1f8a7cfc0d90409395e0bf868b0701367e13082f89b1315b41024d859cae3624036806b1b09362672b8d9f00d2362272bc05d00be018472b4f9980be11b42ff808b20a2112a79ac5d51c693c6e0ea8f4e9e33123c8a54e439ca20d147214f1780b6021a78ac0411ca23f9482644418bb61102789c0771f313c462ff825c9e1b416c71a4f0b8b2e0972784c3850119373e03c8dce9e0f0f8c0bd4f038066416c76f4f0183a6023277fc03503a63bf6889904c9bf313ec6fc4ef9806a1baa77bc5f30c353bd62f9902a9de702bc12c86cd81de061c3664ef18e9e1cd415b4e05806211e47024eef8e9e1f2c3594eed88f61d9273fc5e91cfd3b9e2e98349010e1c7411f4ddd8baa3772772c5891f2d3b8e374874d07213b861c280869dbf172471a4edd87fa3e1276dc03501153a0e017805b011139fe02b90f89cf73f6c21841c18382022a73ac5d51c0939be02a8f9e8eff17e486146e78efe1b9a728c3451ca11ae63eb86b89ca3174c11f4e4f8baa10c2724c5f71c8f00bc82a4e45865a0e02721d01107211bbe36486ef018138d601c82ab206d38ce01f8343047d38c60348367223d38be03685f30b8e11848444e0780821184703823e9c430cb420183809c3b15542984e0f87be3f1a706c0dd0965382e0cb81389c130ffc7c24e078e4a1ea484f476f89ce3cd236cc0410baa38141a1876f0db208fa702c4f7086537f61a1902d20220e526f5c9bb12a6060c4bc4de987b6105c1d782ce8da31bcc3684de78b0e13326f2c5870a59378e1b38e809bc305846efc3e10ae610526eec041086608fc27991289bb717fc03682dd215d373e17b860f2009372e20283808d971b2c81f4c2980d6425a20cc3fd08311fa603390e705be43da3d6c32d06ad0a7614e85be8eeb1574266476b8ac21322078c0f10ed609e473d476b9cf2197407882751ce11cc634385088df31734057803b055e03047f9843082f314240bc46cb8f0e1dda2a7c3a7040904ce03490f0825b171c89640f18e621884142873108b603c40968ee11de21e947838ee11de20d9c055845b09123bfc0e581330b2e17f47898f150d3a3c4427a854f0ed610ba2a7c74d0f0e0e4c2a7840b05a7163436341339de23b841b38e0d00c6447c3948ff11e2a1b2c09982d31e251b2e0bf838305a71a7478885d1058713d4217412d81e21cc422d812d1c0a381c03485f321e20d9c397877904be116c2e38e090912425c705412d81e21cc473c812d1cdd04ce0e5836b05a504b6161812d1dda171c6498c910be6018c05580a90146116c30d825f225a1ea43d383611df23fc47cd903d1c1e09748348ddd05c63bbc77a86f90c221304099412d8be6018c055845b21e20d9c7cd87a702fe072c815812d07063c0c169c51d143104b630d85c50b8e04b478042c3815602a422d848905863bbc3c690691df240f43d387a11dee1a7477d42c380c605fc87883670e5e1de4834914f03963c3c4a7869d070503c60788dfc83fb40f483440f18e6239e40788e411c8607f422d8e4720d240f43d390cf228239243d08e4f0d3a394a0fece491c8217cc0328c29185602ac05480a308b612247288e450c223a04335902b06c238743d48ff122c2383c2608dcf026704cc16181fd0acd0b0e337869a83fb07f42b781748267008c09a81330ace07f4073856f058605dc169835881e31cc4055845b0d9603c43d687751dbe3b7403391208eeb458c03287e90eea447a3f4c72f1f361de43d390691dfa1d962e3861a81e31b2c07887310156116c3b287ad9e0e3b84867877586c244da3b2ce790eca12ac32b8ef28ecb116c3b28edf00ce17c4224903d0f4e43242558ee28ecb458c22d84ab0eca0da43ba87a70c3643242e28f191e2e1a7478d47759cf240f483486571e111d96032825f223e170c3978f090ef241a2365c731013202ac22d84890d951be677885f31c611b2e73d8e6f0be6019473a8e810cd60d840dc81311c4104b634e8f0481e31cc404c80ab08b639e471a87ad0fd204b43b280f11dbe1b2c76e40f1844a03c437c841f1df91d966f08ddb1bbe41a42e3903d0f4e427a37cc0af00ca458c0788efd00761d92096c45b01561eb404c80a9014604b40e886f91bc2376c6e581311cfe433a37cc0af1bc63b7c71780670be211247a7877504121be26f1c0f11ced1fa67778edb01e237723d6cf071dc203c46f1412d825a37846ed806721de17c483487ad219e37ac81e8de706c2182c3d381b90f4243240138de91bca189c3c7412d8fda255c3f48e3300ca458c078812d026206e41b0825f223e17143968f0b0e9a141c89483909c673b7c03385190be21124773903d1dd21e9c34e87a11dc904b6057806522c603c471980371d060d841b481b91e1a04b436a87ab0c361714787869d1e153a0e01b916300ca02bc88f87290d9a04b40da8209227903c603280af20d2433c3ba8361216606dc10480f09c6b) (ReplayFast.packedGroup 6 0x2dea7cecb7516e238d47ce877e89f713ec1a38afe903b02fc313881d0df2482a909c46d08f2343a908c033005e2ea2905c00718e1472602991c8903b001c40e8c709e03018482990e4903b180c05f862707520eec16482731e01206640e853910313c061dd83b10c9212fc17c4007817e001c9058f0109422e9625d921108f611bc5d25211970611845bf520fa41e11ec2408d12a41f2e1c2398b7ea417315c3298c78a40b19745dd4f018ab607c40f78f012407403c2584f018c320a2a76fc561098d1fa605787e8800f315c0f781f11e02001c5b18b7f201e2dc476f86530e4a2e443d481f103de403c5b885c9213e480a003c00718c52e9625d8d0e800f315c05f81ef03d607c480780071752172401992050f521eac3928385047e023419b81bf0392073c5d28ba100aa4282902c1f103de403c5d485c90ca6427c32e8bc5176e12ec5dd4007800e07c40f7900f0cba128473c4f03811a074c6484007805e0aac76f8f030e3e001c37980c09e033c0462b51ff80c2112a780cc5d0b8e07bc0f591ff0c3619ac3d487ab1fe21c941c28f0116c62da401d8f35086641345b884f3172a014c1aa817aa3ff17b42f891ff0dca481478092039706197490151ff9fe247fa902cf01172147fe2f885ed0b8e19748ff8b911706480e25d8b86a3ff00d42184d438c4e418269fcd3f1a861a7469d50eb845608b41424f5189ba04aa702c5ef0c35327e0f781f10b763d425e0c061116b074c04546f98bae18e2378c1ef03e243aa05fcc57017e31d22e7c0af018102fe45a80bf16de156c02584b68b9b31a42308c70817f327c05f85cd176e12ec90545cd817e22d4236802d00c202243728ff10e4a17345d485cf0de117360f781f1201e014c5da8ba10b9a3812378cbc1206e2ea205fcc9f116a1bc490891ff017e196425f8bec817f018421082af005a02bc32c86f91a2e015c02a8c9d1832088c11e871b0e3e1c8c36486f3070a02fc09e80868df3118c37c51ff8976196469851fd88f610c25f0c481098a34c2378c6f1193e22d42e78e350e460e1438f86f3055e00b40608007015e3c34043846d03a633f42628be08de307bc2ad81f10de247fc04282828ecf10c43b380888de347f464f82af116a00b4139920517aa02bc3789202a40b12fc32d8e78a40700b40e98f168de31b9437880c0994f32bc3518ca6a3fb09cc6484d4d897a35328fbc1cd192133ae0f881ed2405327e3278c78916b156c0f881ef23fe22d25e0cc9f23ee2f0245acceb23fa0ea41dd82cf03de0ec42ad81f1096a12dc213802b045a0bec6779201116a327c90a8bc0993f0aac1578c9ea403480416f82db199548062b0855b0aca2f6416e8bf099df07c40f6920099d747f41d483bb059e07bc1d8855b03e207b46758baf19de323415884b5096e109c015822d05f632cc45a82e317ba480626d8114a3fb0ea41dd82cf03de156c0f891fd19d62ebc9008c8d056212d425b8427240a00aa900c1ef0ab607c48ff51fd83de156c0f891fd23ff403c25b51fd87620ea41dd82cf2402483c17c91fd03de156c0f89215242647fa90acbab173e2ea416d82ad1169484e1d483bb059e47f490882af240948462ad84b4a41f156c906c4bf0969482e32d8bbaa4134174044520787da103a8fec3a907760b3c0f781f123fa00ac5e0822b193e0aac2ad84b5240b136c3fc51fd8ab647f2901c11b022948060f7855b03e208b48ffc02b23fb109c25b51fb8be241528fccbc50ca62eba45ac1ef03e222d4459802aa3ef0ab45d451f5885610a429751f39f8a1ada8f8c5890d3206bc29851ef8d5e159a8f6c22f045a0be28f5c5710166159c1d58204a3d3069c0d6802aa3cf15e40f286daa3930d548e451e585360bfa8f1c427095d47862028589035e086a8efc4050336085a8eec589033a08628edc589033a086a8ecc4050356085a7f7cfef0b21475e0708206a3ab3e2c7c783fb234e084431d80e9099d474e2738587089e429c297868b215305fc85451d18126473e18b8128a39b0c243218f40a2cb0e9c1d1826322c9472e26d84b0a393179c12a43018b0e115c26742fd86020ebc17e51c78b0e065c29851c582c643d28d0c3e12341470e05c8122a38309841c151bfa2ee1ada8dec1630a1546ee13091b9a17a0bea8dbc1a103bd46d62b68fa6a3673dfc35f51b181b608028d7c3ff05f53f561ff8fd4a35b115c26451ab89b216528d4c643234f0fec2c086c0a34b0c9c1b951a387fe0c6420b51a182c207fa8a5c13b229546661ff91988b6b16bc2da4ef1851e3bc289bc309226d401e0749006a33f1d3c39a82b48e8b0e843a28372a33b098417d519b81b63fa28ccc3191f090ade1478309056d465e193867b06953fde05281df02420784098807701ee3fda8cac2692101464e1f786bea3230ff420b518f820a0be28c6c3d10cf61ad28c3c0d5230d462e1218356a313190c3605187819200aa8c2c0f9016d460e18e82430505460605281e0a2ff02947d1517d865a0d6a8bdc4b122f3178487c51778e661f528bac17b03c145ce345817f070545c6206916f9f521ada83cc37520f21afa8b6c0dd025545ae0b4850c86970f441a586b4a2c70f8c8b151699f161b028b3c4eb0271459607e82f8a2c715b47cf46b1812a077a333c6670d6145861eb915f8c5a1ada8aec24306b1453e273852ea297))) (q (q (ReplayFast.packedGroup 6 0x2eec6608c4f005e02bc16d80ee989f3a0c5d34c198c4e18343244be19fd61ada5c1ccc105b62faa5bac4d709912d965c18cb2922f13e41a38a0c901f068c0ed4119822e0464003480b8b5a18e2077c0ef0dc51fbe16d81c706ce3c5c82e82588ebb07bc0f8822d010200aa368c5d50082416c81b46c983d6156c0f880e700a212ba2e6c1c7011903be11286f71f36097412c80ef0b3e061c36444fb8b020842248c46917c112361eb86b6817f3e4420740a38e721d7201dcfcb02a1001e003803b0152028c62b83bb03de0ea40f880bf005608ac16484fb0ff102fe36880070076123405f84a1015602a4248845b18ae1fbc5d38c6318e231a42e38b7507520ec41388c53082e3174036880b071a097a01dc0bf000e1b4425083bb07520ec401d82c9048e09141218635045609fc3788c9f0b7e10a420b8c1103de07c440788f5122e3174052838f109900ee05f80070da2315c0f781f1007608ac2f1804904e209fc12a802b085212840f781f10b9a304440745cd87760ec408d8bd305f23e146088c5305b62d9201dc0bf0da212846318c57000e1b4405f84a1174e2dd41dd83b10076313c1558f350e3e1bcc2e785cc96eb313c631804116e917365e98ceb097e12f417d82790b9930462e68c6297eb00ac21484c8976b068c10944fb89f62e9a5c5ccc50ca6332a5c3cbed05b633125b8cc8905b62f52368c3bb07522e2c16480bf0da21fee2d585b90c711b46003855b096207bc0f88427009600aa27dc2ab189d08e61dd83b103e207b408a84c505f5078e2218ede800f13ec11c8b8703c634b40308b7118ae2eec00387fb0ac2131c5da90dd198209cc3688e78976b13ec0f182391a5a2e1c62b80070ff602fc1dd81ef075207c4231881d1a26403c1644ba1a1ba32e25b8c1ef03e248448078676847313ec0f7855b03e208e45d0920316e12ea608281249743078c27d8561098e0ea41dd82330592315c05f800709f6078c3fd881d8bae3f5a11cc0bf18ae001c27d81e30ff6175c1dd81ef075207c411c846908ea343c80782c9103a3f5c69b481d8ac2423a11ccc5709f6001c0f187fb04722edc03081ef03e220745d4900f0cee2ed4576c0890dca3fc48718430903b02fc2eb8c5707760ea411982c90caa3f5c5e2423989f6156c258881d1742109c1d483bb04660b2427d81ef03e208e4015812b0ff108e61d483bb04660b2462b802f03c607ac02a8439087a29245768bf51822051c0a7808d0e3a08e25fac02f00c21b425d0cc5709f6001c0f187fb017e0eec1d485610ab615945fa82c92292175c7248ba097eb00bc62b84fb000e078c3fd81ef03e2403c5fa8d0f04e632f467e805f01121b943718ff11f3610c404785d11a7d2fd6017806120a6018427d81f103de403c0178c57000e078c3fd80890dca3fc413990690892454c65c481d98ae0aac14f84fb017e001c0f187fb0bae20747248b8b17433f5c6514b8b83de156c0f89202903b0aac0f7855b03e2480c64c47fb977a2e2c6a38d3103de156c0f887fb240632723fdc06108d200bc368d0e31e19078e27d800718ae078c6a386d10caa3572368c4fb0ab612c400381e3177a07c40f78429103a08b401584fb18ae0eec1d4900f0592327411182ab00aa30645c58bbd005a07ac21e84c5024a2fb44c5895d0ff6016c05785cf02821b420f1c81d017e0eec1d485d703c6189c13982c90c712e4623c847f1a25078e27d855b03c612c2150c1d319f1084e34c838083c707c40f78429103a08b401584fb18ae0eec1d48561076e403c2438055059213345c88bf506ae078c86381dd04260a841558e790caa328a0f1c3a9076e0d5c3e485610aca14c40bf81e31fea0d840d1821305420aac7818c0119221ba48fb874d14020c1c1c942a183d6292456b89f3028a074c605421387520edc1ab8ba917422ec40e683431415078e0f680e903c607ac082826112f2259c4c489a113520f3c19383fb0b02084c38883a105420a8c5d44bf598ae13ec40e83a9077607c40f7900f05922e445fa847f17752fd62b08487099a1f240f881ef085208b40158055201e00b41d483b708fe39e460a82ab039e2fd41ab8d010686260c4f6810503463fd25fac1cf0ac2159461d853100ba3b9c34f8d5097232e1c32a8b90972b022482e877e96ff017c887877e903b13ec2ad881d09612dd679a8fe51c9d20760f881ef201e0a0a27dc00718e22dd41dd881d075213ec1648b7f16f52e0e5d58ccb197a1fa45ec4b7f845607bc0f8842920112dd61d483bb09f60b2440e83b104e60bec6774677805e00d45da44fb903a02fc25084fb07760ec45ba82fb05fe09cc9088c850d4219da5bacb7507520ec420b4b7b8ac2133a5baccef18ae04845b4cb6906160c244c34b6993020c344ca4b65959a0c345874b639a7635b48738bf48f3b2ec467e8cf9192201842ea8f0c8edb2f246928f35195519de25e921318fe3c04634462380ca42d227dcc57103a02fc2eb8b630c72188c0f881ef0b7216dc01584fb0d462e6a27dcb7f17220eec1d884fb0cee2d9417f82df16d119de25e8b830bee09cc5ca85d10076107c5b882231c6a1c6c391879d0eda19dc21a4b69972a0ea41db827316e22dec1ac82ab068a2b1a27dcb7f172a17445c883bb07520ec42ad83b70aca2dd417d82dd19de2d940328f9d00a62da4288835b09f6) (ReplayFast.packedGroup 6 0x2260208bb6810b323466d80411779020e5c18ce280b7158403784ce80a331d402d8051010602140778561011201e426740ef8fd2022600384ab094a1e42042cc750106014404280890fd2207424880068113014476f8c7500b60144250921280a301440418c75077615841d884290eba0224003807b05f21e64266842900a21d7463a805b094203bc23c8cb881df020c62b805b085201443ae8089000e01ec63a83b107760be43cc84a10cee11e468e82a116fd022621480510eba02140f781f1011201ec015822b0505022663a842900a21d74041860707760ec417c90930ac22ebc266405b98ae014463a8083077607bc1d881f100b619dc07784290eba122c25e82f90976480446d802b00b201fc25283b107760be490088d911ba0edc04486e50dc63e6c37b81e317ba2eac5ec8c2d0d9a0df458341e38ac2156c2b28bc519962fc47798c4280b7016c077c1e318d1016e0778c5700a231d4214875d09562bb402d843118c610a43ae81f103de00ac115876d006a02243718f9b0efe1314368443180be314a02dc42900a21d74218805f00b62f62218c3b1085201443ae83bb05f2315c0f881ef15da00ac077808318ea12ac2188be519720b6c31088da886308ac63a84ab085201443ae8c57006a022437286e31fe23e6c3b68e4f08622dc47854aed81de020c63a84ab085201443ae8c5707760ec402c807f00f60be43cc920116c600d404486e50dc63fc47cd843115da165c351825d19a92d8e61a8cb91a3a33e42fc905e95db00d421885970ba2097466747998c0e424a368cca30da234723b6cc8919721b46019879881df014462b81e3000e1b4402c80211a5a1d7403f807b01dd1b46003802118ae014463a8083010a0eec1d8876d0da2181c3ae807b05f204944cb909324011b4600381e318ae020c63a87e90da11db681d800703c6315c0418c75090e1b443018ba48da3195469b41e398ae020c63a844300c2078c01786770da2001c5dd8bb103a60234371903d219a2f243028655174a2f12368cc75173e078a33bc4a1094a19da0f1cc750eda12940f1876d088631d404185d70ac2189c31c84a509560a7c16380dd15da13245b180610da22e825b1c1f103da0bdc03c811495db01845768c948f3b008483546cd815e1b323b6c0070886020c63a87e903c631d40418443000e1fa403080890dc63e6c62b84a117d22d9403080890dc640f41398bd50dca1c94221879d1ca22d8c34f8f010ed92d962218b6524023c425f4c06101121b8c7cd800700f231e43bf8c528fd30eec1d886270c0619243f484bf19d51fa62b087e90c912ef663a81eb03e2039c14f82c7191a17545dbc4311fca40da5d2c56121261fa608884c889230b1c14140518022001c02887e918ea020c0088491000d2e2e2ff90ae8f231e4423184751a591e4668784691a250146042805104ae1e423ccc799011112462eb862701c618e2028c0830022001c027849100a200b45c581cf011a1b947f88725174a33e473a8c90974b00440038051009e00b45d28c951bf2329a5d2cb951ca234843518d28972b17547194b91972225340a389609723053c0a48944971700440038491009a302c0088007009e01346008051181e00b40e9808d0f331b947f88e4e8f230044003804f0505124623c8011000e01340288c0f1972073c0088007009e014464a804d181e00b41dd83b1172212f47ff8cf917ca3fd41a18f1706c23b8a041c08518ea020c24884ab18fe1e6423d920f174a1e423ccc491010631d42558d1708ea12946a347718456013c015449198e2020c63a8b95092200d43b847918ca63472248c791172a12445c584bb1982017c5de84bb098a2fac904879897171e445ca849101062e2c6718baf894a31d25c5cbb724022ebc02d80890dc63e6c89d8b8a976f03a45d7c653175d1e46041849108521d740268b950f22301c60a8653097630723c8c083172a31d45db86e51fe21e425dec4bb19c52ede0e7808c975f15842ad85651a9a2fc25cac65d18ad12460418c7509222e545cfc0350956318a5cac65d23f62e523c8c7910ee12e5663a84a51a59124663a8cdf00c2124404486e51fe212942558ce32062336a3f4cc750ac212942634771894a12ac6894491806a12ac66d4083800e020c03c84910ee22e2c6594771800e020c03c849118ea30ec65587710fd200bc8fc47e98be6001c02c80890dc63e6c89d87e905ba415466f47e98be6415469b4771800e01646738bbd198a35740178b948923020c25f8007010601e461d84910ee234c45de8cc5005e43723b8cc3b010612443b885f120aa00bc9028bae8ee330ec66f865d1a5912462488d4708de34b2041cc3b000e016463a80831a62337c5f48bb7015e327c74186e31f361bdc88b8cbd01e60b5416f90951a6d020e0038059010611bc2f88e470be211bc5cf8771189d1e462e384308107001c02c8c7519ce2ef45f6802f193202243718f9b010630f403e8cc50bfe1e42041cc7519ce2fb45de800719321fa46ae8c3b010a05fc041860f19de0b548494cef98ea326402c802f01121b8c37b913099d7098c17c4cab995611bc64ccc9908d2351a655cd31193f120423d8d2d0942343a64cc46f08c6128468b4bd597aa439c6514c7f99ce11ec66d4bdd8bf21dfc12e82e317b930ee0038081010a0a22077cbeb1876)) (q (ReplayFast.packedGroup 6 0x1f92803c44f09953fae0d084530a653f2e5dd8faf9f1a083a72bcbbb1cae083a7d2c557096d3e7e3ad84109f3b08c467c4ee787de3b9a79ad1a7200e13ea78dc19d043d3c4655586d09e1b155425a4f0b8cea34c2781c6af05320f02780c3df04a21a141ac4ef386da0b9a773c7cb0fae3b8e5cf8ce29dbf066482b4e838c660a3c15a4e8182c239d607281fe9c9f064c8b34e49821e4242723cf91041d38d633a84e7214538ce192874e9c0f0fdc1084df98f9a1ada6f5c111223537760f7832f1f5d367e1eb8d9f1f5934960868d249b9705ac8eb4d9f9556442a6b6c15902d600aa6aecfc3082135460cd821e9a9b02ac6a3c17f03b934fe1f583ed153d34ee02691009a6f18843534d3184860d72696ca2f031e27a2694c3b5074e0d62692c10700552d3650d8b4d03062ac2339c3310ce533e6197802a8ec715bc67c451f8ae60f8428f8789082a1d8c61a8d2182b200aa364c55b0d9212d214ecfc9053a0f0268bc3eb1a2d34767e184129a2f0fa45864d1386620f02687c3c11f920a642df4d01817e404a67ec725047519be33785be99f310dc2574cef82de081a5e4c571179133ae14c862a8967135c2594ce787d23f12671c6e1081d337e2bf821099b702e4667c4d72045332e26b84b4998b0f8c07282ce99830f8428f4cbd831e15fc1074cb987be05bc0728206996705a42874cab82de328a653c32d04c20dfa651c4370a1d09ae2df8c9504d60dfa64fc34d05a1327631086aa993318cc7a14c958d261a5c2df4c91865a372a646c3e108293226121828a98ff113c2994c7987f244da63ac03d1dcd31c623084908fdf017c3f74c6d83d647aa627c3cb23e522d602f88b4978311b45e04c438baa381a61ec4771d0130ee2309120986b004c7d24bc58d0e2f12618c3f9231110c63ae8430985b171470241198ba6046260ec4ef238d305607e91d0982316048944741879e1d02607c3df22b9302e03290d48527089c14946d388461b4a24ec42309392eee2c08bba974b0fd45d24ba18b062e825bdc58316f51dc62b58770980f01047274c0180da3c425fac31722c92fc623c90d897db00fc6fc4beb80e23c6a5f4c3e31f3d147e2b890f080d701ac28f4be5880242fa5eecfc120651e260f587888ec707b43b14bd987ba080a10fc58b043d1b362f186cc8ebb10a43ae47c981021f225eac05721352f3e1fd8f8f1f162f3a5e9c40123b52f3e2c08bbb041e1a2c0bf85309793105410280b31ff92f161969082977b16043e587d71f1e3e2c3708211234e0b7c3674bbb87f61afa5dbc3d70e121f347d6914b22152ec60a38baf87ae3eb25d5c26121012e962be9088974313642664b9f8b023e3c7c5820f06d61afa10fc4070226087a5c5d14d09612e1e06c91a09707036c8e24b7f835e45625bdc56b09b2164a35ec32d07be462a1b6cf8b0d821af42a8836d0e9d2dc61f08202807702bc01b803a96cb15fc0c1820e96c703a410847b387ea1eca576c58b11bb040c7cb48d9a03e1afa40ec4031b3d198e1f786430616198a3ffc68722d51fa60cd840506f91f3e17d82ff016644f23c8c3df0f211e661ef82430f23444c8ae477189b212d23b6c0550a0a45e2378c57304091b461eb81f88d9b013c16382548cef159c24f84cc8ac3129c2b34491806a171c37585f10b8e427c01a87a90f4e3fc481e84330a7a47fa247cff10e4a3772245cf190b0e176c29a856f201910c62ed8487010243e43e382a18ade1dba11cc071026207540dc41e383de07c43b84119869208fa078c4370935020e1b3825e80b701dc0de405180a22dbc02d8083010b01bc08c408398ea016c0418093000e12942558c6d08e2318a041c05b0d9a31d40f7856103e2024c00384a501522fd462b8bd3076208b48f688db05b6314a02dc6cd18ea07bc0f88083000e1294255805b045a00ac21482790915016e36681f103d6020c00380e7053e31d4255867700b6116c0f680851e6e08e416a81e301120a82042c083000e1b3463a867700b6116c255808503e20eec0f783b105f203c45b887fd0ffe00aa078c05b08b631d43668083000e129433b84ab03e207ac073829f010a1244044848f0862345a041c09900b731d41dd856107621594078800700ea01cc037807105f214bc02d86d10de2339c66f8c310106146c4dd46f181e2001c1d88073077601bc17c86d100b601d42b0856500e214bc63a81ed170e020c37880951bd51bc661682db179d020e60884a108fa020a368c0750ac21594038852f132e266c04a85431295016e078800700ea31d43f4807500b503c63668c750ac21594252867709561b44378807500e601bc038852f01e21244608860316f512460f881eb01ce0a7c63a8677010a022424846d198ea1b342558677094a1b4424584290eba0a12245cc7503e207ac073829f0cee3044042848b193a345c044c5d501111b463668c7503e207ac0738635094a1b443b687e91dbd1db663a86cd094a19dc25581f103d6039c31a86d104f207bc1d485610762156c1db856503da02b464286a30d4214241ac852d06fe05ec0de81da8da309e41dd8561076201d411c82f90c921332366c011008a001a33bc1eb03e20b1c07344919a1e32e485b8be4891707ac0f880e7053e10c42e380890f9d10c632e8d128543343c0778cb883c715842ad856522923224077c06d1715) (ReplayFast.packedGroup 6 0x3cd2973c57117d14b9608191dca5c70074008817aa4cf040c8ef467f8cfe499a970c0dd09b6406a39bc2b70e6e30c28e7c0a5239d4af62028aeca5673fec0f048dd87ae1c243e686d10d6e02e495946c38b16100446e42e78c8616040f3832707ea0c2495e828f0fba1c4439e86c3041e0dc417352df95563f4296ec261231d4b6e7e786b69fcb0c9c95e4d2d833e09a41c14b4d9a5a2d325cacfe5172949362b88204a433098485e881c80b701f480240238046016a7dcc023243134b69268d2c822b037c0af81fe8047008c00e81148cdf3ee43378566a5b3131425f8492a5af095402981e0a5ab092404f82828223044417e5051879e4142969c1e503ce28fa964c57302be4b22968c19525011d863b08ba4a59f1a1c89f50b3851e42ca0c7c18f20f54b363e58fd0a4f301140eb4e7587c639d291ec3db07fe0c4493c4eef87ea48f2153c3cd054e0d1419c8eeea597161c5e752c981c20802963cb0307122c32962c3cb0d6d4b0e34884ed0a594b0616b8372a3f339248fc802aa097184482552bfa5461f2a95ec28f079a0e8286ac327071643527e5c40304c20fec2c08bab1f960dfa95dc7cd0d663fb41d0833f056937e631983d51bf14a567eb862725294ae614783d51fda0e8419c8e829a3b0e3c68e8740a563091495852b79ce649ce9398faca56b05140b98e2286eb0e2c1ba52b38c5a0b32958c0e305914abe3ec875aa4a70fec92952ad866a0dfa955c30f04c2100c88052a98aaa1332953c30f04c2100c7e9524787de491a952d2990d8147b6203811323d943f687e8282a5473e3c7c58f34869719ec0a4834a81e31884078523d8afa48f2950c3db0636464294fc56f250f3eb4885813b250d4a769388aab23194a661eb9298a5370e3c9008740a5331f743f28ce3a4ea338a94bc6990d51424e93a9092a52b16943245293863610047e64185830a41ea948c33307014a3e3218f46a4fb49f43ac528d85020782945c6070b7d4a263108288a373100c130831525121c5c3f18bbb234e1a2c31d91b8a5130c541fd858109f6083c074817f250b4a1440e52878cea3e52942c3b5175549ee201927aa507066c8e0527587ae49d2940c333175542ce1f886430afa42ca83dc3f50d1a41ec5d2527f84d20be2838c67f20e10bae17590bca4fb3e3c27d527b9f1e3e2c72b83b51e6949e614a87d90fba1c4479a52778c9a1ada860c1a30b0e430293ac7090f9a3eb41a3910aa4e70d248855271879e053c7d6526f8eb649b61f4840e8fb30f5c38487cd0fb13cd61fd8f34a4d7011c0b94cbd87e632f23ecc6d10fb21ada934c6050d35499e34185be8d730f5c35c86d0a4cb10ac2138508a4c7013c0268356a4c30f1c15a525f86b6014c1ac525d8b020fec107525b87f62e7a27dc3fb09f549662b784b6a4af0c5476e52558f963eca929c40f1f2242d2928c3d91fa9493e14d80cf016d42be2c390aea49b06140c08ac4a49718ec07482fca49310dc7fc425382d6094c1ae5247a01a1b02922c29b016d490e117822d05f549063da86b2a247469c1fd8581224548fe2f18638a47b1a34361523ba4061b0291cc32d0d0a1a0413550598d5e416291bc6450c8e16fa91ac4e7246715bc21b8508a45f3e2c91792318c76469a917c3f303ce3e3c7c584fb06de03a43a7828d05fd48b60d581a5005548ae2b78f9486df0fd42c08bbb06de083a689c6ad1a25372e2b983e11b9534862778566991b0f1c2084c3599820f840f585731bc21e2461a8d21191948a6115823106b1436620290d8a4431a1c2b892208c7f19d431f4e578b020fec7c78f8b1cad489e1ab85e706b54896202837ea4471f2c35b522182de3e5290fc17f0d16441290ec32d042501ce142828b00e64012779c5e31fad1cee1fc873b1de540de0b29036a4370fbc208521980ee06ca90bc28f056538ce1f88e32a42b3ea42085213864648463638e9ea41f10047cb520b8ade12ba902c58b1f413ed60748fb4a20b0cb488252038dbe1f8a35cc70d0d7148067e1840ea3f70a5418782caa3f306648a251f7879247ce0a38faca29b08cc8a650dd833e4652127c3df049e43728f5c019005205d2307c60f0c913f2e345817f1f95475e72491448ce713b434886810ce53ebe1fd85811f5e469a8e8ce9106d23ab2880c3fb2201471e196837ca317162c8b5c21b00ee3e5a8b2c3df02d6037c0ff515d8f963e2c5d24e878aba086a6ffce871bfe0b8c74c5029a0523cdc1675159889e454e2c384c6997315c465c514d82760d5a8a5c57f07f62e940c78fae869b0d341e0513d8faa1b7c5d8513b8276077282bc58b0436415c7cb51378c923b52740c3df1d0144c60b0906aa2531a2c3615101852a0be47e980e90c76440427d512184a21e4288dc401082d444e18d8f849f1b3e34618510f88023e12880cf8d234d43c63638eaca1cf15f461850e381ca0b2286ec0df0591436634c81af070143560c0837499df15c467750b58b02404a857d1150a5d420e1968f011f621ab484150a387d20e34207509ba3c228ba84ad0650cf9424e3ad86cea1230f2c35a508f860609bc17f508987920f1c5275083865a3ec420186af04d541ae0ce81daa0bf161c3e4505b8d0e05a41ae50578326392282ac68504960d72829c44f092940de124835c8c7f08cc1ac4291852218fc174503180de01dc0ec500d99c6)))) (q (q (q (ReplayFast.packedGroup 6 0x46c1d4848b03d243e4279836303960e421b1c74b0e921ee47cd934c85af3994625847f0916363208dc6050d3e187c22d80c104ae08cc9a882d706ce046a16bd30906ba4c6c1ac933921f214041db86710ade159c293869a82374d441a2845b218e0304005861f0d42046c78c81e921f22dec16b836306ca0e5428283b707620df21cad35903ba134c508436589a6162c5548b3b0306077c50843639b82072c9aa42d7964a14fc593411ba6a20d14060800b08b6187c34f86a10d32148c293811b091607a487c8505221107a6016805526b2390a08dc55b1aae164c2698b268183002c213845b26a2187c34f86050d420eac35686af1af235642df847f08ca08ac1169229173a35146588cd71e32431c1a28699189a0d9c474400b884e187c30286a10946002c25e811b01820ecc1d586ad077a1abc5fe84bb0b7e35cc115822d09420b446588cd7060635ac15882e31165030608d800b097a116c86384a326a21a7c35080c11aee312c5fd81cb03d210c466a82d717360a0403a800685af0d9c01787ef1c8633dc13e8cae83d3312c0e58d770ab61594984805500960774612850d122d030622d800b03d210c406041e98016116c25c84bd0c0a004425d84590a4619da08dc00b097a116c86384a326a21a7c3508bcd1bee2f2c6e88dc90916072c0318d7b023637bc13984311bda015463a8dcc8237128c350935108b6002c8638dd103962f2c34f8df7179a095c1b380c1005a015c7218dec818312e4863861f0d3e181487c84a1093e14147ca9017003e12ec337400b89464d4434f86a11afa030413f828109420b340058df71be637b46f88df51bde0d142e985ff055a08ec38d8f9b1802302c6e4811b08360c2c4c3400b8c3e116c060804b21f2128c250827f05020b34350869f26a235f40058f2b1e423ba4794834500720aac11e871f0de6173c709806f023602b482d89828017030413f82810096116c9a886a100163a7c0df8e851d8600e415585ff03961cac71f8e0300e2046c056400b818209fc350800b00723a12005c61f08b6030402590f905021a8434f935103d23b5c2798e9f068a3944390874d0f761bfc38f86f30e363e6c761806d001507a613f86a11d0903060608f0e8017002c12e85970b3a19f2005c39106ca0d8c16b800a81831a842368ec280170e541e58307018203140f4800b0e9e05443838fac9e1f1a846cd472b9816173c379872a9afb128c13c827304ee3c3c9ae84a11afa074c6cd4d7d9afa00cc728871f0e461bcc1c2903900c2021a81cc0331e6237cc1559039010d35f66d68d7b1b8608f415580390e3e390c37983610b9e35f46e7864f1b894d766e3846d1ecd4d6e9ad846d08fe3d8a9adcdc108ca36f29acc1d303a2360a787cd9d08da3c3a9a7d34f1ec611c47ac5357a6ae36dc2388dc0a6af11fc23c8f5ca6ab00cc721535388be11b46db534f888611949a7466f8ade44247ca855d0ac613a4337862b076a0ebc1be869aa6a31a8475650678bfe419a9a7cf5d08be3d8a7a5cf4b1ebe3c147308f2303960d9c1a28390a69b19f42ce8e30a0cb419411f4241808209029a5c7cd09194d266ae8f7ca3670fbc2be91b32435407e2bd8591203e2eea926c3dd249923662bc88d8a68f15bc2844db19b62074c23c8f4a9b6336dc6d8845f039636f48638d8ca68b3c3c22f8f0497bb0f14186863317b915a62b48f94a1b72ebc86d820ea6871d0486d8b64830b0c9c0c2527da4fa104a9a0c30d19194cfe2bc83cb0b221e4c3ca8f8b0f9a464c35a868b0cea1a9a89fc32d227d4cf61e5830d0c6645bc646533b83da0a823aac28f0eaa30c2922c3cf1f5946f62b891bc99571a1c6554bc180662f02727c1571c9d2f161f08bc4823300f408c410b821649121ddc3bb00a218b41d482cea48700cc73c47cfa4861f3a1b6c3f506d946fe1e591bea3ab16048ea5121a2422d3c2a38a1ca243152c2a28a1e9c170f2470545d98bb244825dec3eb17794ce680a90c7238d4cde7378356a66b0f5435a533387a607e2998c1a321f54cbe3849314a407480c7be523ba47607e2996c3a307014cae995892f0a7224aa995c53f0a8a24ea705d20103f105560aa8e0aa6530fb45b24f4f80fa3d3a7c4cbb70da20ed47c4504387da410a993c2df09f54c96582914b16254c8e2af84cca643161c297407f80fe1162387c70f0b214c7e30a85be95bf2b7c8a58ae8a61f395c3e5530da61a254c2a089baa5d34c3c974531d8af2107246cc8d90b214c6e1d683a306b14c4e1159312a6331464222530d8a964c3298bc1d31c8533be1f08cee9c9b13ac72652e9a5d2254a98ac3c903f14c4e11782caa623431c353521b8796486a987c54b0a8a2552986c53f12ad4c2e31680509c1713bc7055309849201541ae5307a60e287c2a08b54a60f151c29c8a20a60b0fbc90a5303928e4c062a3897aa5ff0f847ce835b06b208ac6b652fd8ae612ba97dc3cb240d44661159118a5ef08ac97b52f981ae00aa726c32f1c99382e1978e0a9a1f0f7c68752f7845a0a0a387c70f041d4bd60348082a5e705940aa8e48a5e305540b28deaa5df0674297407780ee01e48e34cf99f9233e41e04e8f85be0b6c7474fa99f52104a90ac3cb242a4242976c0db0de14bae2bd83ed1b4716443878210839f368c0e78e36a5d3151c4dc4f359f163e3c14a83130806) (ReplayFast.packedGroup 6 0x3e6c6828cc70d5e0efc2af8559045613146af85f905ba096c11c83692096358a11ccd5f19d2178c3278d5a82f301a43c583670efe34cc12c84bf1abd008e293903d1f3609ec13883b30772156c22087a91fe2008c1be81790be6445c11c80691c621dfc5f18d091852131467f42398d5a157c2b18c3317a208e462482c3187214bc036869b0efe182c62242c38d5e0efc2af8559045610a4308904b0a46178c2f38c3718820b0c623423986d243bc12d8c3905ba1314622417984e23152011c27104f6149c2ad84410f523fc401185eb0be605e4280402384e209ec293855b1f361ab40118239222e447c1b084b90aca165e30885938a561a6a2b2d03d1f361dfc88f83610d5a159434d860b20d234e22b2c515089631aa25cc5271f361dfc25c8be31a1213140fe8cfe8973149c7cd877f207a023c5fc8d71098a41a46a04239804609c4293903d0472112465f423984e209ec293855b08821ea47f881790c1a15920bcc2710852012435786ad0ab2158c11585230b7e32ec2f3824b19a22fb460281d5026205e2011c27f04e209ec293855b08821ea47f88f9b0d5e1ab41df855f0ab208ac0008023047210a4308852b218e412c291869b0bce0d8425c8cbb209a334225cd11704b60b7425c8be7209a2fda25cd2d918f508e61388238804709c4011823998d601b462a402384e209ec293855b004612e411c45658ca6333225cc4bd097212f42b285698cba340a2b2c3690cba355211cc02304e209ec293855b1f36315488b8bf906d22f8a011c3b9076609c41bf827b0a4e156c7cd83bd00460be411c8565222e0b745f9860d0a463f745f3456597b60b7c666860d0a463f7465d4239960e02a44c9402384e2149c7cd802304b63152011c27118aa09c413d85270ab60b741dc83b306fe158c0118489214e131411c8d1f0cd6307a011c27f04e20b541dc83b306fe10a402486af0d5a08ac35385e70b7e10a422a87c5014a415c011455b9f3632d466c85f30ab633d41b4808f21ae096c0328ce117be13143218cf08ab733642ad87a91fe240f435783bf0abe1564115906919c210a4308904b0a46178c2f38cdd19da0b0c679455b8456156a293c27b04e209fc11587a70a4e33a465a8cd90ab7156c67a85f31c9633cc3578ef519ba43243c78ced0c161284678865119c9156e2f9861b2192171c6768cdd0a46128467290ef0ca233843068cf08a4f1e9c13d827104fe110463945238d5e1ab411584270bd216fa161c5cb058512fe16d84c517dd110635786ad0456110421484bf0bd216fc30686590ca61974282cd670942353a25fc4290d5e1ab411584bf0b7e17ac30687650983194c68f44bf8bc6179c24585f30cb23322245c6591c9635a2220c3bd0766122c22084c105aa0be4282865d097e330a282c0ef1dea3442260c4c119fe32dc32e8d03097e42dc5f145018be217cc65f44c18d5e13043058648898313042808ef51a4d14061b48ef70b8e433c68844c1997e0ea465d44418d5e1ab411584270bd216fc30584410cb2332425084b98cba330a220c4410cb2197425c90ef1a6a128469744b99da212846aa44419a1a38142e1865d0881122e245849f8ca634e2245c6530cb2359c1d48d1f094219746a744419a0e128468144319a6634642318b8c8753171c230909e87330f740ff439589ea174433e43658a3217ec34742e987d60c2c208839905d10d8e321902085af0fb42bd841c83d30f543198be0823715ec6d140c18eb601ee38487cd02fa442a005c5850802086a002c6a1000a002c13c8e908017002c22d86a11b621a8434f9351001600149a9935700f611e46cd407b9ebe3c8c6db8f5904e612f47828e1500663c5c38e8e50800b1a840058eb90d42116c22f8005218e3b0a002c6a108f2001403d827f1b350016350869f26a2002c002845f08f2095c7b38f731cda371c25e836703960a0478c8e191e9212ec34c82db05fa27f4052899280f71a849a8800b08be13d403d93451cc60d1408d407b8d421a7c9a8800b000a13d42e8847900f601041a28e5102361c6c3908e651b1a3e6c3dd84bd050219f46fd8e5d0b3a302a03dc6a10d3e4d44005800504ae32c47298caf1cf236741b384bd05023c647088eeb09761a6416d82fd05422c22002c45b09a24d5c9a7827f04f23c64863851500f611c47af8f051e9639843a4836700d2072c38080051c8501ee2388f2280174d4434f86a10016030403d836308b6119423f839503d20ea486382d703960d921d4c27f04e636821cad35b04f23c921b2c36504f23354245436588fe116c6d08d9d0f9210c41a2930900aa0e546c181dd0ad241da1b1c45b1ee63c9c13c827326b637049218e79218e074c72882d70e460174770407b80161a8403d8ec88237072c1b1407b8d4201ec2328ec280f70304005869f0d4207a408d807b1aae32bc23f827f173501ee350869f001603040f4811b08b6431c16b93510c0a072c1b2847f1cf239fc13e84f31e720d8c1a38e390a020ea422c807b0882130470b8f710fde17e4001862286cb030424586a10d3e002c0f4811b08b6431c16b93511b82367473f827d09e636b41b183471b0614041b243a98a4e14121b2c48b0882130432a8dc486c70d9c1c8874906c63e6c2cd41e99ee635dc23f848b1b8d046e9a886a10016030422d90c705ae0d9c30f83450ba6)) (q (ReplayFast.packedGroup 6 0x70629180230c320a240e08b850c1a08962938b928383008c30c82890092148c22081c1197e34d402f85c30c9634e430582251a81070629185e9084e1abc1df855f0ab208ac825860d03820b0e6b8864b1da10706291860d0382359c66685c300be089624187be838310b432586510ab6352c83684a30e5e2f0c1c2802f010f120c45a40498046012467d8523038233fc303860d0512021c68241c1809233ec29181c10c3a34120e0c04919f6148c0118b7d196e017c30c846f051217ac2208d07210e4322024ccb7009233fc0e08d0500462df402f8c3a8383008c5be804919fe118c65b827d19b2089430181c0844b336465b806b0383376c684406b8d5e192416a80ee80931abc356822b0852012468285dd2515012665b822b005a008c5be805f009234342148619051201ac30680879a12192c2208d0680d7171c2fe802316fa107c02f82250d5e1ab411585bf0bc6179c6838d0b1dda19a43d487a70f3e3e6c312825d1a120b54324404988521abc35683bf0abe1564863852b0c22412c22d869b0b82187c1b0825f1a0900b6011804904fa00b45be8cb71a0a30cc02f85f300d6343404381c119f61d943d58385039213020e0c5230c16342413e8d050ca204b6681864b0942341a043c47b08de33ec67f86110a4501ae011802d16fa32dc02f8c33009209f468290b90e5e3e6c1c287a700d6120c6168d0b2392303401881c080d7012413e802d1a0a0b0403586571a0d01ae024827d005a341465b8c3321721ca47f8802316fa0b0415f8d07176601ac096846f010e33fa096c68b093e021e161864b1a1101ae01785c323f900b6024827d005a04b40358cc7187e017c83681c70e5e0e142b28d19006a021a2b2c27d198e41b43978385038e15945ea83370e4d159613e8cc700be0afc5df802f010d01ae024856500d5164e3258cc88acb192c2208c768ab7330c65d84a1199101ae0168049025a17bc220855b199230bc66685c30cae01740e385930c361e9c3d5903d070a01ac26085648b2711ec2378565858632fa2adc4410bde017c0478f9b0f4e156c6228c412192195c23d846f058630e2220c6af0881156e02f855b011d0b0e3068523058504b613e8023171a2ddc5b5812d0a4e2e4c3068b8508d61e32293c6af0c962e3c220c2c1247d04b685c8f9b0f4e008c35786ad0456148c5c0812d075211cc5c28b89085216fc2f18b8f0c9612ec5c9402d809209f4011802d08822e345bb8b6b173217cc09986111f36148c3d3902b1701110621486af077e157c2ac822b0882331c6178cd300ba071c308904b0a46179c65d8cd10a4e1302220c4410c22358c62481330ab7071c397838509060232260c47b1db5110602f84290d5e1ab411585230b7e17042f384410ab617cc02f80830c3630dc62384c10f51156e2208c3f1a3235840e380351df9149e37284c19fe22fc2220c48308f23462016c04904fa0ee41d9837d004600b429182711b0a149c2208b8d16ee378c5c044418a4e130422045278d5a30fc6248c39186e140434d8515089643141d444c186ce071c260878b026634ca260c6ad0e5a1cbc38183852176022c28a80350d36349a220ccc7185e32fc65d81c70b8e3be2016c023009209f42f5802d198e2ddc6178cbf08de1104371903d185111060e3846f011910c632884a3198500b6011804904fa00b43058d63173231246a0846f0266071c784872e805b17ac0118d85009209f41dc83b306fa185c016836716d630fc61c846f210e1302016c55f0ac614bc2f5911f1f361e9c396874d0b4a09f401186af0a4e130422082d5061e18e40168431171a2e4c3258b8e805b17ac011802d171a43245c7402d8b4a17ac0e387c1005a0e42293c5eb004634cc2938e4b1a8a1a7469e452789062e12220c5eb223e3e6c3d3872f070a1cb43a6870304fa0c140118441098110c601181c708de0e44218833717a900b619b802d04a913065b58c3f08de392c626869d188d110622086431726357c0e3846f217646cc1c944418a362c2a024c0230512187411583b907660df401182890bba012435786ad0a4611042df449f996e30cc67f878d1a19110621482710c42157c2b184290a6e0ee41d9837d121224bc3468d0d19a60d9c624427182f22e042368d1082f3117c23c8b8480931abc356855f0c0a1a6c8fa85be80471abc1df855f0ab208ac138827b004605e40248441093e10a4308904b0a46178c23b8cdd0cb2346a24fc3b907660df4356855f0ac614bc34d860b08d6127c6704441809205e4011827104fe1104280845b047211ac73f8cff197e30e46a0851d2156451c60944bf88ee11f468a44b988fa31ba220c17904f61104637865d18b111060bc827b097631643298c7a858712ec68a40498092008c22d82c3218e10a40bc827b04fe1abc356822b0d4e179c2df860d08ee130466e4049877a09ec16185230c1a008c22d80490bd214d4863817904fe0eac23e84b90942128c1678440897333943298d4e8883406412a42c3804609640bc425b8d2a14b212cc46b18d508e623584771a2107f625084a3059d05e613f8c72804709fc01181fd02f234ca0fec02304fe149c13881fd198d05e6011827f0a4e3e6c6828271198e09ec6748179187e1ab411c8bef05b601946058259011e17ac1b085931ac508e613f827104f6008c67484290a4e) (ReplayFast.packedGroup 6 0x93422f824d044b10a403684771d7901b6214806d06ca3b0c35180051d7e3b04751866908f2365413f8e77068a08921b2c45f00db10a42138eb91d5e1a8c0028eb51d6e3a8433485fb08da364c13c8e8b00da0da488f872d0f020d92221c443175d10c6113822907410b7618586ce84fb1b7432f424d891609f4224824d05ba2502126c43104991126213842b1ff210d4270427d889209f412684270f2a1c243e686d1091a02e431684b28917093426b848a89c315bc93244c18852109c31080ab092d124609d8bae891711242138eb088631384218444988920932240c3ef081d11262688427085211063108492886315ac2184433888224ec2a3843310ad110629c854110a610ce0538818849b0934409427d8af21642126c441126a10cc495824d0f2a15e42c884d104f9110e555848c886713cc2208935085210ac1268547265610cc388884d09a2163c2c384c926424b94074817f041a229a220c56b09b210c221ac6750276367a219c4f3049a151c9958795109a16442ba857b23ea06744534431884e478c25883a98c5a0e5605c83559e22123216ec4f509ee367a13ec427085615bc284920b096219d431680b90d7109363e68709084e442c5d78675027613e4287892a807f00fc2ea8b95086908962e9804120ca0e520e0c3d51f6505e602b8e7f01ce33045ea408b808210ca035cc29186501961eb8fc5091901763258d38809341347ed902a805b1abc176860e8047008c01682730092019430a852300ba11dc23c8b8c80bb2e042418d1880930194115802d04e2178c024826f04e601746748ced19ca192c25d8cf080bb08ac01682710bc60124139806b00ba05e2035cd490cb2352a02ec6590ca612ec6b3404980d600b41378273045601242f3827104fa34ca024c08b005a09cc011822b0092019430a82710a4617040e086571a3230fc01a805d0ecd0706268849b262101960358c6a809301ac016822b009217a41388c6a809308940e0808b005a09bc16e85e3049a092c6838d1b19da35a424587a90f563fc41c2804917da173404684f31836019462042dd844a01ac016826f045609c413ec65d19c109c635786ad08524c7a112c06b005a09cc35786ad045634cc6ad84290c2a178c2df41c1805a09cc13781c100d600b413786af077e157c2ac822b044a19742f78ce119ea33b421485e320950896035802d04de09cc3568ce91a66356c32a84290bc6350c6af41c18cb6195c674408b80d600b4137827300461abc356822b171a2de45c284290c2a16fc2f18659171d01ae011808b005a09cc5c6826f16f2070411287a7207a17c40358b811fba4472112c3a900d62e020e0c02d04e6008c045846b1719022e0458179805a09cc639408b805a09bc35786ad0be211bc0bc84270bd2418404590c9038208943298504844b33b42508ce4838319743288cf082f311bc0bc849119f505e60e9846f0be20184224877b0dda0232047c6ad0c260dec34d408788fa2e22035c65d0cb22e242508b8e8093171c23d90de805b01240168c7280cb06fc84240498c3a08ac2ee803104fa019402480230d5e1ab429185bf00d6344401a8271010e1a846a24087997e017c6a0920920d901ae2af83b30772158c0438463011e0dfc035862112121a34296892e80d7334c67a83bd0766188403582fb1ae20b7446f408f810e118c2ac85630d421a7c3108509125613d46bc4087810e349c3508d2a810f32ec836872f0ef24392032c02d0092008c1158b8d0bba18742918b81006201945cc86a1173901965c28b7706d205e486740318d5e1ab4214928a805b012401680230c320a24018808716ee2e047178b85011e01945b38527098a2e4a047c0231c5e2e142f986ad1dea1e9c7cd808f223e2e641b08596810f00c401186190512021c0308c3b08de17c4112808b88de018484340878062008c30c8289009200b411580871976344402f808b20da3e6c3d383550902345425d8d1f0c9607021aac5f3044b43240e0c4411a35022e68886ad1a4e022c2958611218e170434d845b06c2097a043c0230c320a242e3847b010e3fc43d4861b1dee17b42808441199a332425d86571985021e02481c108f6171c04383850f563bdc1124087806a01240e08087044b2fc466841c188f6171c01a81c10bde073673d861a8383179c23d85c70d5e1ab41df855f0ab208ac0e684290b7e412c2f5861b0f521eac7f8838521be070427983550d11073623d85c7006a32fc77b87ab070a021a0e0ccd31846017c0e684c081171abc1df855f0ab2349c6888429209500c602480230c320a240e08225006210c404585c30b8a11046b4408b805e074c37540318062141c04544318862170c2e28bc7095635a2218c0490046186414481c1044a00c4218846f211510c62918443005e2eb415f91c919a21e843d3903d21ca334c30584311999110e0e9859b0dd60b042e291c919a100c62218c05006211042cd444383a611bc0308523088643442378031182e43bc611860b0ca2307a221c1d30aca128c2ad408b88de018422185230bd617a430c80230d5a39fc3448499066e090c1aa84a30942138c2ad859b03a6022c3e086e905aa1d3489283228b3733240e985c30dd5159623790ec8ab700bc0188ba2893f192c6b442258382008c30c828900922ddc011852308d643bc5cc860b0449))) (q (q (ReplayFast.packedGroup 6 0x171462a92f5184d04b625c84d1097611dc1408d09025a33ea140c281199a32ec250859285030a046228c370942192c62042818be6072c1b38e310e5a1d341c8874b068a128424f8d6e84ef11f46a54259806209646358c5f18aa1e94613403198e61d24140803080c31cac62f405f9a7a0d1467f403198e6321c3a4803104ee017c3518b9680bf2ddc0118b7316fa1abc35683ab07660ee433a834506b2017c3508b9880bf0064345836906fe23a4387403198e61d24643827700460184018875500be32a2018c0231916324c1de83b3077211fc23c846d1cf2325c64d84bd0976176c350803117ae0c0c652837f195a0b8c1b488d480bf008c645805f1926157c2ac85631dfe325c2ed8607229243bc3508cac8c0f008c6458c9307660ee4350803106fe32b41b4890480c331cc3a48c8704ee00cc30387550d421c740308d0d0dc6334a030c03300c21a8438e802307720eac1ac8c5f03a61b941a287268e3b342c6688d75116a417483646e599a20d1478a88f11976176c018406198be00cc0308d3d197e1b8e728871d11690186019806117821b943718725207a394486686a11ae91d5663986a3190d181e303846d18d5181e6398749190e09dc350861f0d5a181c357879d0f8e14543518c5f18aa31f43cb8c808e9733ec1a28d228e93321c1d983ab082e157c2ac91ab0d8d1cbe1c692528e570d1463e472380461c8c6498ca9068e300a391c7d1068a0d24606471fa53a2aea387c61d22051bfe0118cad0686308a08fc071015a047c19085950d8d1ae6326848c8cef194c32c8d6708ee128468f46258046314230bd0470819171601185c90b8a32a2043c483010d181623e8cc2826b04d47dd83a3082917e61c786228bc712d43b684b08a4f006416782cb01664022270c01908060a541968fb11bba07c41dd9263005601dc93f44c1876a0e9c1ab44418032032c97c44298032034c8694427818e05ca126d3070499078e00c85e31a85001e00c81e3000d09365ab8b590a7a288a00cc4c1003101b614a852680430cb472b40198d72093403680190042109c44040218042189400c8677084f188421484270926134499f40218cea006484887cb0faa3e2c3ab8579003201b421484270b22134427084410c2d00661268021109221ec2a085471242247491086250af223b433a83d10d6a1f2c3ea8f8f0eae164400c842909a2131c2c3858b0bf117f614a831305fd16c61e285b08bf3008442488a30de624822d8c38f081d149e2038fbc89171624245450587921202010c5270a0a0c7c22485f900321c3c2bc80210e0216c437f85fd0c0a3e3427d470f8d861416293870b0a0916c6385852686c715e4618422587f20d8a010c52707b63f5429385b100420892380c3ff06223f4a37fc0e9003218147478dfe8dd30364164467780da19da293c6e90a4d1bce1fd8b648b6f0fe43aa45a9820a0bf2293c5b70b52109c2938019085241f2375c3dd23211ba6224806d0bf2134426b88c50af207a2291c3bd0a451b761f791688d7311242fc46779256151c426441987b21062338c2550515122e080848a8cdf4b6c8d3465f87da4d02293c639095d148e01182ca83eb04ec05c81f488670f4c15781f88857008c1de83ab06220b2a014c3dd1fa9006631d85b70b62192400c80290b6e16a421385268053087403688a7234e1f743e6870b0382231200cc5b70b621924036863b0a46087421484270856135c24a8505020a029c5ba912b0aea161c00c8ff9005200840da84490bf210cc3c98f8b1c36469c417401980520064213842b23d61cc40b946258ae24992311d3291f22481a30bc84d0a8224ba308c3c905ad182e1e582d68c0b093443545fd849a218a2fdc687196517e6412824d111e109c2b980db2395179e06d8cee8ba3136c09545cf8642443a2e6c3d922f9172e2b991b083af02940eb45c788c6365a2e1c3d11f8246322ddc58925dd166e05381e08b2f3f0c7d645658796428a260c5a90b76109c21585650b2e0cdc260859b049a21ec8de891d0d1219ec76b459b88921b1c260c4c10b2e0cdc224806d0b5210a42dd89350b362f6449586890cf63aac995933117a6242445387b3173e1f2c8c6459b80da148a2cbc06d0982148c03684c11bc223d227bceb909ee38b2293c4d70a4e4bf22b2c4c1089201b4213842b126a09342b28881237a4caa219d32b0852109c2c884d1092a10cc995456580da10a49988565098224222b2c565089201b426089348acb01b42cb85650712130447a45658af20f2c2b245978af20f2c205824d0892165c84886750b3649b43ac8f8b23261a2c2cec6c70d49166e1e5824d0b2e1adc316857907d201b421384c11102058483588a7173e1e4c2c884d125f9165e3e587d70dc212042cb83e91f1610a42158579173e464c345852d214a15547d388628b2f3e2c7c78429266221d40b08579232641ac345889d0a66163e0bf8f7a8acb49b43ac8f8b09c3464c34584e08ab715e48c9452b86223f8a293c70b0c71148e12688808a0f10047724505849a1fd222fc3ff209d0896950900480db117c2358225084e01b4759445f884e08942148eae844b117c11245018aaa105227ac31d0f311386214842b1bc912ce2bd83f30e1d122e2038f96889315ac26c902e86cb160c2b3424d884e0d942148eaf049a01b42358eb286cb) (ReplayFast.packedGroup 6 0x1364899444b8da2123405c862d0ee111161fd8f8f1f1613ec36080e90c762e82213c195033e110200cc0191e250ee600c92fe87270064687439180323e721c2c01925e50db600c92f085c7006495942c3803233e214ec0191ad90a0600c867e84ef00649164275803247e2138c0191dbd09ae00c91d684cf006491c425f803248da12ec0191869096600c9056847f006428f423d803237aa11dc0191c9108e600c8d24839b006414e408f8032420a045c0191791021e00c87ce810700646a14073803209aa035c0191929018600c91e880bf00647fd405d80323ff2024c019230d00e600c8ff6806b00648374031803216fa015c019005500b603a848908b20a8429a4001806a00e411680310c32000413885e50d4e00d401c822d000209c42f2802307720eac1ac85e10f9201cc2af8563218e00b434c8ff5043e47ec5518ad7179e01061ea9254805b08b413885e500c21892000c019006a01cc01c822d0062186401186af0d5a157c2ac8563000245242f8802d00820cdc02486130b7e1e3c2e08723213e01543d3903d185247fc2258c2b16e60164033826d06f604c40ea8bd71a4a400a024c5630046157c2ac9149005a324c35686a70bca39bc3448c0309e60744365854c808300e400085630046157c2ac9149005a00c401a80730c320eac1dc80410d1614b459993370d4d010600c80390002158c011855f0ab24524016803100e608b435786ad195a184c2df85c1088900b601185150a32146c656808f1855000600c8031007200d4039822d00461abc35683ab0abe0ee42b185c90002179473785bf06ae17ac309861b0a5a1ea4392802d166608fc133803d16461a34611402d803200c42e4803900e61ab4357822d006a00042f285bf1cde184c016931919fe0d0c609402d8dfe3432000c019006200e401a822d0c321abc35680010bc216fc30986a6800300c42e4803900e618640168d071a6a35a42f8909f068a1ea43d38725207a1a9c11f8c29000231042258515011d00b601183b907560d6401885c9007200d4039802d00be1c8c2f8909f00aa1ea43d387ab0e4a40f41c2823d1852317c00c822d068a2f045e38c47172e01f409881d50056109c056402d80460ee41d583590062172401c80730c6608ec56b87250a461ea4016909f00b900d603980390062321c01a862518ca012467f85f10b9231c484f866b16fa1ea43d38c0d008240f403540498b923c54024808b18e234f40438082811717245c2909f0f52021e7f88c068093012463540838f52381434e8d4080931b6478a85c90d5a17c4621909f066e1ea43d38ff1207a022c61484f30092308434482750bbe0962024cc27008304c40ea8047091d00d603980390062008c0208c97006a323c329865d194a12ec73c4035804608b4138827516e600d4011802d194a17b432580491942177c6544041807208b413880730062020c043802d18ca010478a85c10472177c6b785ed039908e663d864b18ed021e67d8041005a34242f6864b0092341c2ef8d0a810700e401886af0106336404386530c1e3422043ccd9077a0ecc7ff8568810700c430c8023051600c401c822d04e217043e4861500e6321c04180870082097411f87250f5240ac2f6825f0d0a08e212fccf31ade197425d8d5284bb00c40398039045a09c404180870f921854643833718fa08e636c85df00321abc2af85630d3a19fc298823904b2011c84242599836196460442398ac6157c29881d517fd021e6918cdd0cb20972041cf1518c901ce01c803100e612fc11c84bb090611dc5c082750cee3372039cc87006200e4235847d00e634bc2508d3500ba00b432c8ce080e711f4241822d0c3209c42f0808304b201cc04382750cb23392039c0810f92185401183b907560ef41d984bb00e62e4a12ccd67097609da041c22d04e2178404087c90c2a120c01183b9075618641de83b30c962e3c13b8073809609d47ff808304b201ca12ec5e50bbe346a12ccbb5015900e60188619004600e414341338af21f2c3ea8f8b0eae1b043288590825b3f3c5dd411f871249b201cc0310c32008c01c82848107105c26f86c6807300c4643855f0ab200e431285c90106047c34e812d19a632dc60285ef205a07443928dfd0f52102c30d86c709b21812096cc5f0ab2157c041811f0c4a2ffc2f985c9205a07441a1866b0e421c943a687a907223bdc1b4847d08d61a746a08d551a4e128425d82c2810731543128c5f184e17240e5836700d204cc61e80830e521cb423e87250e9a40b41c9840b0d8e319473784d9182d00e60188c870046157c2ac85630b8a00e46498c8b025a1c8c08f8c2b06ce01a461e8083192e11f42358e79229212ec2508ca50c963282096c0231926322c0968c2b03960d9c856412d804632a41dc83ab06b218642af85590ac6047c2868c0309f22cc423586a7218e452201cc0310c32321c2af8559025a047c39182590d4e431c01c8cd109f2301212cc5590ac60ee42af811f0a1a1c8c01183ab06b21864598931104b1047e02381d5023d00e601885f3190e04b42e282591dee1ea43d387251f3608fc11d803907aa18cc000825d04be0adc147864306da1cd212cc02307720eac1ac83bd0abe15642b1823908fa11ac0258d2f1a7a047c25081d51a6a143460984a309f22ee41689098825b00c412c8c5f025a)) (q (ReplayFast.packedGroup 6 0x313a0eac1190fe2209c0ea886d071e0d2c20988830eb61f34962862d25c21c3a0eac1190fe208bc11581d508261d6c3e692c50c5a1c3c06e83df05a10756413822d04620e340ba887107460dfc34586992366221a08cc1190fe2075400282ac83ab029488c41b987120f2c67386b4823306e433a811906920c1498241198232075443842ad8c4221f20eac22d23a23b620dcc6a50816052622486c682330464224888a823308b433f888704621fa442f857f079604640bf81490a7e21f208cc22d04620df484083a310ce04645de862d258905261f6820f1f1e1d6420886210cd50466116823121020e0c433868b23660c14183931310c900fe182803d804a00f437f90eb0c96052401f811882931a8474f4119804a00f437f864b25ee08b408c81d507060be44024119804a00f437f864b0456046201fc6a31d3d00f634e82af002e009c115836902e600f47428e9f1c5a18940a482ab055a13cc6ec8ed309563ae401f8eac807b0abc1b490eb007a06e21a4c6a321d504667388e9b1d3a388c2e9866909f20d2484a8118837300941b38027002e05cc00f822b0d463a4c17380e70366389470d8e731d560d2441e403d804a009c00b81730b7216cc116822b06c243ac35186a10e360e0c17386490372388c74c85151d2639c474d8e9d007a17d42b14369855e00942dc85ab045a05d487583a30c720e6c7498e9f1d2e1a8480a863306d10e6e0ba83a3004a08b4117918f05cd0abe15783e125da1a72157c69d089208ac157885b119a23fc1c78e931ce60ab42dc90eb0df23a9a157c66d0ee220cc15792c50fae1b849a083ed07d60e6c41542af8456036c15787788ee30e3c2dc85ab0c721dc487547799ba60ab46ea4771845618847538e931ce60ab42a588c28cdb22e43fd8633061a3a5a1cdc0e7106d0d2e336839b06951db6193834a8ecf3b3474f865d1d911d962bd90128eab0f2490091f68e9713ec92591a68e93112c3ad40e7845a08bc20380e68e5315e43604723851e190c39d414982921ca4427414982921c8c47b464b900e0c343fc43678c960d9a1b4c8bf10660e3445d436791d2240c1c7884085cf0b9c459830d11ad0b9e184830b117d0096118822b004a0e8c17383590fb643aa17cc2f906ce0da472c436786e20d9c78e42f99e5a0d9c72d42e785f20b9c3a4844921d61604310874b061222e41e8874da1c230c23a5c02507fe22cc47288db0ccf0f5431984d317c10be63a4802507fe16e42d984490c9243ac30c86210cce22cc47282f911b5199e87586431e8e1a8c7a242f989a618cc33342e785ce00941ff83fd0802225444c8579112622442dc85b30b5618e432482f90c8618cc6b24749804a0ffc20085b90b6616ac83a86390e9222443a688928e93009417383ff07ce08ac2bd874b117222cc1e88c310fba1f3435b87f923361d24387474b8b7216ac31c85b3004a41d417383ff0e96234c3a6c63323991d2e1ea857b03ce00941ff83fd0cf61d2c470890b064e16da3a5c5b90b5618e42d9802520ea0ffc1fe874b0c66473446a474b8af6079c01283ff07660ec417c81c10f963e2c5d282a111c50b9e224802507fe0ff420088cd115e244447282e711fd0be619383d10b6d009601283ab082d0096012841707860f641ee82f9117243ac20d8865045a08c411586c50d4223341bf88bb07ea1d262bc871d0fba1e541a2c6c10c9a164217cc6330049039e08082f8804b01447e492f707ba0f642dc822d002e08bc115802521d6106c3a486a30df2039c08b8e971d4e39f47468ecf05f238041a282db11a51d262dc86f90456375c753841b1cfa186c35188b9068a3b3a396c22f04620f6c989930b07811cae1c4832720f51ca641e814f104d1c9e3628ff286bf15b41af4723828a220a0dcc22d003e009c11881b5244a06e2390c56b09691a267428ead06870d0c344471d8e121f3493a92b68e3708b411890e88e1f18cc43246ff814a4bda372c0a503bd1b8e2b5835e8db32374937444b8e121f3422546cb8f9a1c241e8927524e63bea34ec22d002e007c11590fd21d50e1e1168231080a06bc34c83868d1f0fbc336c66d23191a261a28d9e8293051c0a4886c8cff068c28946778a5a14bc345817f20f119b63eb86e10b6119ae18290ea8c97192c1c583891089192e41e838d11d505d600b8027046208ac1ac83570d0e05d2312c8b910660514432461b855e39f41558e96855f0ac41578e7086eb0c9c1ba4613813e0914141460f8d324862303c587089e2dd205fc0bf041d181620390be8be7136c25a45f18c7640822f7c103228917b631d84ca8bd742bc265817f0c763eba2f2c3072089002e1ee856d1b12002c20a45e18b16022e7cb916b0115002e005852117c917261e5916f08211716227932083c70a5417c8fc703c60b222cbc3c90b2e14122dfc7090f9a4a1a2d7c105239d16b67c78f7a8b270fbc2b4c3c525350b1638487cd175e3edc35a42bb85760b141e045639ca219a438d87bd0d1d0d9e1b583671e3d0da672d83691ca9025e05080970055157e88a90a68a4302cc02680188a3f3e5c28cc3a3040901ce2d6832d0b5e169403944ff8cda13fc344450d87de15f43c2852089771f743f187090e2e12ea25fc7cb0faa3e3c36f84bb842200ee5d7803b0da111162c0844489731c1c3e5844a893f10e407084b0891f) (q (ReplayFast.packedGroup 6 0x7c013803d113e22fc3198f4305ce192c1be86ff080621140d98903030239a2012c6250e16009200bc625002e02140124017870e046401f83c90c4a08ac00b84110eb62374312803c802f189400b829f0079046643b81190c4a16e42d5822b038621dc312829f002e0d2c33641c3917e18e4319861b06a9046631286ff100e189437f8119007900fe01f8625004a0fbc3128230807f189401f81c304630fec1fc889f23da235a0e1c62507ce3f3201fc3e70c4a0a7c00b8c590c4a00fc205829f0b6616ac2de82310456005c46e8e7118ae1d6c1c984130686070a3cec3e125d91e2e8098f911eed18963c5862509b60c7418b85ab0b7218e47698ec90b66193489b479781b615cc2c581030a3d1e2e3c581488f1f136c893478d9f1646a23c5c3210c491e160978037015d1de67c58f8f0b021de41074625860a08ac3c28807079618943c5880307de172420886330eb61fe438e870b0fe11e2e118822b06b219d498246258f0a18943fc86330b5616e431c84490d8e3b4a312c785100e0f2c182822b061e0f8c1ef87fd007e200c31286ce8f0b0c5418d87fd0ff21124410878183821f2c3bfcf8b06c51dee7c78f8b24ba1de68b98bba84b7139c2c3845504b5098e1e5872e8223098c088410d821a041c015827725011dc61bc8377078102be03180af22a11406280821a8e5b0a843e44487890e1f1c1508e7e8e43196c35b44e989d2402a38dc6a5000a1aaa387c4e723e1146610c82170aaa1462380c31d22d91be61f7857925491b66189829510391b2e13b821e8d3b113c87d466b8d3243022fcc3cb0e223e3c3e687590f264b14208865b0b2117d61e487590eb63e3c3848f7b038a3eb22ecc63b04410aee01182ba893f15cc24f45d7878a17e20c2c38b0309117e201845e88570c2421545d587fa4052120c5d5048115862c0820c8a470eac29142b18c6a33aa153c2b1054d14a618492b8847f378411f4039862e00e2287c3cd2165099e201826688bf0c5c96e442b87aa3a0a1b3c5d70bb10b361f990d4845b136c150876b03e207bc22b8441005610f481d422189b6379a0bac4e70b8902263ac85b0802f1a7400b83db060a08bc11582c901ca0c14042c22f04560f6c16480b9262618b41aa86cb0fe1005e34e822f04560c1400b9313059a3e0c1f18085100e0c140ba408581ba11243904017802e1a74042808906161ff2044c30b060a1b2c1ef822b045e1ba4224822111c90216316869d011218b434e822f04560c1416483e307be21dc475848d0faa1b7c3a08845060a1bfc40340178d3a08b4117822b060a005c042880701ba0b241d1918e82eb08ac077c0dd0599022605c80e506aa21da042c2d50d3a08b4117822b060a1c0433583db08be10ac00082c908b612ac262822d045602140778c8b011232ea042cc9b0112344200bc69d0e5a005a032c62d00c9005e0ba81f3010a102c117822b060a005c316848d0faa1b7c36880b905920f7c0e187410fd5005e11781f30816112400b802704560b347c180b902e6070c368870d0fae442c33a86c71c7505d6117822b060a00fc1f190e2810b08bc11583050dd200fc182822b0792021438783c9045608bc07386d90df22262042c305045608bc37480e7081608b400b801f004e08c487592f7015200040ba836702e6207438d90810bea045c042869f036a143c27382cd0a521582396c69d0e5a0c1437f472d8e160466224811906961c8611088208e1f481c46e875a8dd30f8c37441d583aa481a34ec305004a1a7237cc40325b90b7e27d82df234d1b2e117822b01ba0b2234ec03d117d19b643b88eb002e009c95a88448cd70ffc188872c8cd30f249a4458f87de4c722afc44f0abd12fe3218fae870f00fc43b41c3838623aa110c1c3007e0fbc2bc8449081608ac110875b0d8e1b2a110d2990d820f24207841124ea1e5432a8590838717d4224803f11fe19ac2798387044219d46cf81c321210e1e1168017004e04ec0b98f7d0cda1c1c33f88951f1e3e2c47e8f7b070714745dd42218cd608843838f8f0cd20e1c2738f950d3222542aa858f0a61088633584f307923df437c81c38fce08b411087cb1f1e070c0df866d0cfe225447e83ed0af608447bd8063031212fa0e1c7cb1f1e1f5c41e854111fa0e1c44a838303863dea335c3c9081623a41f4869d06ce19ac90a8411269219d43ad813b0e121f3437cd29f0cd319a447e469d87d20f2493680651c161d6c31680b90ade496421b85bf11e214fc47e46698a7e328c47845f5807e17d433488f70d3a151c41e469d87921be444a866d11d20fa434e46f987920fb434ec0c1082219ae18286ff100519a6013801702f64a74334866a8cdb08b411887e88cd7213c2b483ed07d222a44858541070e24da334d29d045a08c4334927507121c44485867f0fd224dc454853f1ef635344934669a53a0f2411682310cd2481c93688a90fd2242a334c3c90456189638e875a8beb112401f88ff253a24f22e9cfd1061a3ea22b1c3eb26790d2e1ef834a87370fb499e438387921b843869207175e20ac0a2889486fb08b4117830505ce463c325436989ca1c821a5c23104560d261ac843506ad0abe319806483ab1d647c78f8b0e9505d61ef8174807f1fc408c8827045e08ac0ea8305061600fc43380e710be0fb406e8fbf059a21b431682ad871e) (ReplayFast.packedGroup 6 0x16e61f785790b7106462bc848904e215040c880db0fed09c6212842303ce430c13845e19fd2455448d8163108d022e06780e10ae608e42f089290116456c0a9809703bd17865ec820302c624541d18e872491167e06d80fb10a2212c292c4e3204503ee2e580db0ae603ea0c8c191238a20b207dd2c902a603ea244c5790846109424488ad03ce1d443e5870b03822322244c39f123e0ece1ee84010f12162c09a8f96873f102c2bc864708921b1c64143038c5a1722138c3fb0a49064645685391155022e48f85391235002604581eb0012080c1d582a08013022c004854503222f4c0ce91db23c20f9c8988271089e23cc48a8907054b19ec0dc42718af2109421084230a661a2c35f87dd18ce1b6a022c0b303b240c4022802a832315146f085790322109421188f3114a46340f39176832315e40c887930f9616448c684d1112e113c2f04191884a1084211839e801b05840aa91a104e2068404881d88013022c2bc84250846002448d8bd31156079c1fd86db0fba1c4436084fb0c7603a41108816801306fc28a8579001a0024212842307de0f2c18188ab03ce192c15287510db61f0c3ac87dd0e0a103c35f836b03210c0e9728816854b109421181e70db6167a045c579084a108c152854b0a8e022c49483b31156079c1fd87510f260c0a1d9c54723c224341fa854b125215e420f84250842108c18187930ea20ecc6338c6103a612245b643038af21094211859109a20c0c36d87dd09ff1b0431d91588607108418143b3884a108c62d8750873f1d44181c44f18cd022e2bc84250846022c0f383fb0db61f7427f408b8af21094211808b072e0e7c1fa87510f961ad433a8303246a2292181d1e10606241a045c3b3011633042738579112e22942c3844f08821a6444d838b064e19da1d9c57907661d647c584ff8f761afa1d9ccc10ea60c0c47985b112290c0e2c48cc109ce15c40f583031f2a10542858683075613fa181c58909ce056c0b683b318da0174015845306050ece2c484e70ae207ac7cb83b30acd1d4e44b85b111410a963f6870b25da466c41a83a307860f84423883f07de0a94416858923c2122c8b58f97108620e43af8389060e170c42842a587de15e4212842303ce1d443ac87cb25f6486c99a86b7067a0a943a94135821204d23dbc58901ea08643db851e8f771a2c22047b9853a086a3dbc0c700b91ece0b081da8117162404547af89de069c0ac90fe8dff0a8411681f103de318c07f86fe8a3318ec0828220833f06540cf8270870b03d428c40fb840a0e8c07a821703320e1411c40f581f603d401547ab880206ca3d4c44910451e9e6f089008f4b40c410b47a1880e01ac10b477984c21de201fc03f21e9022e1ee840101151e7e21284230afa1d423c8c7f310f21b0c430475f81ea00fc2e547578ede139c0f881ef0eae068422b914e8eaf0124015843d0a151bfe21e802a8cfb222434686fe8c8f0fbc2dc45998b02079c21284230ea2166438391f68973111425c45a19c4220fa292c3830c950d0e3a4841080ff15ac0f68583043e044c5d083430c8e01fc29280010acd16661e58423084a079c39987d50d6a0fbc36d87110ebe16842cc8b650b62167c3db867c8dff4af443946cb8b021d42340c153047519b619690d88ccb1d8c31683952045186e30d86b68927124c24c804b00b9192e0f384250846154c38c820e8c7302a4078462580ea00aa30dc62d0ec5185e28e91b28c2348cc442459f87da16842cf87dd0e221d6c5dd820f21e6481a2f5c0a7024517860f38425084616042f586db01d21c4427d45bd889e22222dcc4250846154c39991bf0dc21f8c90d864f0d8116ce22785ea8b5711143ac43038b12453a175c2610806486417583028a9f0cb4913805f1c89149e1f7828f078e185a17dc40304c20bec1da8fca8a433e3c7c582de89c30c2c30844418ae207ac27390a700021dba214c3d717c1109e33287af234d0e1e98d91c6870b09c42a780b686fb0c3c40e436d8b0a08f410d43678c3a090c7c183670f220a6434080308697100c18a91ba85530e7415482a51aba07e209ac58b0ae6023c09a83b30756086c00c8414826b07ac09a8566868b0f1c2c7434389b2132213ec75f0eae1d647c583ef0af20d142e4410d84fa1f4a00bc01702190b9e00b85e085c7005c365422d802e08b214ec0170a41025e00b80968503005c2134073802e01ca045c0170115002e00b800a84ef005c2704275802e149a138c017085109ae00b84408033005c00c4267802e0e1212fc01706d9097600b82e284b3005c14e423f802e0a0211ec01704ed08ee00b82748473005c1384231802e09aa117c01704cd08ae00b825e8387005c12e41b3802e09620a4c017047d039e00b823c811f005c11d406b802e08e2030c017011d017e00b806a80bb005c0304049802e017a01fc01700b900f600b80488073005c01c4031802e00c2015c0170055009e0ff8201074600962aa821a803f07140e88e58802f005c00f8027007a0094312822f04561ba407382e6807b189411780170456009c374803f004a052431285b90b5600f445f8639193105262c680250d8d009e0a48027002d052600b8025100d04661fc87e0807f005c224803e810b1394839403f804a248c013c6250e1600f200fc017004a05242d585b90c4a005c3858639004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c1d6832f0662177c8808083010d02c62c083ed03ce0f141939247240e02fc31e875903163e3c3a784fb016203cc37d829284e30e8c72b423f8e221f745dd921f24b906be27c910a8323135c3324017814a0492004c00903ca108c21280170af21ccc3ea848d035e18b40c880170af20024212842323ce1e542c884d103ca1ccc3ea823f0e1a1f7432686c1234e0e5c1fa81f9221602e40be8f0d11563e8448641af802e15e400484250846479c3ca859109a2079439987d5047e1c340d781f9017214320d7c3d700110646004819107ae16e20c8c4250846005c00491e70fba15e40d782710f2a164426888510322151427f884a835f09c411f870d0012005c1cb83fb07f20fd44168839108616e4428819124e206bc34c85a08b73002400b823f0e1a07e405c8579084a108c8f387950b2213440f287330faa143635b862d203509c600b80090a96151c11f870d0e82150413885b907f60fd42de85e11156064447c890d035e14322f0c009002e08fc386839703f202e42bc84250846479c3ca859109a2408a2dec929125a229438789068b73109421180170012479c3ee85790d8207943ca85910e661f5435c45538d0e48d21cfc3f509fd09c62a9839f002e15e400484250846479c3ca859109a21c443ee88a1234e09c427d863b123e167e0748de6873f0e7c00b45538aa6005c2bc8009084a108c8f387950b221d6c3ee880907920fbc20885998caa1b022a9c0170af20024212842323ce1e542c884d10fba162c0818aed07ce1b0431d84cc88431a1c2e6423f8012005c0f28425084615e42a9416f8d2a1a4401840178892005c49f823f10ba05bc49280090a7a250c21083ef0eaa15a41c689010cda244a27ec0b90c5a17ca00bc44902de2494004856f0792079400b87590eb61e7c2df8942802f112411f885d001205bc492859312021a1c210921b0aca13f41828913119e0cb4183817111ce2eac00b881d053608f229dc58b0206136c26644fd889208fc42e800902de24942c989010aca244c1968687181d1086224823f10ba05bc49280090b3222c211fc4490a7600240f2842508461ccc3f1823f089214ec2118425001207943a887590e0e05bc49283c907de07e420784110172108427e89008843112421088b102de249429d800903ca108c21287330fc6464c34583892506244a210c44902de249429d800903ca108c21287330fc6464c34585530e321d443ac83c907de1414210925d09f61044473836b01d20c1490c89128a7711242c0857d1162250c972882288430024224816f124a0f241f781e5084a108c3a887330aa61d643f1871908224c9c360416f889214ec42e842117a622c42c087a900120794212842302dd10863d48449001207942128423128615f40b7c16f0e661f2c3f18c311fa2108229dc7a908921b0c458858107f614ec4a181830c9514ee00484490f521b0c45883fb0b0205bc325870702fe06043a089131202143634c910482df11240b786c3116113f62248305061a0c2c4678fdf11cd1086467901d11cd0eae2b787568117113c26b91528113054c11840098892002444684250846022449f808b1162079c1d589430a7614f42bf893310ba1d443e5918d120205847bc42158ae608521d5c0090892022449f83ab10ba1524499808b1162079c21284230b020fec36d87dd09ae13fa1d5c4490012022449f808b116222340b787cb231a1e9a11fcc3111cd085627181eb0b0e181c24f856701f203fc277802a82df079c21284230d95022e2248009111a10848aa8449001222342108089127e04ec0b783af011624040b0815902d62174118853d042a250c05b805c82df04ec2248009011224fc4468421011624041f0815902d608142aa8f9701ea208a070c4010b121ee4283408988920024446816f011222c411f885d04060e941d191c51c9e4b2406780e104721e9211fc00908920224458816f111a08fc4a18543126615c4924843709ae13ac258849f01c2023c2289114847f1124004888d02de15c40f58f9504b608fc35782a0811305bc0048449111a15c4286844900120224411420787c60364103408987da167c004844902de22342b884fd19de081c48083ab01121124004888d03d63e3c99482a11285167e004844910ba11240048823089200245c1888c8a1b456c49244fd8892002406d888c82df05bc210c4490012223406d882282df1124004888d0ae205bc7f3892482df0fbc2248009111a05b40ad857102de22c421089430f6e208a210c449001222340b1885d0a86333c499416f80121124446816f1202058c42e85b10bae1d644a184e725950dd626b8762801300243f9842508420dd444484fd10c21e4410e867d10d217bc321817f0a1913f60048375111215e413843758af200241ba842508464b9443081e707f61b6c3ee86c118621464434448989ce181c924829d20450dd600488290af2151c44285411112139c2a5887f091221842c491f110e60fd42de90a7229e1a2c0bf86bf0fbe1d1c1ba886f0d0e1842244c0090a8222242a388850a96474c43f41918912151c0c8448990a2150449c441f8ef21d62070c0cf01c200aa0c8c53910a9022e20f84250cf646343c184fc80130024244853f0a7215040c8859f0b72178404587ec8b7312242a085390a7e06442cf85b9102e107c63084371021) (ReplayFast.packedGroup 6 0xa9404586070c7614bc3a485c50c6a155c2778245199605ec022452f82fe3eba118c79908de113c0ce823088df1c2c237875f0af611ec2a289b312d2134c2c7446f8e1611ec269870b08f61e6478d854508dd11ee4b389b9253a2682237c22513310ac6158846f08c2171a237cebd08f63652158ceaf1d6611bc6c9424581c61e7c7d242318b0e14bc27792c30e921e6411885570c6a038c1228fa5241a0ac221fc61f0d550916122902485630ac421f8030848b0e8c1d7824505a11e9e2bc850c8f4b07bc690479f809601540ec47998e1616340bb87890d8e38b23c8c95b12e64a744bd406580ca03440154789972225a44aa814513451e1673f917905a11e0e14c82ce81cb039473a42a5854a25da072c1eb0ae603942f1477d836206a40154779871e491a3b6c3ef0f263b8c3cd475f92f215144bd42a592f625d415289728eaf1f9437087dd0f9a486c9629091060a18b433a87988ea7155c70e4751876a327a31ac6370c6a00c22d8c3ef0b610d36011834c8e971b1c355474988aa1a5429947198542333c0004703834638820d0c6990346470208fc3c5023d037e0d08702819b033406f4087810e13fa387c1a10d611c16273856f0ffd1c0e0cb802a8847065c21146fb8056025c8db450587161db2044c19d011241aa11bc54715e5037e06f802a846b08d411b85048ddf0ccc015400f8e06003a36dc40323391b5e1e59275240d14060c981530a011a0e3168fa48b47190c147873b0f95109e32184268a9f1e842ae815322ad04561f181148a3f1ed43d1423b819a155c11d82390271141634185a287831c247c441358b164b242b98135228a141428f42bd87be07b4196819b080a477c78182670a9d0ae615c82bd07811b5699e8a4c8d97112c3ad921a815f18f43ad4009801202ba25dc009097500ee004803a801f002400746b980121b5a348c0090ef9168e00485a28d07002436a467d852e08f233bc67b206519861f98181028e436a325c6ad0455191e01183588c7b1f3496242e787c60b9a035c06b249d18461fc8fe48c0b462c0e145d5871a34022dec66516a116e61968bb6866b3f1c16481e3066a0aea2b6d1051e9e17521b6c4070c0a086c0c9806a82fb15b46c48415009a10141b680b3217d00968b28fa7234205842ab80cd047200941d6813904750086388871307421d1c960400b801615e44e185b9136a00844be817d12d608742de434987be090c196834882fb05f42dc85ab136916e62dc85e18d8a2dea2dcc00b0af2270a286c3ef06163e04618400b8b7225ac005817d8e162632005c02112fa05f44e185b912d6002c4da83ef268214343ac45bd8896266c3ad82dc8b7305f44e1802112fa0874225899b0fba30c2282c0cf047105f60be850484fb0c2c13e82dc82fb1c2c0be45ab87de4cf2282c98d07aa00844be821d13360fe431981c10c860c24099cf930266198220ec30b07d610720bec02112fa05f4282458f87ae10a42c785a18c9e441a0bec96b06c61f747c587cd091a18b40be450d9f1630c4282c21d133513e626886652619127e3a482dc8867018c07584258e1210920bec3d70e0e1e4c3e586d10b22442c05c84d102fa406c4df436f860e1b3a010c81b06de0a7c010899b0c863ebc8d487dd0e121f8c38b84fb01da03ac212870b12d5109600483d7175e07e409780370ddd0dbe4c6802113360bfe8d48df90fb90aa61fd81e71f1e3e2c1b7874e85270f640c5c32d176e08fa032c02b006a02da010c021060a01944c683d5061a26d41ff91b9135a48bc02040878fc603a438b84fa81070cb47e540658042021c04189a507a20a4c4da92ab00ca0e244d64083816226d41e58305010e07ac03089ad0e5e020c4ab408792d6062c4da83c9060a16041fd82a9131a0a5404389a525321b0431d82ff0fb249d41d1850525461d6217fc3fb0e221d6c27d840f01d20e2417f840313590aa64b5818b136a0f2418283fb03ce02fc7c78f8b0e9609844d68ee706de1234154874e831725ac1ff830507ae48f44c680bf245e49ec4d640bf8e0e1f2c219848c8043008405f89a5136a0e5c4e183fb078a062a1cbc3fb078a09f420840bf817e270c36283151d3d02fe01089a507a202fc2c083fb052626340e081e90f9613442698f8f1f1626ec92e84fb0d82127c0bf80e90c76493c265877508a200ac1cb89bf0a8e255c211c15303b50e5e0ad924885270ffc14a8311198a4a8c127c62d2445062e2d58410817f00844d2896b079e0b542c083fb1036093c4da8669243648543ad83470e1249f4705818b017d093e4b582d5103648f4127898c80430a4c1cb89c3236a255c21189b524360f2c3978759135a100c0104423a36a255c2c080b1131a0f5431986b70f961f347c7823f202626b21cbc293072e26d41d4c27d24350e5e058898d03821f2c3e68f8f047e15cc4d68fa7216a255a149c96b0526263416a881b049f00241e981c10c661f2c3ea83551f1e1b7c05e925d09f6093c7d6429385aa0fec40d80b1136a0f2420887590eb63e3c384925d09f6062c368424f825e02ba0c5c0090f0a3df2058c3111c11021e1ef8295061e090c7df83a923f5019616a83ed061a263495589ad01622694121808707be47ec032896a810f0c344c6830505aa4aac4d680b1134a020c131895681070f8c12191fb052a093c7df816106ba)) (q (ReplayFast.packedGroup 6 0x45f492f83591e063c041a6805f0b7d171638b87e31ddd09961868a8484b3036418e82431f7e130414b8259012609948c145c1876a0e9c1ad45bf8cfa3242173c40505cd16ee125805e8b6b2c2c8098a9c84ef0c84375425387ba125a0fac24305da07d41ae40bf8eb202fc64641b180c20efc13b40738d32100c0f583e100e60cb43398e210362416401881a9045e489c129802b06b20a6c1a645ad87da17522d4cdf90eb5167e268825e8b131c2412f455f878e0f144c1455787de4d022a6c40320c505b614a86e882b705b40ad853781ee03f40154335880607ac1f1829501b20c4c19a85fc8a670c5c13080a9251114c607b80fd0ddd14be32f8a448a5b0f2429685f5240e1c1c0e585ac8a5b3df41e485f503a2481a285c65f1485086608282188a0f18ec2d444f7815204aa274cb630159133e0bf90da89470f6c24bc31f2321121e227844c88f70c848c8447793b6152c54c446f812604a2229c3211f090b3e167854b0a8e2c5a226c58723a9111e0af868086a345048a143018cb60c021a6c351069910261ef875087cf1ab427443c18046121a1d5c05900150df614a837c870b100c6534073880601ca177c3d70e390b2e1eb85be81830f5c060427787be09da0a4c1eb02910b0e1e4850c850b03a408c425f8fba1c448d384fb0c76167a123c3fb048d096e0a290da848f113c2c38f8f1f16084410780e902fe401c88a863b225214da10cc4dd200d07f61ef809481a70f1c2f240c789ba02b612386950abd01762c487af015a034c06380f500ba0862056c5890f5e02b41c2805d01ea0192056c3e102d607fa032cf97075e02da02cc059203a019204ac7cd012902663a4825a812b45841e0406f89a60892032c25f00b20c6c1ed919100de019402c831b013202ac04a928880df0164950870b00ca02b4037800101d2016418d83db082e0ebc1d883e708023cdc1508fbf08f61e4408dc4d3023502b6032870b0002016418d83db082e0ebc1d8840125620a8405680791fea016c8148c8922f20ac423d40ad80b20c6c1d540658c0e019204acff506360f6c02d84170932125c1d781fc80cb016418d83db232201947fa805906360f6c20b83e70b0e0bbc26440658002016418d83db0b0e105c3858507075e0ec495882a108120a14121827f1cfe02b404a806509de065c298868b058502b605681770f12115c7148e271c56118423d4285850a0b2416584a505a21332204c00100b20c6c1ed841707620a841d792b10e160eae141828904861a849748c1d22e90b0e23d879107f6134c46c4247889e1dac2278587200e091c88a82c286cf037c2e24035806a0b22168c6270c06192203acfa5268d012e273804b00ea02b2025c04b008e142a03ac07100ea453a13ac5870755091e227912a839f135c31a8762837706ec6bf81d11b2105be0e781d303a2360204cc059081202641ed831b06ce0c6c31082d1050a091c1ed8587089e31fc2e28749258605bc27782990c6a09d2204c3db06360d9c310828900f24644168407b80f61c421c9c1cb1b0d0d9e20b919108023ee21a7cf3306023da43298f6c8603193c32c8f6a85df13442c385f1099d0bb61218d291f7d0b467fa907f0a650b3e501854514010b0e8f78648857f155c3a9912d0a59097e12f841b00b1097e18d805884b716d432486350f0506c613481b10a25016e7fa86a10c12016c29940e3890611dc6d9406789ce1cc202cc25b04be01644d982d300b2019c33980e30a8a26c2071c08b01c608aa120c3d70481097e02c870b12ca26544d9825187ae0d8c120c07b0fb9038e14a83df053e1704128863705960d9c16880d1057d01661a780e305a6019c3398c87190a161c150825f05a6321c64282a100b2038c0338673052a0f7c16582cf04a203441158240857f3a1422d8c87190a0cdc28a82ef05da0b0c74884531d86419c67e877280b30d3c07182d300ce19cc6438c850b0e0a8402c825f8c6e18d411584550116133c26392e901d2097c26884a125d613dc4bd405985a6321c64282a101c6019c339805904a20afc115810b0481016603380e3052a0d9c1698c87190a0a841ef829f1d0a0b4406880590483090404592e884830a541b381550056039c18040598b0e321c64283370a2a0bc417782ed05863a4402c84571d8613242ff844d09461dcc1208eb886cf0f7c3d8434f843a038a152c32d0d32100c3818e4506b6497c81342418e4a0902071c0670b1a111c3638c85190e11bc36380e308124a5c33f81a304f2077a071c2430ce60f7c1a78695054a18d414c8f0305a2034407180df0d620e421a7c6a50d521a1430e863507260d9c1a7928c88df06748ee826703b5111e033858d0d8e321464382a125d215e41f784d70eae13fa1f4c3e907d6264a21fd0b1204d0a96363816f0d0a10fa122cc870489096e2c686c700ce1a1c91a82a4846349d43ca41ad969e29c49388b28834f2aec2a389e280cf08c427384f30e16145416982a508b6113c85385c50d32069c76180670eee1e1c2a681bf216206b48508e2c80cf111c834903f00ce3a442fb8e031b9e3b520d6c7770f0e15340e88eac834f139c85386990b8a113c22d825b09e614542dd81a7035a087476190051d2241a43bb87870a9a3ab40e881d31c5a49ac6cd42a58002091664282a0846311bc227870b04621e6499885872586) (ReplayFast.packedGroup 6 0x2592063c025018e1814361871d0f3a273a38ec79d0e3a150453a471d8f3a151c2a58a730aa629c2302c025018e18144b283630fba1f3438581c1130d1816302871d12891d1629c89d28c0b100430284b100b21c6238ec4010c0901de200807723b11c663c0895c840b07044ae40e18ae6456c0708204850b15bc33282cb16a1031e14280250d861c642c6824d018e448238cc3f90af206ae2b784db0e3206ac31d80b907ae48ea142c2850e7a1c74005473d89f2089238ec5410a722552142c1ed09120164142825113150a16147857925d2181c32183090509122615083e98002085e26b8175891205d2012c02503320fa410b83ef13f61c74528870b267a2b1a38ec3ef004a0f240e8863b0a751c6608191348d57299429c8a6287d300940cc83e9042e009435587971396150453246ab8f2e040c30389cb0a9629821f4c02507920fa210bc0250332085a2f7c1c11481085e13e80250bde085a34dcaab0381167635584e30b3a1c64502459d8a820f9a10bc2170c690f9e2a58b18842f1a1c2b7840b03da1634081858b09b613241f38217099a183434d859c8c6b18d42a0854716391aae3558a050cca1c6629f8a008d5715042a5866516311906726815d026e442231aca030a7228122f7c27d004a07b4081860700020a8416745e5813a04aa2f1c4e30cc9174e1e38307242d16a618e82ec852f0a5c05b45a381ba040c26d831d024d076629c853f13a6186c4e840f581ea059407a819d013607620ccc1030b164b942f781930332136c264826b099a17ac89c43e98b16040c1f584db099a18ec18583e883a315e4923872903a2480a1f4c4110eb23e2c394402587d200942d183ab0aee26441e5841d0a7e14e4268870b1342268c33289608b470fa401289830ac6264215ec77f0eb100962d483ab00b20f7c15e80250816163436383ef0b4e0f2c2d1830b1332257c4c98241174916a6205832396d20c8c2c692108b4f1a1c967913f0d561a9419892688487090c82d45a388221d6429c8f8b0aeb2e944d545678d1a46ca1f4c40b07d217941d4453581160b3a1f4c27d13220fa4294c98109db15041d543e9a67a0fa433684b18a82002a16dc68724550b665848553160d082e2b782ca8043079c0c0802104160b6c16c8744808f4284026804702410cae50d868d145d0ca61e683f7054d0b9614482830c3e4b5a140d1c90d4d08d6140876b04d503ee190831d01f62cbc11a8aeb07a20c143cb821d257a29dc58a8b410b463f4211ac31d04690a4697083e70c6908d618b80fb165e2ae418283d115d62c540f383f7054e43c2034c3f7051e18cc0f383d11fa20d5405d81230f961f4c388873d0e9e1ce4105909d05ca0a441958329085601a43208234882715bc80d908d09610ce60ca929082470f4495d40fb81f60ce420986c706262c0c32183eb01ba0f2c182850d0b923b542ba862d0b4e136c08184c925c2383429a812288270ce410e80fb15ba158c5814339863a0ce219ec3ed0d9e1d643ad8f8f042210cc1074339862e03ec3a98aa8855f136c8c2871d024503ee18e82af06720c5c1c78305067a03ec503841313f10cf619e8ad32126293a19ec38f067a104e2d486ce867b08242f192c686730abc18b83050f2e104c3ad87090672293c5d78d1d027646044fc43398ac6174c52e42af860a0c7418b82ae854f0a3c319833d06720a9c2b342af855e0f1469f84110eb61f348c6933d01b607ac5498af5170627e438c85d715ed0abe1e28d3f08221d6c96982af24ea293c2948a5c855f34fc15784ed15a50abe157856314b91e1e2b98be88bef458497042158ae6085219ed19f067a490415a407980f2132a09cc3a50271038e3c380e30bed1e1e238847d08fe36d2235cdbf08d636e20b9c581048d00460088172818f040c0634783814a04aa3bbc0a71ea103d68ee815501e90b7e3ee871105bd1dce07b91e48ed70ccc0ab91668ec72f5414547578f4a09aa171c1050b0e0b8a166cbbb0fbe1d1c16646118c221f7239bc28f061204640748c790eae1cda3b0c4d102451d5e26891c28acf0c2477844fd89b604ac237826a815302a4271812489db42242fa8a9285c708842b384ed04550696081858b09b606920d5c10309b6162c2f981a5899a3064264410b82022dfc2c5821f09b613340d581a5099209ac89c810b096210e41714217880a040c2c5821709b613340d581a5099209ac60c85f2887b10f425842b3a4c213f415945e3a112499c2f189e90afa426a2f1c50d140d08562c380db03d6136c10a85e28ea72c0c56e83c70be91d4605381de8e930f2c1c491708e4b0c5c942471d81fe00aa377c3ef0ec11ac60cf81de831f0c9c1c4818e8d53068c0ef46138c860c2c7a3437d8032077a07ec31304c24b4407e837c8123024401540fd81fa03dc309802a8d2b029418b81208bd713742f5468582fe44ea340c297230908a611382290e9d19f61eb866e8c6f0f5c1ea89c6898306dc72e446f81fe11ba21ad2af25f50b161eb82c485db090c7df82ed086a1302313c3ef0e0e1c242908f9e8bdb03a42f64527860e0e2419385268c0740348c945c5997a190c2e245ff862e20722fbcf5b08f236fa2fac5810a1917c64e78a1f029e28222f2c94b0616254201dc12f0075171e2bc87070e121c347c587950fae469c93b85908b7f0f7c0f68405065a))) (q (q (ReplayFast.packedGroup 6 0x3e3c36f820f0d0a2eba1bec02502320a1402c82ff130d0a161be8a3712ee136c1b182250fba0904269828515690df63ce897686e3000413a436b87360cf216bc44f014e181c24a80ff01f20df2161ca3b0af20b0a121c58709b646b20fac30b06122a2a08cc02500ee2a540fa824315f60f6c08c8371092e452c57c4119823201dc1218afb03ea0f6c0128a9516020eac24b831f15f20dac2698afd01ba1dda121c07706e2090c52883c905ae009454a83ed0af6234408c81bf087317e47bd82110a7200ec384870d0eb61e543eb84110b22196c246437180ee264216bc07703ea0eac1218a510792009454a83ed0af6234408c81bf0bf23dec10882d70eb60304384803a85af07d41d58077004a2a542bd824314a20f2406e83ed0bf208440748f7b02fe04642088305014a0774092813b09a23fbc5d742438f0e07d60128077152a15ec08c8ac703ea2bec4c8866703822bf43ea919b0b361b7c2488a5083eb01dc563802507362a520ebc0dd1f7d01de08c802500ee075c1ec81f504862e1c251831f05ae0254388925d02fe1b9216bc2d714a6296c1b584d305b2295a1b5c5790b22407c259879306d60dc42268ff51d11090e0fa81d707b20eac121818b2296264a121c3ab22960f6429c824305ae296415cc32d259d090e5ec82b9161107d62bc81d707b225c45c3831f146602543ca859101ba134c3bb8a9883af075c121843908ee45fc0fa8ace88ef10e412189810af611dc2688667133219944cb4439848610e41eb85290b8e2ebc09d859b0a8a2b32294c24303ea10e2267c59b014e04ec26781de83eb0fec1eb857b1fa2171c3e58baf1f1e04ec0fa44778af607a221cc241234e18ec2a285390016022c4cb4243848610e48bf8de114b110e66f0857b1482199c0f481c114ae13443e582470a72296a121cde112bd075e54285790cce07044b88a990faa37842cd86df092228ca03bc119004a01dc23b83ef03ae090c21c44e98752163c249c6550cb619ba21cc43907be01642c686c70b4e266221cc439048715ec1d485f9060a084406e84db01d2005a0ebc025023201dc23b824312e22e1c51982410a7215142ad8a9d15321a2c0aa81d688ef0f7c54b857908ee2c44343913f0e0a4c9223bc3df08722e1c52a8477160a16e4388879509f614e42c880e91626151426880ad161d11de21c8b8714aa0d849928241234e18ec2a2808b161d10e629c83aa8487090c54d41d79fd600f42d4407782321634274849307da01dc34386c7193a1c6c99e8acc80ef13a403b8118833f05848d0819f03ad01de24983ed087214a403b853908ed01de1f68439079615ec006807704820304208858f0a6b19548d3452996d20ea2249c493162205a4343870519462c4c29f8b0e89272b2c2bd84930a7207a43e6859f162513a60128a970b562a1223bd33d15a110e699e8ace81e30294078437d887200aa16bd14b14a501de1f6857b148229640638077078e0b5c3ac854509a23e2c27f8a5685b3029c2cd860702ca03e41be42b99f4e15640b081eb07b20ff419686eb05721eb201dc06300763eb20fac20f02fe075a0c3c57b1f1e496c7bd82111c16165c0c384e8835f134412341758cea07d208cc11913f605d42a08b0082eb04644fd8025152a152c2a38afd23a62bfa08cc119004a05d44ed894b2336136c4e483d70b8e2ebc0d7859d0c6906be09d825f05b61f340d78a0282eb05d423b85410a8e14d416c8b1d0b3a296a16cc5350a8e152c23b83d90a520c7c3c880950e2208fc3b282d88a53151c2a583d90a520b64196823f0f9a2edc2f745358a8e152c2a0847707b2002c29482d9047e16e44af45298a9606043b28faf0e2218ec29a86870ade0b2c91a8a5688ef466c2a08547001648844cc41758af20f642948a330a8e2a6c2b785b50a82164454e847709a205d22dac5790a8e2a6c3c987951f1e16e416585410b6914a68cd897089d300dc004411989d200944ed89ff07da1c744e4894b0a52046238ec4e90f3a252a274c02509d21c7454b8a3307de0f242bc83a903a219542c7471d8a82152c2a3871d0a5a296c3c8ca570aa6296238ecb13161e154c588452981ba16a2274c0250a52179c38e857b059e18d42a384e316220fb42fc84e88f1318b43c7471d8a8e2a6a294c58d0e162da4909449383822b2a0e1c62d25c106ae0f5848882334cf44f540c7861a290203bc65f1481009603b819900ee031c01289910e3a265203bc025018e01dc08c86c315f50466361879d03da29544ff8547162212242ce4077818e26440d580c7129614a40e083d50f961f547c586df00ee257c7d68541023204ec16d800a80ef0f64070807700162e944c941ab818e00944ca407780ee070a08cc5471331031e08c86c302320664063802506c61f743e683f90af2046450481c115aa1c2c52f854703562caa08cc0c702320094949899e8233031c3c88493004a267c5e9800b0aee10044c1828f0c863ed408c4493818e00944cf878909251e461848982892725342c58401241e086c084854b1342135c2a0800b089e124a3c4c0c7129a18842a589a08f032ba45aa913d1fa11a0e539853914e91816368848d01721a0a063c0c70332031c38e80c7004a181402c800b07be163436385a70ea714e44d946058c0a261c86583628c0b181438ec7ab02ca027c0f046059bc2) (ReplayFast.packedGroup 6 0x73c11b82f1098e0f6431b823f13ee271c8a5818b13dd08fe19b806f07fe073c0e087cb0f9a3e3c7c5823f24ba2eec81a851d063248bc50c44c78af227144ec89e703d2199c26889e30a7219944f242f1866e01bc0e7823707b212cc26389c7009604ec17882db13e615144fa44c7866e01bc0e7845509650bc61ff82f0896727642bc89470cce17144f14237887612cc26382370d0e1504526804b0276328c2a58aee898f12cc21d85bd098e15ec19b806f07fe070433383d50a82002c3e58319245e29b42f18b448b7b0cdc03783ff0a82002c18c84c70a8207041ea87cb245e139e2a38b48896710ec273833700de46e42598687246a0b6c09d804b0a962922025c3d7009512ce2598547149512ce2a38ae103021d942598faf0e2219349a544e788aa10ea263cdf9047d11562bd81c1012302440f442f185e2105a21dc1cf00ce15e421d8541152110ee0f4866709a2151c2a08ac1147a199455e4067839e15e40338a310a8e2a3c343856f246a139c1628a8d0f2a10b6269859080cf15e421684550ade10ec03344558af210b40e7905502761a6c5d785bc885b19cc0e7833700de115435784c70d0e15bc91a8067085a07a426986ff12f1131e115808b034d11563398031066e01bc22a85870456131c26881e88d2f17144e8468587da15ec2ea83c7046f150411b4647a29629aa31ac57b0a8e18d42968a6b14960c343c54635967e06047d7863b0116448230bc3ed07e6284a05bc29b01ee032c05b45c5820a181a2dac48900150bc630382f10115156619686470a9907461f781d0894b416411744778b1a093429c854107de0942210cba513dd078e1e98fac83b304a4252812080db040420381ed06260a541ef806d01ba344c0f141cf866e0874037c025023200340ec84770a2a1564037919b0b6a10842e2856d0d2e1a4c29f832d07b21a1c1ac8233047e3fb42dc842b13a2073c4e345b58b6a0f6411f85b90e8916d64e289e50482439a037c5b5005e1714037853f0bc6182e8a58a148b8b271411284d109a619944f145b5998200be29c802e8ab3251c2ac83fd065a395c383853912aa10845e2813b175e25122acc9470a2a14e429f802f0ab21cf4037455999de32e465580b90a3e27ca017c02f13c910f62b780ff01f209ac21e802a8aa704ec86d44778a82003220ec1c1151d0ad61f5830706de185c72341d9801a04640128541056a11dc0ec841c8a53188414541d983ce0fac2bb830b0a720f2c16e85f90c161d6c66f820f09a21c243e684310076076220ec577138a115c1e482dd083a1d6c29f84d10f9a186c4f14477856a33041f5830b0a7217243c4895488af14e44f242b58a2a16344a882b5139e14fc12685e314390ad628a858d19820932128d33d13e902562c689510bce0932037c5c5139900be8a58a16801b0464012800d005e094415a80950b6a0eac18f8f85075a0f6406e877700de2edc1dbc7dd235101be0378a7a812b0eac18f83d90762037404a89d50b52152c6678a7a856b009408c800d005e094415a800b07620fdc2bd82ff149a133c0378aee856b009408c800d005e0ad412843b1a336002a15ac2b500160ec44fb854715e6152c26d866515dd0ec61ec835787a60a3c1fb81e71fa21f2c3e987d50e9e1ce436f8325085645347d642b58af6002c8cd8a4d13aa147c33380b914f6333c2a38a7e84a3002c8cd825115220f640058a3d063e025604a87dd06c509461ec800b233628f41eb81e5051e0c247e886330f961f4c3ea87390dbe0ad45d7823302761eb41ab8e33155d024626880878f9a097a017c00d005e094408c8091005e37843828059010e07c64b4898b0c860f5c0bcc6330cdd021e02c84770e3100be0068091005e04648cd83d909b614a4043864304be08948d48faf02f2134c512824113a105e62a3854b14f216e40c08b42810f0fdc26d857b010e181a025c5c71f5900be006811900b20f642c3855309ce15bc244821703e20edc1d881ef0d0e1cc462e8359082e012c0bc900f04de2dbc5d3845718a600bc0e98f9918d1154e1fb82d98af64ba430384d7010d02460068119004a02442a9425182aa0c8412840918c6a055438282d909b6156418f80dd02561a0404d80908ab30d8c3ee8df90ab118d6382875f089e135c31080ab093117be14e81de8aa7003408c80250aa6466c1b187dd0f9a070429483d905820c7c04a89c50b7b151c51d4553a606154c2b780010b0e1dbc0258c5d16de074c4a3451f851e0c2428f81c08b6b2e1c1d545a994fe151c4ea407b87ae01ea2cfc5730f1e036c8bd459d8a8a030451c41a7834e15142a589e48ab32a3c2a28a8c858327642a38a8e84a3029427e400d801a0464012855904fa0fdc005859d14ea136c2cf844d15d20374340825116aa416c2fd86870c824b8480782c1209111362bd800b0cce07045a880a70899167e2c68a21049a152c2de459d801616342f38de10499156655b83eb0616156451e8669267a485409d8f0b1521156655b830b07d6002c3c485c8801b046413e800c892f0f2c286437d8d8e3212142c1c1146100360128119050a0df4294849702aa003416b855900de2d3a2acc54508ee29c216bc4db05ad14a6343855309ce15bc2848001085a1bfa24bc3f70af6448430380e904221c5c3f18362892302942264477848246a2226c7cb0faa)) (q (ReplayFast.packedGroup 6 0x9720b2c4d1025101161e2819e804f00540af8045004d04e67d0819b02ca15540af9279040101ae9648139032601ac11c4139880e1e8410d81530a02157409c4161826a05820b2cfa10336153a0b0c23f043a00941e7816517a607940b081991332262c4d983f906de0a3c293875b074226ac19284051769059610e8025047e07940b081991332002c0b2898a847f05840cc896882c3058410e929d0049058611f819902c22f4c4b241618332058211fc21d004a06641e287a712bd08ae5d28a6883af2e947bf811e833f0e243774165a40a26ac308857482c314e400540c78616031a0aac54b0a7e28820a8c105024102860b280a103c104ce10e80248183054419b80c1001a009403b8155026614e40b083370182003429f813300ee05540a88025005e05a4343856319462aca0b0c563156904ce0aa8151066e0304006802500ee00bc0b0917f0a72107418486330c860fe41ea813282c30f6419b80c100ee05540a8800d0aee0094017816117b24b3c4ad832507aa07942db4161866e0304006853902a200944bd415582aa054419b80c1001a0094017917f0a722a3a0aac151066e0304012896e82a305540eb8337005e05440b080c1001a01dc2c6822b0b96067a115c3e10a2a1b1c2d3419f8a7215dc115415582a20cdc060800d005e08fc5b8819f02a908fe19b80c1001a14e40a8898b178a06ba0ebc337005e05440b080c100ee0e6405c81e1047e147c0eb423f82c20f84375827b0f5907c66fc871082a3054419b80c100ee00342bb81f10a7e14e412582b514e608fc538424b866e0304006853900ee0fdc2bb802f037e0f5c01d81c0847f1a1c1698c9c84570ad44d941f1866e0304006822b0a720f6419b802f065a4b3c060807708f607c2115c3370182003429c83d902a200bc03b822b20b64b3c1198325051e0fdc0f383d50e9e1cd4215422b87b20d5c323415183ae0cdc0608077001a15dc28a822b0a7e1634363849702a22b943438c9c846f09c42dc422f9f1630c2115c32d066e00bc060800d07b24b3c29c8293149508667bc898883af0cdc060800d005e05548bf81afa29626120c3d14b167d028e1b780a30ba505c65188bd9151500ee3e587d51f1e1b7c1078f8f03ce0844114803a81ef0c5c196826125a2437496a802b01ee0a6c2ff40c18b1a00bc060905b0d0e05c47d1827f0e9505c6017905b049605a434385c102e20f641ff92cf06620cbc11580e7211d03060608de1005d055629c914b15c10546573853915d103ce1f68187044e0aa2031c3ed0af60c349a086690eb21d6c7c787091ef608449998063025e02f405d815101e61bdc37e40c1843a03040aa8a8f043a25bc8cc8a8b146215e41f7858f075209042cc41558af603040aa895d2332291c1e583a9010629143b68ee70e4216420aac57b07ae13a40aa418b89260ea20aac3d701820b540aa9199117a2b9c2e3804b00f607e40a681ae82ab00bc060898b00f614e42a2925d0096002c4c4817f027605540c581dc835f05040e740c1843a06bc060895b233216ac51b40c1835e0874060841d12f61f5c8cc86e10aae2ad2060c21d035e14e42a281d72332030410c8ab30b3a155a060cab70182155a10cc02f014e19cc10c84dd089e08bc82941d78a7200bc3af800b0af2075c12081e912ea13441cf41af846e06bc8cc839b047d06be2bd89690cce14e40d7423f88aa1a0a0d7c57b001608144b381e9035e1f2a11bc23f066e00bc1e981bf04a23f441cd87cb0faa24647c786df046d0946017857b0a723f441cd81e90f9a134412f83fb089908fe8cc857b047e0fec1498fd10cce07a44d587cb137213448a58f8b09fe002a11fc53908aa002a11bd25d007613ea117c4990bb608aa0ebc6990e05073e92e800909f5062e05080e70c0d00be017833700de0564189829503ad0566017833700de1634058815906fa01820acc33700de00bc05883ab012a073c4a3861712a215dc4a785f9197902562a0833700de00bc14a83ab0626075a033c9e70a7e278a017c18b02b2019c017822f012a33041f68251267a14e44fb422f8316019c660879d058105660c5802f00ce33046ef8237047e05646e583e103d60cdc03782d908060cb482c822f0ab20d6414d802b04d216ec80a42d98a82139a11fc58d0d0a093211bc33700de019c0c58cc100e61e7411f402f80ce062c11b82d90762372c0e782db005e32ac29f860a85b70cdc03783ff07c207ac0e7832d20b208bc2e685590ada0a6c34583b92152465216cc0672336062c91082c187f60b6211bc067046e019c8cd818b066e01bc9108073047f08fc22a854715c108fe1f982d88317073c0c5823f13c216ac4ec423f80ce062c66081cf058207043eb86e10aae151c55a418b80ce466c0e7894700ce062c11bc5410761062e8cd81cf24424c02033c18b039e019c11b84c70c6e08fc19b857905b627dc4f8883107da10e216dc39b03d2199c51084d1143a199423b423780ce062c0e7833700de12cc11b823f939e0e6c4e342378af6012c09d82db08aa27c44fa858f0752090429a40678316019c2bc843b07f6150411b86d514e908de2a0852d00961e04574813b0d0e199c6518b5080cf019c2bd818b066e01bc1fd823708aa291c1e585d50106291211bc33700de14b4025854702760b6c31a8ae708060cb498781c08317) (ReplayFast.packedGroup 6 0x2ec05f806901d2041406380f10002052c13a8adf07f6046c0d6411f8026003c05d80bf00d22a2c125897680d3030411f806915aa4a74573406981d201a4082899f253a26ca034c11f253a2464588830900d1047e2bd8b2b023201ec70340f189b610f2063c4db01f203fc21e8049086e13ac7fc40bf8176259400980bb146e15ec523800f01d2041452a83f703e2084205dc0bf018e02ec2bd800f01d20fb41088f8f0eb21c443848f7d027603c40608983023e2614407814f043102fe05d80c70af6003c07483ed04223e3c05f40bb802603c405d896e829f14fc00540bb81e2031c00980ba81e3031c00780f1020a0fb41e4857b01d208447c7875908221c5439f871125d61b5c08c865505d1052e0ca876a81e3031c1e4800f002604140fa80f1150a0fac15e841081e3041400983ef191a1d643ad8f8b0e124c5405c80f104d215bc18185f281e30d8c08c40c7801e03a406080c701e215ec1f682111f1e1d6428583c508220c344ae40f18026256c063c0c701e104be8c68a6a818f15ec00780e907da08447c787590182142c1e28411020a031a079d1a70c760bea078c0131462003c082823880c71f743888250802f19944d8400f801e005c4c38063001e005c078857b0182267c0f484d109a626c494e8665136503c60078013002e25da031c00f002e2592007c0f1025e005c2bd83c90182003c4c1850d01e626044c28063060a0a12031c57b079214341f686690822052c09f87590eb608a4997400f837e0304031830d07da15ec1e481e50cd21044007819e80c715ec1e4850d00c614e42a2827081e304bc00b801312de02ee0608973061a15e41f780f1268219a4269875b029e25e438480bb12f504be009801712b60e6c4ae40f183ca16443ca879b0e121b847be8161262902b613287ca802f02b400b80f10446291a078c12f04f602b400b857b01e2199c0d6c2ff161d03c626d80f0825f06b40568017025e088e2c686c7048a178c574853f15c904be0d6827b015a005c16a80c10b1a1b1c122812f053608ac053843709c6088a115c3d3000208ac02581c10b8e1b4401b813f04521f2a097c5e3025d0a6e2f1829a825f15ec5a8812f08590a6e29f914b167908ae594853f045a2cb2097c7931f1e49743ca870907a6078c99980bd025e08a67c781e7039f0fec11481ce835b09ec05680170182297c52383cd0af6070426d86330cce115433787cb14e229d431d8f8b199e08ac0d684ca84f702b400b8013146e2a2c125c57903d2134c2f18ab2846b04ec8c040f1814e10dc6678375092a032c60c8775049502b6078827b002e08d414d83c90af60b0415984e3015a143456842b385820f242bd80010566134c270822d15a10b061e4857b0a7e0acc15ac0a7086e138c24a8ccf08a2032c13584eb04950ace2868acc85370e6c13d42358af603041cd8a431482089e1e2850c833f1d643ad814b027e3e3c3848f7b04224c54218800881e30b5413d857b002e06fc2c680f1033e1b1c12282270bc6163c2698aee844f06fc0cf80c10a7e089c1f6857b2532163c2cc8396844f178c56b4223846a333a0cfc3c90ade0fb42bd84f300c60c3432f86690eb21d6c0a5813f1f1e1c247f68f7b04224c54004822704460aca078c27b0af6005c060839b1486067c2c884d109a603c45244239946608e41b7427b84f60a6c2bc809e8537004c06085ab150d0a1e551853f154d09ee1f7801314620c340608a35078a104411cc2390eb5067e1e283ed0f261e6c7c786e11ef6047c0cf8410849749242288048846b12540d6c451046902ee66d9314802f02ec00b81ad14e62b9c96f8ae700262ad42bd827b16aa030459583cf248a04ec125427b8c0e199c5a7424b80262ad458884db07ee15ec060853f169e029c7f0862103ba2f5424c828702fe3fd41bd820f1a6e1c4433a87cd0d6906b62a28539049603040d6870d0fae09ec3038fd115c909ee0e08ae8835b06b493886071659092e538860714e902ee00b801301762ad41fd824b169e181c5aa8533030d09967c78f8b04a30e0c92e424b8a7e134c5aa85d9204102ee00b80130182151429c80bb0496136c1288607253a2cb2128c1ad0b122d42125cab30b8a2ada05dc5390a8a29c42e28a74801f092c1e483ed0af6079c1b783070c4e1d6433481f91f1e3e2c114814b027e02ec7bd82110d7e1474076800f2221092e0f3852701e70f2408f80f30eb1005e125826504f6094494e801685270c2c19e401787920fb426d82930e0e1d640fc841101720c1400b429387da15ec7c78f8b1ef6156c360851d0c76088457942859f960ed440e427b81820e6c56c85390a8a2b6c3038ad684e30f241f6857b0cbe0c343ac875b0cd23e3c3848141029a3dec10881f9001223bc30388fa84cb094452585390a8a29343038a4884a30e6c125419f82fe067a125c01304a209940fa824b04d30fbc334814f05862a6a132c01304a2092c13285ab151d099600992710a721c243ad83ef078a1044182811f26822a443078a88849728ec29c8545049509460608aa50a7215145538607154507d60fa8264849728e43038a3c847f2a8494e8ab484731f341424201a352073a0cfc0c70e4a14ba0c9cd2d08060ce40154161879a0fbc1a2833b0901027e1d4858f0caa1be2009c1610332162c10e832308021eac8b58013013e)))) (q (q (q (ReplayFast.packedGroup 6 0x42c012806d029e1b0c504414f81a2042c012806d139615dc29d863b07de163c1d487290cb618f43ee406d80da0302085c79703da034436184db0206162c29d84c90c1a14e408589cf143e0a444f884130c660e52085c5390a7618ec06881710df2087c0bf86c313a6053c2b7810a82e30f442bb80d102cf1be40b3416d8caa0ea20b3c50d13910596271863882c3178c03341578df227220a7c9cf0e562732067c0cf232105361fd8f8f1f161dec10891a70f9217b2064c0c905ad0346002831d01a200120a0c3cf0f2a338c3cd40c9802a0322070c0a509b61c02068c0dd09b61e0a064c4ef06cd03161e5857b0752062c2d08be081870c7437440bf862644ba056c4db0b3d02ae1ee80e0814f03fc121409b862605b204ac119160502460df809480df0cdc037400d866e003203bc0d1052d01ce19b807680b70324340404d8aaa0afa009c0730549000e06280030185003e1f48274800b004c2bd809100b6003c026856f000a262403ec665086e13442c887950e121f3403e40138122003c0268013000a06445464091809a016c22d800104ea053a02dc091001e013400282b509b6000413a857b0182016c269853f0b223a941188ada80b70f5c0608ad71182171c025805b03f200dc09f87dd0e220802048c013000a003c02685e300022a3429f82751521016e2b787090f9a0b1402d82ee801f003c02680050816004c0b880910136002c8e9837081370014007804d17b2030452183d10816004c0b8853f1492135c056861a812301340078bd9000a0ad40008a4904ea14fc526407d8c0a0b12002c04d000a0644026800f00fa2f6410287cb1f1618cc0608961079a0014055871912be19bc5dd863b0d16022c0058ba5033d01f600780050182029a02dcbd50c090016026800501560dc40e080ad0015001600780ab0af6013400980c10642029402d83c30dca46040bf813b000a3eb438387091f1e1e54106859101d20592002c04d001e0294060832105ca1b9403e825d2302004c02d83a3074a02ac5ec80bf02820a2c30c861f0c3a001483880310122401404d8bd909a605341848426829b14fc52d414197aa01ec13990c7056102fe0e084550f96099453d40ab809a02fc0c880ab001e01345ec801312b502fe055801312f215e433340ab801e030405580a78642188405340ab801e01345ec8013230204ec0e087d50af21b7c33381e314710246322877280f709cc140405ba3463fcc19080a508f60b94372918100fa059c0ab81bd200a016c2d28670809b013403d898b001e466c026807b149601ec0268013151e08d4025407b817e0134048807b001e02ac2bd918d0f963e2c6188029130102fe0b0807a815703040b08982814f1374055407b8122013403d80a7001e0134048807b0af64a748c687cb1f1630c48d380bf1481033e1d3909680f7030452180c1116e00262bd824100f60f5c0258c310b8e13ec92e8141029a002436840a792ba068c2a2898881230134009800f012203045438579231a1f2c7c58c3100522a12048c013009a25bc026800f002603045438a31079e07948c685390f962a447c5809b15120c9c1fa857918621d3c39480a715090136048804d002625ec2bd8667038226e43e58265032902460bd8091009a033a0cbc4870f95033e00785390016108c9648fe9019e1bea0bdc04d0122065c0bd41a3a4e214e40ca8706833f0d2c4b1419783821f2c29c8195890e002a0bdc04d002603044ad929d12e5024602680130a72002c06085450ebe26842bc80912319047e33389a0823717bc0f0404d801e466c02640c78dca46040bf8552817f0c648d1863b074e067a053c319035901360d180c7023e0f3400980c1009a4a742bd811b0372199c5ad404d814e29fc29f81c1009a29e2053c5450a72463453d804d8f96029c05f859b1f1e077c0bf819502f601342b080e90bd5046e053857b017e166c0ef813b02fe06540bd804d1f5a1c1c3848f8f0f2a08342c880e90ec1031e009811f03821f5436f87cb1f16003c08d8ac10a7e439c5d280c7153614cc556411b8af2065c2a2853920a2031c05c811a832f28f429c8a3a823f003c00980c1023e11540608013001e047c3558197166e06e605681c0832f15ec2a2853916660fec267411f946a2a941e985450a722a8c55380a70b361d440cb817b0af20134319811f02320c643bb41a3801e030404d8ff30642029417286e52302065c0bd804d00a60484145810500b5026e35481a30d3219fc99883fd101e029c04d833920be140a0d6c63b051a067e082909682c3466c007411f8c861cda08dc77718620c6454e40c78e3e28e205fc59b014e4b8c0ef8131037902ee28e8c10801f02fc00780bb130d021e043918c817f004c0078579017625dc0f48667038213444d887cb048e3e3c7c582510015003e05d800f002625bc05f857b0182157c0c58590817f0fb4060855f0f261e6c3b686e1130a1044182852124f62602007c39b001d02ae05587630935003e05d800f03d6004c0608973017e25ec244800b0aee0c340e0933d0cce1f4c1ce89790e72336c3d140bf8cf646340dc87d712ea1b8429c836f001606844b840bb801e01a697683a70b96054c96480db1706136c8c282af012e167a007c0bf0176003c0098069023e15ec063898703d2199c00bc4d1002d031e08f8013001e) (ReplayFast.packedGroup 6 0x57c00b800306220ffc8a5910104c2253a00bc15f12a20fbc00b83ab0049005e0af895107de005c012d33d1291005e0af89510a72255403281d7129e005c1738946802f01940eb894f2556000a006c00501a20eaa001c003002e1b0c021800c802f025c0068017000600940f6809909121504589859314b5026604b8017001a06fc2bc8003004a026429d863b07a21de405d4099932a164c4af4097800600343cb8043802e07b42a3899900371224258400d8036000c3618017001a252a00dc01b0af2005c00180250086257c04f899480870094068853b13fe18ec0ab401b802e000c00d87971295005e00b8003004a07b402183b30d8615040058489013202262a389688087005c00180250132010c001858b002e0fe42bc802504120224081853b09b6132431d860d0e5219243f286af0dc2151c2d885410199022611389648087005c2bc8003004a07b43cb8089001612242a380428113150400b4043844e26ca00bc0170086000c01281ed0d8602244a2809709121cf204bc945253a2552044c00500064a4c00bc04307f215e4001802503da005c1e88089021614ec31d87290fba1f348c681671442122450f408980060094021801707f215e40f6894512a24a740a089550b22122427c4017802e000c0128579044d005e0688005075625943a980d1000a0eac112853f002d021e4b1896723be066c0a5810f0212012404b81dc80df034400287530755010e02183b30005010e001802507a215e43cb801b0a1a2542006d2930009000e0018043001a03444ed8547153603444ed80ed0a822a72021c003001a03440378043010e02242a080ea8113000c0068089010e010c07680990a8228f2044c003001a0344037919b011209f455040eb81da2a9a044c00d010e010c1fc854102d1021e0218003001a034403780870112151c51d80998e821dfc3834087810e02262a38aa4810f466c1fc854702b22ad2021c003001a03440378043010e271407680d102c1021e00680d10006466c13e89e0808703444ee83f90af2279422b918d13ce1f2c0d38f8b09c613fa001c00d0006010c1fd811909b6026404380ed0111026626d80430a8204642a383d1163a097c38487cd0e821adc3c48a588087034404c89c9008603b450281b900c627ac3e685f6813303448cd80c513fd021e076854114b6036c66783e6808704640688a030a7249c450282cf0e0e138c0b94003801a021c00186430086012a044c54107ae15ec3a081450e0e1c3486d87d70302152c30d814d1689010e0e28fae8007034403784db008603b41eb80d10112018c00187cd0c3614fc505408983e6034411284d30111010e068806f0086283441d80088087034494e80031456190c11282ff018a3ebc26989f5143e05fc02180dd063e0f6c04c4087801a021c068806f0a8215ec09780f101d62994112821709a62982075c1eb2336036c3c78489199e18b40758b2c81e304bc0d1919b01e20f2c2a38b2a825f15041fb83d1025e05a4076864305fe19bc0e18a4c82d307ac8cd80db0f1e1224667862d055a152c5a8412f8a8e0f4426d854101e229fc321822504be3ebc26987cd02fe060453c869d025d021e068806f010d022e07689d4810f15ec0688169010e000c04589d5044a085c26989d0811703440f5919b0912022c51041898f9a457c3c7416981a2272c0cf919b1411021e26d80d107a2000c07889d3010e2752078c4db01a2466c3c7862d0d6e1f345de825f260d03b624481ef077e03c411640eb9666134c331408b844e283a03bc19513b901ce1d5853912f5010e0458a24801b010c0398973005e003429c897b0a7e17ec21b897880e715e4021897118621f74384807300160eac00289470e82151c4ad81ab12f501ce2bc804312e230c43ee87cd0a7225ec1e8822509a2134c30d89788087010c03983f7066e003406083df012200bc2bd80eb09e605a48a58c310c861f8c7d7871702fe06340c484fb1c9a03a465c8077044a134c07681dd012e203425d40ed8572258a075c0c1053e0034039802f0af630c432187dd0fc63ebc38b817f031a13ec29c80eb102a10943d98968817727fc2a38b108087010c05d83ab000a252c00585471332474c2a58996817704642a0894b000a0f4429c85c7133240044af86d10172333c29f8996808715ec1fb80431862190c3f18faf0e2e084407480ed0176002c1d58607000a26842a5894c817720042bd8183031214e44a689a3000a400425d89608087000c2bd83f718621f8c38b821101d20eac005822509a2010c6f38489252a1b22021c0e90756001400585b325d1000e2a0853907a20fdc2bd81e71862190c17f82250fba1f7c3f18f8b1f5e19bc269851d0a36145c3e68431031a062405d86310c5e195c39986b501d612743698679084a1bb437a86b90ed21a44001842f0c020b841d0808d06820cfc02141a38a8e298a0cfc57b01a20fac41d830b267a1724149862d0f1e272a0cad29d13c9062e1cd829282f700144a485471315006e00d800482bf1c2c002415b800a27620acc78905590456103815b066903365398a75267628da044c9d50cca289a032c1591299006e0448153088e019400d80cc811304540d983ad07c607fc11d841480cb162c0af8153088e023c0324027a3ba02240ce802682e301c40da414f874a4cb2036c79701a2)) (q (ReplayFast.packedGroup 6 0x27e00189bc8133000c59a409780062c6a048c00315e1022e083823c81130fbc7054087863a1792042c6ad0d5e00c203ec003136e26bc1c489a680ef1cb473f4073814a136c094406f81ba1742036c00308920f2c0cc806d16762aa42be839b00ce143456e80fd012901b6001844903320fbc1e580fb00e601b494c929d267a01bc08280770b02469c35f863b00f2016c2fe83a3086a1f641c48711014a04445a5820f0092351a03cc00315c61a3457b407780062b140eb8ab080df000c1f7806f0b02143435f8b210d1a2c32039c00307de0f2c3638073150628fc2be850d14ba041493d87590db24d04527407387de4a6499e8073020a100c0798003158a2a4c2be86c10c7617f2039c3ef00de160435f868b0d4a19d4248910a80df000c56290e7153d01b60018a83147e063c537406b800629f494e8b5c80cf000c59d8aa922962c9a032c56b0109018e0f3832880b30294380402780061c2c2af80090016269c4c7802712fe079c1f680030012002c18680590b862f7471a89c080b3000c1868389054e26bc0d0899c8097000c4db898f060e2672021cff500f2401201dc003134e26dc4d783890006269c4d791971381005e0018017134d00266f08449001100a62c2836c8013000c4d380090052010c01f800900d600ea021c03f0006002409c897f0afe1c2c4c780430cea19ec4e08163194626f4363871a8087000c319813912fe41043e58f8b25a24b248d391930c761a2c07382ea807f000c4db403b800625fc0c789ae80131124004402fa2ba1ad2004c0091bc2006e00189a6802f46344e04009826a0024224800d800625fa004c00d001240042058b6907a20fb420882650eb1003622480030afe2704006899c80131124004400da31a08bc3e5400980060f444db899d12fe2f642bf89c10cf61d32002c31f1bd1000e001821d000a0304017800301621634068805907be1b1c00485a700e500262c68005018200bc00180b10d8e0344004800d00b20f7c06285a70a72061a004c003000a030414a80b107be16343638c85190e1532002c00500121b0c00b83d70036151c0048005007e14ec31d81d1165603b42a08b2c803715e40048017000a034401f800300da2824507858f09a617145054009802e001401f8003008615e4004803b0a8e2a9400d842909a2134c3328aa2803718b4319801b150d00ee0048043002e000c91e80170af2151c1eb81e5007e000c16a804b0b8e050c09e86d1004a02e43c987cb0b2207042a584d115b2408c56b40098af2010c00b800501a200fc001883b13ba0fec1eb8009247a00ec0e089ec8087005c01f857907ae018c0218aa10b1e05b40e84063807e00140688a09018a2772021c017000a034401f80030a5a150459680ed0085005e00b803f000a03444e5854114ca03b40d1400580ce15e40028063007e019427689830c66047c66d8354800b01bc031803f0006001402c83db0622446c033923d00fa0a1a037c07700de019a03bc067001a15dc031803f133e163c26884d30cca2682037c03f00ca267c296813312e5018e01f80631345019e01f801712c1018e01f85470a720034032403f807e01bc03185410a96019c2f180ed0e820f3c2c985c716a21b0c55e4067807e018c3a087090f2a01bc068800300ce15e42c884d10b8a097c24581a680cf1d042a0929d079e03442c685930b8e09343618ac080c700fc03780630bc603b406880030af2019c29f84d30cce10a42c789f70c5a006c0aa406781a2000c513809100ce03140dc8a1d247a27ca031c03f253a01bc06880030af2018c51584db020a17146f38a250c76134c33386f9085227d40438a1e80c701bc068803f253a005c001809100ee012c0dc80c50be248f44fa403f80de00fc2a585470a82005c031816501da29ea031c0d1002e000c0318096810f18b400d403f80de005c068803f02ca274429f808a807f034400b800313a600fc04b406f810e01bc94e857901120eac005929d01321d04384870d0f2a1f5c2c8848d09a218b436484890c6605ea04cc955129206443338952811314542a0930d01322552043c06f002e25142a0854b0112002c10b896680df021c006853f000a000c037831107b6446c91e897900fa01ca037c00d0aee027c03789b100fb15bc006857700f902662b7807c810f003429f80050006026480e800d002e25940eb80c5010e256a04cc00d0a72005c4b440978b5215043a240918a8201b2031c5c514f100fe2a28696804b3e3c0e7401b81ba14aa00bc017003600fc00140178036009400b8091000615042a3854b166e1714598401b80c6005c0f5801a80c7009400b80910a8e268a01fc0db016e4bb45fa803e804b009400b838f081616348784025804a005c2a381eb0a82152c03180db012e14942448b50812f005c2a3854100c606fc001858d00860932031c1eb0b6a26ca012c0290005005e001801701a20094031857301b607ac10e84db020a2e2c4f382210c960b8a031c0c5004a005c8cd80d1144203b40688003008717148904025802e15cc068802f2336000c036802513ba27840eb83ef08ae277c99e811502b50096062801701a200bc8cd8a0907a20624031401783d6057c00b8025001602ac4a3848900ca25548c6819725d100960af80030086057c01281b9129100960af8003004a010e10e8946804b) (ReplayFast.packedGroup 6 0x143403c403b974a00ea025d271155619da01bc04b01a2003404581c503a200fc01b80610736047a030c03f07ae43c43638c8500c2073c773925b02e900de01f81c507ae079400d839b023e01f404490430b2e1d6401b813f004901f6955807c83a3071410383ff203a382420b811f074e4afc104408b83a20032025c00d01a2033411183d7044a00fc2c9872f0036073c045921b060a020c0e2804b03fa0b7a112c22500360744114c1c5040e38220e8c1d1044f0bfc0e442258b02096c3a0934302fe0604383800b039e3e2c1fe869907020e948c89189040d088e1fd800c84230f2c1ea810a807700ec00541ed8afa078e024800a83b706140d041cd816e305413585e5005506660828198810b02140e641a587fe0c6420b83a708bd04b609981d7025a3f420cecf3b0c9a3cf20ccc4df024d05ae7d78110821f15ac1b241099f5e058200fc01f1c3e072c71b40f5825e02641c7815881a74a7409985050359023e24480ea8093002401d80cd0092006c0f691e1039e1224282819a80f308740e240498012012410e91e1038a073c1d980d108020f5c7c283050636047c02ec63301e9012610e805d0092034202ecddf007e071402480d10f5e05ac047922107c219b40e7803b019a15941e587590eb61f3435b862d0c860c2c39185730c0e1cec08f828d1a761e1425b40498076033433681cf007e0e341f781ed0eaa12240cd403b889247740ce81db0212099c087804925ca04ec8f08bd300750026361800900f201743ce80fc80bb002436185a302160f5410e80bb00ca3f443e592bd0e460682004c0d307d64cf402e80790b46002207ac7230f960842069c21d0b4616ac0e1405d80f2087402e933d0cda078a02ec07901ea168c0eb80790b460174081821d03861b0c03286cf0eb61c245d880ed020d02be05780d280f303ec361821d0b46019436381990f2e06947a1863300f2040a10fc4e309ed0436086848c84330c747e641c98c8646a47d7912308661f720d7cf4d035e3d5c32b8f54835f3d340d786511ea506be3268f4c8317397c0e48dae82fb05f423f847d08ca36ea056cdcb015905f6235848308da3d820bac7070d6a0c3c0ba41498276110a080c3ef0c0503de0ad830b03790196032810b0616070a063c1bd0612075a03cc1570216164c0eb406586120c3405d402980ca00a410e809680534af40d183f1005203cc1d98159061601e404886330e921e7404c407980521c2c07940298d864af40d183f102b200a4017d33d012100a695e81a302b20c2c1eb83f10d8e0384097838d0eaa1bbc0cf8245030d0026014810300121e741f083cb001615f4286811f0b0a05f40a4821e801300a408180090f3a25ba004c02902061e741e585810a1a00a4081800b22960024017921b0eb23e3c7c586f3084208644f5402f88162da4041898480530f2c1f7840b005200bc03c896f011610440418b6880f300bc1e580790afa14340638a8501ee14cc4ec85431519031e1e5857d0a1a0fbc04584110106031c08089ea81170cb43ac82370eb501e654888c70b02062c0418ad0805f00bc0c484b9152100be01783ef0afa01e40458a89018e27bc080c18326523ebc388864f2695022e1e58ba522961f743f287090dc22ebc851813b23022762017c00b035e25ba014c3cb01160404005857d0a1a087c4c2811f174a00bc3f286750dc2428c4a49037005101e690d91b30eb6112c03c421f88162da42b38ac88203040410f8189093e2b4210fc3cb0afa143456481c3174a1f7438487cd0da2123405c862d06d104061e590110202062408c8ba50fba1f9438486e10da2428c05c869503ad022e95e808b0816002c873857d23261a2c1c281c316d21b2a045c32d07960fbc3ee87e50e121f342dc86e1175e442c1d382dd082204ec33a830506ba4af44c082491756022c40e421987da107c90d4217822e046a081c449020508461ea86b6841b08740064209802e3f445ec80d0840f0c5419085e1038908162d2880a84070ecc00681cf07e6079c00d83dd07a20814066870b0406047c0cd82070c6619da103c3270f961d3c1478fd5038908161d9800d039e006c282819b059a0614345844100150806180834f0caa19747ba406b80d602620ffc0f30cfa05a20fcc3cb22e1000e001832a83eb000c69f40fb800603ea0f8c003169907a600192d283c7000c68b41e18006243a0efc00313d1077600188ca83af000c4fc41d18006207a0e7c003135d0716001899c8387000c56941c180062a7a0dec003140d06e600184d4836b000c5b041b380062c320d6c00314dd069e0018b268347000c5a341a180062d020cfc00316b9066e00189c0832f000c5614195800628b20c8c0031695063e0018b56831b000c58f418980062bda0c3c00316bd05ee0018ac482e7000c541416d80062d620b4c003157d059e0018a3e82c7000c558416180062aa20afc0031571056e0018a2282b3000c5a9415780062b720aac003142105360018b388297000c59d414380062cba0a0c00310b104e60018a2e826b000c50d41338006275a097c0031451047e001898e8233000c571411180062a4a085c00315d5041e0018af48207000c52740fd800629da079c00314f903c60018a6681d7000c54040d1800625b2066c00312b103160018a5c8183000c59040bb80062c52055c0031261))) (q (q (ReplayFast.packedGroup 6 0xa203ec463005101e6230802880ef1174014406d8bce02b2035c40b00d9018606a808680af15c408a4041863a03ba010c3f1004100761ea82a680230074008403b88e200a2018c16103be15a40b3400f801e025200dc01b031500b62a480288033006401180570eba01dc24285e90c2a00b413780310252002a018c02300ae1d7403b85830ad612142ca4019803217a402b80230eba0bdc01d82f30c5618540208030807f08041a7803f03390106073810509e2043c0054019803200ee255802300ae1d741378077043e008c02b875d04de01dc02084c3090a16540054019804617a402b82730eba09bc03b8019090a116c30a802d007501062b584a900f900ee26281af04020d3c020803b011500667fa806b0046015c3ae8077090a116c2f48615005a09bc1398061003202042628079094e08041a7804102de022e0dc86e70119020602b875d1fea01841bb826d004601dc242826f010209cc01580b50ee2022c5ea83530d4d022e05982bb096a15ac03ec21f0015006602b85e9004604c400c80b50ee20d34783825480f304dc886406b8046015c3ae843700ed018617a83791fe901066d38da90ca236aa01fc34f0ca2195c7a0403d853a06ea01ac03d006900ee0e983928037074c00d403781c6126c014402f89d6189488a40279d2e3b1c32e8eca8037072c6c540179fe6002a009c49902fa00a2006c14303b605b2005c017006e006c006803f065a0f840f5803b023e002c33a90910fae1b8400981c508061292009c00d06de00fa005c03b005e005c00d832d006e0f841ac82330016071400980b90de1004e006803f0146047a005c017003600dc1f080cd178a066c009853d0015003600d83fd002e00dc01383b3001a018402280410016190c7d7817f2439018601b83b3001a009c17f811e8083033401b801700362f1429e819a803700dc00d83b3001a009c17f870b023d009e1148016803700fc1e5801b039e009c02080cd0b5a003403e803f0796073c00d8027008203342d6800d071a0fd403c840c8083005c7408036804f073c08f8027019a00be01b8de1002d009e01f838d00360f1c18685ad0dde078c006401b8b0200ba00bc03b002e00fc00d8037004e03341c783c50082018400586230419018600b8037007e009c066801b00c21a3c0cd4061835600da020c11f002e00fc2b181c4805f07b40064017806e0ecc006806107ba006c8c8820707a2005c8d4924d0fba02e47f6870b023e18cc15b4017806e0ecc006806107ba464410380170f1a1f2a014c029005e11240ac402980521b145bd8029813e00a40b48091011601ac097804101a2160485a914b0cc21c440c3820b033d024602080d1013e00a40b480ab034a089c04b406b812201ac5bd4091813205a4048806b08360bfc1034099808200a401b406b81321b1402080d117a601ac0458091030e45747e840998d8a010406880911fa21f2c319835502d20f5c035808b03fe190c154925b040e0a8c7494091808a0242035c6c501320ff40208bb50cd60cb403540998d8a0114048804101a2061c7e887cb1f16439c04b81a5006d010604c80412336027a04cc5e1008300bc0ac848f156613642c1800101ca2b94222804080ff3a7c32c8ecc805f033c068807f0eb6112c017407f81d20f2404c83ef005e10447ec807f12f103a61e4809907de03a438387590f96197c208904313120c143688baf221602e41a382ed134103a6222802e819f026401780cf091e25e2067c1f3000200bc2c184d9088a03943ac80ce813316ac04c8029005e03a4546831d01ba112c3ad82dd03322a62074c02f09720266017835f01a100be04f802902d20fb404c80e1005d026604c804901320f2c0c3857d01e6040434680e881e70264097838d01d34af4045409987de04bc1e581690e5e022c07481870bae2d9404c8f8f01061d6416e809681d305a42c083ef079603cc20792470eb218ec7c784fb01d20882079c3cb025e05a4397808b0b02102c07a832d1f96143404b40d1889203ca067c3ed07960b7497d865f08222b3452483051f56139497685cb0f3a07341d28ad70262054c1c4838f17562852045c9a90dc6068a044c207063a02ec0e1800907360702007c089037a07d42058337001e063494e867b018a4854013857317d20192007c089037a102c19b808b001e01b40e2408b9706009a044c1c103ea15a42eb80c501821a3c34c8441031901861018036808b038401dc70b006f00dc044929300c2022c0e78089006e034401f803b00360124005804500f30c2c03c403b807e00ec3ee87090f9a0f24848848d0cea18b46988c0f027607ec2044061806e0344067803f079200fc0f68060819f022401b8401019e444c00d40cf806e022c0e780cd030a078a045c037240a022c01f8089006e03440668593003616fc33a86871b3e051c0cd408ba542022608f803701a202240e281ed219630c2044c11f0112022c00d92570b5600fa045c2d50112047c01b8113011618ec09f8207019d04fe068803f061a34746a880cc811700dc08f8089022618cc068808b007e4b143e581ed0db9022e16a820703da3f443e58f8b0d761a2c90c408981a2047c01b81e50112006c0e780490016143c03c4089839e034408f83d3006e02242008f85060a01741034089807e155c03ec75900923e2c5d2800a80c3) (ReplayFast.packedGroup 6 0x54031806109b604ac094804f0196046c08280ff09fa0e44003841b07b23b7435086a306b6190473f84af0146013401680c6800f002c030800700ca02241e080a28113002c03080651d2a02346c740158bba002c0308255002a13f203ec119061206ca036c0610251016e1ae8beb070d016634992ac801b018c006404b80c602e40d340298012063c0258142804701845d58531250900360b0868f00390006363802900c6002c03084db000203740068009017e04ac02187671d9203dc13f8655019a1a241768108801b002c06e84db0f1e39d40068215077a008c061400d80c6002c03081f1036e016c73286550cba39ac73382d1013609fc5d4400180b2042c014815b0342084400580610c660144006878f00024a5405d8065251d0036031800901123f42000c00b020a00a40ad84db00c215cc06d80a91716000403682e300190166108802900c60164021830d03ae1cbc088407780ca010a02dc063001601840f884c080b3018c0b1839b0231010e00580611d3d00a600580a500ee0164363802900160384030852905161f24304861f09b6016c045863300fa3f5c2558ba90085022e03181110232452c0c4407d9b863dbc0458f6480ef0164005806105050166005806100ee0a24363800b09b6188400580e100c216bc032805880ef00ac139801280531b1c00580e109b600a403280770c0e03e406440298016029c26d858700c204142e28001014a049403e802880ef0184052805880b7016c03b40898fae1b843e58f8f214642d40af405f8532017c85e4087871e055a016c02d012206d203ec4a90ead01e618d90f680ef02cc7ae406ba636114a030c4490111016e02d8077011636da02dcdbd013e3d6201dcd9b1d7201f4761402980523d7404b8db6805300ec0148dc0807b045c01e403780f200dc75980771d7900de04c80871d5d008620c80091d3e0d2403240198e82052a004c00b001200dc081800b01c204cc00c8167004203f413181ac8033008407e83cb00d6059c0158019080617d4062402b89b6002a00cc00b011200dc08180e100d611bc02d80610056059c099808f001600dc0818173003203c435e815d0a7a03aa047c3330efa084a035d2bd001500de0058089004203f4363830d1d3d006619b802101fa05cc03585d70265004e0098019006d008600580ad018a00848cc80f08043002c05680c5043a059c1ff80210156040c044808e815b02b4078802101a502b6005808907b2105c1d680af02ce0f640108103051e02ac05681ad05520352057c5cf001500860228133001602b40048167016a008405884bf0189008605680450266002c0048167011206b4078832707a20e2c05780c500423a4a057c0ad035a002c10e816707e6011409980b507fe03c41c58327011242d4389874706e6095c880408f815a06b4319922f229601443e581730cee023a056c0cf015e02b406240af8016022406880af01a7040c067828f061218cc0b383f701a5035631987350f9610ac31f86b281a707a409183b681a33b7407840cf8d86002a02ec30900b9033600480b5037e03340678049003a051c6cf84430cea18b431984f50221033e00481bf01da07c2066c009016a06fc0f88181019a051c0768190819b060400480b5037e07c404484430c5a18cc08c80dd0a460eec06682a10091033622186330232022431680dd03c2383c11381b2816b06b40c08166809301240998195253a0552024c049016a069c0788bb100161c1c0048f8f017342d40b040b581a601260758191029a1d043838f8f030a42d40da8049003901e675d8eb100f23b12059cdc100fa3d8a031c0090015000e2f08139000604d4031914b03bd018e200858b00c6086a001d2a1000502be251800a800717840eb80b30d86077c00181a505fe06f2001c5e101661b0c0ef919b000604b2031c5e10166002419080af036e077c76e81d7034a05540de80c700c63a4a059c5e1001502be1ed8009064246440db40ada372059a051c0a3012e00ec6d240a39b4e00a479740599b5a025c79c40399d5236640e38e3c803b25ec0cb80ad01662a3c18683ef0c6607e40518aa501662a3c00e8a9b00b228ec1c4838f155a279405286b100710076319830d07de02bc31e801d0fba154461840b3832e458c51d80590159028e0cb80a3015b1c9c55a40a380b21e7451d405987de4cf454780a315360a54056830512f6065c06e84e51f7e2a942b4805913c902b61e583ef0686065a051c49f032d022618e80ad011218cc190810a8113022418e80a301561adc3e58f8b015a0c8400491a902bd02b604480a300120c741f5933d0143077408881c9020502260448009062e0702044c31d01120fb499e831703850226103831d014602ac04480fb021602ec07e8633016e3f443e587d51f161b7c056810509b62eec337868b0c761334265822102da2e940d08403202a064c050905e815b03f48f9815a81471e7407d4089863a0c8400480890146063a044c31701120c1418e832101f63304056800901660bfc0af40b380120c5c0fa8305063a0c8407d8cc101124cf4056c00903ba042c088810306d615fc076818881570f5c1ea81028147041c1cd8196806b0c7401a402988f200a204fc475005102662398028812f11fc01440918a8600a2046c46d0051022e2348028810f119c014408188ca)) (q (ReplayFast.packedGroup 6 0xfbc0008011000e000c0df80630016004c00680570061004e00092ab000d0026008800700c6002c03080130b0200242058001000a0f2c1f180d90a1a003c7e38f35049d00260098007000606fc0058017001205b41268183000a12fc02b80ba8013005c0098003001606941fd80090e0e3e3c7c58b6523520302004c007002e002c1298009034a004c0088003002a060c00c40158022000c3a08014802f004c2c08007000606fc031800b000207c41fd820f0e2e1f8c00b91a91f5e452c31d81f70181005e00983fb00c6000c0df81f100021604008800b034e096c8cd800880270044003800300c6002c0bd81610a7a061400e81630026128c0af401380c600440038003037e002c1f792e700610046003800b00c203747df83af1f0a0044003800b00c20004363825900410046928801f000f001c0058061002218b426d803f0c76004c3c780170006018c066863302d5004600584db0026041403081270016136c03080130022005c7048000802f001c0058061034a1b1c3b340118016036c26d806100a2004c082801b00220bf499184cb02ca1cb2008c00b01b6006c07680d7002e12ac256820509b6004c05b8105000606fc0038fd70046177c01792330a22004422c80368037004c00d8003037e002c01481a50091005e00584db002d008e005810500d9005e003800b00c2009a009c01300ca005a009c02300c600b40e0802500260022012c3d50c66079c0018fd106aa110c3e580bd027a0092016c0230612002c03086330c863a5c94a8e988047006c085800b2336070c03180a08037102c00180630002006c032830d04c2044404180870071006e20580178d8e010a001c0070016018400b801b02b6008c00181d7061a1b1c7a38f3f0ca2136c79c40038056000a011c003004600ae3c3800a804718ec00d801702b60f2c03181df02f2075a00dc00300d2002a00bc0030027466c0054003800e002c03080130006018c00581df000a0ff40d281bd05fe08640eb400580120f5c003800b00c21b1c766807f0086194c3374003800a005c0018000802f001c005806100270294144828b0056004a002c005001601840228007014a4604387801700360a2c03d80b720fd006e005800700c202948c086e50516014c06f4017800e002c03080a5051100160048135002e00140eb401787ae018c0ef800b0c6601743378519037900161eb806303be000400580050c5a19bc31d864303ee06f2002c00b01ba001400040078016006c00b8023005a001c001919b01da0122003c02d0016466c00d8023002e0124003856f0012018c025806705961c42003c0090e821c343eb8009028a00cc00b800b019a001c13982570e82110c7e887070c5a1d0c020811907160fcc8d240338012008c003827300c6002c0b08145088618b431980410221008e011802d802e0002011c00704e6002c030841b0d4601aa00bc00b00c2005c76e8017000e098400580610d8e0084021825900c9005e003826106c2005c0118065000e09cc00580611ce209e474f8e931b1e1a8c01993171d35008e3858017000e098413982790036002436380431d5a366c07b81c70d12005200bc023002e1a84351800b04ee00240038279003601848c881bb029e04ec02390a102ee110c01e80550c5a01d2011c00b04ee002400382610036018c0a081df044e06f200fc00b00c206c4000401b800e006c13c800b00c2085c015812a8037002c0308072800f002c003809d04fe024c00d861f003e00041ed803500c2466c052841b203a086403c86a3075e4c6c16882c90092047408b84ab09d64aa4284401f8016018c030805f0186002495086c711ba1a243ee801f069248c40b0401f8d8e002c03092a7004200ec0a1401b8016006c7f980070016007c00d809d0c420184016851300463c640328f3109b6020479c402d800e002c00f801b013a018401681a90d3201dc29b9218805b007c00d8007001602940318beb02e207bc199802d080601da016c063000e002c00f801b0c3a187c13f837f00b21a7c02d8077010a172c1f2401f8002005c00dc00b0036466c363401b8d42002c030801b009e1b1a00dc00700160294350800904fe1a8c026801f005a031c00d83ff0d8d00b6003827f0d421a8c00580a5009a002400f802d019a01bc038807d088604ec0a2835d02ad01f6003827f0d421a8c00580a5009a002400f80cd00c6193c0b540718c660aac1aa406f86a23902016c0630016058c09a807d019a00b200fc00b00c20be408c81350c66052400f404f87fa3e1a026c06300e206dc801835d2456012201dc6c700c6002c0308613001d00e610880630016018408581d5022100b600580610a0e3eba00dc063001601840ef813507ae440491792cd03ad00560318161097e0252003c01b002a002c0308283000e00b41638150805b002c0308ef3247e18a436d80008037005400580610506001c363862100360b1c03b401b8d8e002c030812b024212f4250803a802b002c0308283000e0054779923f0c5246bc005919b001201840ec8ef3083618b430c86a30c42006c08684d1025612ac08d80a3018e00f401c401b801601840ec919b00c6136c27e812b09561b3408d80a307b23b741978641018e19541ad843f0035005600580610506001c16385d0800f002c03082830016018403786210016) (q (ReplayFast.packedGroup 1 0x6fc005919b000a128c0244005801603b40044001800e0004031815f00560012000c00100120044001806300160f2c009800f0a1a1604076800c8027) (ReplayFast.packedGroup 0 0x892001c00080110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30726 : (runProg 6 (evenMask 217) (s30726,get4 s30726 0) p30726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h44 h46 h56 h62 h63 h64 h80 h84 h92 h102 h103 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3997 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z4969,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z6178,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2600,(R (R Z7077 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),Z5173,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,(R (R Z6344 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u124 Z2976 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z334,Z4451,Z334,Z334⟩,⟨Z1199,Z5515,Z1199,Z1199⟩,⟨Z2171,(R Z6502 u92 92),Z2171,Z2171⟩,⟨Z3422,Z7528,Z3422,Z3422⟩⟩,⟨⟨Z518,(R Z4799 u8 8),Z518,Z518⟩,⟨(R Z1409 u92 92),Z5992,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6752,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4030 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z830,Z5006,Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6224,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7188 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z182,Z4211,Z182,Z182⟩,⟨Z1096,Z5236,Z1096,Z1096⟩,⟨(R u102 Z1962 102),Z6384,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z3083 124),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4532,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z5572,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2215,Z6558,Z2215,Z2215⟩,⟨Z3493,(R Z7577 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z547,(R Z4828 u8 8),Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),Z6034,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2502 49),(R Z6817 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,Z5088,Z908,Z908⟩,⟨Z1762,Z6276,Z1762,Z1762⟩,⟨(R u56 Z2794 56),Z7307,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4329,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1134,Z5292,Z1134,Z1134⟩,⟨(R u103 Z2020 103),Z6418,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z466,Z4656,Z466,Z466⟩,⟨Z1317,Z5658,Z1317,Z1317⟩,⟨(R u44 Z2249 44),Z6596,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3566,Z7678,Z3566,Z3566⟩⟩,⟨⟨Z567,(R Z4884 u8 8),Z567,Z567⟩,⟨(R u93 Z1499 93),Z6082,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,(R Z6862 u64 64),Z2522,Z2522⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4123,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z967 84),Z5117,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,(R (R Z6309 u16 16) u80 80),Z1821,Z1821⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7361 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u102 Z291 102),Z4394,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1160,Z5447,Z1160,Z1160⟩,⟨(R u102 Z2067 102),Z6460,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3339,Z7495,Z3339,Z3339⟩⟩,⟨⟨Z497,(R Z4755 u8 8),Z497,Z497⟩,⟨Z1360,Z5838,Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z6664,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3619,Z7770,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4926,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1532 93),(R Z6126 u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),Z6950,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4007 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z724,Z4980,Z724,Z724⟩,⟨(R Z1604 u127 127),Z6188,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2605 113),Z7085,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4167,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R u84 Z1040 84) u92 92),Z5210,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1848,Z6350,Z1848,Z1848⟩,⟨(R Z2997 u126 126),(R (R (R Z7412 u16 16) u80 80) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4476,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 Z1205 56),Z5525,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2183 u108 108),(R Z6520 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3452,Z7534,Z3452,Z3452⟩⟩,⟨⟨Z525,(R Z4803 u8 8),Z525,Z525⟩,⟨Z1414,Z6000,Z1414,Z1414⟩,⟨(R u109 Z2421 109),Z6770,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5016,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6238,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4226,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨(R u102 Z1968 102),Z6392,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4563,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1260 29),Z5598,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2234,(R Z6566 u64 64),Z2234,Z2234⟩,⟨Z3500,(R Z7626 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z554,(R Z4839 u8 8),Z554,Z554⟩,⟨(R u93 Z1487 93),Z6046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),Z6823,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z923 84),Z5092,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1788 u39 39),Z6288,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7314,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z276,Z4347,Z276,Z276⟩,⟨Z1142,Z5419,Z1142,Z1142⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6432,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z3317,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z475,(R Z4736 u8 8),Z475,Z475⟩,⟨Z1327,Z5687,Z1327,Z1327⟩,⟨(R u44 Z2257 44),Z6608,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3581,(R Z7686 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u44 Z574 44),Z4907,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1503 29),Z6094,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),(R Z6900 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z979,Z5127,Z979,Z979⟩,⟨Z1825,(R (R Z6314 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2895 49),(R Z7391 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,Z4422,Z300,Z300⟩,⟨Z1172,Z5458,Z1172,Z1172⟩,⟨(R u109 Z2115 109),Z6472,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3355,(R Z7500 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z501,(R Z4761 u8 8),Z501,Z501⟩,⟨Z1369,Z5962,Z1369,Z1369⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3635,Z7803,Z3635,Z3635⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4932,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),Z6134,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z6956,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3973 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z748 u16 16),Z4986,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6198,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),(R Z7094 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z172,Z4194,Z172,Z172⟩,⟨(R u29 Z1057 29),Z5216,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,(R Z6358 u92 92),Z1863,Z1863⟩,⟨(R u124 Z3028 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4494,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1229,Z5535,Z1229,Z1229⟩,⟨Z2187,Z6536,Z2187,Z2187⟩,⟨Z3462,Z7554,Z3462,Z3462⟩⟩,⟨⟨Z536,(R Z4813 u8 8),Z536,Z536⟩,⟨(R (R Z1437 u20 20) u60 60),Z6014,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4061,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5058,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1735 u38 38),Z6246,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7204 u92 92),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z206 1),Z4235,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z6400 u64 64),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7445 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4569,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z5610,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),Z6578,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3506,(R Z7659 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z558,(R Z4849 u8 8),Z558,Z558⟩,⟨(R u93 Z1491 93),(R Z6058 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z5102,Z927,Z927⟩,⟨(R u103 Z1798 103),(R (R Z6296 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2846 56),Z7318,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u102 Z283 102),Z4369,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1146,Z5425,Z1146,Z1146⟩,⟨Z2030,Z6440,Z2030,Z2030⟩,⟨Z3321,(R (R Z7481 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z483,(R Z4740 u8 8),Z483,Z483⟩,⟨Z1350,Z5711,Z1350,Z1350⟩,⟨(R u45 Z2305 45),Z6618,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3591,(R Z7708 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u44 Z581 44),Z4911,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6108,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2530 49),(R Z6931 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1018 84),Z5138,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1829 44),(R (R Z6326 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2934 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4430,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1184,Z5468,Z1184,Z1184⟩,⟨(R u109 Z2128 109),Z6480,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3373,(R Z7516 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z505,(R Z4770 u8 8),Z505,Z505⟩,⟨Z1380,Z5974,Z1380,Z1380⟩,⟨(R u109 Z2362 109),Z6696,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3642,(R Z7814 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4955,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z6154,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R Z6981 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z3978 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u80 80),Z4996,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u92 92),Z6210,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2628,(R Z7171 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z177 84),Z4206,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1077 93),Z5225,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),Z6366,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z385,Z4525,Z385,Z385⟩,⟨Z1235,Z5545,Z1235,Z1235⟩,⟨(R u44 Z2197 44),Z6548,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3467,Z7559,Z3467,Z3467⟩⟩,⟨⟨Z543,(R Z4819 u8 8),Z543,Z543⟩,⟨(R u29 Z1470 29),Z6024,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2493 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z904 u20 20),Z5063,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u102 Z1751 102),Z6260,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7271 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨Z1122,Z5263,Z1122,Z1122⟩,⟨(R u103 Z2008 103),Z6410,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z455,Z4651,Z455,Z455⟩,⟨Z1309,Z5633,Z1309,Z1309⟩,⟨(R u44 Z2243 44),Z6588,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3531,(R Z7666 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z562,(R Z4861 u8 8),Z562,Z562⟩,⟨(R u93 Z1495 93),Z6068,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6848,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3843⟩⟩,⟨⟨⟨Z88,Z4101,Z88,Z88⟩,⟨(R Z957 u20 20),Z5108,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,(R (R Z6304 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u56 Z2853 56),(R Z7332 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z287,Z4381,Z287,Z287⟩,⟨Z1151,Z5436,Z1151,Z1151⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z6452 u92 92),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z3328,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z491,(R Z4746 u8 8),Z491,Z491⟩,⟨(R Z1355 u92 92),Z5738,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6628 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3614,(R Z7740 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4922,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1025 84),Z5150,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1833 44),(R (R Z6334 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u62 Z2953 62),(R (R Z7403 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4443,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1195,Z5509,Z1195,Z1195⟩,⟨(R u44 Z2152 44),(R Z6494 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3385,(R Z7520 u92 92),Z3385,Z3385⟩⟩,⟨⟨Z509,(R Z4774 u8 8),Z509,Z509⟩,⟨Z1403,Z5984,Z1403,Z1403⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6708 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3649⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4961,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6164,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),Z7054,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3990 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3998 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z720 u80 80),Z4972,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),Z6180,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z139,Z4162,Z139,Z139⟩,⟨(R (R u84 Z1036 84) u92 92),Z5178,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u44 Z1838 44),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 Z2986 124),(R (R Z7409 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4470,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1200,Z5516,Z1200,Z1200⟩,⟨Z2179,(R Z6504 u92 92),Z2179,Z2179⟩,⟨Z3427,Z7529,Z3427,Z3427⟩⟩,⟨⟨Z519,(R Z4800 u8 8),Z519,Z519⟩,⟨(R Z1410 u92 92),Z5994,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6763 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4031 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5007,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6228,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2681,(R (R Z7190 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z183 84),Z4212,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1098,Z5237,Z1098,Z1098⟩,⟨(R u102 Z1963 102),Z6386,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z3089 124),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4534,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),Z5588,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2229,Z6560,Z2229,Z2229⟩,⟨Z3495,(R Z7596 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z548,(R Z4831 u8 8),Z548,Z548⟩,⟨(R u93 Z1484 93),Z6036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),(R Z6818 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3773⟩⟩,⟨⟨⟨Z61,Z4075,Z61,Z61⟩,⟨(R u84 Z920 84),Z5089,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z7309 u92 92),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4330,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1135,Z5293,Z1135,Z1135⟩,⟨(R u103 Z2021 103),Z6420,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z470,Z4675,Z470,Z470⟩,⟨Z1321,Z5665,Z1321,Z1321⟩,⟨(R u44 Z2251 44),(R Z6598 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3572,(R Z7681 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z568,(R Z4889 u8 8),Z568,Z568⟩,⟨Z1500,Z6084,Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R Z6877 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4124,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z968 84),Z5120,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,(R (R Z6310 u16 16) u80 80),Z1822,Z1822⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7369 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4398,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1167,Z5449,Z1167,Z1167⟩,⟨(R u102 Z2069 102),Z6462,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩,⟨⟨Z498,(R Z4756 u8 8),Z498,Z498⟩,⟨Z1362,Z5954,Z1362,Z1362⟩,⟨(R u109 Z2323 109),Z6668,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3620,(R Z7775 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z618,Z4927,Z618,Z618⟩,⟨(R u93 Z1534 93),(R Z6128 u92 92),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),Z6953,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4008 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z745 u16 16),Z4981,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,(R Z6190 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z7086,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4170,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5211,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1850,Z6352,Z1850,Z1850⟩,⟨Z2999,(R (R Z7413 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z342 103),Z4486,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 Z1210 56),Z5526,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2184 u108 108),(R Z6524 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3456,Z7536,Z3456,Z3456⟩⟩,⟨⟨Z529,(R Z4806 u8 8),Z529,Z529⟩,⟨Z1416,Z6006,Z1416,Z1416⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6771,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4054,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5036,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6240,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2731 u101 101),(R (R Z7196 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u84 Z187 84),Z4227,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1107,Z5248,Z1107,Z1107⟩,⟨(R u102 Z1969 102),Z6394,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4564,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1261 29),Z5601,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2235,(R Z6568 u64 64),Z2235,Z2235⟩,⟨Z3501,(R Z7631 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z555,(R Z4842 u8 8),Z555,Z555⟩,⟨(R u93 Z1488 93),Z6050,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6825,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z924 84),Z5095,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1789,(R Z6290 u64 64),Z1789,Z1789⟩,⟨(R u56 Z2841 56),Z7315,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u102 Z277 102),Z4349,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1143,Z5420,Z1143,Z1143⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6434,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z3318,(R (R Z7474 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z476,(R Z4737 u8 8),Z476,Z476⟩,⟨Z1330,Z5688,Z1330,Z1330⟩,⟨(R u44 Z2260 44),Z6612,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3582,(R (R Z7696 u64 64) u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u44 Z575 44),Z4908,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6098 u64 64),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2527 49),Z6903,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,Z5131,Z980,Z980⟩,⟨(R u44 Z1826 44),(R (R Z6316 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2921 113),(R Z7394 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z314,Z4426,Z314,Z314⟩,⟨Z1175,Z5459,Z1175,Z1175⟩,⟨(R u109 Z2116 109),Z6474,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3357,(R Z7511 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z502,(R Z4762 u8 8),Z502,Z502⟩,⟨Z1370,Z5968,Z1370,Z1370⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6688 u64 64),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3637,Z7804,Z3637,Z3637⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4952,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z6138,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6957,Z2575,Z2575⟩,(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z749 u16 16),Z4991,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6200,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R Z7106 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4198,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1065,Z5217,Z1065,Z1065⟩,⟨(R Z1865 u108 108),(R Z6360 u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z3029 124),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4495,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,Z5536,Z1230,Z1230⟩,⟨(R Z2188 u108 108),Z6538,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3463,Z7555,Z3463,Z3463⟩⟩,⟨⟨Z539,(R Z4814 u8 8),Z539,Z539⟩,⟨(R (R Z1438 u20 20) u60 60),Z6016,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2482 u108 108),(R (R Z6783 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z5059,Z883,Z883⟩,⟨Z1736,(R Z6252 u92 92),Z1736,Z1736⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7206,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,Z5258,Z1116,Z1116⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6402,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4571,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z5611,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u108 108),Z6580,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3524,Z7661,Z3524,Z3524⟩⟩,⟨⟨Z559,(R Z4852 u8 8),Z559,Z559⟩,⟨(R u93 Z1492 93),(R Z6060 u92 92),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),Z6840,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z929,Z5103,Z929,Z929⟩,⟨Z1800,(R (R Z6298 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u56 Z2847 56),(R Z7319 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z284,Z4370,Z284,Z284⟩,⟨Z1147,Z5426,Z1147,Z1147⟩,⟨(R u56 Z2047 56),Z6444,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3323,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z486,(R Z4741 u8 8),Z486,Z486⟩,⟨Z1351,Z5712,Z1351,Z1351⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6620,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3595,(R Z7718 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u44 Z585 44),Z4914,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1508 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),Z5141,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1830,(R (R Z6328 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2942,(R (R (R Z7400 u16 16) u80 80) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4431,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1186,Z5488,Z1186,Z1186⟩,⟨Z2136,Z6484,Z2136,Z2136⟩,⟨Z3375,(R Z7517 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z506,(R Z4771 u8 8),Z506,Z506⟩,⟨Z1381,Z5976,Z1381,Z1381⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6700 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3644,(R Z7816 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z671,Z4956,Z671,Z671⟩,⟨(R u29 Z1565 29),Z6156,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),(R Z7008 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3979 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4025 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z4997,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6216,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7173 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z178,Z4207,Z178,Z178⟩,⟨(R u93 Z1082 93),Z5228,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),Z6368,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z3051 u127 127),(R (R Z7431 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z386,Z4527,Z386,Z386⟩,⟨(R u84 Z1238 84),Z5546,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u44 Z2198 44),Z6552,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3488,(R Z7560 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z544,(R Z4820 u8 8),Z544,Z544⟩,⟨(R u29 Z1473 29),(R Z6026 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4069,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z905 u20 20),Z5066,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u102 Z1755 102),Z6262,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2787,(R (R (R Z7296 u16 16) u80 80) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z255,Z4322,Z255,Z255⟩,⟨Z1128,Z5270,Z1128,Z1128⟩,⟨(R u103 Z2009 103),Z6412,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,Z4652,Z459,Z459⟩,⟨Z1310,Z5638,Z1310,Z1310⟩,⟨(R u44 Z2244 44),Z6590,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3536,Z7673,Z3536,Z3536⟩⟩,⟨⟨Z563,(R Z4862 u8 8),Z563,Z563⟩,⟨(R u93 Z1496 93),Z6070,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z6850,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4102,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z958 u20 20),Z5109,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1818,(R (R (R Z6305 u16 16) u80 80) u92 92),Z1818,Z1818⟩,⟨(R u56 Z2856 56),Z7341,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u102 Z288 102),Z4382,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1154,Z5437,Z1154,Z1154⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6454,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z3329,(R Z7490 u92 92),Z3329,Z3329⟩⟩,⟨⟨Z492,(R Z4751 u8 8),Z492,Z492⟩,⟨(R Z1356 u92 92),Z5768,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),Z6656,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3615,Z7742,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4923,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1528 93),Z6120,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1027 84),Z5151,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1834,(R (R Z6336 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u62 Z2965 62),(R (R Z7405 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z331,Z4445,Z331,Z331⟩,⟨Z1196,Z5510,Z1196,Z1196⟩,⟨Z2156,(R Z6496 u92 92),Z2156,Z2156⟩,⟨Z3388,(R (R Z7521 u64 64) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z510,(R Z4777 u8 8),Z510,Z510⟩,⟨Z1406,(R Z5986 u92 92),Z1406,Z1406⟩,⟨(R u45 Z2386 45),(R Z6730 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3651⟩,⟨⟨(R Z696 u46 46),Z4966,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6166 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2589 49),(R Z7067 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3991 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z721 u80 80),Z4973,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),Z6184,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),Z7082,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z141,Z4163,Z141,Z141⟩,⟨(R (R u84 Z1037 84) u92 92),Z5208,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1845,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1845,Z1845⟩,⟨(R u124 Z2987 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4474,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1201,Z5521,Z1201,Z1201⟩,⟨Z2180,(R Z6512 u92 92),Z2180,Z2180⟩,⟨Z3430,(R Z7530 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z522,(R Z4801 u8 8),Z522,Z522⟩,⟨(R Z1411 u92 92),Z5996,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2412 109),Z6766,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4032 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5014,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6230 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4215,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1099,Z5240,Z1099,Z1099⟩,⟨(R u102 Z1966 102),Z6388,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z402,Z4535,Z402,Z402⟩,⟨Z1254,Z5592,Z1254,Z1254⟩,⟨Z2230,Z6562,Z2230,Z2230⟩,⟨Z3496,(R Z7604 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z550,(R Z4832 u8 8),Z550,Z550⟩,⟨(R u93 Z1485 93),Z6038,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),Z6819,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z921 84),Z5090,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1786 u39 39),Z6280,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u103 Z2829 103),Z7310,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4332,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1139,Z5298,Z1139,Z1139⟩,⟨(R u103 Z2022 103),Z6426,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3309 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z471,(R Z4733 u8 8),Z471,Z471⟩,⟨Z1322,Z5666,Z1322,Z1322⟩,⟨(R u44 Z2253 44),(R Z6600 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3574,Z7682,Z3574,Z3574⟩⟩,⟨⟨(R u44 Z569 44),Z4904,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1501 29),Z6086,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),(R Z6880 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z970 84),Z5121,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1823 44),(R (R Z6312 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7376 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),Z4402,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1169,Z5454,Z1169,Z1169⟩,⟨(R u102 Z2071 102),Z6464,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3352,Z7498,Z3352,Z3352⟩⟩,⟨⟨Z499,(R Z4757 u8 8),Z499,Z499⟩,⟨Z1365,Z5958,Z1365,Z1365⟩,⟨(R u109 Z2324 109),Z6673,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3632,(R Z7790 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4930,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u126 126),Z6130,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2556 113),Z6954,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4009 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z746 u16 16),Z4984,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1628 u64 64),(R Z6192 u92 92),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2613 113),Z7089,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4171,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1042,Z5212,Z1042,Z1042⟩,⟨Z1851,Z6354,Z1851,Z1851⟩,⟨(R u63 Z3018 63),(R (R Z7418 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z343,Z4487,Z343,Z343⟩,⟨(R u56 Z1216 56),Z5527,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2185 u108 108),(R Z6528 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3458,Z7537,Z3458,Z3458⟩⟩,⟨⟨Z530,(R Z4807 u8 8),Z530,Z530⟩,⟨Z1419,Z6008,Z1419,Z1419⟩,⟨Z2435,(R Z6778 u64 64),Z2435,Z2435⟩,Z3739⟩⟩,⟨⟨⟨Z35,Z4055,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z5037,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨Z2734,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z189,Z4231,Z189,Z189⟩,⟨Z1108,Z5251,Z1108,Z1108⟩,⟨(R u102 Z1970 102),Z6396,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z406,Z4567,Z406,Z406⟩,⟨(R u93 Z1281 93),Z5602,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u108 108),Z6570,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3503,(R Z7641 u92 92),Z3503,Z3503⟩⟩,⟨⟨Z556,(R Z4843 u8 8),Z556,Z556⟩,⟨(R u93 Z1489 93),Z6052,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),(R Z6828 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4084,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z925 84),Z5096,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1791 u39 39),(R Z6292 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2843 56),Z7316,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z281,Z4350,Z281,Z281⟩,⟨Z1144,Z5421,Z1144,Z1144⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6436,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z3319,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z477,(R Z4738 u8 8),Z477,Z477⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨(R (R u44 Z2266 44) u60 60),Z6614,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3585,(R Z7706 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z579,Z4909,Z579,Z579⟩,⟨(R u29 Z1505 29),(R Z6100 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z6916 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z5132,Z988,Z988⟩,⟨(R u44 Z1827 44),(R (R Z6318 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2927 113),(R Z7396 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z317,Z4428,Z317,Z317⟩,⟨Z1181,Z5466,Z1181,Z1181⟩,⟨(R u109 Z2121 109),Z6476,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3359,(R Z7512 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z503,(R Z4763 u8 8),Z503,Z503⟩,⟨Z1375,(R (R Z5969 u16 16) u80 80),Z1375,Z1375⟩,⟨(R u109 Z2359 109),Z6690,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3639,Z7808,Z3639,Z3639⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4953,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z6146,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R Z6958 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z3975 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4021 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z767,Z4992,Z767,Z767⟩,⟨(R (R Z1632 u16 16) u64 64),Z6202,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R Z7136 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4202,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1070 93),Z5222,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),Z6362,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z3033 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z347,Z4515,Z347,Z347⟩,⟨(R u84 Z1232 84),Z5537,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨Z3464,(R Z7556 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z541,(R Z4815 u8 8),Z541,Z541⟩,⟨(R (R Z1439 u20 20) u60 60),Z6018,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6784 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z900,Z5060,Z900,Z900⟩,⟨(R Z1737 u38 38),Z6254,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2770 102),Z7209,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z232 65),Z4316,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1117,Z5261,Z1117,Z1117⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6404,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4572,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),Z5612,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u108 108),Z6584,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3527,Z7662,Z3527,Z3527⟩⟩,⟨⟨Z560,(R Z4853 u8 8),Z560,Z560⟩,⟨(R u93 Z1493 93),Z6062,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6842,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z5104,Z934,Z934⟩,⟨(R u103 Z1808 103),(R (R Z6300 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2850 56),Z7320,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z285,Z4374,Z285,Z285⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),(R Z6446 u64 64),(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,⟨Z3325,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z488,(R Z4744 u8 8),Z488,Z488⟩,⟨Z1353,Z5732,Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6624,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3596,(R Z7719 u92 92),Z3596,Z3596⟩⟩,⟨⟨Z593,Z4915,Z593,Z593⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6114,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2532 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1021 84),Z5142,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1831,(R (R Z6330 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2946,(R (R Z7401 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z328,Z4432,Z328,Z328⟩,⟨Z1191,Z5489,Z1191,Z1191⟩,⟨(R u44 Z2150 44),Z6488,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3380,(R Z7518 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z507,(R Z4772 u8 8),Z507,Z507⟩,⟨Z1383,Z5978,Z1383,Z1383⟩,⟨Z2382,Z6704,Z2382,Z2382⟩,⟨Z3645,Z7833,Z3645,Z3645⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4959,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6158,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2586 49),(R Z7030 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z5002,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6218,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7174,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u84 Z179 84),Z4208,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1083 93),Z5229,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6378,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u124 Z3079 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z392,Z4528,Z392,Z392⟩,⟨(R u84 Z1239 84),Z5566,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u44 Z2199 44),Z6554,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3489,(R Z7567 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z545,(R Z4821 u8 8),Z545,Z545⟩,⟨(R u29 Z1474 29),(R Z6028 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2496 49),(R Z6805 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u20 20),Z5067,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u102 Z1756 102),Z6270,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7303 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z264,Z4325,Z264,Z264⟩,⟨Z1132,Z5271,Z1132,Z1132⟩,⟨(R u103 Z2010 103),Z6414,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z460,Z4654,Z460,Z460⟩,⟨Z1311,Z5653,Z1311,Z1311⟩,⟨(R u44 Z2246 44),Z6592,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3538,Z7674,Z3538,Z3538⟩⟩,⟨⟨Z564,(R Z4863 u8 8),Z564,Z564⟩,⟨(R u93 Z1497 93),Z6078,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z6855 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4103,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z959 u20 20),Z5110,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1819,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1819,Z1819⟩,⟨(R u56 Z2859 56),(R Z7342 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u102 Z289 102),Z4383,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1155,Z5438,Z1155,Z1155⟩,⟨(R u103 Z2063 103),Z6456,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3335,Z7491,Z3335,Z3335⟩⟩,⟨⟨Z495,(R Z4753 u8 8),Z495,Z495⟩,⟨(R Z1357 u92 92),Z5769,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),Z6658,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3617,(R Z7747 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4924,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1529 93),Z6122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),(R Z6948 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1028 84),Z5152,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u44 Z1835 44),(R (R Z6340 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2970 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z332,Z4446,Z332,Z332⟩,⟨Z1197,Z5511,Z1197,Z1197⟩,⟨(R Z2161 u46 46),(R Z6498 u92 92),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3412,Z7522,Z3412,Z3412⟩⟩,⟨⟨Z511,(R Z4778 u8 8),Z511,Z511⟩,⟨(R Z1407 u92 92),(R Z5988 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6747 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3665⟩,⟨⟨Z715,Z4967,Z715,Z715⟩,⟨(R u93 Z1580 93),(R Z6168 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4006 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z722,Z4974,Z722,Z722⟩,⟨(R u93 Z1593 93),Z6186,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R Z7084 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4166,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5209,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1847,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1847,Z1847⟩,⟨(R u124 Z2988 124),(R (R Z7411 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z340,Z4475,Z340,Z340⟩,⟨Z1203,Z5522,Z1203,Z1203⟩,⟨Z2182,(R Z6516 u92 92),Z2182,Z2182⟩,⟨Z3451,Z7533,Z3451,Z3451⟩⟩,⟨⟨Z524,(R Z4802 u8 8),Z524,Z524⟩,⟨Z1412,Z5998,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6767,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5015,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6236 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z185,Z4216,Z185,Z185⟩,⟨Z1101,Z5241,Z1101,Z1101⟩,⟨(R u102 Z1967 102),Z6390,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4562,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1255 29),Z5593,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2232,Z6564,Z2232,Z2232⟩,⟨Z3498,(R Z7611 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z551,(R Z4833 u8 8),Z551,Z551⟩,⟨(R u93 Z1486 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),Z6821,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),Z5091,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1787 u39 39),Z6284,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2832 103),Z7311,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z275,Z4345,Z275,Z275⟩,⟨Z1140,Z5418,Z1140,Z1140⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6428,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R Z7463 u16 16) u80 80),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z472,(R Z4734 u8 8),Z472,Z472⟩,⟨Z1323,Z5667,Z1323,Z1323⟩,⟨(R u44 Z2255 44),Z6606,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3575,(R Z7684 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z573,Z4906,Z573,Z573⟩,⟨(R u29 Z1502 29),Z6092,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),(R Z6882 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z971 84),Z5122,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1824,(R (R Z6313 u16 16) u80 80),Z1824,Z1824⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7387 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z294,Z4403,Z294,Z294⟩,⟨Z1170,Z5457,Z1170,Z1170⟩,⟨(R u109 Z2110 109),Z6470,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3353,Z7499,Z3353,Z3353⟩⟩,⟨⟨Z500,(R Z4758 u8 8),Z500,Z500⟩,⟨Z1368,Z5960,Z1368,Z1368⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6676,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3633,(R Z7795 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4931,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z6132,Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z6955,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4010 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z747 u16 16),Z4985,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6194,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4172,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),Z5215,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6356,Z1854,Z1854⟩,⟨(R Z3023 u60 60),(R (R Z7419 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4493,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1228 84),Z5532,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2186 u108 108),Z6534,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3460,(R Z7538 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z531,(R Z4808 u8 8),Z531,Z531⟩,⟨Z1425,Z6012,Z1425,Z1425⟩,⟨(R u44 Z2440 44),(R (R Z6781 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5042,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1733 u38 38),Z6244,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7202,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z5252,Z1111,Z1111⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z6398 u64 64),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),Z4568,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5603,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),Z6572,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3505,Z7644,Z3505,Z3505⟩⟩,⟨⟨Z557,(R Z4844 u8 8),Z557,Z557⟩,⟨(R u93 Z1490 93),Z6054,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z6831 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,Z5097,Z926,Z926⟩,⟨(R u103 Z1796 103),(R (R Z6294 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 Z2844 56),Z7317,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u102 Z282 102),Z4351,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1145,Z5424,Z1145,Z1145⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6438,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z3320,(R (R Z7480 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z478,(R Z4739 u8 8),Z478,Z478⟩,⟨Z1343,Z5710,Z1343,Z1343⟩,⟨(R (R u44 Z2268 44) u60 60),Z6616,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3589,(R Z7707 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u44 Z580 44),Z4910,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1506 29),Z6106,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6918,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1016 84),Z5133,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1828,(R (R Z6320 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2933 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4429,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1183,Z5467,Z1183,Z1183⟩,⟨(R u109 Z2122 109),Z6478,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3372,(R Z7513 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z504,(R Z4769 u8 8),Z504,Z504⟩,⟨Z1376,(R (R Z5970 u16 16) u80 80),Z1376,Z1376⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6692,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3641,(R Z7811 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4954,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6148,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2577 49),(R Z6970 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),Z4995,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6204,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2626,(R Z7151 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z176,Z4203,Z176,Z176⟩,⟨(R u93 Z1076 93),Z5224,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z6364,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z3034 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z380,Z4516,Z380,Z380⟩,⟨(R u84 Z1233 84),Z5544,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u44 Z2193 44),Z6546,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3465,Z7558,Z3465,Z3465⟩⟩,⟨⟨Z542,(R Z4816 u8 8),Z542,Z542⟩,⟨(R u29 Z1468 29),Z6020,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4066,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,Z5062,Z901,Z901⟩,⟨(R u102 Z1749 102),Z6256,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u102 Z2779 102),(R Z7227 u92 92),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z244 u101 101),Z4317,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1119,Z5262,Z1119,Z1119⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z6408 u92 92),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4650,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z5632,Z1307,Z1307⟩,⟨Z2241,Z6586,Z2241,Z2241⟩,⟨Z3528,Z7663,Z3528,Z3528⟩⟩,⟨⟨Z561,(R Z4854 u8 8),Z561,Z561⟩,⟨(R u93 Z1494 93),Z6066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),(R Z6847 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z5105,Z936,Z936⟩,⟨(R u103 Z1809 103),(R (R Z6302 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u56 Z2852 56),Z7323,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u102 Z286 102),Z4378,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1149,Z5433,Z1149,Z1149⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z6448 u64 64),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z3327,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z489,(R Z4745 u8 8),Z489,Z489⟩,⟨(R Z1354 u92 92),Z5733,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6626 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3613,(R Z7723 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4916,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6116,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2549 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4146,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1022 84),Z5143,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u44 Z1832 44),(R (R Z6332 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u62 Z2952 62),(R (R Z7402 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z329,Z4442,Z329,Z329⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨(R u44 Z2151 44),(R Z6490 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3382,(R Z7519 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z508,(R Z4773 u8 8),Z508,Z508⟩,⟨Z1400,Z5980,Z1400,Z1400⟩,⟨(R u45 Z2383 45),(R Z6706 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3647⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4960,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1567 29),Z6160,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R Z7035 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4029 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,Z5005,Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7176,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u84 Z181 84),Z4210,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1095,Z5230,Z1095,Z1095⟩,⟨(R u102 Z1961 102),Z6382,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z3080 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z398,Z4531,Z398,Z398⟩,⟨Z1241,Z5567,Z1241,Z1241⟩,⟨Z2209,Z6556,Z2209,Z2209⟩,⟨Z3491,Z7576,Z3491,Z3491⟩⟩,⟨⟨Z546,(R Z4827 u8 8),Z546,Z546⟩,⟨(R u29 Z1475 29),Z6030,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2497 49),Z6809,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),Z5068,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z1757 102),Z6272,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u56 Z2791 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4326,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1133,Z5272,Z1133,Z1133⟩,⟨(R u103 Z2013 103),Z6416,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z465,Z4655,Z465,Z465⟩,⟨Z1316,Z5656,Z1316,Z1316⟩,⟨(R u44 Z2247 44),Z6594,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3540,(R Z7677 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z565,(R Z4883 u8 8),Z565,Z565⟩,⟨(R u93 Z1498 93),Z6080,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z6857,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z960 u20 20),Z5116,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1820 44),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7345 u92 92),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z290,Z4384,Z290,Z290⟩,⟨Z1158,Z5443,Z1158,Z1158⟩,⟨(R u103 Z2065 103),Z6458,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3337,Z7492,Z3337,Z3337⟩⟩,⟨⟨Z496,(R Z4754 u8 8),Z496,Z496⟩,⟨(R Z1359 u92 92),Z5774,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3618,(R Z7767 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4925,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1531 93),Z6124,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6949,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1031 84),Z5172,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1836 44),(R (R Z6342 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u124 Z2975 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4450,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1198,Z5514,Z1198,Z1198⟩,⟨Z2170,(R Z6500 u92 92),Z2170,Z2170⟩,⟨Z3417,Z7525,Z3417,Z3417⟩⟩,⟨⟨Z512,(R Z4779 u8 8),Z512,Z512⟩,⟨(R Z1408 u92 92),Z5990,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2395 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3670⟩,⟨⟨(R Z718 u80 80),Z4968,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3996 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30726 ok30726)
