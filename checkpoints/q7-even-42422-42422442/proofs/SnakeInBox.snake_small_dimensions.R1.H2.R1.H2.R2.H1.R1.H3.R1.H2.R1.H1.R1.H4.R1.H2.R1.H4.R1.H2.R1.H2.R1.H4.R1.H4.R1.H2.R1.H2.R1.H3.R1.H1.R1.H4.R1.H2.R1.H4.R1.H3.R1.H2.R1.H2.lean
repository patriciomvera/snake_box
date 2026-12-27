import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s24524 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918839888039215168) (lf 57349) (lf 57349)) (node (lf 127554691580068) (lf 954863182198456374) (lf 127554691580068) (lf 127554691580068)) (node (lf 15101206729) (lf 1153003977911222292) (lf 15101206729) (lf 15101206729)) (lf 2023607)) (node (node (lf 900812293645844612) (lf 9297942725255005323292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3557072917) (lf 1062934733338279944) (lf 3557072917) (lf 3557072917)) (node (lf 14564384981) (lf 1098968476816900132) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 117108525670533) (lf 7896107275837910876200) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559221) (lf 1098968479434702884) (lf 12953559221) (lf 12953559221)) (node (lf 876611) (lf 8560262142076933308496) (lf 876611) (lf 876611)) (lf 3359063)) (node (node (lf 29140078370853) (lf 8264961095818015064110) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 8707601867903835865096) (lf 57729796874249) (lf 57729796874249)) (lf 1071986469458493610) (lf 963856087936163868))) (node (node (node (lf 729663413244969092) (lf 963880277192015907) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926403915789) (lf 7822338327135587500096) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531272257522515988) (lf 8560262109091584475156) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17248887001)) (node (node (lf 95118293049483) (lf 7822284264148849655836) (lf 95118293049483) (lf 95118293049483)) (node (lf 7986405399) (lf 1071941932861472780) (lf 7986405399) (lf 7986405399)) (node (lf 1810587) (lf 1153040262869221412) (lf 1810587) (lf 1810587)) (lf 3227941)) (node (node (lf 118209782145159) (lf 6715425585324827770924) (lf 118209782145159) (lf 118209782145159)) (node (lf 516143) (lf 135250333057072) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1153052362060709992) (lf 7315726437) (lf 7315726437)) (lf 3539297)) (node (node (lf 8412526037914533249156) (lf 7896161322331974303790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399305) (lf 8560226073697495678984) (lf 14027399305) (lf 14027399305)) (lf 1067481769849749676) (lf 1134999476013858856))) (node (node (node (lf 1220741) (lf 1008922875703066708) (lf 1220741) (lf 1220741)) (node (lf 61026184060943) (lf 9298167929425630068808) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 891795194289455126) (lf 65426915254295) (lf 65426915254295)) (lf 1153060608667254972)) (node (node (lf 11745222795) (lf 9298167905236374257692) (lf 11745222795) (lf 11745222795)) (node (lf 532533) (lf 738675560972320788) (lf 532533) (lf 532533)) (node (lf 14832738461) (lf 1153040263003439142) (lf 14832738461) (lf 14832738461)) (lf 3178809)) (node (node (lf 729097) (lf 864785691690139692) (lf 729097) (lf 729097)) (node (lf 13758963845) (lf 1098992668690514000) (lf 13758963845) (lf 13758963845)) (lf 7047274567) (lf 3277175)) (node (node (lf 127005875298439) (lf 8265006135112823734324) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124497688531386380) (lf 1153011673955860492) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7047094321) (lf 819750800632234030))) (node (node (node (lf 13355786375) (lf 6420241642551826022428) (lf 13355786375) (lf 13355786375)) (node (lf 4362477615) (lf 1135030259721961550) (lf 4362477615) (lf 4362477615)) (node (lf 8191327264458147414166) (lf 1153049058022850582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 10109185075051545919507) (lf 7895990182247599030312) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1564827) (lf 891797948437413910) (lf 1564827) (lf 1564827)) (node (lf 193520556769360) (lf 1108015258624950320) (lf 193520556769360) (lf 193520556769360)) (lf 3260743)) (node (node (lf 157236471513102) (lf 9298122878036193493036) (lf 157236471513102) (lf 157236471513102)) (node (lf 98531217821735768159698950) (lf 1108015258960576620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15503777959) (lf 774704902311346204)) (node (node (lf 57727112241161) (lf 9298167918430513791028) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 6125057700878335901710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980549813) (lf 963869282075697204)))) (node (node (node (node (lf 548875) (lf 954868685058244672) (lf 548875) (lf 548875)) (node (lf 127554691563656) (lf 8265096208204882935862) (lf 127554691563656) (lf 127554691563656)) (node (lf 14430150867) (lf 7674584206371291693076) (lf 14430150867) (lf 14430150867)) (lf 16577880247)) (node (node (lf 13624254603) (lf 8264952078723155656732) (lf 13624254603) (lf 13624254603)) (node (lf 99517816152213) (lf 140747891343368) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493385) (lf 7969885242734605287460) (lf 123709622493385) (lf 123709622493385)) (lf 3440925)) (node (node (lf 954862087519248530) (lf 9298077839840896450600) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058221) (lf 972868789379727398) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 9076861048134287851600) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 7822284274044454305838) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1153012773199069192) (lf 14027399367) (lf 14027399367)) (lf 8389500973) (lf 1134992876326379548))) (node (node (node (lf 2483101701) (lf 1135017065582231619) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 954868679756595264) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916693) (lf 1153055654958497812) (lf 14295916693) (lf 14295916693)) (lf 140753999036632)) (node (node (lf 11611119757) (lf 900805692616146972) (lf 11611119757) (lf 11611119757)) (node (lf 855784546461073558) (lf 738675560569667598) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 1153049058962374692) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 963870385950048390) (lf 7822230229749414133804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292335) (lf 1044943975603830854) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1153056760375722092) (lf 7852564517) (lf 7852564517)) (lf 3309929)) (node (node (lf 88858040197222780681601030) (lf 9298167915131978907694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906121) (lf 1153040260990173192) (lf 128107668906121) (lf 128107668906121)) (lf 7449731119) (lf 819749701120606252))) (node (node (node (lf 1543577607) (lf 1135024762163740739) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 1135019264605536332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103366625961301253300994070) (lf 1062931982679670806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140753999085758)) (node (node (lf 1171597) (lf 7084324435803647606824) (lf 1171597) (lf 1171597)) (node (lf 516157) (lf 936833944576983060) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 1062958370958917680) (lf 6510338127) (lf 6510338127)) (lf 3440955)) (node (node (lf 1286173) (lf 9298023798844391161900) (lf 1286173) (lf 1286173)) (node (lf 125358554317000) (lf 1044953871208480856) (lf 125358554317000) (lf 125358554317000)) (lf 7986798663) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 7822338320538517733428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832771277) (lf 1153030365653811212) (lf 14832771277) (lf 14832771277)) (lf 16577896691) (lf 900815593925050414))) (node (node (node (lf 11208417415) (lf 7379472334386467536924) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 130852286586990) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 747687701318516772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 12013723795) (lf 7379517376979811090472) (lf 12013723795) (lf 12013723795)) (node (lf 855787295240175770) (lf 1062934734277804054) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 17248821469) (lf 7969930297422576746566) (lf 17248821469) (lf 17248821469)) (lf 3457353)) (node (node (lf 15101075613) (lf 7527082325669036064814) (lf 15101075613) (lf 15101075613)) (node (lf 126457260597382) (lf 666607514862911496) (lf 126457260597382) (lf 126457260597382)) (lf 13282128667113555558440) (lf 819744752848519196)) (node (node (lf 2751766537) (lf 7822284278442500816950) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929432590) (lf 7969732108252646506510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104664461525) (lf 1135006070465912884)))) (node (node (node (node (lf 1204357) (lf 1008911880586788928) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 9298167919530025418806) (lf 15772000427) (lf 15772000427)) (node (lf 14430134419) (lf 891794094777827348) (lf 14430134419) (lf 14430134419)) (lf 16577896681)) (node (node (lf 42333143932933) (lf 7527091322972686172188) (lf 42333143932933) (lf 42333143932933)) (node (lf 1098981675319574692) (lf 738675560435449868) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008925627905638600) (lf 8560226089090658467876) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3359007)) (node (node (lf 450583) (lf 9298167911833444024360) (lf 450583) (lf 450583)) (node (lf 16980091053) (lf 1107976778201088038) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 8781695132953935151192) (lf 1925351) (lf 1925351)) (lf 3490139)) (node (node (lf 99517145063557) (lf 900815588220796974) (lf 99517145063557) (lf 99517145063557)) (node (lf 119311039013063) (lf 1062924286098276360) (lf 119311039013063) (lf 119311039013063)) (lf 139104127639725) (lf 819747494782369827))) (node (node (node (lf 9463472261) (lf 1008918473160097859) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 7896161332227578953792) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443482325) (lf 7305649325995941199894) (lf 16443482325) (lf 16443482325)) (lf 1711436586065756268)) (node (node (lf 112710479093893) (lf 8265060165114212745244) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220062870) (lf 936833944174329870) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 1153056755543883812) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 188437) (lf 7084369473998944649260) (lf 188437) (lf 188437)) (node (lf 1441187619047702576) (lf 1107994370387132486) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638241445) (lf 3457393)) (node (node (lf 100617059377319) (lf 819754093462863924) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772262603) (lf 9076861008551869251592) (lf 15772262603) (lf 15772262603)) (lf 7449976937) (lf 94568939372588))) (node (node (node (lf 2617368583) (lf 6420223628153316507676) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 8265105227498765598796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881991) (lf 7969885235038023893014) (lf 122610110881991) (lf 122610110881991)) (lf 2105597)) (node (node (lf 1712271) (lf 8264916056523206393896) (lf 1712271) (lf 1712271)) (node (lf 417835) (lf 1044920335634071572) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 140751447654448) (lf 15101321431) (lf 15101321431)) (lf 3375425)) (node (node (lf 156134677913620) (lf 7822338316140471222316) (lf 156134677913620) (lf 156134677913620)) (node (lf 125358554316932) (lf 140751985139800) (lf 125358554316932) (lf 125358554316932)) (lf 16577798375) (lf 3441021)) (node (node (lf 2751782949) (lf 954862082686828596) (lf 2751782949) (lf 2751782949)) (node (lf 15906611405) (lf 1153040261258608652) (lf 15906611405) (lf 15906611405)) (lf 13724904574675183108148) (lf 819754099167117364))) (node (node (node (lf 1122313) (lf 8264916049926136627228) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 698140414741495816) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 8560036937906308562980) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 1946329093) (lf 8264961092519480180776) (lf 1946329093) (lf 1946329093)) (node (lf 4362575901) (lf 747687708499165220) (lf 4362575901) (lf 4362575901)) (node (lf 17248821457) (lf 8707836089169320017990) (lf 17248821457) (lf 17248821457)) (lf 3539277)) (node (node (lf 319523) (lf 8264952088618760306734) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 675614714117668872) (lf 48933703852103) (lf 48933703852103)) (lf 15638241449) (lf 900805692213190684)) (node (node (lf 7046832169) (lf 900819986267308086) (lf 7046832169) (lf 7046832169)) (node (lf 5436465225) (lf 1153011674090078222) (lf 5436465225) (lf 5436465225)) (lf 2023543) (lf 918834384642531382)))) (node (node (node (node (lf 1335431) (lf 918844280247222339) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 7896107289032050409536) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327403610195) (lf 1153030366190682132) (lf 64327403610195) (lf 64327403610195)) (lf 16577798361)) (node (node (lf 9887797121270128132100) (lf 9297978754052024352796) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098981675319459988) (lf 936833944040112140) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1558312547588390986) (lf 9076734923155465437220) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 3490079)) (node (node (lf 5838659603) (lf 783720898397323308) (lf 5838659603) (lf 5838659603)) (node (lf 4362592303) (lf 127553751547952) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1153051261475323992) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 125906229436549) (lf 954858784151945262) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125705) (lf 8560181037701221892104) (lf 119310502125705) (lf 119310502125705)) (lf 130307497500845) (lf 918826693899681832))) (node (node (node (lf 10000375941) (lf 117653516173379) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349391) (lf 9298122889031309770816) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 1153011674626949142) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 1171471) (lf 1008892084881047580) (lf 1171471) (lf 1171471)) (node (lf 4362526761) (lf 1071941932995690510) (lf 4362526761) (lf 4362526761)) (node (lf 14832804045) (lf 1107976775717486630) (lf 14832804045) (lf 14832804045)) (lf 3359023)) (node (node (lf 729111) (lf 7896026213243641315372) (lf 729111) (lf 729111)) (node (lf 581699) (lf 1044949473161969744) (lf 581699) (lf 581699)) (lf 2007269) (lf 3228021)) (node (node (lf 127004935774343) (lf 7379562419573154644020) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 7305649320498383061004) (lf 1679437) (lf 1679437)) (lf 7449747505) (lf 1008900880973791267))) (node (node (node (lf 4765048839) (lf 7527028272577902870556) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 1008922871206674510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 8560262110191096102934) (lf 135804116164807) (lf 135804116164807)) (lf 2105537)) (node (node (lf 1712265) (lf 7379481348182792060968) (lf 1712265) (lf 1712265)) (node (lf 1548459) (lf 140747891441684) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 1108004263508508720) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 14832345237) (lf 1008900880974069804) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821735768226848834) (lf 1099005862830047336) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16040911047) (lf 3383707)) (node (node (lf 26940786663433) (lf 8265096207105371308084) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523106831) (lf 6124994650483552600078) (lf 44535523106831) (lf 44535523106831)) (lf 139104664576213) (lf 918833285130903604))) (node (node (node (lf 13490004103) (lf 7527055294175667142684) (lf 13490004103) (lf 13490004103)) (node (lf 16308920467) (lf 891797947497889800) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 972867685371478052) (lf 5973385289) (lf 5973385289)) (lf 3326217)) (node (node (lf 46732801187861) (lf 7896071247040891846696) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 1044925283906158628) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 1153049061244076102) (lf 827459) (lf 827459)) (lf 3375445)) (node (node (lf 1368227) (lf 7527091332868290822190) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 6125057697579801018376) (lf 48933166964745) (lf 48933166964745)) (lf 15906726091) (lf 918820090991370268)) (node (node (lf 128104447402149) (lf 918834384776822838) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223433) (lf 9076861011850404134926) (lf 6510223433) (lf 6510223433)) (lf 16577880279) (lf 1135007172595253302))))) (node (node (node (node (node (lf 90117) (lf 918839882200670272) (lf 90117) (lf 90117)) (node (lf 1044928033423917192) (lf 1008906378532208694) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123159329734856) (lf 6125057704176870785044) (lf 123159329734856) (lf 123159329734856)) (lf 16577781975)) (node (node (lf 1006739467) (lf 7084360458003596869660) (lf 1006739467) (lf 1006739467)) (node (lf 7852171301) (lf 1071941932593037320) (lf 7852171301) (lf 7852171301)) (node (lf 123709622509769) (lf 1107975676205858852) (lf 123709622509769) (lf 123709622509769)) (lf 3424531)) (node (node (lf 117110136348821) (lf 8265042157312772997160) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559213) (lf 91269867372582) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 8707836094666878156880) (lf 942147) (lf 942147)) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 9297978763947629002798) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745161) (lf 1153011673687425032) (lf 57730333745161) (lf 57730333745161)) (lf 1941613) (lf 1008895937198424092))) (node (node (node (lf 1089541) (lf 963880277192015939) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 7896125303430559924288) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12544308436063486623764) (lf 1153040261795479572) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 140753999134952)) (node (node (lf 112711552835723) (lf 7896071240443822080028) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633159703) (lf 1107970729880502284) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 8781695104366632828964) (lf 1827027) (lf 1827027)) (lf 3260709)) (node (node (lf 100065692762246) (lf 7084360466799689891884) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953575607) (lf 17181138992) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 9076870070726705397868) (lf 7852597349) (lf 7852597349)) (lf 3162467)) (node (node (lf 8412526040113556504708) (lf 9298113871936450363438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143177) (lf 1153035862943596552) (lf 15638143177) (lf 15638143177)) (lf 1135037413930401964) (lf 783720904101576748))) (node (node (node (lf 1351813) (lf 1008922871206674499) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 954875276826361932) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 936831191234248726) (lf 65426781003847) (lf 65426781003847)) (lf 1139544861982818492)) (node (node (lf 11745222791) (lf 6420241649148895789096) (lf 11745222791) (lf 11745222791)) (node (lf 434217) (lf 747682760227078164) (lf 434217) (lf 434217)) (node (lf 16980353181) (lf 9076861025044543668262) (lf 16980353181) (lf 16980353181)) (lf 3211577)) (node (node (lf 1286299) (lf 7822284272944942678060) (lf 1286299) (lf 1286299)) (node (lf 14295834757) (lf 1107999867945271376) (lf 14295834757) (lf 14295834757)) (lf 7047274535) (lf 3342711)) (node (node (lf 6715398561535624495238) (lf 9298023803242437673012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027432139) (lf 936825693676109836) (lf 14027432139) (lf 14027432139)) (lf 1657385143260282928) (lf 864786796906020910))) (node (node (node (lf 10134610055) (lf 6641602571436743295004) (lf 10134610055) (lf 10134610055)) (node (lf 3288703017) (lf 9298122900026426048596) (lf 3288703017) (lf 3288703017)) (node (lf 9076798002144061571222) (lf 9076861016248450646038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 10134659219) (lf 8264925063722461151272) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 936833944711200790) (lf 1466539) (lf 1466539)) (node (lf 15101321425) (lf 140753326932016) (lf 15101321425) (lf 15101321425)) (lf 3293511)) (node (node (lf 1288081174635397134) (lf 9298167914032467279916) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 127008023060679) (lf 140753327317100) (lf 127008023060679) (lf 127008023060679)) (lf 9076870068535266164902) (lf 783712101566103580)) (node (node (lf 3288670245) (lf 7379562420672666271798) (lf 3288670245) (lf 3288670245)) (node (lf 100948774286038799349235726) (lf 738668407435853838) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443547861) (lf 1008905283517022260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756505152) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 9298113876334496874550) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 8560027921910960783380) (lf 16309199059) (lf 16309199059)) (lf 16577781975)) (node (node (lf 7453250302387237781643) (lf 9297969746852769595420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996881045) (lf 698136016963354636) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 8560181053094384680996) (lf 15101272277) (lf 15101272277)) (lf 3473693)) (node (node (lf 954862087049461892) (lf 963862685006020648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058205) (lf 1044926383417786406) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1153051260938453072) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 99517413531813) (lf 7896071250339426730030) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 891787497708060680) (lf 14564270279) (lf 14564270279)) (lf 7315497005) (lf 774711505823563816))) (node (node (node (lf 1409392645) (lf 112155421147203) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 963875879145553984) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007239381) (lf 1153056754470141972) (lf 134705007239381) (lf 134705007239381)) (lf 140753864818904)) (node (node (lf 13758603405) (lf 8265042150715703230492) (lf 13758603405) (lf 13758603405)) (node (lf 1107989974220161190) (lf 747682759824424974) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 9076861023945032040484) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 117659959222406) (lf 7896017206044386557996) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564855) (lf 1062958374113345606) (lf 1564855) (lf 1564855)) (lf 15906709733) (lf 3342697)) (node (node (lf 88859811084653856798556166) (lf 7084369478396991160372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769480) (lf 8707908112678497615880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943791) (lf 864785697394393132))) (node (node (node (lf 2617319431) (lf 1135030262339436640) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 7896161338824648720460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215151126) (lf 1071939182068629526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140753998954686)) (node (node (lf 14026924173) (lf 7379472340983537303592) (lf 14026924173) (lf 14026924173)) (node (lf 499755) (lf 936830094608564244) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1107994367903711280) (lf 794719) (lf 794719)) (lf 3473723)) (node (node (lf 33537050976269) (lf 7527172396562072010796) (lf 33537050976269) (lf 33537050976269)) (node (lf 116561924391044) (lf 1062968269717995608) (lf 116561924391044) (lf 116561924391044)) (lf 7986798631) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 7896125296833490157620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906513101) (lf 8707800028486463782924) (lf 15906513101) (lf 15906513101)) (lf 1108019665060905138) (lf 95668451000366))) (node (node (node (lf 13355901063) (lf 7527046286976412385308) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 698134917183275016) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 7527091329569755938856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1071941933532561430) (lf 1548349) (lf 1548349)) (node (lf 141302345441489) (lf 8560226107782356140102) (lf 141302345441489) (lf 141302345441489)) (lf 3391821)) (node (node (lf 1843393) (lf 810743595673223214) (lf 1843393) (lf 1843393)) (node (lf 1035945575462789254) (lf 7674512142180183867400) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15638257865) (lf 819740898585133084)) (node (node (lf 7046766629) (lf 7896071254737473241142) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 8560027918612425900046) (lf 1712209) (lf 1712209)) (lf 139104664461493) (lf 864791194952532022)))) (node (node (node (node (lf 1335429) (lf 1008911876090257472) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 7527172407557188288576) (lf 11745452171) (lf 11745452171)) (node (lf 16309182611) (lf 972858889278455828) (lf 16309182611) (lf 16309182611)) (lf 16577896665)) (node (node (lf 42334217805837) (lf 819740899323330588) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319574676) (lf 747682759690207244) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778323) (lf 8707800041680603316260) (lf 778323) (lf 778323)) (lf 3408159)) (node (node (lf 712727) (lf 6641611587432091074604) (lf 712727) (lf 712727)) (node (lf 16980091037) (lf 108862053597232) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1153049062452035672) (lf 1990887) (lf 1990887)) (lf 3539291)) (node (node (lf 125906229469349) (lf 7896107279136445759534) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035271) (lf 140746615554056) (lf 128107132035271) (lf 128107132035271)) (lf 130307900154029) (lf 819747502097350696))) (node (node (node (lf 10000343173) (lf 1135019267223158860) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 8265096213702441074752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832803989) (lf 7674584207470803320854) (lf 14832803989) (lf 14832803989)) (lf 14020088513050675347516)) (node (node (lf 112711552835717) (lf 9298077833243826683932) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 972862741193359374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1044926379994775590) (lf 15101305037) (lf 15101305037)) (lf 3375405)) (node (node (lf 5972877333) (lf 7379517379178834346028) (lf 5972877333) (lf 5972877333)) (node (lf 17248559295) (lf 140750777180230) (lf 17248559295) (lf 17248559295)) (lf 16443613413) (lf 3482023)) (node (node (lf 96218610196615) (lf 7896026217641687826484) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 6051207673089068548108) (lf 13758980235) (lf 13758980235)) (lf 7449976881) (lf 954857689941966892))) (node (node (node (lf 4764852231) (lf 6641584557038233780252) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 9298122895628379537484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 1153030366324899862) (lf 135804250415303) (lf 135804250415303)) (lf 17249050849)) (node (node (lf 1155209) (lf 9297933724652820332584) (lf 1155209) (lf 1155209)) (node (lf 11585104751533025017898) (lf 1062934734143586324) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843423) (lf 1044953867785797680) (lf 1843423) (lf 1843423)) (lf 3408193)) (node (node (lf 156134677913612) (lf 8265060173910305767468) (lf 156134677913612) (lf 156134677913612)) (node (lf 1630279) (lf 140751984877656) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 3473789)) (node (node (lf 22542605918217) (lf 963869282075787316) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480269) (lf 9076861010750892507148) (lf 15906480269) (lf 15906480269)) (lf 16980549875) (lf 864790095440904244))) (node (node (node (lf 4899282953) (lf 6641611578635998052380) (lf 4899282953) (lf 4899282953)) (node (lf 16308936883) (lf 738675560167014408) (lf 16308936883) (lf 16308936883)) (node (lf 6510288983) (lf 1153012775078117412) (lf 6510288983) (lf 6510288983)) (lf 3178761)) (node (node (lf 3557007381) (lf 9297978760649094119464) (lf 3557007381) (lf 3557007381)) (node (lf 8389140541) (lf 90170355744804) (lf 8389140541) (lf 8389140541)) (node (lf 9445746397716005191888) (lf 1153040265150922822) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359055)) (node (node (lf 352291) (lf 9297969756748374245422) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 7969669054559328321544) (lf 57729796874311) (lf 57729796874311)) (lf 15638012073) (lf 900809546141335580)) (node (node (lf 57727649128457) (lf 7896107283534492270646) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223439) (lf 747675606690611214) (lf 6510223439) (lf 6510223439)) (lf 1684411689229664310) (lf 100060793167926)))) (node (node (node (node (lf 1204363) (lf 109962102161480) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8265042170506912530496) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369429) (lf 7969930269934786052116) (lf 48933972369429) (lf 48933972369429)) (lf 17248985321)) (node (node (lf 10537246859) (lf 7379562406379015110684) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 972862741059141644) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 1153035864822644772) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 3691175943) (lf 7822203208151649861676) (lf 3691175943) (lf 3691175943)) (node (lf 532543) (lf 129752774836272) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1153055659521900632) (lf 1990819) (lf 1990819)) (lf 3473761)) (node (node (lf 6641602578041397330052) (lf 963865983540903982) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 8707754990291166740488) (lf 128106595147913) (lf 128106595147913)) (lf 139104127393965) (lf 963862690173468712))) (node (node (node (lf 11074117765) (lf 123151745400899) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 9298167925027583557696) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587207) (lf 747680004737122326) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609204256988)) (node (node (lf 5301723147) (lf 1134992876326469660) (lf 5301723147) (lf 5301723147)) (node (lf 532535) (lf 1107970730014720014) (lf 532535) (lf 532535)) (node (lf 16980353237) (lf 140748628820006) (lf 16980353237) (lf 16980353237)) (lf 3408175)) (node (node (lf 172041) (lf 8264961094718503436332) (lf 172041) (lf 172041)) (node (lf 614467) (lf 1062963871671484496) (lf 614467) (lf 614467)) (lf 16443547813) (lf 3277173)) (node (node (lf 100617059360903) (lf 7527136372163099492404) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162573) (lf 7674584201973245181964) (lf 59928820162573) (lf 59928820162573)) (lf 7315726417) (lf 1008900885470511148))) (node (node (node (lf 9597689991) (lf 756690504540028956) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 1135023662652096590) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068439) (lf 8707836062781040951318) (lf 135804653068439) (lf 135804653068439)) (lf 17248821441)) (node (node (lf 114358739894408) (lf 7527055300772736909352) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548443) (lf 738675561106538518) (lf 1548443) (lf 1548443)) (node (lf 1585320401457315920) (lf 140751984590896) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 1135001672419491884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98530627489893313900199942) (lf 1108013062084804712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911015) (lf 756694358065217564)) (node (node (lf 57727649128487) (lf 9298113875234985246772) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 675618012652552206) (lf 61028331806735) (lf 61028331806735)) (lf 139104664576181) (lf 98966985883700))) (node (node (node (lf 11342520453) (lf 783712102304301084) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 936833943771676680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 1044925280483147812) (lf 6510288969) (lf 6510288969)) (lf 3178765)) (node (node (lf 99516339626131) (lf 8265006128515753967656) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009373) (lf 1044925281758674980) (lf 4094009373) (lf 4094009373)) (node (lf 942183) (lf 9076861042636729712710) (lf 942183) (lf 942183)) (lf 3391829)) (node (node (lf 1400995) (lf 819750794927980590) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 738665108900970504) (lf 57729259986953) (lf 57729259986953)) (lf 15906726059) (lf 85767142006812)) (node (node (lf 128104447402121) (lf 7896125297933001785398) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085556937) (lf 675621311187435540) (lf 123709085556937) (lf 123709085556937)) (lf 16577880247) (lf 1135007169977540662))))) (node (node (node (node (node (lf 548869) (lf 105564055650368) (lf 548869) (lf 548869)) (node (lf 1044928033423917192) (lf 1135007169977630774) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 738671705970737172) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 5033271307) (lf 7527082315773431414812) (lf 5033271307) (lf 5033271307)) (node (lf 7852171285) (lf 1098963530357309448) (lf 7852171285) (lf 7852171285)) (node (lf 15101272279) (lf 140748494602276) (lf 15101272279) (lf 15101272279)) (lf 3375389)) (node (node (lf 810733704834072708) (lf 7822338313941447966760) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559197) (lf 891803996086911014) (lf 12953559197) (lf 12953559197)) (node (lf 548899) (lf 1153040265822011472) (lf 548899) (lf 548899)) (lf 3539287)) (node (node (lf 88255274414894044227608610) (lf 7527136368864564609070) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12101532535098593321030) (lf 747672308155727880) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 7315693645) (lf 1008892084880957468))) (node (node (node (lf 872488965) (lf 1008916274136809539) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 8265060184905422045248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564368595) (lf 9003074038853966594068) (lf 14564368595) (lf 14564368595)) (lf 140753999134936)) (node (node (lf 10537246853) (lf 8265006121918684200988) (lf 10537246853) (lf 10537246853)) (node (lf 100617327796375) (lf 140747891376140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 9003056033251550101540) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 117657878806662) (lf 7527082324569524437036) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953575599) (lf 936857584546742342) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 1153052362329145452) (lf 7047258149) (lf 7047258149)) (lf 3178857)) (node (node (lf 1368103) (lf 8265105211006091182126) (lf 1368103) (lf 1368103)) (node (lf 14564270217) (lf 8560262102494514708488) (lf 14564270217) (lf 14564270217)) (lf 1135037413527748780) (lf 810742494416699427))) (node (node (node (lf 1105927) (lf 1135023662652096579) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 963882476215320652) (lf 34637770711055) (lf 34637770711055)) (node (lf 65427317907527) (lf 972859988790083606) (lf 65427317907527) (lf 65427317907527)) (lf 17249001711)) (node (node (lf 95667109314694) (lf 6641602578033813061672) (lf 95667109314694) (lf 95667109314694)) (node (lf 532521) (lf 85222083657748) (lf 532521) (lf 532521)) (node (lf 1826911) (lf 972886377069330480) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1269907) (lf 7896071249239915102252) (lf 1269907) (lf 1269907)) (node (lf 15369674957) (lf 140751448268880) (lf 15369674957) (lf 15369674957)) (lf 7449927751) (lf 3449251)) (node (node (lf 8486322024707362447522) (lf 900818886755680308) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906480331) (lf 972854491231944716) (lf 15906480331) (lf 15906480331)) (lf 1990771) (lf 864786790463569966))) (node (node (node (lf 11208351879) (lf 6715389547731715719196) (lf 11208351879) (lf 11208351879)) (node (lf 4362477613) (lf 9298167937122211463254) (lf 4362477613) (lf 4362477613)) (node (lf 9076770979996205891734) (lf 1153051257046138902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 12013707411) (lf 9297942731852075089960) (lf 12013707411) (lf 12013707411)) (node (lf 1466523) (lf 972862741730230294) (lf 1466523) (lf 1466523)) (node (lf 15101305049) (lf 140753461166128) (lf 15101305049) (lf 15101305049)) (lf 3342663)) (node (node (lf 1581213) (lf 6715425586424339398702) (lf 1581213) (lf 1581213)) (node (lf 126458200129735) (lf 1108016360619688046) (lf 126458200129735) (lf 126458200129735)) (lf 1908841) (lf 810737553593761820)) (node (node (lf 26940786647049) (lf 7527136373262611120182) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364581849158054887438) (lf 7305649321597894688782) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16443547829) (lf 1008905279020490804)))) (node (node (node (node (lf 1106053) (lf 963875884313002048) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 8265105215404137693238) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 8707601874500905631764) (lf 14295916691) (lf 14295916691)) (lf 16577650871)) (node (node (lf 1155085) (lf 7084369465202851627036) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 698139315498287116) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 1153030367264423972) (lf 14564368585) (lf 14564368585)) (lf 3490077)) (node (node (lf 954862087519248516) (lf 1008898681950814248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091061) (lf 1062940781927301158) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1153055658985029712) (lf 1990885) (lf 1990885)) (lf 3440987)) (node (node (lf 95119098552453) (lf 8265006131814288850990) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012103) (lf 972852292208689160) (lf 15638012103) (lf 15638012103)) (lf 68726792233005) (lf 783718705078321192))) (node (node (node (lf 2483134469) (lf 954875276826345539) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 1008911876090347584) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449557) (lf 6125057705276382412822) (lf 16443449557) (lf 16443449557)) (lf 1024123)) (node (node (lf 13758734477) (lf 918820091125661724) (lf 13758734477) (lf 13758734477)) (node (lf 1107989974220161174) (lf 85221681004558) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 1153051257985663012) (lf 1663131) (lf 1663131)) (lf 3260711)) (node (node (lf 963870385950048390) (lf 8264952087519248678956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 1071965573368102982) (lf 1564847) (lf 1564847)) (lf 16443580645) (lf 3285391)) (node (node (lf 88859811120682653817520134) (lf 7379517383576880857140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8781695088973470040072) (lf 1663051) (lf 1663051)) (lf 16040911023) (lf 900814494413422636))) (node (node (node (lf 4764803079) (lf 1135030259721961539) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971431) (lf 8265096220299510841420) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748167) (lf 1107967979624464406) (lf 119311441748167) (lf 119311441748167)) (lf 140753462083774)) (node (node (lf 1171593) (lf 7527046293573482151976) (lf 1171593) (lf 1171593)) (node (lf 516147) (lf 972862741596012564) (lf 516147) (lf 516147)) (node (lf 778327) (lf 140750776483888) (lf 778327) (lf 778327)) (lf 3506491)) (node (node (lf 1279055281468375052) (lf 7822320301741961707564) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 125358017413252) (lf 1071975468972752984) (lf 125358017413252) (lf 125358017413252)) (lf 6912794663) (lf 3391869)) (node (node (lf 1384489) (lf 8265060178308352278580) (lf 1384489) (lf 1384489)) (node (lf 14027432077) (lf 1153035863212032012) (lf 14027432077) (lf 14027432077)) (lf 2007157) (lf 1008901980485607470))) (node (node (node (lf 13356032135) (lf 7822194192156302082076) (lf 13356032135) (lf 13356032135)) (node (lf 3691405331) (lf 698136016694919176) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348821) (lf 7674593222366639472676) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 1220629) (lf 819747496393097256) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 1107970730551590934) (lf 4362575925) (lf 4362575925)) (node (lf 15101272273) (lf 1153035867104346182) (lf 15101272273) (lf 15101272273)) (lf 3457357)) (node (node (lf 15033958556) (lf 7822230230848925761582) (lf 15033958556) (lf 15033958556)) (node (lf 126458200121478) (lf 7969660047360073564168) (lf 126458200121478) (lf 126458200121478)) (lf 15638257833) (lf 864780749122306076)) (node (node (lf 57727112224777) (lf 8265006136212335362102) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412365) (lf 8781388847497343172622) (lf 53331750412365) (lf 53331750412365)) (lf 139104664330421) (lf 864791188510081078)))) (node (node (node (node (lf 1138823) (lf 1135012670153392192) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 900825483825446976) (lf 15772016811) (lf 15772016811)) (node (lf 1089988771796639890) (lf 1044916484390125588) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17249001705)) (node (node (lf 9887652997285959254020) (lf 7896026204447548293148) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098977826827436180) (lf 85221546786828) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778315) (lf 8781587017975575740452) (lf 778315) (lf 778315)) (lf 3440927)) (node (node (lf 5838921751) (lf 6715398563727063498796) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 114359611818032) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8781713147352444665944) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 99517413499013) (lf 8265042160611307880494) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 7674737322161552801800) (lf 114912455614601) (lf 114912455614601)) (lf 139104127590605) (lf 864783498371137576))) (node (node (node (lf 11074084997) (lf 1135019264605519939) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 9298113881832055013440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443416725) (lf 7969732112650693017622) (lf 16443416725) (lf 16443416725)) (lf 1711436586065756220)) (node (node (lf 112711552966797) (lf 954848888547295260) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362526773) (lf 1044920335231418382) (lf 4362526773) (lf 4362526773)) (node (lf 16980386013) (lf 1062940778772693030) (lf 16980386013) (lf 16980386013)) (lf 3391789)) (node (node (lf 188425) (lf 7527091331768779194412) (lf 188425) (lf 188425)) (node (lf 17248559293) (lf 140750776918086) (lf 17248559293) (lf 17248559293)) (lf 1941733) (lf 3178869)) (node (node (lf 100616656707719) (lf 8264961099116549947444) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 7305586270103599759372) (lf 15772246155) (lf 15772246155)) (lf 7449944145) (lf 963864889196724268))) (node (node (node (lf 2617434119) (lf 6715371533333206204444) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 9298167931624653324364) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 7969930271034297679894) (lf 119311441649815) (lf 119311441649815)) (lf 17249050817)) (node (node (lf 14026907785) (lf 6715398561528040243240) (lf 14026907785) (lf 14026907785)) (node (lf 1564861) (lf 1071941933398343700) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 1062968266563715120) (lf 1827031) (lf 1827031)) (lf 3506497)) (node (node (lf 10537312397) (lf 954857684640317484) (lf 10537312397) (lf 10537312397)) (node (lf 47834058006599) (lf 1062977065811017832) (lf 47834058006599) (lf 47834058006599)) (lf 15638257831) (lf 3506557)) (node (node (lf 57727112241189) (lf 1008905279020580916) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 6051198666989325418510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662549) (lf 900818892459933748))) (node (node (node (lf 9740205152082650513412) (lf 6715398554930970476572) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282388627) (lf 747682759421771784) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 891802890870849572) (lf 5973401673) (lf 5973401673)) (lf 3211529)) (node (node (lf 5704491029) (lf 7527136365566029725736) (lf 5704491029) (lf 5704491029)) (node (lf 4094074925) (lf 891802896575283236) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 8707908146763358076998) (lf 843877) (lf 843877)) (lf 3408207)) (node (node (lf 417827) (lf 7084369475098456277038) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 8707538817509052563464) (lf 44535120453641) (lf 44535120453641)) (lf 1049465172316979368) (lf 900805692213452828)) (node (node (lf 7046766601) (lf 8265042165009354391606) (lf 7046766601) (lf 7046766601)) (node (lf 5436448841) (lf 1062927584633159694) (lf 5436448841) (lf 5436448841)) (lf 13798700558169410289718) (lf 954863182198366262)))) (node (node (node (node (lf 1335435) (lf 109956397858883) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 9298059838636526469184) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327403610133) (lf 9002947938064399990804) (lf 64327403610133) (lf 64327403610133)) (lf 17248985305)) (node (node (lf 11610988683) (lf 7527136358968959959068) (lf 11610988683) (lf 11610988683)) (node (lf 3691307031) (lf 1044920335097200652) (lf 3691307031) (lf 3691307031)) (node (lf 1810643) (lf 8560262117887677497380) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 5838921751) (lf 7895990184446622285868) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 130852286480432) (lf 4228309039) (lf 4228309039)) (node (lf 1089999768121016482) (lf 9076861061328427384936) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490145)) (node (node (lf 8412526040113757855906) (lf 1008901980485697582) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564335817) (lf 1153030365385375752) (lf 14564335817) (lf 14564335817)) (lf 1135037413930598604) (lf 1008898686447255592))) (node (node (node (lf 1155205) (lf 138546787237955) (lf 1155205) (lf 1155205)) (node (lf 61026184060967) (lf 918844280381472840) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254343) (lf 8781397859094644441110) (lf 65426915254343) (lf 65426915254343)) (lf 1153060609204256956)) (node (node (lf 5301985295) (lf 8265105201110486532124) (lf 5301985295) (lf 5301985295)) (node (lf 450601) (lf 140747891392526) (lf 450601) (lf 450601)) (node (lf 14832803997) (lf 1153030367398641702) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 5972860937) (lf 9297978762848117375020) (lf 5972860937) (lf 5972860937)) (node (lf 680003) (lf 1062963869524000848) (lf 680003) (lf 680003)) (lf 1876133) (lf 3162487)) (node (node (lf 127005875364007) (lf 864790089736650804) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254455284244554) (lf 7969732107153134878732) (lf 1495254455284244554) (lf 1495254455284244554)) (lf 7315726385) (lf 1008900880973979692))) (node (node (node (lf 10134560903) (lf 8264898035527627112476) (lf 10134560903) (lf 10134560903)) (node (lf 3288719405) (lf 1008923970718318670) (lf 3288719405) (lf 3288719405)) (node (lf 135804116066455) (lf 8781623039076013375510) (lf 135804116066455) (lf 135804116066455)) (lf 17249050849)) (node (node (lf 1204243) (lf 783718699374067752) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 747682760361295894) (lf 1564851) (lf 1564851)) (node (lf 193520556818520) (lf 140753058463792) (lf 193520556818520) (lf 193520556818520)) (lf 3211591)) (node (node (lf 157236471185422) (lf 8265096202707324796972) (lf 157236471185422) (lf 157236471185422)) (node (lf 98531217785703672605851654) (lf 1099008061853302892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781959) (lf 756690503801831452)) (node (node (lf 2751782921) (lf 8265105214304626065460) (lf 2751782921) (lf 2751782921)) (node (lf 43435743043599) (lf 8781325797102559870990) (lf 43435743043599) (lf 43435743043599)) (lf 16980549861) (lf 954862087988478004))) (node (node (node (lf 13490004101) (lf 7895990175650529263644) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 972862740790706184) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438565960) (lf 1062939679261065252) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3195149)) (node (node (lf 117108525670547) (lf 9298023796645367906344) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107757) (lf 1062939682415673380) (lf 8389107757) (lf 8389107757)) (node (lf 843843) (lf 1153051260267364422) (lf 843843) (lf 843843)) (lf 3424597)) (node (node (lf 1466531) (lf 7822239238048180518958) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 7674584199774221926408) (lf 57730333810761) (lf 57730333810761)) (lf 16040943819) (lf 954852741669879836)) (node (node (lf 128104447385737) (lf 8265060179407863906358) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027432137) (lf 7674521155976508391444) (lf 14027432137) (lf 14027432137)) (lf 2023655) (lf 900825489529700416))))) (node (node (node (node (node (lf 90119) (lf 105558351306816) (lf 90119) (lf 90119)) (node (lf 127554691580040) (lf 7896161326730020814902) (lf 127554691580040) (lf 127554691580040)) (node (lf 5839167571) (lf 7305649324896429572116) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 9597722763) (lf 810733700068573212) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 1107970729612066824) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 7674737337554715590692) (lf 14564384969) (lf 14564384969)) (lf 3391773)) (node (node (lf 954848892909928580) (lf 8265060171711282511912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980123837) (lf 936839992360697894) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1153049061915164752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277145)) (node (node (lf 88255274378863047984037892) (lf 864786791201767470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877768) (lf 8560036922513145774088) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8389501005) (lf 1134996726765027356))) (node (node (node (lf 1409359877) (lf 1135017068199903304) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 9298077853035035983936) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416787) (lf 9076861015148939018260) (lf 16443416787) (lf 16443416787)) (lf 135256306680024)) (node (node (lf 11610988677) (lf 9298023790048298139676) (lf 11610988677) (lf 11610988677)) (node (lf 135801968320663) (lf 698140415144149006) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 9076843009546522525732) (lf 1826971) (lf 1826971)) (lf 3162407)) (node (node (lf 117659959222418) (lf 810742496161595436) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581247) (lf 972886381565771846) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 9076897092324469669996) (lf 7315693605) (lf 7315693605)) (lf 3211625)) (node (node (lf 30239724216359) (lf 9298122879135705120814) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012041) (lf 8707836055084459556872) (lf 15638012041) (lf 15638012041)) (lf 1957999) (lf 810742501865848876))) (node (node (node (lf 1006706695) (lf 1008923970718318659) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 1008918473160114252) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 1044917583901753366) (lf 65426780905495) (lf 65426780905495)) (lf 140753999085790)) (node (node (lf 9597722761) (lf 6715389554328785485864) (lf 9597722761) (lf 9597722761)) (node (lf 1405158271735988264) (lf 891797948303196180) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6510338135) (lf 1044943972181000240) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 1269899) (lf 8265006130714777223212) (lf 1269899) (lf 1269899)) (node (lf 14295867525) (lf 140751448006736) (lf 14295867525) (lf 14295867525)) (lf 7449927719) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 8265042163909842763828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980237) (lf 140746883989516) (lf 13758980237) (lf 13758980237)) (lf 7986913395) (lf 900815587817930787))) (node (node (node (lf 13355835527) (lf 7084324429206577840156) (lf 13355835527) (lf 13355835527)) (node (lf 4362477609) (lf 10402881584) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002144061472918) (lf 1153052356557783062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3219847)) (node (node (lf 14161191059) (lf 8264952085320225423400) (lf 14161191059) (lf 14161191059)) (node (lf 1400987) (lf 1044920335768289302) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 140753998102576) (lf 15101305041) (lf 15101305041)) (lf 3408201)) (node (node (lf 1843357) (lf 7084360467899201519662) (lf 1843357) (lf 1843357)) (node (lf 117661167575174) (lf 5534689829625983565832) (lf 117661167575174) (lf 117661167575174)) (lf 7047028777) (lf 810733699330375708)) (node (node (lf 57727649128485) (lf 864791189248278582) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 7674584203072756809742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443416757) (lf 1135006073083625524)))) (node (node (node (node (lf 1138821) (lf 963875879145463872) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 9298122883533751631926) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 8707610881700160389140) (lf 16309215443) (lf 16309215443)) (lf 17249001717)) (node (node (lf 42333143932939) (lf 7379517370382741323804) (lf 42333143932939) (lf 42333143932939)) (node (lf 846776247694688404) (lf 698140415009931276) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272265) (lf 7969930278730879074340) (lf 15101272265) (lf 15101272265)) (lf 3522845)) (node (node (lf 1237015) (lf 1134999473396236328) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 1071947981182058534) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 8707908156658962727000) (lf 1876131) (lf 1876131)) (lf 3473755)) (node (node (lf 125905692598437) (lf 9298023799943902789678) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512009) (lf 1044909887320358920) (lf 13490512009) (lf 13490512009)) (lf 139104127639757) (lf 810740302842593320))) (node (node (node (lf 2483200005) (lf 963882476215304259) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 1135012667535769664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564368533) (lf 738672805482364950) (lf 14564368533) (lf 14564368533)) (lf 2072701)) (node (node (lf 95118293049477) (lf 7896125283639350624284) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107986125593821334) (lf 891797947900542990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999920077649821850) (lf 1153052357497307172) (lf 999920077649821850) (lf 999920077649821850)) (lf 3309863)) (node (node (lf 1543675913) (lf 9297969755648862617644) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 1098987171132375110) (lf 1581121) (lf 1581121)) (lf 1908965) (lf 3408241)) (node (node (lf 88859811120685952352403462) (lf 7527091336166825705524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 1153049057083326472) (lf 5302231115) (lf 5302231115)) (lf 131407344877742) (lf 918828892922937388))) (node (node (node (lf 1543626759) (lf 6346436651858344083484) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 9298113888429124780108) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415315) (lf 140747555078166) (lf 135804250415315) (lf 135804250415315)) (lf 135255903944894)) (node (node (lf 14026924169) (lf 774711500119310376) (lf 14026924169) (lf 14026924169)) (node (lf 1007679) (lf 972858891627593748) (lf 1007679) (lf 1007679)) (node (lf 778319) (lf 1062963868517138480) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 156132597465100) (lf 8265042159511796252716) (lf 156132597465100) (lf 156132597465100)) (node (lf 125358554284164) (lf 1108004265991782488) (lf 125358554284164) (lf 125358554284164)) (lf 16040927463) (lf 3416479)) (node (node (lf 26940786663461) (lf 9298077846437966217268) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 8707836057283482812428) (lf 130306155323533) (lf 130306155323533)) (lf 68727329169461) (lf 1135002771931029550))) (node (node (node (lf 7305658333200028598407) (lf 7895981168451274506268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282405043) (lf 698139315229851656) (lf 12282405043) (lf 12282405043)) (node (lf 5973401685) (lf 7969741127546529169444) (lf 5973401685) (lf 5973401685)) (lf 3514795)) (node (node (lf 1946329107) (lf 7822239234749645635624) (lf 1946329107) (lf 1946329107)) (node (lf 4362575917) (lf 140747891458070) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 8560262136579375169606) (lf 17248821465) (lf 17248821465)) (lf 3490125)) (node (node (lf 303139) (lf 7896017207143898185774) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 1153002877594271752) (lf 1646665) (lf 1646665)) (lf 15638241481) (lf 864776894858919964)) (node (node (lf 3288670217) (lf 9298023804341949300790) (lf 3288670217) (lf 3288670217)) (node (lf 5436465229) (lf 9076536752677232869390) (lf 5436465229) (lf 5436465229)) (lf 9298262528114529304756) (lf 900819991971561526)))) (node (node (node (node (lf 1204359) (lf 1135012667535679552) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 7822320312737077985344) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 140747420860436) (lf 1744981) (lf 1744981)) (lf 17249001689)) (node (node (lf 9887797112474035109892) (lf 8264961085922410414108) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857884217955877012) (lf 891797947766325260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 9002947946860493013028) (lf 680011) (lf 680011)) (lf 3473695)) (node (node (lf 3691175955) (lf 7084333445201925619756) (lf 3691175955) (lf 3691175955)) (node (lf 4362592311) (lf 118757658394672) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9076861052532334362712) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 125906229502117) (lf 918829986730311726) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 7969885227341442498568) (lf 128107668906183) (lf 128107668906183)) (lf 139104127590573) (lf 900812295390167080))) (node (node (node (lf 1122437) (lf 116553870327875) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 8265105220901695832128) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 8560027923010472411158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436586065690684)) (node (node (lf 7527046286980775231620) (lf 963856087936253980) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 450613) (lf 1062934733740933134) (lf 450613) (lf 450613)) (node (lf 15101304989) (lf 1098969576328527910) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 5972877321) (lf 819749695416352812) (lf 5972877321) (lf 5972877321)) (node (lf 140750441922748) (lf 972891879123910736) (lf 140750441922748) (lf 140750441922748)) (lf 15906676901) (lf 3195253)) (node (node (lf 127005875314855) (lf 9297978767246163886132) (lf 127005875314855) (lf 127005875314855)) (node (lf 128656552321162) (lf 738667307924226060) (lf 128656552321162) (lf 128656552321162)) (lf 7449944113) (lf 963864884029186092))) (node (node (node (lf 4764917767) (lf 7084306414808068325404) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 963886874261880910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 1153035863883120662) (lf 135804250415255) (lf 135804250415255)) (lf 2105569)) (node (node (lf 1712269) (lf 7084333443002902364200) (lf 1712269) (lf 1712269)) (node (lf 1548467) (lf 1098963531162615828) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1071975465952673840) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 12684861589) (lf 963864884029276204) (lf 12684861589) (lf 12684861589)) (node (lf 43435608825863) (lf 1071984265065775208) (lf 43435608825863) (lf 43435608825863)) (lf 16577847527) (lf 3539325)) (node (node (lf 3288670247) (lf 1135006070466002996) (lf 3288670247) (lf 3288670247)) (node (lf 61028331806791) (lf 6051207674188580175886) (lf 61028331806791) (lf 61028331806791)) (lf 16443662517) (lf 918833290969448500))) (node (node (node (lf 11342520455) (lf 7084333436405832597532) (lf 11342520455) (lf 11342520455)) (node (lf 16308953267) (lf 85221278351368) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 936838887815643172) (lf 6510288981) (lf 6510288981)) (lf 3293449)) (node (node (lf 5704687637) (lf 864783492666884136) (lf 5704687637) (lf 5704687637)) (node (lf 4094074909) (lf 972867689868099620) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 8781695123058330501190) (lf 942181) (lf 942181)) (lf 3457359)) (node (node (lf 1351843) (lf 7379517380278345973806) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 1153003977105915912) (lf 57730333745223) (lf 57730333745223)) (lf 16040960235) (lf 918823944650850332)) (node (node (lf 92919941079177) (lf 9298059833138968330294) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223437) (lf 140747018207246) (lf 6510223437) (lf 6510223437)) (lf 2023667) (lf 1008906378532118582)))) (node (node (node (node (lf 1335443) (lf 954873077803057219) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 918839882334961728) (lf 59926672416781) (lf 59926672416781)) (node (lf 1531287650886656082) (lf 1153035863748902932) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 16443580633)) (node (node (lf 13758472331) (lf 864776895597117468) (lf 13758472331) (lf 13758472331)) (node (lf 7986405415) (lf 1062934733606715404) (lf 7986405415) (lf 7986405415)) (node (lf 1810635) (lf 8707836070477622345764) (lf 1810635) (lf 1810635)) (lf 3195173)) (node (node (lf 118209782145171) (lf 8264925065921484406828) (lf 118209782145171) (lf 118209782145171)) (node (lf 516151) (lf 134150821412912) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1153051262549065832) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 1135002771931119662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638077641) (lf 7969930263337716285448) (lf 15638077641) (lf 15638077641)) (lf 1135037413930598572) (lf 1008898681950724136))) (node (node (node (lf 11074183301) (lf 963886874261880899) (lf 11074183301) (lf 11074183301)) (node (lf 34637904994319) (lf 8265105225299742343240) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 1153012774138593302) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609204125884)) (node (node (lf 9961593105863866925062) (lf 9298122869240100470812) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362510377) (lf 698140415546802196) (lf 4362510377) (lf 4362510377)) (node (lf 16980353229) (lf 1153035864956862502) (lf 16980353229) (lf 16980353229)) (lf 3506479)) (node (node (lf 729109) (lf 7527136367765052981292) (lf 729109) (lf 729109)) (node (lf 14295867593) (lf 1071971070926241872) (lf 14295867593) (lf 14295867593)) (lf 7449944167) (lf 3252619)) (node (node (lf 127005338427527) (lf 7896071253637961613364) (lf 127005338427527) (lf 127005338427527)) (node (lf 1495239061920104460) (lf 8560027917512914272268) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 7315529777) (lf 1135001675037114412))) (node (node (node (lf 11208302727) (lf 9297915703657241051164) (lf 11208302727) (lf 11208302727)) (node (lf 3288719401) (lf 1135024762163740750) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061571270) (lf 1153040261929697302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050817)) (node (node (lf 1543675923) (lf 7822203205952626606120) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 85222217875478) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 1099008059235991600) (lf 193520556818512) (lf 193520556818512)) (lf 3227975)) (node (node (lf 157236471513110) (lf 8265105209906579554348) (lf 157236471513110) (lf 157236471513110)) (node (lf 98531217821732469624815622) (lf 1108015261108060268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781927) (lf 774708756574732316)) (node (node (lf 7046766631) (lf 9298122882434240004148) (lf 7046766631) (lf 7046766631)) (node (lf 61028197523471) (lf 1153003977508569102) (lf 61028197523471) (lf 61028197523471)) (lf 16980549845) (lf 963869287243235380))) (node (node (node (lf 13490266249) (lf 8264925057125391384604) (lf 13490266249) (lf 13490266249)) (node (lf 64324987412517) (lf 1044920334828765192) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709622509781) (lf 1071946878650023972) (lf 123709622509781) (lf 123709622509781)) (lf 3244301)) (node (node (lf 99516339626117) (lf 900812289685913640) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107741) (lf 1071946881670430756) (lf 8389107741) (lf 8389107741)) (node (lf 843811) (lf 1153055658313941062) (lf 843811) (lf 843811)) (lf 3539285)) (node (node (lf 1351717) (lf 7896026214343152943150) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 8560027915313891016712) (lf 48933703852041) (lf 48933703852041)) (lf 16040943787) (lf 954848888547205148)) (node (node (lf 92919873962120) (lf 9298077847537477845046) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101206733) (lf 7969669061156398088212) (lf 15101206733) (lf 15101206733)) (lf 2023639) (lf 900825483422752832))))))
set_option maxRecDepth 524288 in
private def p24524 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38cc64c843d053e379435886cf0e8617d42e38e589c6738cc6484e61806e07ec0404e439c86324272bc037010138f62978e3c9c9b01647304e418276302271ec42f1c791b163ac86c505a5382e2178c0888cf3244726846700ce2f9c0308b7d00d630cc0368c6d008a395c63b83970aa6076472086770e2a1abc71d854b1c163262233ce4d08ce324271fc42f1b9938ee0b881d91c75119e233805d186639ec02f805d075201dc6368c33053a39c2233cb7d190e119c714806918da077471f4e8b8a563952744c54507be0d72743c0bd1ba53a1614e8e449c9b391c5be8c911c9a3a0e2a9839b06d13a0639f80be9cff181c1574e4d9c8e2df464883a7190e390c6478e8118da39fc7218c8f039a3934735c0591cd53a0664781fb1cff02040198e7d827e302273dc139191d39e6181822a9cc339146f2829b1cc2326273bc0bf0d021b7a73ac50b0b5d39ce25484a508bd39c663680cd18ee2f9c0eb823b11d223646fb832905c60942737c29d035939b61e983509cc700f47314e6b9c6a389c6f2c1711bc938562a983971c2939a628a80209ccf0ce41518e1b1c8a389e71386e29ccb14ac01e838d1cc70f4c1a64e6188ae04a272fc5f70a3939760268e34839305e40e44e5b8e8e1cf272ccc970c36326a72bc137191d37962a58de49cab15dc2d04e538aee16ba71fc04d1c7e186403a8c990cee0a7c38a86af1c8939462a785ae9c9f10e414d81289c9b38cc64c4e4b8d0e1a4a724c21505d1391e6488e4308cd38f60208e3c9c8b05c42a681ac9c87188464d4e3f8046009c71f4e4180ea04bc0118e3f981210bc2978e3d87460d3a71dc23b035538e611b80c49c6f1b8c71381aa8073055401c8dbc9c6b0ce42a4843d06bd38ce30a8c9a9c63171c2fa4e2f801a14e4216834e9c5b003400b8e2b885e041a714c1351865389e38a86ae8a4314842b44e259b8e1c92711c23d0355119e0a08c8e88cb119425184669c4301b46b54e1f8812118a2e4c5c90a72147270ec539085a3732707c2a31c1d2eee01480251775386e2a4844706bd386638a86769c2f017404042b18aba01841b542af855e0b741584dc182de3702707c1711c1d1cfe35586818e7e1a0270ac45506d5384e008800d0245384600681249c1f150c02a81ac9c1b019c1b442998bfe1804093429585320b5c14a4e0b88a60d92704ce0713860bf44914e0785e60bb4177892e9c0b126c095c32b0c95049e0958017024d10c630084309b630c6c2658db08b4b038c08245a38b4a142c2d14e0385aa194c32646b78e661ada700c5410ad137fe105824a9bfb14f40d14dfb854e08026fcc429095d37de19482a89beb038c0924df38d9e1caa6f8c5351aa1061e0b7802d0442061a6f7c0e3021537b60818292839705e42af81ca9bd70c946b0440b8816172a6f4c7490e6d379e0bd820f0041374e0268dd29bcb0a7c0d64de38a9a0d7619c835c8e771cb439d4de184de0ba26efc2db05ce08aa6eec041020d376e0bc855b0a3937663388672884b10946e64dd780ea1a7e34f87490ce9375633887249ba70ce41ae8dd180ea1b6c3a386729b9f083412846fd8e8a1bf2397c62d0e5d37361d28dcb806e0d3a1acc33906b1372634e8dc78e8e1b6a6e2c16f030d18ce31686329b8709442d74dc18502149401781889b7f17b431f4dbd81c6041a1dfc3af077d36c66d884dc9b771354306864a9b730c7c088815e9b6f0c8405e81609b170c646c54db58bd2176428e458d85fa163431b4db389be36c6198871d0e3e1b5232dc32709a6196c3258557060e12d46d7c6410aee04326d4c4d31b5136b625d85df0c8536ae2c3872e9b53196c6d3c3270c99112e2258da58cd61a526d1c4dd083a05426d0c4bf0c81043631f86410b9214cc28e410982120044086466780820d2a332c00b0cce19926cfc57d076d36762fb864b0946172a6cdc32d0c9d366629783489b2f14940c3443186561922213c427086212ba6cac27705d1364e25c83d49b23179c3134d8f84de0aaa6c6c0410215362e17983308037006c0924d8981c604a26c3c177008600826c2c409095d360e29a83d1069136061c68d769aff2ae42574d7d8a7a010c1a64d7b8e921a7a6bcc3931aef154c1b44d7588aa0e441b54d7381ca0ba2045c14701151c1e39687069ae315841294d658996133c4ac46919aca1a421f1c3e31adf19b434b46318c5a18c26b6cd570e9535ae2b083689ad305e40e54d6781c6048a379c6f31acb1d6438b4d63820203f40104d61841a095a6afc70309bd35762b0836c9ab705e42b081ca9ab3195c32c8651147519fe39f867e9aaf1d643794d55896a12dc45947018eb21c0237bc6870e3119b633686f68d6b1d3c35a47038e9a1c62335c66b0e05354e1818d449aa315dc2cf4d4f841a094a6a6c20d0b32063c1164d4b8cde1d526a4c5831a891cc633687309a7f0bec69f4d4782f605f41744d45841a08c231ac62d0c691a1e3a786869a87062c6a0c309045534fe2c486369a7b09bc69dc20d06120ba269cc74d0da51c8e20284ae8daf14e41a746718e8e1a9a331c6710dad141e33187230a0d1af639986bc8d731d6435c4d37881210da397c5c30c6e1cbc3a6c74f0e9934d63688d338eb21a4234cc71f0d3134c616b82aa8d1b0c24116466f8cde1a32697c3f30992137a696c2f102a134ae265831b02bd) (q (ReplayFast.packedGroup 6 0x10bc248466980ba0d9c10087490ee20dcc6058e1d052a329414286690c4613bc1fc89d48ee301741b38bba8cd30a9c09344458a422fa463c8c6f047f153411d82399b52324a0a5ce250672043c63d8beb15f6329c5df8c0b00a61524041802b06ba1b7c3728681017e08e411f812501ba19a40ba8821088a057c349866105d6052c0ad87709c4b15042e08c8517c618740298c8106ba38947234e298a6a0d3270dc02b0cc9382e70585c1193a04fc6054e0b98f204fc6024e038ae2186430f85cb0a3937f619482aa9bc730145f18c69176e320c0158171010637941a686a9077219f433280ef012d370610087470e91026e04d80209b7714846028bd5180636de6aa854d047636a26d5c3d907ae2fb239fc0bf0e7e06aa3a4c74919120dcc64e4da98dca1ac40d54d979aea31ec0eb8c709aeb077c0f88c689ab7156c0e34d3f9d0206ba5ddcc750b82322a3acc29b024d1d3e6058373180d1d261be837119151d1e2b0836a8e8b154c1b547418c5a36aa399c5451c6d1cb61bb8e468e3f011c5dd471d809638ea38ac0591ccd1c4e19c8e1a8e230164742470f82de365a2c6c62d0b19196e32d8da8877f0fb41df418582de06120c1c16f030506260b78188835f05c40d741a982e206a21afc33906bd06ae0b881aa8db318b469f435b86720d6a1b0c33906c118de31686368d371b6434d468f8db21a3a365c71f0d951bbe38f871c8d9f1c7c37746698d9e19a2371c7150dc51bb639986ec8dd31ccc37440e18e8a0382364c74f0d9119863a786608dd71d3c37546cd8eb21b32386c72d0e8119f63a4867c80171d1c00544998e261262385c70d09311c2638784988d9b1c2424c46cb8e221262364c70b09310b4e36682d28d8f1b2416946838d960b4a330c6c705a5038634180e08017198400546698cd2002a28bc5170b3d35562a6805907b20d7269ec55906c9326e0298e88993301647224c9786f2397264ac1771bf9061e2938186992701646f14c8f89a6380a643c4cf1b6d31de0f58dc098db01ac6ba4c3389663552075c14501d5071e0bc81c6838b05e40e2415b8286056a0d1c177034506860bb81a0833b05dc0ce419f82ee067a0e1c179038509ee0be827a833705dc0cd4be785fe18d222ec55d08b91cf61958dba8db701b46ad452180a601645f04467879a0d3211ac2e305be0aaa0d6c235190e06b402984668733102422f4235846a0e3c33c42358cf208d402e83690ab20e6464a44679d1a2f9a1ccc6db08cd08d633c8c330e7a017c11a80cd17ce013c6b581ac846b30cc09c8c8f0cf20e642908057190d08be11782d9046930261c783688e7b30cc63680550a42390c64745218cf206b42338521192a1b6e2db8c768a430e6403084258ab20da2158c39908a60ac2152c5770b3906b62128c8f1cfa19e4152846718ee076c39e8c3300ba321c2a08425191e0ddc2db8c950066038c0d687470e4a15a42908e471936147c6498c970c7215dc21a859f021638a436d473d884a39ea39bc5351cc517ce1948d3c884b31dc15281a508ce19e42b28201084a0dbc01b8e911ce2324c61985350262382c1a74425854a321c33c8e4d181204c47388c32854b119c643867918da017c2f9836f06ee323c01b8e1d18ee1cdc60481311866326c30b85b70b7a325464985770a6a10946ed834f0b96120415280e902511cde33c803708ce10bc1a785350b7a324a2f9cc6d0e6e30242f98c8f02723a4c61946db8612379c11545f398ee396464c8c9b190e0ce46048e3f08ce07c470087250e8e1b6c70d8c330a820d7c21c867900be038c094829b0e7a187464b85c70be51cde6368131027e30cc6478737054e115c093473798ee326423381f1193604fc6478467190e150419c86790c3a13bc64b8523050a391c2e387270e4a1d243a387370db617441af841708720e9424846b18d9e1ac2353c1df1cd906b60b883390d4e1b6c0d68e4f06bd3a4e6478c8701c63a4c37187150e5231dc23383770a8207c47008e470a4216dc28f8c971926325421a85771b1a175c6ed4e938cf2017c23383770a820ce41af8e350872326415381289d2316f42334e8f87660f52726ce3f0cf2119c2a081df0ad21c943a386a71cda30cc02e80e31c9938fe33c851f1c7d3a3606686789ce300dc1d28e169bf313546cd46fb8e9e1bea5bec33916f910ce2198df88cf319e463b4e6f82e206b2736c1710a8639ba714c03d1c5138de0b88e89048e38da714c4670a823804290851f1cda324a711c04100412df621f835e8cf32df40a086788e5705c471146798cf2323c5be872b0cf22df409a8c3300d60db423385590b6e32525ddc5431c751cae22a8e288cf32df409d8c8f16fa321c09a8c33009a119c1bd81f3181210bc01c8bbb00ea19e4367872b1c8e325c30e8c9a9cb3185c64d4e478a463802719c579095d19de38a867700e938560368d5c9be737cc33c4c9180d6385222ec06b08ba0daa356c4b9086d119e3568c910aa6119c1b78e3300c20da2720c36f06d138ce7238b7c8d5b39045be86ad1cb2323a356ce331c822df402f8c6d00ba30cc14e8c870a9a011464886190c3e326464b84470b8e17d43a0872d0d5a3a140eb8c769c83321c2338c9106f2323c71e8e409cb338cc02e8e43827230ca719cc871c8631dc2338c8f19220dbc1bc8b7d1cc231b402c854d03ae) (ReplayFast.packedGroup 6 0x32ac01a8ce1133a330c06a8c36933b017c04040d583b608ec46c40cf98fe2fc467d8beb195600d468b8ce116be07f429881a10612322c661854d00b232241b88d091afa033c06a83ff17f22f4c6a285750476020c2a78d2307be02fc4ce868108e21b7c1b04c89986e31ac5f58cab03fa14c45f88cfb01a63222645c1fd006a017c6184c8987b233845e9808317c2348c640c54f0ae931fe5f58cab006a338406c8d090b8234740fe8c6f8a62067a61bc0cd17f12fc667083a7074230d468e4beb819a31ac6708c6f18c6078c5fc805d18fe2fac1ec83db17e233ea5f5cc7f00ba345c6708beb1a3a35dc67d837100a230dc47f4c7f99c20e9c2e08d1c98df04e468b4c6b81b23422634c5b717e130e61e68d0897df2fbc68e4c3783f6330a61ac5c11a1130c62aa85310392071c0d085f3033d30b629e81a0981714f40cf4c0380c23a0a5f8c4251a452fbe6848beb8b8233825f4c54303c206aa11cc54d00b208f41eb823897cb093c5dfc55b1ad12df61278d5a89cb09f4084405780ae2df20a5c5d30a3903760a583a701ba13940d640dd81ba0e9c0a54bb786460cda11fc4dd0d921c6206ec14b074a08fc02981ad07b2037402f814b06de2edc64e8c7b00fe034c5df808317c2328c2ad81c7039208dc05f86810dbe0d6c71a843f194e0a9c61b4be180a6326c1208e7697af038c6c64bb7847e052c02981ad07b2037402f836f0a820d7436f868117ae156c03f80d3038e08dc05f80830b822eda5ebc1ad177717042da8c7e938b09bc14746e584ee102a11fc1ad047e2eea36ec2150a391a9e21a8350885714442ce423f81ba017c6ae40dd81ba06b40a58be3047e2fa41d4842a847f03745f081ad029608fc5f28be306de17045f58bf10c2a2fbc0eb8e6a847f2f8c1cd842a81bb052c1d381ad01ba300c63440dd82960e9c0a5836f17ae06b46aa86e50d621534029835301ba08ec0d789c5022208fa06ec14b06de2f5c0d68d550dca1ac463d805306a60374353823e81bb355436e817100a60ce402e80d3176e020c6fa8125180a037470d4c038b8231c25ebc1ad02960e3c1d38bba9767135c0b649c58eb206ba454c32b05d11aae3438d2c8c2f01746fa45218d9a1a12028c0511b6d11162bb85c8829706b40a5852100be11145eb8617010200cc355461783f61392222c52100be3984290805f1cae06b40a584450a4238ec027805f0e8e07345dd83d91152271402785c10c2e32a42a48713088e0a8430e86e1194a1c3471849c58272170464e48a9827222a230bc5c1194e185c65448a998f631e42a0835d1b8e1c9470e8c810e93148c2b44521888a052c454874917c627145f08bd703ae148409c82af0c322fa24e2ce0b17ca2f842a68bd700aa073438886af0dc60d7c21f8da88e9322a40a58749185a04e44e28c6e8e9306b40a584451152300c7058bb31aaa1b94358854d00a604440d7823b02721d2463c4bb39aaa1b7c340805307b230bc11d80bf0106034c5d94c03829622a47058c31191a188464448a9835a22a42724bed9cde389c1af4bd5822a0d7a480c42f069d22a6222814b035a385c100823f11520f64605874e9153365c47f423f98620f6411f474f82262402290c901022a23a2248c23b035511160a5849117ae06b422285211c7a1aae0988bd48a431aac5f58061115216d45f644918a42017c730852100be1d1c222814b035a36ec60183730e9e12442778ca88e9f10bc3a74c03977606b2334c54d047634fa290c4450a42052c3108c390cd238f40988c028cd3111470b85210cd21d260d683d90c4232140eb8748977300dc297834c8e9318840a58c39009e370464645219c2e052c0d68bb91b2e36ec61a804f01a61d24290808307e21d1261ac5430a9a322a5dccc6b06e631c23a7c1310e9d1d265df837317711d1611d873e888b06b43a48745088a2fa4705837117c91d2601b805f0e8e02040fd87488e8b06b40a58745192630d40278c8906e20f646378dc18a9a1c4435786e302260d82644c13919111d1601b80610e8a37040404e3b986e1704617423f985a01446188c37185e076c11f497b933604744bd4e3781be00ac04186649c4b10d436b4e1780c20d9a705c0610e89324e649837118f2075c6374c35986a0dc46184dfb8766022a6f1caf5095d36ee61b83731861052e01b814a9b532fa43108bf09a6314ac2ba4c9398d6075c63a4c0b991631ac0ed8c74980f014411d8543035522a62ac836a8d572fac1b98be48a4331d41b98c7a888b2fa41be8bea829706b40a584450c4201741b386690a420f645f8452180ba0d9c70b81cd03f6034c3348521067222a402e836703f619a4290862117e2034c0fd81cd0d552bee6988336915338f445446ab8d5627163108c728d57153411d81ab0d561a0405f80830c422f02454c52f0c32378a334c621191911160d6814b00ba0d9c04080d3039a07ec4548669088a0f645f48be11cd62fbc30a8bf0888b111409f8df51b7519a61b38668915306b433483710a422fa463c8bbd18de0f6411d80830a9a1cfa334cdf515f5052e02e808100ba37d40a58dfb024d052e02e83670cd2301c5dd80d3039a052c1ec84e597c610ae2e08bea8297052c2728491097a10ac45482951c4a27140798c0a980f01746fa8e0a95f7322409f8c068cd301746fa83f10cd1208615d89b48ee3))) (q (ReplayFast.packedGroup 6 0x18d2694c0a71a5136ee106832d04ad34fe137818b051d34a604e80209a4f062c0ff4d2384de0a4a68ec20d0189345e29a834e9a131b2c3aa4cfb9a7218da670c3110cba12d431f4cc38d9e0ef2655c3af0779329e29c834c992706ec061825098c71a3c37f4c39899e02f40b14c37845630d629b81a09863062c1484c278b9a0a4a1f3c3af07cd2fe6032802089b31d5437784d897e301ac6b34bef9ade0f9a2aec55d06c92fb6079815097a70b8c116438786aa0e1a5d8c55503892df6376868a8d9f1b3c3aa4b618a760672480c7530dda0f02363c22b0d0708442ce4667886e14f60208e28887706c412843cd8a6206721cdc06b06cd09162988035033d07860f1836081c30e6c70540cf819e2ec464980e1019e30c45d841159bae0d82070c0cf17620384026811481c3038408ac43b19f503860678bb1022a008c0138025184e2f4c0f08d1d0a82033c5d8837b022a008c0138c27004a2f4c122835f0e4a19c407041e1819e2ec468e837b0a820782122c0cf176234741bd85410dc61ca40f0c245195614f468e8bef0e92078208ac0cf176234741bd85411b8219cc3388dc706be038621c80cf1762038461b8c63027637d461340e197de038403280631986318c08a8c988313149401486750ce635ec338870f03122fa417a820b0799148e0148dd71c890916067817f0412091221dc0e100ce10ec69143cd8a86012c5f483cd1cdd09161228ce0879b09ac18e824b0d7a1a0a122c3cd019e2ec469180e10486330c0258bef048a32ac01480750cea35ec33384e50a462f4c722838d1a39199e67d86671a4603841218cc30a9a0f340678bb1048a32ac014804b17de01d433a8e191af61ca465285691a4e34a468e4667848a32ac2928d1d0a5234fa291c0c901c1147e269864a879b038469180cf17620dbc2728cfb06f60f3468e44e580ce10921e6cd230a9e38ea122cd23019e2ec412283cd06de109467d837b1a3a153c2988574879b091469183cd19f610ee2ac836d186a38c21e6c0cf1762324c691824501c2090c6618e3f01c615340678bb100962fbc0928d6708720a6c5f6426d8cee1aba122c0e100c638fa121c06516f90386653851f1986033c5d88bf9008e2d840708bd304da389c68b8e3d085e34741e68cab0052089403a836f070230e433342258a4a00a42a180470cea19cc6bd86710e1e062438f8be91cde09ac17a8243048a1b143598224879b147c6618ca7008209b47138d17085e03845e98bf90a7a390c480834f079a33ec1b78d0900a23382136c51f1986033c0ee8bb083c336ec69340e1994e010428f8cc317f2033c5d880e11a3a07842a1843b1c4a349c291826d1a2e0e0c70b8df30ad109b60708d1d194e010421d8e251a4e148c28f8cc30a86033c5d881e117f2020c217834f069614f41dc8cab09ca1aa413644e5819e2ec4012867d1af6025c0c4814909c910ee1b7851f1986033c5d88bf901c234742a181e11c2e19cc338826d8e3a3382070cbf9019e2ec40128ca70082147c6618e3d1a2e391c67d854d06f203841cf8d0907b2374c0e98bf1195503866538e3d1a2e033c5d88e4719f60de428f8cc30a9a0ce42978d230a9e2fe40418025008203b40b8804716c20d341dc8575039a385c33a86730cfa19943388dc70132025c0d58c9900ae0d7c17d8243048a09b421d80e10d8d391e653838d1c7a345c0678bb11aee01ac09b8c62994f033c6498bb088a314f4228451f8a3e329c68e4e1b838e17cc0e44c3588aa38fa28fc51f19f630d46704c69807a0d2a61ac06d18d217041c48d0892030e2c480451f819e2ec467081f317f20dec2a08e271a2e147c014802519562f4c72383cd1869147e2a080cf17620dec67081f317f2374c1ec8d09073a393428f85250a4632ac70d8d269c9b033c5d8837b17f2011c67081f300ea38643948e009c8f033c5d88d7d1c860e742178d09184e0f640138dd29c8b14941b04e438a7a010c1a840898112367a71fcc3718c538ee1b7852f0ae9385e012804700e9348e6538d1d1c2e348a718ce271a2d1d1e22a838b0e8d389e06781411761386e216845180860d3a226c451089a12ba70bc5b719c137065f780cf00ea2ec2233c38908cd36ee21a828d06a202b40d14db7885e199a6d4c52f073e119a6b4c0411c49119e01e84669abb0f0437687088e57151c3954c319c7a30c26adc06d1b0132961418ca49a7f349c694c61b1a51329e0678bb1028204ec68b8e3d184d322e2a3802519153296294818898d715146354ca3873e15d2635c02518d516061d88580993b09bc1564c938276309a645c247191301d46ec81aa98ff1514635c3d71ba530c60a08d1697e307340678bb116be30dc6318bf100d230c261bc0cf026a2ec22b0c561038d2fc666181d919c12fbe0678bb103de338233dc00b072b19ec04c4361805a086c6e241f788720d8202ac055053a39ba067cce1019e347406c8c34819f033c3108d2881ab09bc19482ac819f033c06a839503ee2fba5f5c49b08c50356067806101aa2fac6558035010126761848d4483ef300c06740d599c2033c030807f17d632ac0fe8c691a39033e5f58cab1a2e33ec0678d1d06ee034c06a81cd03ee330c61b8ce100a231aa06acc7f17d632ac01a899d03420c2406a499d97d614f465540d598fe351468b8cfb019e34741bb8bf117d6) (q (ReplayFast.packedGroup 6 0x61e16d84a10796187c2d180918c4218fa029c5df086d001e0488053008600dc5798a7703d20b6c17382310122014c58d8a95154a010c579822100822b1401b8a770046061c35086a50cfe386474d8b19036e2c541dd83810132001c03a41b796322bcc0c386a51c3229dc1ce81b718da2c4c026837b00e931b66368e98836f2c6453b81b706f62c4c56c85b1163906de579822114ee0514465812f036e048c56f4e9b8c422c8a74cc12f15bd2a9601b8a7700822b1409e8b1680a702440298aa49b5b036459d4ad987221092552c03700822a0409d8ad28a4f050c293895080a7024401b80528a4f03d4435405380a60b6c173823101222a9456c821f1d36149c75b80411d320ee425084ab1b3236b421b4527954a024456c8d79043e008c75b85270d4219fc7588eaf8106026274dcaa51af20e7c74cc5bd14fd014e0488aa5006e014c6bcc5bf14f5014e0488eaf154a00dc56c821f00463adc0b780410a4e0e742128a790672014c0688a6d010635e2029c0531d61149e29381e09af33b1c5374ad9806e29aa552cad91d322b645528a971af23a6a552cad9012216f454e81ef1d920de454d862115493b26011804d00ea19d46bd8e9f1522149c6518dc515213b160268147018a093c54981d91d6715346444ad99d5e024456c8eb31d8a013476485bd156a3a8c11b824f161607642a681ab0d5235ec0c3804315f13b260268339043e008c04185bd0086010457c8ad102de07940c38ec78d3a1a84005867f01de0252762cec30b7a2ca2761c55907120da2760cdd91c2d3afe1b7838109ca2ca275cc0f5158d3ace56c85bf0b7a2ce256cc21f1d5e024401182db05ce08c4256814309420b94759817f02de149c0f283610d3a3afc56c83d51d720ce4026811506ea2d04020829715920a1c4318925011e03bc0054eb99d7e01c40118eb906de036c2728ec09d73079429383610d4a3864350867f043e045470b800701320eec5588b25071a139256cceb303ca149c1b086a51c323abc0488023028e35e456c81151c2e01340258aaf1d722c1256ccebf1d820de456c804102762b3256cc13b0082188456c4ec185b6087c17382311d8218845994ec1965e05fc16d84a105ca12ac5938041052e2b1c21b8287083a24a275fc61b0c3e05045a84ebd9d7a2c941bf8b269d7b0dd41bc8b369b5b0ee46cc82db0c36179c6d68ebd05022b6275ec587125d3ace0488145028e361c7594ebb828e3ae612780c49d6f010c01b8a729d6b04ec5634e7d899639f2759c13b00822b02758c0d114d93abe04885b3006e01045418ead82762b52755c0c51afd3aa611e81d9118502460a281471b0e024274ac0d104ad38e60688ab699473aa474a8a9e8123328c04882db05ce08c40a282e1028e00840bc82531d463a9474b8ea91c722a7a754c21b043e2bf2752cea5048208ec5874ea5895a129c25084ab155608f46bf4ea3828e0312651c09105b60b9c118814505c2051c58d8a95163a2bcc110802102f2094c5818e97048e0314556409185b60b9c11884ad028a12840a3809116362a5474f8af304423a941ea802102f214545818ca3039a3a8c0c38b130d3a153402c8671035608dc06287b1017a2ab2651c17916061454287878b03aa328c58c4ea595e608840a281470b0a0eec58a802102f2143c581834d07420e7c53b820303a61e2a74fc145028e361a71cca9315162a4411d821d1d2d1ed60a281471c7102463da8145028e024410e821f1c722a4274dc5bf1531370e17382e11b8532260a380c5046e322271cc177004116160a281470f5e0082048c7b505b60b9c1188e9f095a051425081471b0e008428a87b11c723a941ea87af1d521e2c751807f06de050c3af858507de2a6453d81ad164a024474d4ea983b60e9c753cea7039e079453a4ea795e207645394ea5873e0e84101878b03b73a940f381db15e13a9657c81cf161538e60a381450042143c74f84ad09420d341ea8147028a008428c851505ce0b842d780d104a11ed616d82e704623a7c0a284a705c2051c54f8b0d004205dc28a8afd0436073c3c58ea316561ec475287ad06aa38e43da86a91af639141b08b550a522d742ff861b0c953a960bb82db05ce08c425684a11d4a1ebc1ea839f0742080a752c17700fe080c1cf83ef16753a8e1b48ea1871e0e341014e39828e153402c8491035638e455b4e9f828a051c0bc80209d3b050454d4e9b809a045274cc5bd15393a5e0a281470f46008274ac21d15213a4e089815c9b7f12ec1868dbe9d23024c0a94e8d87da024c0a98b7d078117ae0bd817904a106de0db82028bb7176c2f5851c9d131a442704e859ad2056a741c5391ad20d3c058c0b102b53a0625484a508c539f60b08e7b8d22137273bc4bd0cba177c7374d098c5a34222bcc579076d39be189863e9cdb101c23784229c63130c7184e6b8a76068a24bc4970841399e19682598bfe1354325425584b20b7c12a4e6383620aba684cd090c6d398619481b1046a094a72ec5310345396626986571caf0cb43264e4f8abe0712726c41101d537ce18386408497082c05e824a8ea337cc3a84c2781da309a723c6bf0495067629b819c9c7f180432546bf8d321afa71dc53b0a6e190a718c3130c810f061d783c09c4f1974712c5e10c7d382e2998e549be71bf42114dd78be20aba6e0c2f90b9e) (ReplayFast.packedGroup 6 0x12ac74f822b1bc607bc02680250a5631ac03a8aff0ce615dc6e3859f06c22b4264bc4ad05ce129c17084a10956051c1298eaa95a301347538d6a8f6b2b443398dc700b2086c10b802500a6001c024808f027a14ac0f787b5192e31ac74f8aff0aee167c1b08d6b95e235542a68c8915510d8616d84a105ca12ac1b08dda992f086c0a281471b0e2bd23dac08f0f692b4602c821b011e2b443dac04d15ea1ed401f8eb495a301640128ad08e8f2b840978ac6827b05140a38a9d027a086c3a34ad183de01d209eca9d14fe2ce45948145028e04f43a3cd8715f104f609e804d06ea00940a381e518d601d408a8b570cea13d433e8eaf156a3224062824f161504f60268375004a05140a38d8715f2079408a84f507de374a047c049011e360453f8147028a05e4010804115a204bc573874702791c960a1816c8ac316e4541453d80ea3764395452582762b221b0c5d30b96185431f408f9b020d4c029804900b205140a38a9d14fe2ce4585802503b2012c2dc8b571b0e2be406d8ebf022a13d46444053809201643928053153a2d5c53f8025011e0d842b08b0b03b2012c39586af1c3201d41b78525156a14f40208e688ac305140a381791c4514f67208e1686c3023c024805314fe016454e872516ae0b9c0a282db05c2051c1b0852504ae2ad4120853d1b0e08ac57c821b1ad6230a29ec1cd03b21584585436195a20e4409ec13d1691023e02480530e4a0b9c1708b291d2a01240298a7f0e4a2d5c29e817900b22a7400382e7028a0b6c0a385351b0e0f2c010822b0082023c1b08b4906f2380c0628ab486c30e7475d408f95a22be410d81e502de013419c802505b6050c1728b59052e14a41438361124a218c077869d011e002a29ec7250092014c5ab8a7f00b22a74173814505b6051c5858d8704562be4101821b1d51014e173814505b6051c56c8052830f2a4c5878b051c062aaa029c0070a56128425583cb073e14f41a485a3030e014a048c2db0942024263bc029004a2a42392c0070e4a090a588c04d1ba2325a56ccd8704551c9616d82e71d3e08aa2b2c615151113963108a888093001c173814505b6051c2b280491b0e08ac12140498aca01241b7872514f60dcc2728a788e4b01242b2836f07020dec2728b248acb1c9402480590aca0e04722472580920dbc02c80071d8e16dc1e5853d1d5915962db8a828a4b0b9c1708147018a35c47064049828a051c6c38048831316dc59640498092016400382e705b608ac2db81891542090e29a8724831301642db8049162207cc2928565004a2b641218541009a148c03a8af70ce6371c0c48439073a05140928adb04121d3a56cc05903e612b425384a1095631dc56c8aff0a46011c0688d7e98ef31dc57b4d6b9ad6080a75dc42d0691012602c80490b822a62024c145028e361c0244e458b6e2cfa024c059162207cc2928ebb04863b2472285b718ee1a9470c85c100922cfa764c0590b8206b2272c4e501b53aee01281f3028e15040268dd30a4606b463583d915fe2aa464480c5049e2bc2121c1f30aca12b425384a10956378c29185b70096011c5968b05155e08241214c7783e6148c2db804b008e2d345848ebb156501260128e1700ea012c0248c7715ba3aec5534ec7950616dc02c4ec381a229ea701c08307be2f825b2c1e71c892c4602c800705ce051416d81471b0e08ac2db8a830aee14d42d083cb154b170453d472786820082292c059028a051c0a08a6b1b0e29cc0f38e450b6e35ec5418727028e05146c38a7303ce149470085c114f23b0c53d479780821692392c3cb1ca9157e2af855b0aae2c422afcb650abe2c3a0c4c04d06bd04b62bb8dda80b30624701812d163206240038aa518da05dc0bc8af31606080429281eb0a861e5c2b4872500b20e3c5894c6d806e05140a38020954b00dc1b7837d14cf2c5430fc53506d506260968b190312299c0fa8a77006a187a533c12d163206245338b17000e0b9c16d8aa5006e29dc1c0837b162a2c4c0218041079608ac5628c6d1d6f14442d04c77828a11540924aa5831200dc0968b190312008c58b8a77154a31dc03a4eb18a4a010c5794ea1832a08aa63bc6751af6010c0208af318ee2b12552c04d009601245898b030e8e2b7a533c535000d187e0f58af283132c5c00381890b6b14d41ce836b87960d320c4c12d1632051c0a280210a1e2c54734818906de0dcc1a78b1309020daa0c4cb15163216d40bb8af302f22c0c0ea8a95005a299c30f8a77009601d406d80b90311187e58c817715e605e458181d5074a08043cb412d828a051c5528021000e14ac17382db094205dc28c822b025a2c5c2cf80918c3e0242096ca9502ee2bcc0168179154a001c09681cd1d620dbc75083a7162629dc02680590ce601d2758c179160605dc57982db05ce08ac28c852b05c21284172859f069e177c58f863f0c2a0aac1488b2105060a7c3e8412d954a39a4003852b025a1e661b78574825b1e6453b817715e605e458181d1074e1e5a02cc179160601642a6817715e605143388dc700ae0d7c56f8439025a0a6c0e88c988f332a540bb8af3005a05e458182db05ce08ac5528e69000e050c03881d300961e2c3ad8d3101260dbc3cc83fd01b60e347598b129cd305140a38e689d33094c0624e03828229da552ce9b154906de2bb8e030ae9)))) (q (q (ReplayFast.packedGroup 6 0x2fe09a8ae8812b29dc04a8a6d017e03446bc8a80817f060c024809514da019c0328a7500c629dc17382e1035e2a0c129823d0aca02fa0d7c183009202540d78a6c83b7191408641af8a9e06ba0dbc52b00320b94255854f036d06be2bb80c30b5d060e04a8a6d14ee29fc2e08ec2817f29c453a8a79094e0b8417284ab150e0acc2348447054625fa04aca770092025453c806d00d60b8405c82e704a229d411d80bf14e229d417082e50552075c14e88d4817f29dc024809514f202e403584a7095602fc2a981af1502036c1c985b315062a241b28645030506be04a8a79017e154c53b804900da0b8405c82e704a206bc1c98e530ac229ea0d7c0bf012a29e4024806b0aa6129c2558365151218540c1c62108c502fe024809514f201b41034097817a233a04ac18314fa012404a806914e2025c0988a6e812f050c7164095830629f41a9833914d6020c05c8a77009201140a18a7500de05c42a6823b01b602fc1ef8a8303b6049c14d81af0d5202547168a6e812b19f4015866501de025404b8217043e086c1dc8a8114e614dc72a41db828613b40b684a705c2115c0e7c6590c9502fe11d854d0cd202fc14d8681024e1b7c0fb41838172036c02481cf14ea01a4538843f08d6129c255835308c229ac53b82e705b6060c11b8241150606fc1188a81043e02f44ab41bf8ab6394a0c1c049039e29d40348a7108d6129c255835308c2060c0dd81bf087e29ac53b82e705b608c4540821f022224e20dfc2e701720b8412b824305ce02e417082570aee01240df81b30032003416d84a105ca12ac11585371bb606841e5859d0bb6172c322863e830701240348a71087e11ac25384ab06a611840c18a8307be266a0c1ca770ab6060c53f8e530b7a2a020c1c46b094e12ac1a9804900d21184538843f133629c421f846b094e12ac1a9846103060e7c4c941cf94ee075c05c8049034a0b84173825114ee08ec2a68a6b0106011424887450d5e0f7c3718a83030638d454386451511060e235835314d629dc17382db094e12ac1bb835514fe153c72982311502087c48e85ff08bd04f629a803707420daa024c02d01b20122016c049005a05e463640598b6e2a82016c1830059014e25684a7094212ac54b821b1bc500b609e82db05ce3a7c115804900b2001c1708251039e0d04752836103b60e8c016821b083a2d94350867f0a6a00dc029807f069a0ee47578aaf006e39a4604441d956a08ec58543a395e208ec55443618aee39421a0c059039e0b841738251027a0b6c74f822b00920d0428a87a30436302457a434795e2076c6038af8868331b402441cf85c20b9c128813d1d3e012402c8a9715262a2c54881cf04760d021a1c6510c7d0d060a28147006e39a4010836900fe1e3209ece9f027a012402c82e7028a0b840a3818304a20d045498a8b1522073c1ec823b11ba1f2c03d802086830b9c0c182db1d3e08ac09e804900b20b841738251028a051c01b8e69004214642d78ea50f461f2c10d8daa83070334024413d809205140a3813d02ee00d4010413d960e2a64024805905ce0b6c170822b035a086c0e780cd04a22ac411d88c300f63a5a029c145028e1e2c010404985ce0b840a3805300920d1c029818314f605140a381791c461492047cac9025e2b8a024c053030629ec02c81ef0682001c2bb80590092014c047813d0a9e16bc0c18a7b164a01341b082e705c20d0c1288eb3160d0d0e003857700b20124029808f027a153c2d7824f01b50d06029808f030629ec02c8049027a001c173814505b6051c75e8ad90121060e0c1834106c20fbc1a14361828a051c6c38c7686870d040478343152e0dd402c805306c215145508ec501b50d860f78dd286870d04012805900a6060c1dc8049011e04f400382e7028a0b6c0a38d8704563a2c2dc83f515fe2cb40f2804d1ba613d408a434183060ee402c804900a6023c09e800705ce051416d81471b0e08ac7458560830705140a381830682361c539434185b60b9c0bf822b030629ac02c821b000e0124029808f027a14ac0a28143068229bc1d185770a9e3a2c2cf836100820d0c19f8106874729e40a2814715060f5c3d88e22868301641a08560868f3a6406d434185b60b9c0bf822b14d6016410d80070092014c047813d0a5605140a385770a9e3a2c2cf836106860cfc1d1834114fa00843d9841d151218e4542434383fe15d2048c52b0121060e00380590092014c047813d0a560b9c0a282db028e060c1ba8ebd1b0e08ac2dc8b2d012315dc048859e830701640298049011e04f40c18a9703de05140a383431b0e2a421a1c04d000e14ac02c82e705b605fc014822b00ea19cc6e385b9154215dc2cf8361152635542a68c891515060e02987b500b22b440f282db05ce05fc1158727011e050c1a3886b0b0a252c06d8041068625442938183158d0d1e16d82e702fe08ac02c8053000e0124047813d0a5605140a18147068e00840bc85190ebe1eb406d833f0f66167c4348107030521a60f28025160a2ccc0258639022a14a4597434785b60b9c0bf822b00b2014c047814300820d041a38869129a036c75c818383ca00940a3804d18d6045403a84f50cea35ec0c180c5191203e45618ad503622f92393c145028e1e2c466872711952b4602c80530092023c09e8007095a0b9c16d84a70942) (q (ReplayFast.packedGroup 6 0x4561bd8541009201140d480750ce6371c1af84390ce20b84173825100e201bc0068c9b022a2c0c08cc759193104562a081a906f6374c1ec8007180e061c58385770b5e157c58885b51611025e0248045001a06a40038b19153a2ad401287b300ea19cc338809715ce01a4585854d0e39025e58c8ab5153a0124029873f00e2043c0378007001a1ecc7018b570ab615dc02285370032025c10b819f036616ba04bc0070aee020c01281a905b6128403a86750ce619f46e380990e260ee45ad805983b61672029c73f009201140d4800705ce0b8463b845700ea19d43398d7b1b8e014c19c805904a206ec12b80690366025c58c8af9153a2ad4573816f022a020c33284f502320d7a04bc339009201140d48c7700ea19cc6e38ddf0a820d7c04b8aa915222b6c0418119023a1e440054097809201140d480750ce6371c2a0835f067219d40b78097155a2a5456f80830232199204bc1a9000e148c2e082431531014e5948b1300a61c3c57a40598092025c0388203037201140d48c77000e1cfc22b80750ce6371c3a287c70f6a14fc29180588f8f394c0034745809201c410181b900d201140d48c77000e1cfc22b80750ce6371c00c8b1915f22a7455a8ae7022a380c389852916ae2d6c222c44516b1115e6ef8049001a115c3a2837b0f671f1c1ba8b388e8b2ca41c08b250486062204bcc771bbe1cfc024800d00e206a400380db0e8a14fc3d987c700a62abc04b88c28f8f0dec1bc85b516911ece0d4873f18ee1d1429f84ad094e01c406d8ddf009201140a184a1095601d43398dc70f661f2c3e387b51bc51f2e42888c311b210041fe82fb11c63a3446d47c78092011463b80750cea35ec29f85a904ba1c3c5ab47b59552326c57f47b3919e097446e453f88ae2c4c5568b19163a14fc1ef8dd28e8b01c406d8ddf0486001a39fc04900e2019c06d8049001a001c1c4c3890c3d151e2a3872b0356091c556472796161a862db8b0e8d03019c06d460f86de183a334cd5f0c6d183e1e58d7c8acb15dc27fc5590b5d0e86583823b156106a600381cd07420a1c0d4809509fe07bc09a8ade89ff06a40e683a1050e0254024806903ba07bc581428780760a1a1d0c1a9074229dc0f18a72874307a40f78af2871b3a9c5818af303a629da1adcaf702f205140a38041004201a409b8ada850f14dc113819e835306a402e802c835306a401981af050d07c603c802c835307c429581cd05b60b940d482870752020402d8e1d1b9a0a4c0d0848101b2188406e81e316450a1e069804900be0a1c09c8add03ae2b7a143cb1703ae2c220f8c1f1050e2c640eb8b0a83e30a1c0f881df16050a1e02f802c8467031c02441a9801a00c4024402d81b2034c01641178aae16ba003c0071676045c1d08a81073a05045a54117871a045c1198ab700ce016c03181a884670d6c5868117071a00340038b3b05ce0b6c17082e5017213fc574805d00d62a04595837b06f22d545a58da91c7a38bc5698b5d0aca2bf41198297050e2c6c128823b1946244a2b2ce3d1b520b9c16d82e504620a4c64a44ff800e2cec06c868086b7045c1c6806d00be01a40d4cb2b15022ba41bd837916aa15945a54117871a00340038b3b05ce0b6c3078669150206a4032806d00d22adc5958ae901ae2c6c1188a9f004a385c04186750ce6371c08b88cb1816328a08bc339008a06d40d981170cca13fc74387c6822f045c08c8977017a0d6a0d4c007167638e458686691502183c1c681a915d201ac595854d000e2cec06b8b1b153e3b0438e41a9961a19a4540860f071a01140038b3b01ae2c6c54f823b004a385c04181a90ce5183e0038b3b0c1e1c9c3508b548e4f07cc58d46a1871a00340038b3b1b52073417382db163608c40f28c6f15f919a60038dac8c1f0364540438d800e2cec05fc0d70091001e05f800701a62a7a05fc0bf156e2a0402386a115fa00a458d81e50cd201d433a8d7b194a2d741c68b2b07b2374c2a48b5f0c1e2d8a1c6c6a115fa2a040148b1b03ca02fc55b80470cd201d43398671000e2a7c173803d05c21b7c586825103fe301c11d88d9071a2d5236fc145028e05e403680208d4305140a38d870d422ba43a28b1a8d431a8459587270dbe2c3408780bf156e1cfc58d47458d422cac39386df161a018c02e8ab715020764028473f85ce0b8405c83d9047601bc128807913211a8603580610d411c9e3938a810cd30e041bf866916aa2d2c57485659c7a1592393ce9f06de001c54f803b00c22cac1b98b5503fa31bc0568bb88dbf3a7c02f80690d432ba4340c135150115960978ad2817f001c0648a9e800f15945408681156e02340038063017d15963408ab7011a1592340c08d0d022a0435083d91656018400346a18d422c3405c83eb095a128404683d505ce0b6c0a182e104622c6c128823b10f6265c04989188d431a04540808d00be001a340c0b907d6023403880da8cd30dd41c0837f16562d546488b4a87b7091c2a383db0e7d06a60b88671035606a427e81170015161606180488acb016c003456180ce3a8a293c3751d7d149658a8b3f0e562c1a248c2ff0c6d0f5e58a83d71625115e58c837b16250e8e47f80bd11b10e4e55a8373155d0dae1a083db07b22cb21a0c4ad094e12842558ab11afe0f5c55741f787b223720d7c145028638aa0c1c4ed02d9) (ReplayFast.packedGroup 6 0x16602681a900ea19cc3388049004601c40038187036e036c03280630a4a31fc6e38671009a2c3c575854d00b1061e00c852b0aee153c28e84a705c20b9425585f70c96186c2e5411580463a6c0db8b15000e015c0c38b13031206a458b8115152a00946358b11163a2c843228b22822b001c02b81871626062402680230352050c0a3811507a602dc10b822715e601d45888675164235ec6e285290c222c7a0dbc00700ae008c0d5c39f0c3d06261b7837514cd061e02b8007030e062458b837f07122c520c4c18706de06240358adf00ae008c2a98145028604bc562810709020d920c3c18900ce2ab402b86df1606012c01181a9000e061c58b8397036e2c746458547152a1abc08a8676830f062403581868313008c0038e650091061e09b8ade819719d43398d7b1b8e0d7427a85451b8a2bfa02bc00d007a0122029c2db0942076c0c340478096069403a86730ce2371c39585251aaa2cb2011c00700a6008c1b787368047014c0118b190352001c0a28143028e14d401e83d30e6e0d4405b8217044e2be40148047161605e436f802116520114032806900ea2ad457386750ce635ec6e38dc519361c4c2948b5716b6157c2224047805201c402580750cea19cc6bd86711b8a13d4294871d03562d6455a8237085a032c2b083aa8047014c03880070286051c02b80470312008c01483d3016e09b411386788313011c02b8053000e08941a38189007a1b7a1a3c05300ae011c003826d167e16dc58a426d8a6a119a112c00703520034022806d00ce0e2458a8225160d06261368b0700960622136c2e705c2159406582508313150c0c44225956209b438f41898352001c17382e10aca3224128404780a600f4029804707a6001a023c0570dbe062402981a90286051c05b8217044a1c3c3528e1900ea012c02380c9155508960038147028602dc11385c115e5062602980070b82045202bc053000e015c0c48225004600a401381af0b8201c40d480070286051c1e9835f016e089c33c8ac10a6a0d442da843515ee0d6c58083471baa1cb2112c5c1007a06a40038143028e089402680750cea35ec1e980b7079e085c387835e879f06a402680750ce619c433a8d7b000e15dc0a184a10956051c05b8217044e1c3c0d6834702f2156c29a83510b6a16741ad8db5086d08960d480070286051c59283cf019602dc5578217044e011c57a80750d3e1c3a0c4c1a9000e050c0a38b13009a045403a86751c3235ec394818907a602dc7588e00831306a40038217044e1c3c57941158286051c08a41178e1e37241ae405780a6015c11281890352001c0a18147009a01d433a8d7b0b6e00f408b83d30e1e085c05b435f87a6050c0a38097016e032c11381ac844b001c01180290b6e045a0d7c4ad0286129c25084ab028e04646f141178286051c08c8afe812f050c0a381191551015e02b80530352001c0a1814716262c742a080970a7e045601181ae812f2c4c0bc8065012e045c6e94097828a051c011802080af014c0d480070286051c02b804b0a86025c5898b1d0e662ab408a81171ba606be0148af302330f4c11380b6822f032c1eb4115809600340118c88812f015c0258053011a06a42db8a69012e0034011803b00ea2bfc1128c96812f16dc534804b011a06a40038143028e025c1e780b70196089c55c8aff0052089403a40978b6e2cb40d484ad094e12842558b3f00a203246bf40578d422c0a029c04900a6019402b80970e4e2c0a04bc1a90092014c0328057000e1cfc04b811700c604542a18049008a06a403a86730ce22fa408c823d162616a46e941198092018c09a8aea822f01240228b19153a2c2c5ab80250a79025e024800d08ae025c3d98b28812f0dec04b405780a6034400385770092014c03180650e7e06a41af858500ae2ca45858ae70e2a045c5ad40578e7e014c1af804900c6011400681a902321abc70c86e300ea00940138a97151e2a340d7854100ae2a6a08cc1a90e7e014c1af8585000e15dc024806300ca045c08c8b0515c2383c59841198092014c0318065008a06a408c802500ea19cc6e383df0b822c1c571871516850f7e56f871316410d7e2938b3906f62c9208cca9d151e2a4c551837b0e290456012811880b32f5464c40538e7e014c02c81151651061e25382e105ca12ac2e586390c9504565578b1303522a5c00380971c2e19cc3388c07160a19d433e8025010614dc0248019001a0b9425581890aee156c6ed85af036606840cf821701320ee42ce81871665025e1c0860f16490166029873f009201140d4809706f6150408a80690232009403a8dd30cea19cc70c867d1b8e1ca41af8aad00b216dc55c405980d22a9c55685a70b8201621afc04900d2001c29b8019001a0b94255808307b20f7c02c8aeb0aee156c6ed85af036606840cf821701320ee42ce8aef030f176c32285ca80b3150402281a5000e14dc00c82db09421c4c02b855f06be061c5a68b4f0aee0f2c02c435f834a157c2a081a9000e2cfc5a185770b921d245a04187801a16d40034119826a2a3a08ac54106f60124022800d0352001c17382e104a204540128a9515162a4c38f873300a21abc5508a990dc615dc2da835f022e2a6c21e8aa2822b01c4024806f0a820dec02281a900ea19cc3388dc706be10e408a8119155505be55d86451579))) (q (q (ReplayFast.packedGroup 6 0x80402f8bbe879f0cb41e7436b897a0daa0e1ce4f0db6070c03484648c3f0b1415d88f08c1f0bcc31a45b58c1a193a2cdc5ad1b350f3e2d685ab079d161632886011c0a18fa2b2c5e503260a522b0c191051d05fe0bf82908abf043c154454d82fe0a522a3c17d07ad151631b8d4b037d150e10882e88a7f0c240cb85e5052114f62c4820b04450e8e05a83a28a4f1d3431b4525828a09c469d44f585fe13d40a845238ade179431340b181fe02c227acd4b17cd139603481c6895b03ec07f80208957126c0ad4467899e36e2230cd350661115e18482e3051208aa225c5091ce9111617182d905ce0e7a21dc2e305b20a4221ac113141910ce13985ca885b0a44149803f033d10762c4895287bf09cc2eb8d9c87b717fc6fc43d784e200821e8c5e50c450f3e1848d3b1a8e09cc28e43a9990e0c8472343a38982056a1b6c00d006e0db41d543a184a6019412b439f9a8e1b74174406580ca07221cbc27305d10e4e1748d47042214721c8c03d06a10e260ca822e86d7040c0ad435f8b5a14721aec2110b010d6e18d8160868f0c3c05a8230868316ac2c042e5823a13340af42878b0e18da0dec51d04da06f4155426d8bf6181428e42458316082211cc4c11d0908ce17d8e8c82e3179c0b841158a720452113c4cd1d25089617b8bec83ef0c2461841f183d635d20edc2fb1d21021e1868086837f0bfc0a9404b8a72012a0dbc043181506be2618e6e835307f41224189874e2ee20c3c3f709bd060e080815a82e309bc6f6416f85fe1a1c3a68151184e2f9a09ec0f502570bfc0a84119836237da08bc4d3025504561a484c11d05032e0888d2a818b131c26e40b78896057a04bc2df05aa08b204ac4cd0226057a048c3290875023e1d78498810f178431e407584a6095c0438bf880e30c240c58bd31861016602084331a2d015e2cd8da080a717f472f4051878a0f44257404d8a6604b2025c0410d4d011e02e8d888053121c3144025801a0da2011c5df0c7d001e03180c48007001c0018025012a01340118e6514f1008e0128003009629ec0148a6d004629f453b80950352001c0a284a70956051c1a983d906e2014453a8179007a00840348a7108c210fc48581b50366011c4bd404d804a000c0258a7b14ee170453f404b804a0132023c237048208ec54181bf14e900a60018029004b0094022c05b0465009617082e7000e008c016805f04a201dc03081a9004a2c9c58b8ab3161204f411d81f7166d0096012802d00be01dc02e806101b2129c255802308c20b84173825106de06a40038737008a2c940238ae3087e2382022c0450352001c1b8837d155e2a5c5828b290106061c1ed8b2c804b008c0d4802d05ce129c17084ab00c201e402f805d00ee094423088d90e9e2b7c56e823b154d008e012802300c200b2017c0ad0b3900960018023004a0e5c53f8a7707222a92011c003005e025406b802f0006008c5528a76805f00b406c8023005e06a4029804b0b822c92025c1a9005e008c06c805300be016c25384ad00ba1284255804b15622aac553837304721c540b78d7e809706a4017802301b2014c170805f05ce016c128805d008a012c19c81a9000e0dcc5838ae30a6a373439b8171180e10bc54c86a91c6e2b22029c2e100be0b9c02d825116262c545568373009701dc1d140238046000c53f80d900462ca40018a7f163206a417382e1167200b402f805b00960e4c128841d07b201dc46e402f83e200ba025c05f00b62c2c0288ab4805f0dbc01180030352025453b8a79009a29ec017804b14e9013600180d70129012e02880c914d9011e1d08b14805f29fc53c854102f20dbc0d48007028a050c0a38a7b0a6a00f41e9802106a202dc0228065085e085c1138a6d14de29cc1ec802f022d00a606480948047000c01183a909c9008e003852b0006008c2aa857503f61392011c0070a56008c2a78187012215d40248227004f034c0ff4023800e129c1708023004a01dc69885510c9d009600180070e6e0252011c0070e6e0122001c00700ae000c0128023004e06ac75e4027800e000c012836f004601c401387371c7a012406d8063011e0dd43a34027804e008a012c071004a012403381b701b5009e16d82e10c420cdc0a18182804b000c1b78737000d000e003802300ae06ac0018115008e2c9401280070046009c014855502f214ac2bb83d30a3a014c2ce40298006011c0138057000e00a40bf81ae8053011c0018b05009604540138007004606a457a802900ea19cc338872b165a15dc2a780c91b85011e01380231cca001a013c0030092009c592806b026a2b8a013c04900e21a040248003022a008c0038187004b16e459640038046011c012802700062a3471e8e9c8007001c0118057008e06ac0148003022a14ac0d4804d035a0f4c064809700a20f645f08af115fe05e42aa85770b3a076c28e404d800e015c0a181470231011e02b8023000e06ac1128059009a0d4c08a8057004606a400380470312032403a86731b8e032c1a0836b19362cfa065c04d035201d40038143028e032c10b83d3016d06260fc8286808f03240c483531ba60d041b58047160d089602c8007004614ac2bb82250b3a02b42cf42258046153c003857700b214ac17382e100a616bc0648ddb04a1014e2a785770a36014a0edc57700a506262a2854d161d) (ReplayFast.packedGroup 6 0x1c742068128858f0b1c0234185830a078410e8bd10e6e3462163c6150c32184468d81fd194214a41418cdb082e0734214845b09a2317c388829d0d821aa41638d7b065e07840b6815517a110a6214818900a22c1c68c40558c320a6430a845d161e0624297836f006e0d3c25c84170aa207f40e6861106e233fc5868c8d050614a4588869d0d4619c439d85d109f601546298b0908b61b0c38e4b0986e233fc584813f18312c261b78c8d050614a45888b0f006e0d3c20b8b08962306140f0821d17921cdc67e4b098d3a1a8c338873b0ba213ec02a861718a51b0e1b78b0f006e0d3c214868100a216fc67e4681968a2ccc1b88b5088bb185430c829906de11745888c0302721a02360c6c30d8237a43388b089623315c62f837f18062dda14cc0d90c2a18645888ba902720a645bb4b11828204d414c8c5e961f2c3c5888cf306ea3412588c37906fe33b2587cba917460dc45ce47998f322ea409f8b6e8f33050409d8c228aa314bc2a88798961b300c6664b0b83a232ea584c5d109f60152583c5bf19b52c161aa8a2e9607128c2794b0183de07a463e405f80be071a3d9c0170f652bfe056822e91a7162c4694afd82220c7c0fa4afb896211fc69b4af98a6a38cc2ce4af782562bd6725815e95df0894725809495d709943954ae985e6099456fc58919f61caa55bc65f1be529e632f8a788ea30cb432445818b1e16021d4c0bd07511d3e6e085cf0ea118f61788ab688270c4431e4341842a0d020b8c30b02e109e613c841285cf0b9c001858305b608c203ac74f00e92b661798d0895ab018c6fa497b828a25ea569c2911ad20a3a55bc2fb156d2b467258d2c95931a1c09e4ac78a720d42562cd4b0b192af618d809487a71c3c26f439187a60e4224fc4a9093e10da55dc2dd05aa0a42073c0e7020d2ace0bb8ab29573130c3214ab785fe25221b5c30b06d52ad61788152956705ec11640eb861612b42a380ea9563160c0014aaf843a086c5e545318a5a14c41484aad8a5e0d3a555c47708e628c2531c47708e6298a2edc30d0bb6190a554c30b0a8e0a4c148817709592a760bb8a9c954f0d34009851c954b0b94406415d899639ec0ae4aa386360cc21c9c30907252a8616a864e953f27bc1728a38953b05e40ff499199d234041bd8b9e915314d41a443918a6a0e42304c32b0c122642387c69102bd07d62658e7b02bd077e13788a883bb07740fa81df0e1d07760ee81d103d21c3a0eecc7103ba2dfa54dc30b02860f5e6a383d705d12a6626584de8e270bcc389860e952f2f141108c78952b132c18d8a9389be1a440b040eb82b6008424e80ea8f8f2e3409d8c128bab17543e348ff897623fa548c16511112a3e1908094951b06bc7058e3095170bfc343874d037e18dc0468a6895131f2c36c4a879bea0aba542c52b0a66188a21ac11108692a0e2958d50950306c411a809094ff16ec6684a7d82fa007c00c8125056518f62cb85dd0c7906060c088fa87470c3c1d14183897a0c3c057818294f7181c092494d860e0c8c4a64a79860e008a53bc03f045529666e08a5890430b044104a7585e618da35acb8d171e0ddc5c5466181ee39b217ac20b05ea1982293c2f90c6509fe3a6828684471d3431986b50cc209fc111441d8b120bf4293418d831a29542c58962831b161c20e40578622015a059c18d016529ce18885d30c7d29be18882e894db21a43494a6b845615dc29b859c923317fc48c4a698b0608ba059c0b30455299e19389938cb20cda4c8c2770555172e0d883291a9d104e20985ca92f709e417448e182a22f9c07688e092a30be414342d190f6352c6e0426982ee05e410040238976008a124c2d104d209224a6c65f066d252e0c680b3045d247613a82ac9233120470f4595897e165246dc20111b6081a2cac5951217177431d45b5865616d20a5c4bf1b4218fc2c78595029523fe2ef863a8e8f0b8c3a341cf865618040e748e18b9a1c7246ec3230cb2180457d486985fe21a246dc0351cd5092615581a5834a092246cc27505d1233e1068d45119708b401d81a18a620682205c5d50815230e298822e8bc7178c2ea835e80cb1554032487b85ee03e40a842e5863e0b92021c043185921a6343874d02a20a145f347cb8eaa19bc11247c78bc614723dac2ef04450d7e2d5835e8f6700340834791861a17b425d86428c3f187c4f682bd11f51d661b183aa833303fc0cc82948e8f19143a3474f82f605e4129419f851e14ec0cf474984de17942eb81bc8e8f093415547458a22167a1a1c30d0bc20d0a39fc4b91b091cce2f08651035d02c6260830b01611cb620884ae8ac30c2c07f85608e570bbc19846998bce12f434c417f8b9a05fa393c32b1c7d14ee147853b05251c7e10583a8816f133423780b68d33040c38e42d38d320b4a38ec4811a6d1536076854c8e2b180415647139a720cc21d4c5a9075107ae0f58cb28e1f2de40f58b868dbf0bc436ec0f502a1016e02d805f04a11abe1a88e43007a08aa018c309032a00c2353c11117bd17e620785f90bae10ca05bc407016d079e5d781e717051a965c98c17025e313a2a2c2ff0a891a8602e81228d3f0b8c115428985120ba2340c135175119f613786798c020aaa094c05d025100c6018822a8cef095c128855b0ceb017c0e4467399ae334c2d88cd48ad30dbc2b446658412)) (q (ReplayFast.packedGroup 6 0x36e426787da884702fc21185cf1771108e287851b017e105c2f78c28817f02fc245848f0a1e004c1a743b78abe1d92154c0f501ee1d9205fc167017d05a62678a70817f05a4009801f020a0aa455280bf02d60b0440440bf817e11e417b86dd0d0a34cc0b58b070802034440d87fd056a321c3f787c9065217aa05fc65d096a006405f8519003a05ac40684d109e624641ff85cd076e1c8c211480d81f2006400f812517fe044c160880c954b2a940b442a98cba12d41544aa582d6157e160876c8553177c21b8919160506ae55287ea82d305a40b3817902fa0aa430381ab05550aa63e882a9060e0ac20d5c65d02ce0b545e48abe82d306ac3ee81790032007c3ef855f184e05a418a8125056202dc6eb87d08abf1d940d587dd0cba157c56086851a660b945e487d095831d940d587dd02f605f414e82e90dbe1f4c1918abf85521f422afc2d505d60c1c3e9831b0abe2ca4349455f899a05e40be82e502be157c3e841ab8026007c73b8105035529c61d78d5c9233197425a85190a1e18ec67083ff0b4106ae32e84b511fe177c245862b086e06ac581448d89aa2462158c2b705761f4a154cc2d053a05ec0be82e9056e0aec19387d2853b05e40098019003e050c61681050552048c560829d0eca044456e8abf053e04ec09f80f515da29c457287dd0562036430c848d15c22b8c57383730fa90a7600f80190552048c0bc817715860a0456d829d15e12b0e561829d157d2b0600f80190552048c0098143185a041417081770ed21f440798ac1157e0b0414181390fd62b5c566861d066d0aa617081790032007c0be82a8985b004c00f817d02ee0a4414785e7020d309e0a183131a8d0aa61548a7b94f60aaa5dcc7e70582205212bc329041a095c0a1830f05d209d413b8bb9014202bc0104c2387de0f9a60fc1b11b1d306626584fa9817095c096825098130c94593c301132511ee265847b164d301e31686c897f31a4c34386de97db156420083688b0308542c04be98bfa16b43a84be59a6a321a5e5cbcb0c95031623980c497c30bcc67d8330977308345dc4bd5841a35845dcc2511a8a2ee41154bd38bce18925e8c4d3096a192c5e5864c884703e421140b7822602da3dac6fd0d291e5e3cb84368d3b32942e3869d1cb617d2150c2a1053a32e235bcc4d053e30ea289c51104de144c28481bc8a9b162436c87530eaa1adc33787b50a9a04aa5e6c31114e6104c32085910a392f2e2ab8dae9793180408b406780ce0d9a5e2c2f304ce2a8a5e0c407098e11221ccc4d107311c3e265870f09b52efe01e839106a2190e29c86428c8f13542ff8646977b00dc1a546758cea16242c389248ceb273c2c5892e85b315540fd8674829f03d40a74119841a024419482e90232000c03185831d3e08b2052c2e305b20a3a04dc0a501352e465558b90977314dc0964b9f802238422a8c3f90aa12e46519846f146d2e3e18d81f48d571aac38c46f785e21bda5c5c2f31b612e262698646970f0c8c64e4b83815208aa5c0c11107a52dfe32a8da696032c0463e81ef17012c0658081e3172107ae6cb81e303a207aa5b2c3270c912d8e110821b199d2d7e20380f70e9d125e20380f5092e1b325aec4c30bbe2d6e085815a96b30c045db4b57843a2f025aac31b15d52d46054815a969f132c26d4b4d864a2c7a5a5c30d1c490bee17d821f02a52c9632a8307164908ce2c58232969304ec5ff4b4585e60a1a5a1cd351b152d0632c8b3f864e2c8259dc3270c020ab416b8b3296730bc42064b3785e61032599c659176d09fe13f86d2963b0c3c58e4b318ca2015a597c32f02d91a46239869115792cb6239811303e92cae1f684de8def1bdc36e4b298d0e1b72593c4db0dee0892348c69109b52c96193833696430c0419b4b1f86060cda480c3ef075e240258ec0a91a89108e43d8c6308450f061f783c0963702ac1b54b19898202ac0ad4b178626056a58ac32d1a9d2c4e1808d22962312fc1a1471584de0cac38a4b0f86460aa2586c18b052919f6195867c9613043c69540bf894e02fc2794b07896a134c32984f2888f111c6624ac9864a373a562c21b179d0f4e265831f07a52a4e55d8d8e8d831b040954a3d958a076a47ac30314cd1cee1308d8a8e73330c24847378d260c04137816e8e6b173427a471f95921c62388c0ed02551b0e34486fd08411b066a584908d53173407684f48d4702342a2444799b2111c622457b8aee15ec12b46818a123ada33fc3910096056a338c2fd0b1218da2e8cca7086d15461fb83f31479141e47a82bb11d502660a4816c8013174439a87390a0e19fc004809888ab11541cd4549802a0eda294c21d177913ee1fb845d8b0e19a2214c43d0a9217d2206c31b099636ca163c0bd0e3d0a6617e85890cd107862658a92830b132c3344129861a12d47134055861234ec2a185ae808f154430c86150532011c0948055198104a60948371030a2c3c0fd8cbc830b300c1bf8d5b171104a665f805583f6356c5874047853215440e686110c32185422e8b0f03fa01546828d0d035a33b46688529025204e462b85ff008e0a6c64c86a91af607840698bcc8253341409f8c1e80ab185430c829908ba1a0458781890a5e0dbc01b834f097215440fe81cd0c22015468d8cf31942336c1418529030a1a743388c990e220a6c62f82c7086e) (ReplayFast.packedGroup 6 0x13542ff8651065a192a211c2f30d2634cc3a686d10e2e29d419885bf09bd0efe054836a876f04e409f8ad11a550e6619482e304ee302a1aecb6317850b461958746859b11b45e042c784ba0b1a091c25d02450aa625882a884d311fc1cc424985be111211cc657179108a62c9835c84430b3412441bd865206f20c4c3290e91048e17e853c82330c1c19380c98caa2f2c5bf40c78ca2008a022c3270cb20962017c17914f9007e3298bd08027143c00983031566160c001817b02fa0c9c1744019860600ba009c50f02f605dc0098ab30d1a0c4418782d102ee08bc0468ab3061e1db41888815037e05ec34680ad0d161bb440080bf10220efc4024013808a143c0bd81770032004c16a822b01a609841338a9d0f19004e2c1800302f605f4537817702f6145401783090582004a00cc583008a143c063808d003220542a280a90ed900661148583000605ec0bb8515019205ec0be82e90032007c0b681190656194c3f581230d4d04663e180bd1009031e2c1850f02f605dc1158311061e0c2440a876d0bde1f4a022c0450a1e05e40bd8177018e0c0c28c8ac8818f05dc0bd85150eda062440a80c702321a3c4008757015a29a42484189866a05b208cc2ff018e1a3c3ab8286818f05ec0bb81bf044a02346a087d2808b143c0bb817b0a2a01141628610808b05dc0bd8515065e05e400c801f02fa09a454e84230472024408c83b71bee0c4411080c7008a0494204822f08b601440c446118582108c3c7455f865a0ba228cc0c9045514561878b828a1f00743c5802d058a1eaa017c5190a1e05ec0bb822b005e2aca27ac515005912e6269864c866b04a405f430587e62ce2009c0130fa50b46160801285431a1c38c80c48027088419a83050fc61f9c2af80130e2e1c6469986870e9a34b430780ed0b9a12e455e87de8027004c15085cd09ea0b4430740138026007c08242a18abe0bc4150861102a50a862af82a10c231a1469984b9018a1f7a25cc40909021c74303849b1612118a150c2f11a5a0b44150849085a31d2c69981311a550a8606287df11c212e416882a08abf0cbc11c42d187762a62110c30505a20b043ee82211a5a1a1c38c84cb05390b4619a830510961f8c16888408a9b12cc1ff84f28a37195c12c43358cae134c393851b017e30b4184831b065e2ba419a451b8cae2f2415d87f888f729b40af4423861230b2182c30505821d92182c179057619f43b44281850219d2158c4cb1b710aa6268847f09e50a863bb82250fad0a7623b84dc84430aa421187dc808f130c58b401d953a00b40bc817b003a0a84066832d04a1007613480470c36185454e8019003e033400e812304d2011c30a829c803b00b40bc801302f600640be8177003a0abc0d587eb0f5208e4554829115761da418682510ff21f04105854c808f09a42b98a9d005a05e40bd8177019a088402382a104a2024455d8238808f09a454e8573044200b428c850f02f205f4023859f0b4212fc31f8b4b05aa19e411c404784d22a742b98221005a05dc0238305047238f414a4239856208e2182c2690c320a760bc817d06560aaa023c269153a15cc11080d901a600b4312829d008e1eb214ec2690ae62a74287801303120d3c25c83d5094a338c47f8727053a0aec2c488148443143c009861104420c142f3834e866b1eac15d87a8860b00b405f816c84430334069802d02f205ec00c801f02fa059c11082d50616094415582a1024606ac11cc7d105821faa110c02d066a11ec1108239060911ee009801f16b9088601685190a1e167c11c82210e462ee417c82c1102230644004335805a146428785e10b3e08e418283351022205440083f989960bf427d43358442099467143058f561efc3dd87af05e63062150c2a10f4609943e142a184ba09843d541ab85421ada03fc17902ee2c2c642402d864e05ec0be802d060e0ba425080030b062ada016c1ab005a01fc3df83050ebe0c043d380bf0f7621a438c8d2f0f6101fe0d5807f005908862c4858b106500b60bd801902fa00b4174407f866a06ac03f80d304410a762c487f8844305dc1108b57178e08860bb8221043e32120d5c29d06022a740d5851a853b0cdc0bd817d066a0a74174407f8006351c180807f03570b0c0d582bd0fa101fe2af851b060a0c0417585190a1e0cd4134807f0b9a02fc2b9859f0e4611ec3c183f90ee511ee134857308f61f2c31945ef8f96124203fc26900fe146428780bf0ae6167c2f787238fc61f541fcc0d907f2342a23dc84b104e0fe423d45ef8026007c0bb810501e617ae6128283181901fe3c3807f02d61dcc3c183f90309157e0bc817703fe146e182875b06021e3c0b5879d044a132c3428d331b7206ac3c9451582f605f41818ab315620ba2211c0f30ef90ede0bc817d1bf906ae0bc8019003e05f41918a7b02f205f458740bf82ce02fc15480bf02ce05ac32b801f00320edc07987dd0916145409287df022604fc62f40bf82ce05ac1db816702d6108c00f8013020a02fc2af82c1102a202409586851a66195c2458515179206aa28ac4b10a321454287851b09a213cc1ff8401154d173e258848b09e5157e05f87dd0fa61f9c258812b0d0a34cc55e87df0e6a1c72211c6570a1e146c05f84170bde007c009810508461d943c385cf1851108e21187d30dbe1a146998bc90fa2))))) (q (q (q (ReplayFast.packedGroup 6 0xee419e80c900a220fc417841f00ae1bfc31d87b680a338c4189802309862d2c0a184d5077a0e44028804708223632064c3b90626008c06481af0b9a007c19e841f0df2355c2ea8647008a14642d388130992114a2eac1af0b9a0cf418980230192107c37d8719003e211c2ea8b4e819320b441f880b09aa03222eac3f30a3205944074519808a201a1dcc65107720c4c2618e31035e008c33f445386720cec1f983e087c70b6c3c0801f0f0a0cf419c833b09aa132c1f1876f064e14643c486550c9608fc59a845316a5146600f87850973132c25c43e38636007c3c284cb06720cec3bd83f30a4213841f187630e2e1c8405c832d1aae198c1f08b550b4e35843b044b986760cf4316823e823312ec08c44ad8626031a1dec31309862efc023804100960d4429a851885b70cf419d84cd022612b4382866b0d36057c167870a827b0594409401f85b6007c0b5880f099a04f43ff8475095a1c1434d8db904721fb216dc485003e0ce419d816b077a201c26785210f8a0b6c278873d09721fb42d386528a430c8412142db82d6007c58388170a42200c0b3876f077a0b6a290c4b307fe144a1dec16b003e04f43ff83f1100d0aa6290812a803f059c1de801f0a260aa425884b30d8620b43538778803f0ffc00f43bd88d6121424583bd107e1a9c2ea46c3827a12c4259881908f220b235bc65d00ad17561de87808a3b0cf419d85d48553059c1dc801f0a3a0aa4235813d0d4e0ef440f847f10450e161a187e085530ee400f83850a3a11ac1fa86a7077a13bc16082a9099e1adc3f08dbf107d1ade23f8836877b13342568da515790e1609e851d070a0ee400f882909161ada1c2c3b90b0e1b0a154c51d05e20ee400f846b063604f419e833906761c7436487090da61b9c37a86ed06620ef415485bd07c20e1440e471d89da2d1a28ec13d0eea0fd418d833906761474130826704ca1d8c3ae8761065a08343bd84cf07c602e46b080910b4e1dac329c3e11ade36e228ec31b0a3a0a8c3c4451d89a612d432983430e4e1d9c15a876a85b70cec28e4243817a0f8a00fc71d0e46007c329813d0485007e17082db003d1c8e11c82bb0ff51ade42284790d6d1c76179813d06761c743ba8779050e161c1fa8cc28e3b04f436185870c5a0bcc40c882b06360cf419c833b099e0fc436586c90daa1bd419885b307c11b0e19e833b15b2133c40e882b06760fd439c46b78f122114353c33d01ea1b0c36f413d827a196e2478401160d0f8e19c833b099e0f8c0b0463b8cc62d52154c33b0b6616e41de413d880218ec32b848f055204f425886a6827b18b419e833b0d6e196c41f8781027a1a1436684cf1071196e316833d0676133408986cd0bc61a1418f82390cb51ade25b86a789a613ca31dc657091e1344279849d0c75196e3b5813d0fe918ee26882a90c5a195c247873d008a09642ff831508c6043c2f184cf100e0aec3f945e3867a0cec24c869b02bd0aa632b848f0bc62124268840109e60aa425b88450f1203d40b588171a5a1a14699883d099e36e439e87fa8bc7134c32b848f080205ac279881702ce12c455e878917f221122edc5831aa517562c38ad88b93161c248451d8b0e1ce2289c4d30cae13ca27ac33d0672047422487050d360b92256c33d0672044c224430d861a17842c2415582aa29dc085449386760cf4364446d88ee37043a7875509261bbc14e435d955e0d72213c1d11bc9090e25a8b0708da12b4714800f084e18fc1888243191d109e2698579084d12b625a84d30c8218ec16a8c8f0bd21764213851f0aae15f4553446d896a0f2c485834887970f2c45440c9864e0c1c25f80c8860b0994182445b8426022a1afc13f16d1068601f81a0866b19645b243338cae2e22151c58717c1004e00985d484db004c22d4257802611b2064c013019104660098118842f004c5e6401f8026007a0f5c01304ad075e00985128137004c04d41bd8026176a075c01301d5062600984ac8297004c0a5417d802606220bdc01306bd05e600985e280a7004c0294177802606f2086c01304d902fe0098d6280ff004c694402d80261722013c0130cb50086009810c803b004c28e40198042004e009801d02f205f403f82ab004e00b432f801880ff01fc195802680ff0ccc00e401382f2004c0bb81eb0c2a0076009817902ee00740eb81e318e500be0eb81e316f1009e00982c5057a1faa00ec07f00270074017816d002605e40bb80270d4d0076009801d02f605dc28a402f817e004c0bd801d1a8605e40bb80268027004c3ca832709e9004e10b86b7063605e400983310da234cc19a8651005e1e7465d87931a560a8c1728ce70bfe1e6a35bc17b02ee0bbc178878b0a2a1d6a009c265002500be195802e842f1e8435b87950636085c574878a8d6f1e840bd8177005a1a9c181808d045a160c0b285450eb5085e1798177042e004c5f083310b061b4c5598a8b061e1d6a353c17b02ee39e4016468d97ca362a33cc3f3017a2a52017c73d0c0200ba30cc2e1094e1932308c5890e5d136626c8dc089730cb425c45d58baa12f46b1871c8a8f06542a345fb840e00d4100453d84ea393213bc5fb04ee0ab228cc3131571143e18d8ae888db051469482e685430a84112445b8652083412881bb0622116c694814511b1116e1888329041a0b9c6ca8bd4888b) (q (ReplayFast.packedGroup 6 0x8ac117852b0d050fee0c58d43045e18e421d43e3802e003408540e5828608340aa80e514dd0eee18880228773104c02943ad80a61d42057c0af00310e2e13a8018870b0c4c32881af0b2a052c2e98384842f1944209821714e60e160bd85fd0ea10d0e3288216867b17dc0bd433b8b5237fa19cc5970b220072182c5a918450bee286851685ef34cc6438a2a85d719c4437400b89be1c0c2c64005800a002a16dc4cf05510ad61d683d485530c7c08880f515ed0a6625983fb050b123c289424b85f213ea09ec0cb141d045644a8225136503e62678a5c81bf133c064c5a9017a321c6b78c22810f098418c8db280a30fcc14c401f8d0e1d3400f402b86420fcc05e81e0803f001417f812b02a60a1c06f802b0cf50026125801c800b014408a84cb010e001406484dd0c5a0b3c38b871903ea34cc343810f003e205c08982251b7221243f487fb0c1a2e1a002c1150996014419e833b001204f431682ff09321b2c249868f0eaa1c645f386371b46001407c880a80130024316813d827a021c42483b9022904f6239811480130454239805106760cf408a84cb0d961d5409e80090b9a2f9c24c869b010e21241428d2b021e1232142c08700a20cec19e811509961b2c3aa813d001217345f3841e827b014408a84cb09261c6419d833d09321a3c04380ed027a34b4062841e8013014408a84cb06760cf424c869b010e002417882f705fe205c3f48b131b721fea004c46b00a20cec19e811509961b2c3aa80870012160c2488285106a0cfc3568829081211c4424428580a20cec19e811509961b2c3aa85830922124c38c808705090026028811509960cec19e84990d1e054c046846b093e124c38c84df07d61b2c3aa8417010e364c0048491106a0a16595883c8013014408a84cb06760cf424c868f02a6124c38c84df010e0eec41a80051006002418f87f1162608943ec400980a20454265833b067a126434781510266178a002c05106760cf408a84cb0d961d545f384930e32137c24c868f02a60eec0a886630a0a140c00284fd09f214040048aa2803f0cbc0288149003e05b2043c08700a2052400f804502d903e628e8114810f0454043867f010e11ac08a84cb067a0cec07c84990d1e177c25d80510ca2031c47f82d505d6054407684370a6a128c325864d0aee014a07cc115059e2cb453c811500a2203c06383110f6e0c1441c4087822a132c02884dd0e321a1c04384bb05b608941c24087822a03241678b2d067203e43288343010e2cd45a9838b1b05002614282fb0011090e2f38b12809b013415740f9907e1f84028887b01f21a2437e83e2827b014419e833b0551045600f8115109a04f45928812827b007c18d8243108e133415a8843022a21340288651081e1fdc18687e5107621ec3428d3302be321c09e87cc881f007c1218847099a0ad4421846f09e90ad600f8115109a29e440980c706221ef416a86510bbe0b5c6ce84bb06861f9447f82b50fee1804218883b058e1f34542817a877b0c1c32a863e8487007c08a884d0ca2090a125c40f0865090e2ff84d5003e192c16a832d0f9a090c00f8115109a18fc25f8831003e20ec1f785208487007c2ff84d50c960c9c409873d0fee045442682b50bc21f9208ac01f1076007c08a88130636014417f862d067a0cec26786cd0d921a14368874b0d262ad40958c87011a1f34307863706620a142c182fb0fca26743de413d865a043c00f8259108e04743fb86010e2a398c3f282bf0f3d0456028862f0c5a007c19e83390676011432c8847099a1b3438486c90d0a19b4349883b037e0b94643808d0fee1f340e78601086238145a684a50b4e1ef41f081db07d620c46f883d4811f16a4190824a80a3007c08a808f1086014409e846f108d04f600f8115027a21343168051008a204c18d883b099e115a09ec01f022a023c421878500a211ac2618313027a11e42378825108e2c643288b4b0296180c1b18bd708c904f600f8115011e0ef43c2408f822a007c047883a82070c3c5a8408f822a007c210884d067a133c31681031062023c34d87851b721fdc0b281710a32204a081c01f022a1e140818b190616090a081c01f022a1e1409e801f022a1e1408185188843007c08a84ad0f09045608a805108d611dc239877f0f021024022848d0ede108425c8788884312ec2ef83430f2d04560288453084204542ea467f88ee11cc41f46538ca6194432382590aee0cb427f46538ca238c208ac31308d619440d783bd022a052c2b585fd0c51175623b8844877320f41f983b90a42169c1ed87ce8843114c02884ad08e6212420f86990841147623b8473008a20fa25cc62d09960c6c22bc1390bc5114e2298050877334bc37983b888a718b426584930d26114c09c8d2a88a7132c31684930dea1a4c265816508e636e440787ed09aa16d42d38453100d108616087e887c70cf421042438fca0b0409e405187c60b6c00f80510486107c25c8847008a204a20fc849008a205a121c41f10920c6c41e801f109a0fcc27082430e2e1f3c6ab83db0b4e0ee220fc01f0972107c418851d099e20ea20fc01f083e115c19687cc88af02ac0a1801f0a1e1ef418783a3083e1f3410682e908ae146616087e4883f007c130868d10750ee619c833b09920f82064c33d0676132c11f40518ca206bc2e683130046) (ReplayFast.packedGroup 6 0x28aa373c7190d0e1914355c303166519fe45b822513a519164518225137d18fe263847309ba1c5c6998abc8c2f02a40c58d43014a083c0c48077036a349a085cdef123a042a2f1cb8113d516366dc897e8017002c29dc3ed145512e6517858d12810a2630b82ae83d701e406d41d786422cb20d2c5e30dce07ac0d2863f088a075c18d82bb126a2ba44ff41d7888a05f418d82c1124a2ba44e74199858219fa0bec6070652050c18581d704de17e406a84b91c92007408f817d0a76066400c829104260a2231fc1a50dce11141ed85ab07ed178e0d281eb008a1b9c265864513ca178c6998717053a288434c863e8c8b11143558a27028617cc2e5864487cf2bf44f243b789960c6c1db84dd07ce07d237bc2bb11211aae513893f00a2287a33dc7030ce113264d7822511211176355886a8467117433d84c9001608cc44c445d927a24dc264845c894b220c2e489c2841327bc4f384a5135506460c882088cf7281451e88928c071c6433d459d8576219226cc3291bc10fde18780a91a8a16741c5c30f041a02a425f4353841a1452080c10101fa0b4606080c3003107ae265818703d6132c37381a50e2e1c643908d330e9a198c6dc82d1168a2d5416082c506a6111449e435389961c5c6998db907ee1c64375830f041a02a46a2858306a6350c65588ec86a732ac4d842d183d60fdc02281a505a2111430142d18dce07ac26587171a6636e438c86eb008a0694054830f1a8a160c1fb8cab13cd07ae265818703d60c6c26586e7034a1c5c3908d330cc634ac0b082c1021e02e437986071cc6035457582c5118907ae23881ea8517162c65540e585160c4c1948143015217cc072804685170ca40a1820d04da29bc0c180c101860e2a0f5c4cb0dce01140d281870e2e0d4c38c874d0dd6355c265814309be136416883db0b4e0a2c05c84b91956162c0f5894885a3132c0a186f70df20c2c0ef8e6705a20f6a37bc32902860c3c10680a91b2a351425f8583181618dc05c82c903c1136637b85f309b10d4e30384cb09021a6426f86fb09aa0f6c2d383528b970c3c10680a9030614546a284bf186a16742bb85ca8df728bc12589bc8df3002c12589228def28bc33889408de70ca40a1830f041a02a458e8d95097e302a373c04517651b6e11281db125d1b2e17f8c188d8f044418f847a8d870c9c58f46ad910a0adc44846ab844a2492353c969044a21e21a9cd571a660ebc1f0835308be1194202810f0d9a0b3c0af469b8d36132c6dc85c910e91a6e57e89828d23156c272467b89922caa0d2c04503490f9e09886aa86a30fbc1a8428b87da0f9a144c28b05110ee632883b880a31324028463988de2d7a048c20d012116461948c1e83af0ca40eb4551899a1a420d2c1a50aa21a9c33d85910d36265c524848709960c6417982610c72108c6d886071a5611dc26a810f1c3e290a353c67b0b221a6c4cb84710c711a6e1f981a48d0711dc57e467f857626ba33dc3f7034919164dd80f7144118fe15b89ba8b23069426fc3f307ee287a159c4771451069615984cb063616440d284df0e2e1c64699874d02be043c06582c10c7e25e438a89688c7f0b045a285b593061c544b941a58b220acc26584df06361c5c69980cb02be043c54a80bd09aa18fc2da85a709be1c5c35c8261010e0b2c0d28e7e8c7f137c39086630e76281231cc679057627e22c8c2b30636132c26f87170e3234cc343815f021e032c160859108e212344b2897d0e661b7c43a45918566132c26f8a95017a0b0438b8d33019611c42c889b10e66224a2eac26105450ace15985d5130a132c26f87171a6636e44ba84cb131e13ec12582c912ce057c08787148c07132c26f87171a66178c38c874d1b7217964f7858d1261178e6dc89e48bab0acc26584df0e2e34cc2ea8321190e057c50f810f145e092c38a89bc85670acc26584df0e2e34cc6dc847112e9177e3288646856711c42ea405582860cac30684d50b6a09bc0ef80ff01f601546f3855b02420aca2eac4cb09be1c5c6998db90b87321c4f345af857628122ccc31904b61caa2c9c6f705391646178808686a316a42c583508af7279c15b89bc89b328bc51489bd08ee13621a8c25d0b85068e18b8319130500ee2fc85e5003900d631082008067068c01f803b008d00c601a8033014a00c20f6c1ed190907ce01b835083cb07cc0f28ca88ac716f468543e789920f9a14bc533052d1086232845f1c26102421040b3841a02cc1068d4d036605ec4bd80ae8abf135432284688a7b14ac46144579ca6115a29bc4d50b69115e22b85ae8a4308c425f859c8a3b047c29e4519919608c228bc20d060630dc6a9435f8f8e05041af442b8a1210aa282cb8d02722dc2281c325041a0c0c6a984bf0af616720a2c1451ae51406363822e89fb062c21d8d4283971b6c0e5846489f3304c0988c4489eb12742198bf108bd12fe1188537045512e60dd81211cfd1296264824a89471c7c14e436386c6158a24fc121023e02ba24cce131b79124e204845f00d6387a038c5cd00e111c626a86510e4d11b60a2872c815f02bc051801888af08441184453841a157a21bc231045e00fc6f34433893a2faa159c26f05650f562cc8593003902be057801880b301641ea4421893a10445ad441f8ad615bc00e40f781ee11b2057cde71bf5028605080ae881f))) (q (q (ReplayFast.packedGroup 6 0x14940cb80750b5a16ac1e784a1037908ce05e8304842f0cac6c78c9d0d22193a0edc32d042e126c72b864b0b560ee20bac26704c2238a0b9c17302ea1b120ccc127189d02960c58d4309fa1aa4052406780ce0d920c3c58b0126076c5be83c080cf019c2ac8e2104a905c628082e3052d05be0a1830f08a5056e32b8e6682a717fc19941198d56056a005c119001606940a9818708e618fc1f34153968203960728119001606940b88119034a049c00584d70ca205bc089816d14f2042460081530d5903960728119034a002c0b8c16f08e605940cc83e682df27ec15b89ca81cb046400581a501ca11cc06287190d0e2bf426440e594a627ec45780e51395046611981190e6605bc1198119001606940b88715021e09b45118a4b08ee2e3a119c1a500160464119816f046e031438b8d330986090c10b824a84670694005811904660594136c0c50e2e34cc14580c50e321d3438b8d330232002c55e8243094a0a3a11bc237144505be0b2811882a703cc07a89c88233054c26b811902da19545ac411982a6002c08c88850582253444e41198016069408c826d018a1c5c38c8d330d0e08940b7426d876e288a08cc1530656002c0d28655060e0a0406287170e3234cc3438225165a075c11382c90d4e02e436e89c9023212ec25383bd1be617642f4826d07321a041cf42818502272a147c671127d054e0a98bb285172af45134243957a075c4c2416f957a26ea0a9c1a500160a2c0a9816f03ae302443c416f84de0c0406287190d0e002c0b78b2d0592054436e80ed0486293a0a9c1a500160a2c06287190e9a1a1c59681d705921a9c147822502a6273c04686710c6e176c22e428f801622cc33886ab10d50a2e52988af0996128c525828113960c04137816f0e32137423586590c022f4a140c2250d0e1c646978a44830f061c511423393960b0411942378582272a119c1651445061e15d89fa81971a14065868882b70c1c39385850862126c2ee8e551be504f61818bb6822b06240ad40e589961b1a065c6fd092d002e09e81a500160454072863f051e1c5c38c8d330e9a2d1411981870ca206bc2e985dd02f610c418d8aeb019508ce5aa89608197032c49c41878582061c399892b0b3225ba0c3c9610b32269a072c1150016069407284c30e66085c31f828f0e2e0b04699896f190e274a09ec6d50dde0a3a072c63f01520c3c26581870e2e1c64699874d01ca08dc1fb8d450b56160c53a813d0656180437980c3046508de5a289a681cb132c0c387171a6608dc64380e48467366c24d81c1841a0c3c05483530182056c01f814500310456005832f1765039652f899b06321752005c0e500161ccc08a419f85ca24c208ac1151765039608a800b01ca06945d9830b0382131c23984dd0e321d34119826f0e2a180433e8b9f00d237d40cf82930b2217342e585870c6107064a283f9147104565a0800b81ca045400581c10497069432881af1c6217742d085770862049c2398b2d02260c5462f86130c91070600580e5022a05940e0423395fa17920e0c4c708e6137438c874d0dd612e426f86f905162522005c11502ca06941a181a501ca04540b28945137e002c51c84cb030e0b0c47c871b0e62130c1898a2b06a2262c0d88651086216143208e8b11b5002e265800a822b135c0b680e5164a069408a84c703ae2cb4164847309ba1c64343874d0382092c38b8d33044e02e41678afd1aae0bac1d783ed0d9a08cc32c85a30c0210c459d8a810b4e2e7c2d2819b07c2110c65880cf050230aa175c4fb1175070636d82250cea124208ac1c10caa070418384cb176e04520e0c4cb030e1c64343874d0382172417541c18db622fa072c0e50382082417b81a501520dac555814306861ccc255820d065a0e2c1fb8d43079e14441d044ab95fa140a17bc1c11766082619383091325070607281a503820bdc1a1847309562bf410484c3042d140e0eb897489571bec263847309ba1c5c69982b70b8625d21a1c53b0bc50bde17b84c708e6137438c868715fa26ac112888c838303940e0816506862c94263847309ba1c6434387171a662cb457e8227059202e4281808d02a613ec44c4343834a132c0b28115830e1c5c38c8d330d0e36e408a41c182ca039459281a5038211cc26384dd0e321d3438b8d3303ae1a6a0e0c16503820a3e26581868383132c38b87191a661a1c2c68c870cfd039626b80e50382302439285f2838303941a1861706560c24137814305d2083c25587150cfa0a3c27281c1031112ae30b80a906560c24137814305d2083c2a18197021a32746c784e50382156c0c484ab0c9d0d0e35580e5034a0d0c1868473098e137438c874d0b9617240eb88768b97075c4c7434391461b2c1868a38849713ec44040e584960d0c0b280e5098e11cc26e87171a66129625286f281cb06944df80e51472172c07b8a308687092c0d286ab05ee11cc26384dd0e321c5c6998343094b02e411343438e9a1a1c13684a485ef191434386031455092e0d286e702ca0bdc300830f0152092c32884c3018e0d0c023843107c6156c543424b84961bea17bc16505ed1b9e37386ab098e11cc26e87190d0e1bec0eb822510ed1b9e0d286e68df7075c4b3424b898e075c125898e85ef262c26586fb05ee1c5a252c4a5044a254445346e78dce132c37dcb2b0d56) (ReplayFast.packedGroup 6 0x12fc0f680188183030c06040b180160a5c15a8b1b0106046c0be81bb01f602c4185814304fa01540d284cb0426031414e8a0684271c5c38c8d330e9a19c449c8abd126106ee26b82bb17222bf20bec11b056a0a5c04180fb163602c4185814304e2298c0be827d00aa069626c8213003206ec33e417d95fa27bc12a8a0a823709f402a8271056a02c414b8b1b010603ec0be811b0bf2027c00c828b056624c449b82f307e60cb41ed840d02f6099c46381b303490ace33880510eae18ec4f3428b89960c7c08882b107a62bf421183f30565046e14589ef141624f4132811a851704441e98afd07e60a2a15ac4d702da0a5e13e8c0900a90a2e23b8a5a84e32c4400542558636132c14e8b2d0e4218ec49c41eb9a6a2d52037c0c300dd03061fe81ea813f084c06083b3013e022a0f6c0c304a906960c9820103fe14b406681a480df019c03741e78b0e0f02037c077036601ba0f2c37519dd06460c881e503cd064666e81ed172501ee03d819084a70bac14b42498a6210b20fec0371a2d069616c81fd034908fe0588a9a846f19cc11b85b30b6e343a11bcd150b7a34420fbc85f10b6014442741f5841a0c2475041a588760942063cb4916e5015602a81d7009d021e07288ba81070c2c58c40559682002c02a804f018e2c440418679076e22da041c67904c22c6c52b823714bd01560278083034a2c4433c8261063213540fa81f7015a015415d83b7140222d430b821680ab0c64130867903ee132c02a8237010e22ea02ac3090cf2132c130831909820e8c02a85af0e762e2c59b871317c21b4c1f584190b060ad460341f7847e07dc52d423f8236256c11bc4771715046e17784771b61020e0d2804f1622132c0fa811b00560c245178a29094611dc44f8083163107d626a85ff067e057620484810926117c6bb8d908237132c0158a2f128228a433d829c821702f411b40e5990e0fcc74440c7805628aa041cafd061601544f3401f863e132c26e81f51cfa1c6408d8687003e020c0df40b5815a036a038c407022611dc26583f309b61c3c38b8719059e34cc38086c90516089a027c04f00e202d44b78473018e25cc0628afd0e3225943a686710d56244a063c071022611cc02784cb14f225b414e8407165a057438b82cf0e0208fc16683dd12d502d6022804f80e2259c18d804f165a25ba027c07112ce01c407283b710e60c6c26585ff018e25cc1798ae908460aec489816112ca0c3c1d180b50172013c19583e312d60fcc33485830216004421b40c780e20c4c063847112da1a0c4b2407196822ecc00580b10616050c5888b19163603ec038825308ee26241388055049101c62658afd09ba1c5c38c8d330e9a0c34038871503be19f408780691a56379c338891680e3132c26e87210cc61c643a68afd12ea0c1453a82c50c1e160c03888d4861b263c58485b4800b00141ca430596aa245217bc25d06750bae09d813518010a5e5bb813116dd085e300821685170f74166428181ea268a138c9991346014448d425388e611dc4d04249857625f2111c0c51a5e22da0fbcae912a9021e2c982f1010e296a0dec20f1bf5021e1f9808683732ba44934175950a3542074c1b1065218043048a811cc63984155817b0182030c07485710bf600620b1c321187102ee124825280c70be43168222809f060c24f848c803702ec027801e800f018c00d800682332e844c8837717290106020834c80fb0db4563407980fa01e400c410781c63772023c1191662011a064c0a70711011e0648047167e197c064c0c90c3e011c08c85e1161a07dc27e82710152029c0838dbf0f2217b41fd81f700fe09cc03b83390372349a026c175009903261868046809b263412f88fa808f013402381190cbe2d32026c0470192253415b804d130104160068104819327341458970808f04640de804701920c144e040c9808e2082026c9fd01be280a023c1190622011c4c689c1018e11c42c28321146628dc07c8a2d0b9a044c05e86610f6a058a023c1190622031c23880c9157a1a4c343804705020bc436e82c113b1011e30086511c0a046405480470622031c23883e31bea0132145c0df13a9032652e80f9134a03245284243990e0984230411985160bac592811905160a5c4c68243051e2892121c28b0e66090c452429785160b1c5164119851604644a3892d129a0adc49d411982320a2c17b8315051e0a5a18acb2506090bde4a6828b023228b4163828f13190466145811905d72c944a3411982320bdc1758315056e27f218ac187056e280a17bc9cd030e2752175c28b129a090c512411985160bdc08c82eb02ca0c1615b89ec85d70adc44b411985160bac452865502310bae145862f05d50bde54889c085d73564546843085170a2c597429382be34cc3688aea81f3133407c428f865a19442ca828f02960b5c149817b0b020072149c6510ba63672147c5110b5a0eb2026c32b0ca218042c2827708620134320428b85161ccc149428b851e0a2c1c2873305820a5e4b882c713a90a2e0a4828a85270b04496428f8e662082145c651061a10c4546828185822222019c313098638ec019426d85ba095617182731815092e2c3826717c1090e0c38a2c829b1a3c0a642378b520fbc2c384cf18461bd43758caa83b70c146b68950837b19440ed4075862208341168d45065a)) (q (ReplayFast.packedGroup 6 0x289c1f789490c7a007c2d18093167a0f0468181690de2106c0a640af801628ec25984b11c860dbc63488a9045e002c51d84b7114e12cc5138949003e024c5e740a38a560a92050c1670cb608e42b9856f00aa123c200816b0a2612c405180af11ca237c05088d505b62142058c317049502be057898f1306267c4408281034604442678af51a5902be1628975130e21dc16d898881470a642b9856f047215ac02a81c50cb6100424785130962195c0b580a3015e037c0588a2f01730ae450240b18642097c2c38be1113e28a417f832101ea1b7434286871a661b4c04a873b1456279c2ff864704aa069c1528c0e815f02bc4fc82b9143d02be2588c870d261a1c12f83a9015e0b2c61986dd149d02be6438d330da21a4c343825f07522f14165889d0dba2882051c2990ae608e432d8401091e144c258816b0142133c06f88eb10b224241548904814315cc47b890f10b615cc05040558cae015402b40a18c5e08e414c8149091e100428984b1057623ac477885511e617246a586de80af0cb428f4055867a3962029c3f50e81006e00d815e80a30c6c1788242809f002c5308a5913a9010e005894703022702015c30f1bce0284115401f9292162c513400b8162010c02a802b003e002c028831b15d2015a005c04f0056015400f804300a2002c1db80a280a30edc445401f80560154027800b0066010c18d82bb015e03941f9801f166e01440f08053034a248405c85ff1501007e015801f1c1224bc132840c815f0c6c2a883f301c9015e1db8862808700ac00f804f00aa270c00589bd00a234bc49187170e3234cc15889ab0066220c54580e9008500ce19684c100ae00ca02ac04f051e002a027c0af0056013c02a80bf018903960dc89d6818b19e41db802b110e098433c800b0056275c5c581d708ee274c00989d0817f02bc0058651076e0154015804f0cf2221c15d89b108e206ba059c3091a7e085a057c02b003e01540dd40878e7e12041d884ff1ce500ae015808680e30984346402b858200aa02bc32d098202ac187810303060d4c1068d45020230d412880b31b7500ce1878103041a05140aa402b801600ac01980138bfe13540a184090e7e120422f83b10766124c00980bf0ab22a8458c4033803e00cc02b816f01ee007c13c8071031d015e00f800b01560c3c02b82f901ee28a40b083f301fa262202bc00b0982040c13e83e3003e00cc13c818f065607043794033805617fc26a800b098209f400f8651062611c42ef84450ca6052c3208b310ab6153c019402b81ca007c0158057128a01445154057803e031438b87191a661d3402b8671003e05f407482c31191015e06287190e9a19c40eb89168057039417c800b0156015c00f830f015e28ac01583f3131603f66a48184815f002c17c84c1020603f40c180c50e321d3431b8583061e002c0558d45018a1c5c699801f03ae089c13680b90586180405788d7036a08d41a340e580ae12b400f8a3908e628bc07283f3131e138438b8d33153e01c607482c311f9015e00f84d71722015c26584dd0e2e1c64699874d00e2370451881d7044e0b944c480b913d21bcc0b74071946a28e40388a2e80af002c00f8651051e015c51580e51315021e5d9801f91ea2c940588165008a07dc0bb8053018a007c38c841d10c5014e058892b00a2274a00fc0870016132c0fb80b102ee128c17f865917d211cc06287190e9a19c431b86350f4a24a42c185cd003e0d041a2892100a61b9400e4177810e07dc05880450cb2275c11089df022601c41e989db136e2ccc218860105ae16ac0bc817683ef01140b281f705f203dc0fe82230cb2002c0b280870e2e1c64699874d0ce218dc31a886d0b061734158834110ca2ccc30082d702ef1b94311852f02ed07f615082250d0e1a3c38c87571a5e19c44ab41f782ca021c0fb82a103f908861f989d6810f2c9402a8087009e01140eb802b13a5021e0b280870442011443e8045005622da110c221044a1a3c3ab86870e32021c36c8d2f008a23d44ab4221810e05940fe8045117d07f611286870e3201146978a5e810f03140b282a1010e196423987190e9a19c40eb886115fa04f443a4087854205944408473010d049602e812481bb033406e41dd8b4e0882019c0ab0066108424381fd040a077413888d684f30adc4f741f784f21aac07482c303ed09e615b889880af015c02a8439035e09c413641af86262c6425683e31bea38c42c781af0a66014c2e98431025a0aba138c57b04e20adc163892284e30b1c498426d809e0adc4ba418f931e00ac5174161805628a2051c4cb0636108c0b080b9014602b4179820d065a36ec128888707e634bc59b86690e32099c2c1874d10a608bc30781b31296063c2e6801902f617dc13c4075865a07d4292807505a2160c2cb826d000634ea08dc487023507d605381f481f3132c07c41bd809e25c202ac27d00a9028e05181bc8167093c059415582aa042212ac49b09e9087e12a8a97043e14a212acc9f158a33520b7ca3502de250a109c26b05a60b920f6ca2f058e263a0ddc04f005626f20d2c26504ce23120cfc2fd0c21047651c811d13dd05f60cf894482df0144514411b8bf217fc1ed852302f5030e1968525061202b406182e708a502c6058827d00aa0cb4292800b056a05bc061c309041a02b404f81f50462) (ReplayFast.packedGroup 6 0x9c4072827f017d045e0fa832d0a4a0b4403a80c30612358401e808d0b560fdc068811704f2161c1e086ed0ea62d146048136814f095c053424d85e60bf40b041e5854a02b46a140bb865a05ec05d40a580fe0292004c30b028609bc19581df0c1a14dc11a82ad0ab609342bf8069038e00ec0048290823304641a081e506862e5a0cdc3a1034903f630080fc82eb12d402340fd866a0ca40b28389049a0e6432c833702d60b5c18382ab055a06c41ae8b4d0296054407e8155044a03cc34787570e7a2e7c6fa85890336149c2e681750bd50d761948659066e0b5c155824f03622d341c4833705ae0aac183816b06ba2d841e6862286bb1cf470a82c3034a02bc1d0826302ea2c0463e8bf51992036406983d906b90e862c4818087370e6c4698908873716242c388cc87330ca4649424d849a08d21cac14b02a203f45448154871319645ac438589f204fc09c8bfa84570d244548642826708ac0998c1506ee3042115cc4106ee311a000c54b000106560c182b7044105c615b824a81930c24064819502e208aa1bfc5870d450db616082bb04850d4e162815086a30b0c0c1434d858206021a3c1b9058a052a1a2c30904e6175c148434386820dcc5d24341823207941be8371173107961c0837f03c909fe179827e84bf02d415d825e823304644c8838306f233aa19ec08302d909f6023827c821703140dc810b01690af628382c5057a279219dc58712021722029c2f300a509fe13f8bc486730c6c19080b48217042c0d74333817a2fbc0b1431984f20a0402880e484fb039413e80df0501022e107809d01160ed429042698962134c0a985ff0a26124c5f682688047197401143178bce2bea18ac2c103790b26164826704c60582186c30d02c209841424313856e05f2186c25d04ca02d2182cce314fe3372177c3f107ea09c2175c6b505d633141c18cc685d70de41bd8cd285d3011c0bc414982920ba40b5886685d3052426986570e4e167216dc53305210b4e2848744818f031c0a0813f16cd07de111847903ed0b3e05780bd03790b3605e825e8597032c15b80ae8593053413281508013064c00442b5857605f2053c30905d20f5c2a380a705670b5c34f42b1816a321c062429f83820b941104033818600ca026c3a71b95000614f85c70d3a17d400087430d62109a005c00b0099011e00580468543002c21a418d8016063214ec00b0c3d0a5e0058d58851f002c506428b80161ee2142c00b123d0a0600589a884fb002c52a427980162302138c00b148d09b6005847c84bf002c4c0424b8016225a121c00b1369089e00589fc8447002c4fa4221801627b210fc00b142107f60058a4c83ef002c50441ed801628ca0f0c00b12bd075e0058a3e838b002c45e41c1801628da0ddc00b14c906e60058a3a835f002c51241a78016286a0d2c00b1259068e00589cc831f002c4ec4185801627720c1c00b1381060600589e082fb002c49d41798016258a0bbc00b12b105be005895282c3002c4a3415f801625720aac00b11cd054600588d0829f002c478414d801623ea0a5c00b122105260058870826f002c452411d801622aa08bc00b11610426005888881fb002c42e40f78016241a07ac00b120503960058a6081a3002c45c40cb8016280a062c00b145902fe005890c816f002c43f40b580162632057c00b13a902460058a4080f3002c4e340738016265202cc00b129d00f61068a6b1a89007e0058a3b007a007c2428a38803f02dc4f7831f08720474266803d003e287404a86950cd62c14005846b14761124203848b146900f6005801f143a28ec01e8a39145e0d541f88079022602441ff80d101b202bc02c8b9700e623f2057c39b06ca10ac2ac855318b631742d88c58812333a41cd8c5480f3007c50e846b08ea00f451c4059801628ec5178059131e07b406f8949144e0ffc05a4059801628bc51d84cf02ce229c00f8a1d07e2016451c806706aa11d4089807919d231441ff8127144e02440c3894880f3002c51d8a39003e28741aa83f109da13bc6764059801628ec0b388a7007a11fc27684ef146a036c046814f0d0a34cc6dc873d13dd00f60058a3b02ce229c268801f007a28d4258840900b20ffc06b8a271afa28bc0c3894905ce2be41174059801628ec01e8079146900f6005801f143a28ec2688167082e11e445380f5015e031401e8059145d00f60698c69007a0f1c1a7846d0a5e37746108c1b07022db202cc01f143a02bc22880bf0b0622a41e2800300b20fc460d40c5803e105c2288a1d08f2035c1e580bf843e08bc4a440938c16166a00fc00b1476059c0058a3b0126120c200801f00f312c4289401f801628ec04984830802007c2598512803f002c4538a3501ea28ec04984830802289c00f8a2f07de0ebc60d8acb030e252426780df131e083403c80b713de384c6dc86930d9210645638c1c816f002c11c8a3a80f3002c51d80930906100460d8bfd022204dc4f78b6b0c0e147406680d31d02022c03c401f945e002c51d88a7144e042451a809309061344200801f01be263c0fa8dbd01ce17fc2314093801628ec247800b147610040498a3509620a12049c00b1476059c2008285001628e423788a7022628ec25984e9144e024c62a83ef145d024e07a846f082e13340938b9f022e36f42f88acf016e032c1648150803f)))) (q (q (ReplayFast.packedGroup 6 0x14e0498117003a011c2fc84d5008a17fc08d83db01ca009c0ae85a702f61594052834706a6014c04b833d03f9025e2c482f30c6e067c3aa82ef07e219bc04186df01a1024e08b801d008e17e402281b90126046c1ed80e5018a009c2d3817b02c209341f885650b1202943974093822e011400e8047012604dc041810a8127011408b8098806b02dc03880d0803b045c022816d022e00d42438045023617fc29184d50012025c32782df012608840628111016a0ce424385f9099e02f40b186970d7a19b417b823302c206bc05482291a86007420f81c306c5025e08b8035090e01142ff800902360ce407d830b04be024c11080c50222133c05e81630d2e1af433682f7046605840d780a907fa115c2ac854f0eb21a842324093808e097c15d821f00e2032a01dc27d05460aec113403581620f6c2fc817b0a5e02c41ed8035049e011408b8e2109aa17fc0ae803b01aa0024083403b853a01ec0d98d6708d212a420880e70032026c22d40358162045c26a809307b616ac01d85f902f617fc02280970cfa03fc313829d032600d207fc571053902c608b804502da0c2c34c80ff05ba02c207fc0ff0d3213542ff864f08960d3a08cce210401025e08b85f909aa01142ff864704b20b7416a82e10232025c08e854f003a100c2be873f190205b42b0834e823b191c2ff8e670e7a045c0228623051a199414e41198a620f4204bc11904b2399c323873d022e01142ff8e3d07a20a7402380971aa20c3418241198bfe35a4312411789aa17fc32b8239090a045c08c825509e504662ff8657090a045c31480a102a6153c28d82d505ba14c42ba8625051a179c0ad823902ce036424c87b3039607fa08bc4850cae13542a685ff0cae121418b86290142366208ac2351b1e0aac16b851881eb111c21f843d189902e662084470882332a011c0470622008c02380b908020ffc0ba83110455031e2828141026a3112053c0a7018d02e6023865d07761adc0ba83110c8233842098ac7072207cc357800f001a347406d40a7826204e409a8b6c814b002c02a82c8812f062c16e82df012e14fc0f2408981120522048c355004d023659f804502ca0b0c084818501f2044c04688dd024e090c18f8db905522bdc34b818f01da1ba447a8185022602bc0e68047034a098c2c482c7030e30ec62481bd03460b4c0ce833f185e009c0338d3103a607541f88133070d02361618045030a044c07c8165021202bc70a86c3034a098c1638187037a068c07e8127048631041548355031e0cfc0134089864211ea03fc5d7049101e61d58119004d01ce1b6819480b30c2c08a402780b201cc01381a700f22864028c47f04d1009e02c8073034e08e40288a1700fe029c0138a1d0552133c50a407980b201cc0d3823900e6016450a805100e60164172869300f2009c50e85870dd60fbc655407980b201cc509807f014e009c50e82ff034e134c03c86930d0e1b7450b865707fe173a03cc05900e601e40d3402780b201cc01381a680f30b94044407382d619640398051063e01fc053832704b2075c5778b2100f101ce03f80a7008e024407e80730642196439e81d715de025439b807880ff059c02c8165034d016604680588037133c18d801b06b50166023809101720c6c02c81d7012a0b1469980f50da203a439d807280b302e429b831b008e024416080790e2a19f4004811f0242156c57480a700b2029403f82e71c35030e06182c506a1030e0a682c102a9009e046823900a2009c09482b7137102e615d80508163114456940a7823a029c0b5889a814f0474046c2bb011308e4028c223011a278c05389f700a227cc55e82c10a1e1a4c16289ad126623a40b3818b1516223a028c089011a278c11189f102b601444bb40898112088a053c223011a278c09482c1135902360b582228117170468f408982ce223a03ac1cd036e07c2036c2f106621c4c36985cd0d0e1c44586405b83160d1202ac30903ea0cb4061820d00ea14941688d6104a2022c2d5803d014e0fdc0d9839900d203940b580550162016c00f889910be22cc13383ef0222035c621405b818601d419681f50a4a0b446b085ab07ee0834184808b014e0e64072816b00aa016c37b889c80b718b40618075065a07d429282d11ac216ac1fb820d04a20c2404580a703660e64072816b00aa02c4269806900da016c01e808d011202e442b858707de000c0b483cf080a065c257822d0962028c45084071146157c0c840b983ce1b3c5a240b1915a227c42d88bb0162224a02ac0e503ea0cb429282d1041a094403a80c30612022c0538399036609fc02a80e502d607d4196852505a20834128807501860c2404580a7073206cc08b801f0172243a08bc1f5065a1494168807501860c246b0837f0079015607281f5065a1494168820d00ea030c1848d61007a023408b80550a8909fe0b582bc822f03940b581f5065a1494168820d04a201d406183090116029c1cc81b3003e045c48482b913fd045e03a80e502d6007c19681f50a4a0b4406183091ac200f40468ab50d161bb403a80e5065a08340fa852505a2030c1848d61007a02341e080558b0608b40cb805481cb07d4196852505a20834128807501860c2404580a7073206cc6b0803d011a045c60480e504fe06e410f82b9029509fe19d80f7035e0ae411340e5818a) (q (ReplayFast.packedGroup 6 0x19640d4804701b202640d685bf0b7232b45418cae8133011c0f1814b02a2010e10d821d0a8900ae023802b0a560b4c2ba83a7005d00ae01781a900560004023804301ee074465d861b0c2a32dc141819b060203ec55d843b052a051406686a10cee2fcc0d580ca8087000432c8ce2807f0594000c29d02da00bc00086050a5e00fa000c009005e06a4000830b05122712000c02f013206a4164802b0002010a04cc0470a560b4c01fc3a70ae9000601781a90056011c070800103360afc07b400199c632d40678cc90c42186c66a8cdf087a0002017c09901b60344017867d079900be01f80db01a2011c1a3802f02a2143c0a640d181b600fc0b68099015214f4084800b0cfa042c086862101a20d7c0d08514821b0d84218410b81320cac30080db0229042601f80e302d9036e01f816d0212038c084803f02da02a418780990ae20344118856d0ae600243008609055e0f54003840301b5042604c81ff0012180433e82af173e397204cc03f00120264080800b061a349c0394101824e01ec31080c6813300fc04c804d01c601bc295810080df002409382a1008e04240c6809f015613040048127053a01cc2b9806f00b104266328b750c42050462d40e3808e038c0198b1507160a9204cc03f0131041e36c874b1a66143c14f403f91ba0c9c004865900f60a840938b21187e2ddc0ec803f02aa0adc0a7403f8cb223d401f82528207011c174825d0501040602382d3008e0bec05d40f7808e052c2c3858901ee2bfc0a8402f805e0404015402f83de00ba080c1d103d22e1207dc6150c362a4a07ac047016e0702073c4bd1ac204040814019813e1304055808300b203ec03b801880f70a840cc4035808e00d200cc20700f6006201fc1ff040e00fc72e401983660062072c31b05250146088805081c72c740b640d18422043411a40b98216097a05bc1ed030618e40dc40b181ea02e2049c2ed05f206e2045c48f0c55021e268845909ce12ba040c4eb00af2e2402b844a80ff1e442f68666805b03740164075957a0bcc699810680db01b403a80b101aa2e9a03acb9b010e33c2036cbab1a1e02cc67a406385022a3c0dd404d82da018c05b804d18120422026c04d02e1018e026824b1682042413588f502920c7402382790c5a0bd43498062809b011c02680fd016d013602686ab0291018e64380d0809b0c8413c862d06460bf412e820b009a0424180826f00da34cc35c86c5012a071430681dd0a6d0136105825d04f2162419080630d760134068406d8b121acc3a5812302fe18ca030c0090541012e15b821e806f01e42788037009602cc06a8d1280bb16fc045404f8122314a025cb9d19da33e4276808719e500e6139807e806f2ea45d780b1173900b604880128047008c215402b80562dec030814118f100ae0308c79027204fc6178c0500ba359c0308c79027e301409c8c2f01c601b41d38c7b009e0e3c63a854101021b8438380e7082e37740ac815700ba00dc0158def00721b8c394870d003203640d6829b04de0a4429c804b1d1e2eec2bb802d190610a427b85c50ad204b403a4081809e03640d6806d01ca0f640668be2809f10e4027406d80c231e40368c750126047a036c11f00c231e40368c0318f50186030839d00c2045c63d83a516f604d409d8c2f180a10bc040848715a902060d680db0b760e4463e4061822e31ec0308b7b01aa31d40408061022e31ec5bd8071035a035463a8af302320f0c1e4844d025e30142768770823301845bd8db70235018608b8c7b01b201840d6408188aa30ba030c09718ea00dc03081190101047e06c81ac823b00341a7411b825e301208bc6211909007600e804c82170a840858117048208ec61e411797b208f45ee410b9876312c1238bda81970b3406541078da22a8a082c2ff05fa0522016c557005903fe25885d081cf0dbc13640e586de0d62013c567004d03761f8802681ab0dec01340b386f2009a058c377004d02961ba8026812f0dcc013409386e2009a047c357004d021e1c1802680e30e04013406d86fa009a035c31f0425014e1378ad2800307440004051899e0cca027c0d901b9013612e808e808b14bc02640418a5e010200bc017020900ee5cf85a48053009c6cc82ea8013002426a8657090a0114279803b02b6054c01483ff08960d22022c00902a6121426a85ff093a10cc22f806b0052109201dc051001100a600486570bfe0284014401387d212541f2400980120114039801301d200ea009c0470026011400480358302011c16081b88027014c004831500a6098418d804700121cec15180710da609c4057874d10d2013c009803480a7014c00484d5008a17fc0c1806d0a6e021c0f68dc10e9634cc1584087816a12042498257018a021c26780bd03b606ba036c009008a0652029c04500a602d40b0820b064200240c1804703720c342c480630d76023c06240538012014c16081a480a70c6c00480471c0e014c036825b15bd01b602380090699014e00483148077011400480c2803b1afc0b1401b9aca36e40be40098012014c0498117003a1354022830d04c202cc12f400980a6024c08b801d008e025c004831906360bcc19886d30e9a006a004c0090075006e3688d330da60bcc316831b006a01b40b986d9003605da01dc31b010600ea04bc11700a6135402282170539) (ReplayFast.packedGroup 6 0x1401184ae800b00bc016834b0022143420a8005089e013a002c02f005a2ef46cc800480a700bc00380d9000900966cc8349177a0d2c284802500f1014603682370b7a16cc67b80b3175900060438000809f0204000404d80ae0002025c08b0001011e07f800080870284000403f8532000201ec513000100ee2458000807312240004037890a000201ac4b1000100ce24780008063134c000402f88020002016c3ff000100ae32b8000804f13c4000402389ce000200fc4e30001007625980008037008c3404019860a01742b18d068027059c000400b89de0002003c4ed00010016000807907d600da000c00b000a001c35580010069002e00280070d56002400080470016024c0098019038203d454786930d2e1d343368287035e03142d480bd067e00b200cc2c10015004e00582c1000a001c355816d01520c3c004832b0002011c05a80f501ce00cc01e400b8012001400386ab0002060c0c2807504c2030c0748314800f001447a807300032d04000829d003a001400f80a91682001c000800b0032004c0238189003603241af8aa90c3a305c09d8b928037001400f8013077e00640188ac715510006002800103160914069801a803f2d040b6401b803200141848047045e0acc16d8500803300141848a67000a02b400c80130002006c1228009006201dc09380eb02d9006e002861702d9006600c816d0026020c0c4801b003b1c54034867c8037006414e4013802600661048004802700141078309013a350c0a381df0539001e02a8005803201340158047003a006c002801f02c2004c0134005803a001c0028001008e03f432c80090542049c6328c610b6e37c4633401d800a00bc07e801c805f00640b640278012041a00ec659001201ea00dc019009a001c00282c901fa0074248874b1a66006c13180bf08ce053a00ec04705d2098c0a540198056011c00c8165003d00660b2802b000e00640d780c507de093414387530dda32aa00cc0ab049a00ac06281610c5a001400080090382044c0138067012200740a680190026060c110812700d6310410c8bb4803b00ac0e080c502c2098c00e402781561304002809f0056011c19f80b70182016200ec0050002009c0338091198d004e0748004800f011c002802b000e007c07e80610002002414b812700f616f46304007800a00ac2c4816101fa0c940be82b7164e0692002c0050056001c05a80090382044c00e80c4800f00140238007050216240238281064e19640b28b21009a17bc0de4007800a09740b2804d064e19640048b2100f62cec003803b17ee305c07982ce800b0a140bb828b00560584023817901be321c05e85a902de1a4c34b81650d0e1d34336804d020a08940df8be702561b740d285cd01da03bc078815f162605f419f80dd00a2004c042808f000900ae017831b001200ac574804703d6018a015c02f063600ac0238179050a07845a18094805f00bc01c80e906a500e60238009063603e4072811315d206ea017c047056a0024150850f01ca13340dd402b84ca0ad4197830d01d20b22000c03f02ca00ac2b9803f007200bc0008061008619640048e15015e049c02781848087013401f804701e6012c11286c10d1e1d5c02188f50319012e01780470095010e02680f3005e000401581f90d821b642c18aff062500fe0178073007300bc000802b0ae207ec0238b41007205b40048101061a06cc196806f0b46167c04f8215047d00e60008555168200ac0fc85710e4a05b4054851505660b7c02d8392805f00ac000802f007207e413783010522186c5ac4039805e000401581f902da0c2c2b98052805f00ac00081b1005e00fc18681fb00862e4c0da8135027600e46274043805600040d8802f007e0c340da81fb0c4200241af8df5018d00fe0158001036a15540fc8047007e0c3c0548515081e08bc16f8b1907aa00246fa8276807f05b4017c659167600ac00081b503f600bc5c9813b007300246fa8c16805f2cec087802b02ca04f40268001036207e408181cf021a1314017828501120692017c589008632b2015c0010aaa00ac01780fd00be071c2728165007e005c129855509ca017c01c403f96b218545c3402f805600045d8832502ca2c9c0008555039200bc03482d90056011c00b839500721a94131808d02f100e631080a6805f00042aa81c9001a01945d8802b008e0c0c6048deb0a2e233c05680a28057030c000855500562ec427287148057000402a82c90056186c004802f05b20402017c26f02da0c2c124402b80aa0b24000855502da2c8c185829d007209bc1948531073d000601f802b053a23d4000402b805600ba01fc02f00560024093800111ea15b406680d302da038c18784570171000601780010057180401f4001805600042b685710132002403d830d065a02ec1ef8072813300ac01780d9019a002453380e10542049c1808c5317be315c1ec82ca805700ac0b2802f0002185401f86210ada15c400480e1024e02c418680bb065a026404d40b1835602c4147409b8c2a102c0224099805e000430a802b007e002409382a10286188403b856d0ae615c416b82e30132026c065839700e5032e05d827b061a0dac0d581f71889026617182d7028a25ec1c280bb061900fe157832b00120aac13a8124805719640b64001807e0134000802f0056))) (q (q (ReplayFast.packedGroup 3 0x9c02087988003014c00980d9003e001c000803501ae00b40178e21000a34f42128409002a00340238d9f002e12bc6be807f00060b9c1c682030735001600f8027000200d4016802f000a003c001801b06d20d9400a84090af212ba007c011000a003a008c0051a3d0006017802d00020d22007cd250b6e338a002c0050b6216f467240059a4216cc66e40018a1614240188005004e013432682d5000205d40104001800a009c026861901ae00c432682df05aa12fc000802f005a168c003800e8003142c284802d005e15741b485490001003e6cc8bbd00a200a2002c03101ae00b4017834b001e00346cf8049084a) (ReplayFast.packedGroup 2 0x3601b803b00660032007c037173e00cc01d8aad007611440058007001e08145cf8127054e1b5c311400f88aa39c400580058022001400780a5175d00466838ced01aa2e8a007c097000900361b383650a120472002ccf900e22e72001c0010006009401a803c8007007401e8001805e000401680d9000e)) (q (ReplayFast.packedGroup 1 0x1c025400b800a000a003c6290bfa01f2002c00f0016001c01d80051b9a14d400c4005801e002c003800d00660012007c03b1c7a0114005800f04a5) (ReplayFast.packedGroup 0 0x9001600040018035007200f2001c02b00020014001803f0086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24524 : (runProg 6 (evenMask 217) (s24524,get4 s24524 0) p24524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h56 h64 h72 h76 h79 h80 h88 h98 h103 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24524 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4518,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5680 u103 103),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u72 Z2074 72),(R Z7187 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨(R Z191 u76 76),Z5113,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u28 Z1321 28),Z6010,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u124 Z2271 124),(R Z7509 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3385⟩,⟨⟨Z503,Z5376,Z503,Z503⟩,⟨(R u93 Z1527 93),Z6390,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2500 49),Z7797,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3716⟩,⟨⟨Z894,Z5527,Z894,Z894⟩,⟨Z1837,Z6801,Z1837,Z1837⟩,(R Z2731 u125 125),Z4167⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4565,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1114,Z5718,Z1114,Z1114⟩,⟨(R (R Z2158 u34 34) u46 46),Z7272,(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,(R u124 Z3095 124)⟩,⟨⟨Z281,Z5141,Z281,Z281⟩,⟨(R u28 Z1370 28),Z6086,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2317 109),(R Z7551 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩,⟨⟨Z558,Z5431,Z558,Z558⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6486 u88 88),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2523 49),(R Z7839 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3764⟩,⟨⟨Z933,Z5566,Z933,Z933⟩,⟨(R u98 Z1857 98),Z6857,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R Z2783 u120 120),Z4306⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4654,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1158,Z5781,Z1158,Z1158⟩,⟨Z2199,(R Z7334 u88 88),Z2199,Z2199⟩,(R Z3208 u125 125)⟩,⟨⟨(R u72 Z329 72),Z5185,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z6178,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2364 109),(R Z7617 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3581⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5456 u103 103),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u98 Z1751 98),Z6618,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u49 Z2578 49),Z3855⟩,⟨⟨Z982,Z5603,Z982,Z982⟩,⟨(R Z1948 u46 46),(R Z6958 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u56 Z2859 56),Z4374⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5088,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1210 56),(R Z5830 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2237,(R Z7387 u64 64),Z2237,Z2237⟩,Z3317⟩,⟨⟨(R Z429 u13 13),Z5334,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1491 93),Z6258,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z7680 u88 88),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z5497,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1791,Z6683,Z1791,Z1791⟩,(R u113 Z2617 113),Z4131⟩,⟨⟨Z999,Z5645,Z999,Z999⟩,⟨Z1998,Z7082,Z1998,Z1998⟩,(R u124 Z2985 124),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4526,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5688,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2110 109),Z7207,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z227 65),Z5122,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R Z6026 u64 64),Z1341,Z1341⟩,⟨Z2279,Z7532,Z2279,Z2279⟩,Z3454⟩,⟨⟨(R Z508 u76 76),Z5388,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1531 93),Z6422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z7810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨Z907,Z5535,Z907,Z907⟩,⟨(R u98 Z1845 98),(R Z6817 u64 64),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u56 Z2749 56),Z4183⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4583,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,(R Z5725 u103 103),Z1141,Z1141⟩,⟨(R u98 Z2171 98),(R Z7291 u64 64),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R u72 Z287 72),(R Z5149 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1407 u92 92),Z6114,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7556 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨(R Z562 u76 76),Z5436,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1590 93),Z6578,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z7848 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩,⟨⟨Z957,Z5579,Z957,Z957⟩,⟨Z1864,(R Z6868 u64 64),Z1864,Z1864⟩,(R u56 Z2797 56),Z4322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4687,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1170,(R Z5794 u103 103),Z1170,Z1170⟩,⟨Z2211,(R Z7338 u88 88),Z2211,Z2211⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5316,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1468 29),Z6202,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),(R Z7655 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3593⟩,⟨⟨Z671,Z5462,Z671,Z671⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6630,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u49 Z2589 49),Z3868⟩,⟨⟨Z986,Z5618,Z986,Z986⟩,⟨(R u98 Z1961 98),(R Z7008 u64 64),(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u113 Z2921 113),Z4382⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5092,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,Z5939,Z1254,Z1254⟩,⟨Z2241,(R Z7489 u88 88),Z2241,Z2241⟩,Z3327⟩,⟨⟨(R u65 Z446 65),Z5353,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6274,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u80 Z2477 80),Z7769,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3656⟩,⟨⟨(R u80 Z819 80),Z5512,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6752 u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2652 u60 60),Z4142⟩,⟨⟨(R u28 Z1003 28),Z5656,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2002,Z7088,Z2002,Z2002⟩,Z2989,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4534,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z5700,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2122 109),(R Z7229 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z265,Z5129,Z265,Z265⟩,⟨(R Z1355 u92 92),Z6046,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2290 u76 76),Z7540,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3460⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5410,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1535 93),Z6442,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z7819,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩,⟨⟨Z923,(R Z5543 u103 103),Z923,Z923⟩,⟨Z1849,(R Z6824 u88 88),Z1849,Z1849⟩,Z2769,Z4265⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4603,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z5732,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z2179 98),Z7311,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z291,Z5160,Z291,Z291⟩,⟨(R Z1411 u92 92),Z6138,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2356 109),(R Z7566 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5443,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6594,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2552 113),Z3829⟩,⟨⟨Z967,(R Z5590 u103 103),Z967,Z967⟩,⟨(R u109 Z1905 109),Z6876,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2841 56),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5074,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),Z5802,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,Z7363,Z2220,Z2220⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5322,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1477 29),Z6210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R (R Z7666 u64 64) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3614⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5474,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6650 u64 64),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u113 Z2603 113),Z3876⟩,⟨⟨(R u28 Z991 28),(R Z5625 u103 103),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u98 Z1967 98),(R Z7021 u64 64),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R Z2970 u60 60),Z4422⟩⟩,⟨⟨⟨Z141,Z5097,Z141,Z141⟩,⟨(R u93 Z1286 93),Z5966,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z7495,Z2247,Z2247⟩,Z3339⟩,⟨⟨(R u12 Z470 12),Z5358,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1503 29),Z6350,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2481 80),Z7777,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3679⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R Z6767 u88 88),Z1823,Z1823⟩,(R u124 Z2669 124),Z4149⟩,⟨⟨(R u28 Z1007 28),(R Z5664 u103 103),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u56 Z2036 56),(R Z7094 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2999,Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4555,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,Z5711,Z1098,Z1098⟩,⟨Z2139,(R Z7264 u64 64),Z2139,Z2139⟩,(R u124 Z3086 124)⟩,⟨⟨(R Z270 u8 8),Z5136,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1359 u92 92),Z6070,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z7544,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3465⟩,⟨⟨(R u15 Z525 15),(R Z5423 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1555 29),(R Z6470 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R Z7826 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨Z929,(R Z5559 u103 103),Z929,Z929⟩,⟨Z1853,Z6850,Z1853,Z1853⟩,Z2779,Z4278⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4627 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1151,Z5741,Z1151,Z1151⟩,⟨Z2189,(R Z7319 u64 64),Z2189,Z2189⟩,Z3195⟩,⟨⟨Z300,(R Z5167 u103 103),Z300,Z300⟩,⟨(R u28 Z1418 28),Z6154,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2360 109),(R Z7576 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3536⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5448,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 (R u98 Z2556 98) 113),Z3845⟩,⟨⟨Z972,Z5598,Z972,Z972⟩,⟨Z1924,Z6950,Z1924,Z1924⟩,(R u56 Z2850 56),Z4349⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5079,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R Z5818 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2229,Z7377,Z2229,Z2229⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5330,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1486 93),(R Z6230 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z7671 u88 88),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u80 Z710 80),(R Z5483 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1786,Z6662,Z1786,Z1786⟩,(R u113 Z2613 113),Z3881⟩,⟨⟨Z995,Z5633,Z995,Z995⟩,⟨Z1984,Z7055,Z1984,Z1984⟩,Z2978,Z4435⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5106,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1299 93),Z5994,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2257 12),(R Z7505 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3359⟩,⟨⟨Z478,Z5367,Z478,Z478⟩,⟨(R u29 Z1507 29),Z6378,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),(R Z7786 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5523,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,Z6793,Z1827,Z1827⟩,(R u113 Z2713 113),Z4155⟩,⟨⟨Z1019,(R Z5672 u103 103),Z1019,Z1019⟩,⟨(R u56 Z2047 56),Z7165,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3028 124),Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1038 u88 88),(R Z5682 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7202,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u1 Z195 1),Z5116,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1322 28),Z6014,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2273,(R Z7510 u88 88),Z2273,Z2273⟩,Z3405⟩,⟨⟨Z504,Z5377,Z504,Z504⟩,⟨(R u93 Z1528 93),(R Z6402 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),Z7798,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3719⟩,⟨⟨Z904,Z5530,Z904,Z904⟩,⟨Z1838,(R Z6805 u64 64),Z1838,Z1838⟩,Z2734,Z4170⟩⟩,⟨⟨⟨Z35,Z4567,Z35,Z35⟩,⟨Z1117,Z5719,Z1117,Z1117⟩,⟨(R Z2159 u46 46),(R Z7277 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z283,Z5142,Z283,Z283⟩,⟨Z1380,Z6094,Z1380,Z1380⟩,⟨(R u109 Z2318 109),Z7553,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3493⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5432,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),(R (R Z6490 u64 64) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z7844,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765⟩,⟨⟨Z934,Z5570,Z934,Z934⟩,⟨(R u98 Z1858 98),(R Z6862 u64 64),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R Z2784 u120 120),Z4314⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4655,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1160,(R Z5789 u103 103),Z1160,Z1160⟩,⟨Z2203,(R Z7335 u88 88),Z2203,Z2203⟩,(R Z3209 u125 125)⟩,⟨⟨(R u72 Z332 72),Z5313,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z6182,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2365 109),Z7625,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3582⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5457,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 Z1753 98),Z6622,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u49 Z2579 49),Z3857⟩,⟨⟨Z983,Z5606,Z983,Z983⟩,⟨(R u98 Z1951 98),(R Z6974 u88 88),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R u56 Z2864 56) u64 64),Z4378⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5089,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1214 56),Z5841,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2238,Z7390,Z2238,Z2238⟩,Z3318⟩,⟨⟨(R u65 Z434 65),Z5335,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),Z6262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2470 80),(R (R Z7681 u64 64) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3649⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5501,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1799,(R Z6686 u64 64),Z1799,Z1799⟩,Z2626,Z4135⟩,⟨⟨(R u28 Z1000 28),Z5653,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1999,(R Z7083 u88 88),Z1999,Z1999⟩,(R u124 Z2986 124),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z5691,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),Z7209,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z244,Z5125,Z244,Z244⟩,⟨Z1350,Z6030,Z1350,Z1350⟩,⟨(R u124 Z2280 124),Z7533,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3455⟩,⟨⟨(R Z509 u76 76),(R Z5391 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1532 93),Z6426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z7811 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩,⟨⟨Z920,Z5536,Z920,Z920⟩,⟨(R u98 Z1846 98),(R Z6820 u88 88),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u56 Z2750 56),Z4254⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4591 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R Z5726 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2174,(R Z7292 u64 64),Z2174,Z2174⟩,(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R u72 Z288 72),Z5152,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1408 u92 92),Z6118,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2324 109),Z7559,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5437,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6582,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2549 113),Z3800⟩,⟨⟨Z959,Z5587,Z959,Z959⟩,⟨Z1869,Z6869,Z1869,Z1869⟩,(R u127 Z2828 127),Z4326⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4702,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,Z5796,Z1172,Z1172⟩,⟨Z2212,(R Z7339 u88 88),Z2212,Z2212⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u72 Z383 72),Z5317,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1470 29),Z6203,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z7658 u88 88),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3594⟩,⟨⟨Z688,Z5464,Z688,Z688⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6634,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u49 Z2590 49),Z3873⟩,⟨⟨Z988,Z5619,Z988,Z988⟩,⟨(R u98 Z1962 98),Z7011,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R Z2942 u125 125),(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5093,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5954,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2242,Z7492,Z2242,Z2242⟩,Z3333⟩,⟨⟨Z455,Z5354,Z455,Z455⟩,⟨Z1500,Z6278,Z1500,Z1500⟩,⟨Z2478,Z7770,Z2478,Z2478⟩,Z3672⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5513 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1815 u97 97),Z6756,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u124 Z2662 124),Z4143⟩,⟨⟨(R u28 Z1004 28),Z5657,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2030,Z7089,Z2030,Z2030⟩,Z2990,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4535,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z5708,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2128 109),(R Z7231 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3081 124)⟩,⟨⟨Z267,(R Z5130 u103 103),Z267,Z267⟩,⟨(R Z1356 u92 92),Z6050,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2302 45),Z7541,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3462⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5418,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1536 93),(R Z6458 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R Z7822 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩,⟨⟨Z924,Z5545,Z924,Z924⟩,⟨Z1850,(R (R Z6828 u64 64) u88 88),Z1850,Z1850⟩,Z2770,Z4266⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4614,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z5733,Z1146,Z1146⟩,⟨(R u98 Z2180 98),Z7312,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R Z3180 u64 64)⟩,⟨⟨Z292,Z5163,Z292,Z292⟩,⟨Z1412,Z6142,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R Z7572 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3527⟩,⟨⟨(R u12 Z569 12),Z5444,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u80 Z1642 80),(R Z6598 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2553 113),Z3830⟩,⟨⟨Z968,Z5592,Z968,Z968⟩,⟨(R u109 Z1906 109),Z6918,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2844 56),Z4342⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5075,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z5805,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,(R Z7369 u64 64),Z2223,Z2223⟩,(R u127 Z3293 127)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5325,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6214,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7667 u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3615⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5476,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1765,(R Z6651 u64 64),Z1765,Z1765⟩,(R u113 Z2604 113),Z3877⟩,⟨⟨Z992,(R Z5626 u103 103),Z992,Z992⟩,⟨(R u98 Z1969 98),Z7029,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u124 Z2973 124),Z4426⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5102,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1287 93),Z5974,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2249 12),(R Z7500 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3351⟩,⟨⟨(R u12 Z471 12),Z5361,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1504 29),(R Z6354 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2482,(R Z7781 u64 64),Z2482,Z2482⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5519,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,Z6772,Z1824,Z1824⟩,(R u124 Z2674 124),Z4150⟩,⟨⟨Z1008,Z5666,Z1008,Z1008⟩,⟨(R u56 Z2038 56),(R Z7095 u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R (R Z3021 u60 60) u63 63),(R Z4483 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4558 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5712,Z1107,Z1107⟩,⟨Z2140,Z7265,Z2140,Z2140⟩,(R u124 Z3089 124)⟩,⟨⟨(R u72 Z275 72),Z5138,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1360,Z6074,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z7545 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩,⟨⟨(R u15 Z529 15),Z5424,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6474 u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2519 113),(R Z7831 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3761⟩,⟨⟨Z930,(R Z5560 u103 103),Z930,Z930⟩,⟨Z1854,Z6851,Z1854,Z1854⟩,Z2780,Z4290⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4631 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z5745,Z1154,Z1154⟩,⟨Z2191,(R Z7320 u88 88),Z2191,Z2191⟩,(R Z3205 u125 125)⟩,⟨⟨(R u15 Z315 15),(R Z5170 u103 103),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z6162,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2361 109),(R (R Z7577 u64 64) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3538⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5449,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6610,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2557 113),Z3847⟩,⟨⟨Z979,Z5599,Z979,Z979⟩,⟨Z1940,Z6951,Z1940,Z1940⟩,(R u56 Z2852 56),Z4350⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5080 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,(R Z5821 u103 103),Z1203,Z1203⟩,⟨Z2234,Z7378,Z2234,Z2234⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5331,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1487 93),Z6238,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7672 u64 64) u88 88),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3642⟩,⟨⟨Z722,(R Z5486 u103 103),Z722,Z722⟩,⟨Z1787,Z6666,Z1787,Z1787⟩,(R u113 Z2614 113),Z4126⟩,⟨⟨Z996,Z5636,Z996,Z996⟩,⟨Z1987,(R Z7056 u88 88),Z1987,Z1987⟩,Z2979,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5107 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1304,Z5998,Z1304,Z1304⟩,⟨(R u12 Z2260 12),(R Z7506 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3372⟩,⟨⟨Z491,Z5368,Z491,Z491⟩,⟨(R u29 Z1508 29),Z6379,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2496 49),Z7789,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R Z6794 u88 88),Z1828,Z1828⟩,(R u113 Z2714 113),(R Z4159 u103 103)⟩,⟨⟨Z1025,Z5674,Z1025,Z1025⟩,⟨Z2067,(R Z7176 u88 88),Z2067,Z2067⟩,(R u124 Z3029 124),Z4507⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4522 u103 103),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1039 u92 92),(R Z5685 u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2083,(R Z7203 u88 88),Z2083,Z2083⟩,(R u124 Z3034 124)⟩,⟨⟨(R u1 Z201 1),Z5118,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1323 28),Z6018,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u124 Z2274 124),(R (R Z7511 u64 64) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3451⟩,⟨⟨(R Z506 u76 76),Z5383,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1529 93),Z6414,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2504 49),(R Z7802 u64 64),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3724⟩,⟨⟨Z905,Z5533,Z905,Z905⟩,⟨(R Z1839 u34 34),(R Z6806 u88 88),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u56 Z2746 56),Z4171⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4571,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,Z5720,Z1119,Z1119⟩,⟨(R u98 Z2164 98),Z7284,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨(R u72 Z284 72),Z5143,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1400,(R Z6098 u64 64),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z7554,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5434,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1581 93),Z6570,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z7845 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3793⟩,⟨⟨Z936,Z5572,Z936,Z936⟩,⟨(R u98 Z1859 98),Z6863,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2786 u120 120),Z4317⟩⟩,⟨⟨⟨Z88,Z4667,Z88,Z88⟩,⟨Z1165,(R Z5790 u103 103),Z1165,Z1165⟩,⟨Z2206,(R Z7336 u88 88),Z2206,Z2206⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5314,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z6186 u88 88),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨Z2382,(R Z7653 u88 88),Z2382,Z2382⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5458,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u98 Z1755 98),(R Z6626 u64 64),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u49 Z2587 49),Z3861⟩,⟨⟨Z984,(R Z5609 u103 103),Z984,Z984⟩,⟨(R u98 Z1956 98),(R Z6975 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2893,Z4379⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5090,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 Z1216 56),Z5855,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2239,(R Z7391 u64 64),Z2239,Z2239⟩,Z3319⟩,⟨⟨(R u65 Z440 65),Z5338,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),Z6266,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2474 80),(R (R Z7684 u64 64) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3651⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5509,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6694,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2628,Z4138⟩,⟨⟨Z1001,Z5654,Z1001,Z1001⟩,⟨Z2000,Z7086,Z2000,Z2000⟩,(R u124 Z2987 124),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z5693,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2116 109),Z7210,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3044 127)⟩,⟨⟨Z247,Z5127,Z247,Z247⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨(R u124 Z2282 124),(R Z7538 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3456⟩,⟨⟨(R Z511 u76 76),(R Z5392 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1533 93),Z6430,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z7816 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3737⟩,⟨⟨Z921,Z5537,Z921,Z921⟩,⟨(R u98 Z1847 98),(R Z6822 u88 88),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2754,Z4258⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R Z5727 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u98 Z2176 98),Z7307,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z289 72),(R Z5157 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1409 u92 92),(R Z6122 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7560 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3503⟩,⟨⟨(R Z564 u79 79),Z5438,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6586,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨Z960,Z5588,Z960,Z960⟩,⟨Z1871,Z6870,Z1871,Z1871⟩,(R u127 Z2831 127),Z4330⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4703,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1187,Z5797,Z1187,Z1187⟩,⟨Z2217,(R Z7341 u88 88),Z2217,Z2217⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5318,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1473 29),Z6206,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7659 u64 64) u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3595⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5466,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6638,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u49 Z2591 49),Z3874⟩,⟨⟨Z989,Z5620,Z989,Z989⟩,⟨(R u98 Z1963 98),(R Z7015 u64 64),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2946,Z4403⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),Z5958,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2243,Z7493,Z2243,Z2243⟩,Z3335⟩,⟨⟨Z459,(R Z5355 u103 103),Z459,Z459⟩,⟨(R u29 Z1501 29),Z6286,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2479 80),(R Z7775 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3675⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5514,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6757,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u124 Z2663 124),Z4146⟩,⟨⟨Z1005,Z5658,Z1005,Z1005⟩,⟨Z2032,Z7091,Z2032,Z2032⟩,Z2991,Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R Z5709 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2133 u97 97),(R Z7232 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z268 u8 8),Z5132,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1357 u92 92),(R Z6054 u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2303 45),Z7542,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3463⟩,⟨⟨(R u12 Z522 12),Z5419,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1553,(R Z6462 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z7823,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨Z926,Z5546,Z926,Z926⟩,⟨Z1851,Z6848,Z1851,Z1851⟩,Z2777,Z4270⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),Z5736,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z2182 98),Z7313,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z293,(R Z5165 u103 103),Z293,Z293⟩,⟨(R u28 Z1414 28),Z6146,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2358 109),(R Z7573 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3528⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5445,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u80 Z1648 80),(R Z6599 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u113 (R u98 Z2554 98) 113),Z3842⟩,⟨⟨Z970,Z5593,Z970,Z970⟩,⟨(R u109 Z1917 109),Z6923,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2846 56),Z4346⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5076,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),Z5809,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,Z7370,Z2224,Z2224⟩,(R u127 Z3294 127)⟩,⟨⟨(R u72 Z392 72),Z5328,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1484 93),Z6218,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7668 u88 88),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3618⟩,⟨⟨(R u80 Z708 80),(R Z5481 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1770,Z6654,Z1770,Z1770⟩,(R u113 Z2605 113),Z3878⟩,⟨⟨Z993,(R Z5627 u103 103),Z993,Z993⟩,⟨Z1974,Z7039,Z1974,Z1974⟩,(R u124 Z2975 124),Z4430⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5103,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1292 93),Z5978,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2251 12),(R Z7503 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3352⟩,⟨⟨(R u12 Z472 12),Z5364,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1505 29),Z6366,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z7782,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5521,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,Z6774,Z1825,Z1825⟩,(R Z2677 u120 120),Z4151⟩,⟨⟨(R u28 Z1009 28),Z5667,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u56 Z2042 56),(R Z7113 u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z3023 u60 60),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4559 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z5715,Z1108,Z1108⟩,⟨Z2152,Z7269,Z2152,Z2152⟩,(R u124 Z3090 124)⟩,⟨⟨(R u72 Z276 72),Z5139,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1368 28),Z6078,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2314 109),Z7546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨(R u15 Z531 15),Z5425,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1564 29),(R Z6478 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7835,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3762⟩,⟨⟨Z931,(R Z5561 u103 103),Z931,Z931⟩,⟨(R u98 Z1855 98),(R Z6855 u64 64),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R Z2781 u120 120),Z4294⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4643 u103 103),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1155,(R Z5753 u103 103),Z1155,Z1155⟩,⟨Z2197,Z7328,Z2197,Z2197⟩,(R Z3206 u125 125)⟩,⟨⟨(R u15 Z320 15),Z5178,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z6166 u64 64),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2362 109),(R Z7604 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3540⟩,⟨⟨(R u12 Z580 12),Z5452,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6611,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 (R u98 Z2558 98) 113),Z3850⟩,⟨⟨Z980,(R Z5600 u103 103),Z980,Z980⟩,⟨(R (R Z1945 u34 34) u46 46),Z6952,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,(R u56 Z2853 56),Z4351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5083,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1205 56),(R Z5823 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2235,Z7379,Z2235,Z2235⟩,(R u124 Z3302 124)⟩,⟨⟨Z406,(R Z5332 u103 103),Z406,Z406⟩,⟨(R u93 Z1489 93),Z6242,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7677 u64 64) u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z5489,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1788,Z6678,Z1788,Z1788⟩,(R u113 Z2615 113),Z4127⟩,⟨⟨(R u28 Z997 28),Z5638,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1990,Z7064,Z1990,Z1990⟩,(R u124 Z2983 124),Z4442⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5109,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1307,Z6002,Z1307,Z1307⟩,⟨(R Z2263 u60 60),(R Z7507 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3373⟩,⟨⟨Z492,Z5371,Z492,Z492⟩,⟨(R u29 Z1509 29),Z6382,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2497 49),(R Z7790 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5525,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1835,Z6798,Z1835,Z1835⟩,(R u113 Z2719 113),Z4162⟩,⟨⟨Z1031,Z5675,Z1031,Z1031⟩,⟨(R u72 Z2069 72),Z7180,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u127 (R u124 Z3030 124) 127),Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4523 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5687,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 Z2084 45),Z7206,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z221 65),(R Z5119 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z6022,Z1327,Z1327⟩,⟨(R u124 Z2276 124),Z7531,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3452⟩,⟨⟨(R Z507 u76 76),Z5385,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1530 93),Z6418,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z7807 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3729⟩,⟨⟨Z906,(R Z5534 u103 103),Z906,Z906⟩,⟨Z1843,Z6812,Z1843,Z1843⟩,(R u56 Z2748 56),Z4182⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,Z5723,Z1140,Z1140⟩,⟨(R u98 Z2170 98),Z7285,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u72 Z285 72),Z5146,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1406,Z6106,Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z7555,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3498⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5435 u103 103),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6574,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2529 49),Z7846,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3794⟩,⟨⟨Z941,Z5575,Z941,Z941⟩,⟨(R u98 Z1860 98),Z6864,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2787,Z4318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z5791 u103 103),Z1167,Z1167⟩,⟨Z2209,(R Z7337 u88 88),Z2209,Z2209⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u72 Z380 72),Z5315,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R u28 Z1435 28) u60 60),Z6198,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u45 Z2383 45),(R Z7654 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5459,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u98 Z1756 98),(R Z6627 u64 64),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u49 Z2588 49),Z3866⟩,⟨⟨Z985,Z5612,Z985,Z985⟩,⟨(R u98 Z1957 98),(R (R Z6981 u64 64) u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u49 Z2895 49),Z4381⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5091,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1219 56),(R Z5907 u88 88),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2240,(R Z7394 u64 64),Z2240,Z2240⟩,Z3320⟩,⟨⟨(R u65 Z441 65),Z5347,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1496 93),Z6270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2476 80),(R (R Z7687 u64 64) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3653⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5510,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6748,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u56 Z2647 56),Z4139⟩,⟨⟨Z1002,(R Z5655 u103 103),Z1002,Z1002⟩,⟨Z2001,Z7087,Z2001,Z2001⟩,(R u124 Z2988 124),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z5696,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),Z7222,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3079 124)⟩,⟨⟨Z256,Z5128,Z256,Z256⟩,⟨(R Z1354 u92 92),Z6038,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u124 Z2285 124),Z7539,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3458⟩,⟨⟨Z512,(R Z5395 u103 103),Z512,Z512⟩,⟨(R u93 Z1534 93),Z6434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z7818,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3738⟩,⟨⟨Z922,Z5540,Z922,Z922⟩,⟨(R u98 Z1848 98),(R Z6823 u88 88),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2768,Z4262⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4599,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),(R Z5730 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z2177 98),(R Z7308 u88 88),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3158⟩,⟨⟨Z290,Z5159,Z290,Z290⟩,⟨(R Z1410 u92 92),Z6134,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7563 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3505⟩,⟨⟨(R u12 Z567 12),Z5441,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1606,Z6590,Z1606,Z1606⟩,(R u113 (R u98 Z2551 98) 113),Z3827⟩,⟨⟨Z962,Z5589,Z962,Z962⟩,⟨(R u45 Z1873 45),(R Z6873 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R Z2836 u103 103) u120 120),Z4334⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5073,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z5800,Z1193,Z1193⟩,⟨Z2218,(R (R Z7342 u64 64) u88 88),Z2218,Z2218⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u72 Z386 72),(R Z5319 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1476 29),Z6207,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z7662 u88 88),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3613⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z5468,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6646,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u113 Z2602 113),Z3875⟩,⟨⟨Z990,Z5623,Z990,Z990⟩,⟨Z1966,Z7017,Z1966,Z1966⟩,Z2965,Z4415⟩⟩,⟨⟨⟨Z139,Z5096,Z139,Z139⟩,⟨(R u93 Z1281 93),Z5962,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2246 12),Z7494,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3337⟩,⟨⟨(R u12 Z460 12),Z5356,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1502 29),(R Z6290 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),Z7776,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3677⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5515,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R Z6763 u64 64),Z1818,Z1818⟩,(R u124 Z2668 124),Z4147⟩,⟨⟨(R u28 Z1006 28),Z5661,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u56 Z2033 56),Z7093,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z2997,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5710,Z1095,Z1095⟩,⟨Z2136,(R (R Z7237 u64 64) u88 88),Z2136,Z2136⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z269 u8 8),Z5133,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1358,Z6066,Z1358,Z1358⟩,⟨(R u45 Z2306 45),Z7543,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3464⟩,⟨⟨(R u15 Z524 15),Z5420,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1554 29),(R Z6466 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z7825,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨Z927,(R Z5551 u103 103),Z927,Z927⟩,⟨Z1852,Z6849,Z1852,Z1852⟩,Z2778,Z4274⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4623 u103 103),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1148,Z5738,Z1148,Z1148⟩,⟨Z2185,Z7314,Z2185,Z2185⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z298,(R Z5166 u103 103),Z298,Z298⟩,⟨(R u28 (R u12 Z1416 12) 28),Z6150,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2359 109),(R Z7575 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3531⟩,⟨⟨(R u12 Z574 12),(R Z5446 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6602,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u113 Z2555 113),Z3843⟩,⟨⟨Z971,Z5596,Z971,Z971⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6947 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u56 Z2847 56),Z4347⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5077,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R Z5817 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2225,(R Z7376 u64 64),Z2225,Z2225⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5329,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1485 93),Z6222,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R Z7669 u88 88),Z2435,Z2435⟩,Z3619⟩,⟨⟨(R u80 Z709 80),(R Z5482 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1772,Z6658,Z1772,Z1772⟩,(R u113 Z2612 113),Z3879⟩,⟨⟨(R u28 Z994 28),(R Z5630 u103 103),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1983,Z7054,Z1983,Z1983⟩,(R u124 Z2976 124),Z4434⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5104,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1293 93),(R Z5982 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2255 12),(R Z7504 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3357⟩,⟨⟨(R u12 Z475 12),(R Z5365 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1506 29),Z6374,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z7783,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5522,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1826,(R Z6778 u64 64),Z1826,Z1826⟩,(R u113 Z2708 113),Z4154⟩,⟨⟨Z1018,Z5670,Z1018,Z1018⟩,⟨(R u56 Z2044 56),(R (R Z7117 u64 64) u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 (R u124 Z3026 124) 127),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,(R Z5717 u103 103),Z1111,Z1111⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z7271 u64 64),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u72 Z277 72),(R Z5140 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1369 28),Z6082,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2315 109),Z7547,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩,⟨⟨Z554,Z5426,Z554,Z554⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6482 u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2522,(R Z7836 u64 64),Z2522,Z2522⟩,Z3763⟩,⟨⟨Z932,(R Z5564 u103 103),Z932,Z932⟩,⟨(R u98 Z1856 98),Z6856,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z2782 u120 120),Z4295⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1156,Z5774,Z1156,Z1156⟩,⟨Z2198,(R Z7331 u64 64),Z2198,Z2198⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z323 u8 8),Z5181,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u28 Z1424 28),Z6170,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2363 109),(R Z7611 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3542⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5455,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u98 Z1749 98),Z6614,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u49 Z2576 49),Z3854⟩,⟨⟨Z981,Z5602,Z981,Z981⟩,⟨(R (R Z1946 u34 34) u46 46),Z6953,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,(R u56 Z2856 56),Z4362⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5086,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1208 56),(R Z5826 u103 103),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2236,(R Z7382 u64 64),Z2236,Z2236⟩,(R u124 Z3303 124)⟩,⟨⟨(R u1 Z408 1),Z5333,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R Z6246 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7679 u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z5494,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1789,Z6682,Z1789,Z1789⟩,(R u113 Z2616 113),Z4130⟩,⟨⟨(R u28 Z998 28),Z5641,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1996,(R Z7067 u64 64),Z1996,Z1996⟩,(R u124 Z2984 124),Z4446⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5110,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1316,Z6006,Z1316,Z1316⟩,⟨Z2269,(R Z7508 u88 88),Z2269,Z2269⟩,Z3375⟩,⟨⟨Z502,(R Z5374 u103 103),Z502,Z502⟩,⟨(R u29 Z1510 29),Z6386,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2498 49),(R Z7795 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3715⟩,⟨⟨Z883,Z5526,Z883,Z883⟩,⟨Z1836,Z6800,Z1836,Z1836⟩,(R u113 Z2720 113),Z4163⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5678,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u72 Z2071 72),Z7181,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u127 (R u124 Z3031 124) 127),Z4515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24524 ok24524)
