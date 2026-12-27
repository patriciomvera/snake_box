import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s10727 : Store4 := (node (node (node (node (node (lf 1106053) (lf 48933703852101) (lf 10201726992) (lf 1106053)) (node (lf 702640716170477700) (lf 1098995421161226388) (lf 17047126190) (lf 702640716170477700)) (node (lf 84122707067016) (lf 1925283) (lf 17181081620) (lf 84122707067016)) (node (lf 131403519221927) (lf 140753999134952) (lf 129756332163152) (lf 131403519221927))) (node (node (lf 10000343173) (lf 114912455598217) (lf 139650057502736) (lf 10000343173)) (node (lf 6420178585566483398790) (lf 1549287205854937160) (lf 11141341222) (lf 6420178585566483398790)) (node (lf 87421510402190) (lf 7986798663) (lf 127554489745446) (lf 87421510402190)) (node (lf 1098981675319574676) (lf 3260681) (lf 129757942186072) (lf 1098981675319574676))) (node (node (lf 11208302727) (lf 16040730767) (lf 15033630816) (lf 11208302727)) (node (lf 14161207443) (lf 123160135106716) (lf 137999715860516) (lf 14161207443)) (node (lf 1324114368157466630) (lf 16040960235) (lf 13288276038) (lf 1324114368157466630)) (node (lf 581699) (lf 3187075) (lf 581699) (lf 581699))) (node (node (lf 7379382255801213173892) (lf 15101206729) (lf 17047077022) (lf 7379382255801213173892)) (node (lf 7822230218758660702340) (lf 141302345490641) (lf 7674728314962298044424) (lf 7822230218758660702340)) (node (lf 11611234443) (lf 9224480056519836713138) (lf 17181769832) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 109964250300488) (lf 12027664485213765386246) (lf 12027664485213765386246)))) (node (node (node (lf 1204359) (lf 48933166948361) (lf 139648178454544) (lf 1204359)) (node (lf 9731956875) (lf 48934106488855) (lf 139653010538592) (lf 9731956875)) (node (lf 1286299) (lf 7047258149) (lf 135249997512726) (lf 1286299)) (node (lf 1071953480082866318) (lf 17181868264) (lf 8560226106682844512324) (lf 1071953480082866318))) (node (node (lf 11074117765) (lf 936859236700815496) (lf 17046831120) (lf 11074117765)) (node (lf 44531361882121) (lf 1810635) (lf 13288824902) (lf 44531361882121)) (node (lf 303139) (lf 16577798375) (lf 15570698344) (lf 303139)) (node (lf 1548467) (lf 3326247) (lf 1548467) (lf 1548467))) (node (node (lf 11208417415) (lf 999913480043151502) (lf 10604478492) (lf 11208417415)) (node (lf 117108257235091) (lf 1843423) (lf 1130537658029604902) (lf 117108257235091)) (node (lf 1035923583015338118) (lf 15906668716) (lf 13959364688) (lf 1035923583015338118)) (node (lf 1728707) (lf 900827137522073616) (lf 1728707) (lf 1728707))) (node (node (lf 900803498022609028) (lf 123159329702032) (lf 123157383200864) (lf 900803498022609028)) (node (lf 1252047976952643590) (lf 140752589668560) (lf 8560226073697495678984) (lf 1252047976952643590)) (node (lf 368652) (lf 1103514964915290292) (lf 17181818990) (lf 368652)) (node (lf 13490512007) (lf 123158390014048) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 872488965) (lf 57729796874249) (lf 954849992085504016) (lf 872488965)) (node (lf 11745239183) (lf 135804116164759) (lf 17047289928) (lf 11745239183)) (node (lf 1946320908) (lf 15638241477) (lf 108862657576996) (lf 1946320908)) (node (lf 11879694508) (lf 9445881521099734106334) (lf 1062977068562448452) (lf 11879694508))) (node (node (lf 13221798021) (lf 1925323) (lf 116558836990036) (lf 13221798021)) (node (lf 114910844559497) (lf 2056415) (lf 2056280) (lf 114910844559497)) (node (lf 1400995) (lf 16040911015) (lf 108864805060676) (lf 1400995)) (node (lf 1466539) (lf 3211591) (lf 1466539) (lf 1466539))) (node (node (lf 1122313) (lf 1071978770662473870) (lf 963865988238589980) (lf 1122313)) (node (lf 117108525703317) (lf 17114587351) (lf 114358336749576) (lf 117108525703317)) (node (lf 319497) (lf 17114718439) (lf 135253889826896) (lf 319497)) (node (lf 125907571875973) (lf 139651064135696) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 1946296333) (lf 14430134419) (lf 15033679968) (lf 1946296333)) (node (lf 118208171548823) (lf 1892581) (lf 15838838796) (lf 118208171548823)) (node (lf 130303739076749) (lf 16577880279) (lf 1153012775078117412) (lf 130303739076749)) (node (lf 1646665) (lf 2080931) (lf 1646665) (lf 1646665)))) (node (node (node (lf 4630618117) (lf 128107132035271) (lf 139649654849552) (lf 4630618117)) (node (lf 96217938911367) (lf 1108007568553951382) (lf 1130494775062216712) (lf 96217938911367)) (node (lf 990878240020267148) (lf 16443547845) (lf 17181212708) (lf 990878240020267148)) (node (lf 12148170899) (lf 17249067233) (lf 1062977068696666182) (lf 12148170899))) (node (node (lf 2617434119) (lf 5369315340) (lf 963864888458526764) (lf 2617434119)) (node (lf 936845489248239752) (lf 9224371956932425629850) (lf 2056428) (lf 936845489248239752)) (node (lf 125906229502117) (lf 860233) (lf 15839297604) (lf 125906229502117)) (node (lf 12685058205) (lf 3277145) (lf 12685058205) (lf 12685058205))) (node (node (lf 84122371432581) (lf 6510223377) (lf 139649520746540) (lf 84122371432581)) (node (lf 117108525670533) (lf 17114587295) (lf 1153011673687425032) (lf 117108525670533)) (node (lf 860197) (lf 7449944145) (lf 16509747288) (lf 860197)) (node (lf 8412670170696942895236) (lf 98966986522652) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 95118293049483) (lf 64327135043605) (lf 139652339318870) (lf 95118293049483)) (node (lf 711652314142883974) (lf 1876131) (lf 135249460641806) (lf 711652314142883974)) (node (lf 8707709974640019669132) (lf 1144050111280365782) (lf 1062963872409452582) (lf 8707709974640019669132)) (node (lf 48933703852103) (lf 1008916280780783688) (lf 48933703852103) (lf 48933703852103))))) (node (node (node (node (lf 1204357) (lf 57729796874309) (lf 900803498022076432) (lf 1204357)) (node (lf 774698310208405636) (lf 1098999269653250196) (lf 15033811040) (lf 774698310208405636)) (node (lf 10268885140) (lf 1990819) (lf 108861718052886) (lf 10268885140)) (node (lf 131403384938639) (lf 17181884660) (lf 15839133784) (lf 131403384938639))) (node (node (lf 11074084997) (lf 128106595131529) (lf 109960827043856) (lf 11074084997)) (node (lf 1187857) (lf 778315) (lf 1441947) (lf 1187857)) (node (lf 122056462254230) (lf 7986798631) (lf 135251071254566) (lf 122056462254230)) (node (lf 1098977826827436180) (lf 3326217) (lf 140753327947880) (lf 1098977826827436180))) (node (node (lf 13355786375) (lf 16040681671) (lf 954873082366558280) (lf 13355786375)) (node (lf 1220629) (lf 1826911) (lf 1130537657895387172) (lf 1220629)) (node (lf 95668720124038) (lf 15906717924) (lf 127556637229126) (lf 95668720124038)) (node (lf 1614019) (lf 3219847) (lf 1614019) (lf 1614019))) (node (node (lf 900799099506311300) (lf 14027399313) (lf 109963243667528) (lf 900799099506311300)) (node (lf 7822230220957683957892) (lf 141302345474257) (lf 882780299661443080) (lf 7822230220957683957892)) (node (lf 15772000427) (lf 16443662517) (lf 16510713974) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 117660831694934) (lf 12027736542807803314182) (lf 12027736542807803314182)))) (node (node (node (lf 1335431) (lf 57729259970569) (lf 1144000076922978320) (lf 1335431)) (node (lf 96216999387271) (lf 65426915254295) (lf 15033860192) (lf 96216999387271)) (node (lf 1302683) (lf 7852564549) (lf 17181098006) (lf 1302683)) (node (lf 1071952929991475342) (lf 2089211) (lf 1062963874422718532) (lf 1071952929991475342))) (node (node (lf 13221601413) (lf 1044945627757707400) (lf 10470227996) (lf 13221601413)) (node (lf 79724190736521) (lf 2056413) (lf 16845946950) (lf 79724190736521)) (node (lf 319523) (lf 15638257863) (lf 1933488) (lf 319523)) (node (lf 1548459) (lf 3350935) (lf 1548459) (lf 1548459))) (node (node (lf 13355901063) (lf 1071971074081079438) (lf 900806797362266140) (lf 13355901063)) (node (lf 117108525670547) (lf 17114603743) (lf 90169080578056) (lf 117108525670547)) (node (lf 319525) (lf 1957999) (lf 127557308317776) (lf 319525)) (node (lf 5704851525) (lf 954870333050617872) (lf 5704851525) (lf 5704851525))) (node (node (lf 9597722763) (lf 14430150867) (lf 17047126174) (lf 9597722763)) (node (lf 87421443301523) (lf 140752589652176) (lf 1044909887320686600) (lf 87421443301523)) (node (lf 97318390243469) (lf 1684411689229664342) (lf 135256305746036) (lf 97318390243469)) (node (lf 118210990497927) (lf 14362894422) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 2483101701) (lf 57730333745161) (lf 1008893187614048272) (lf 2483101701)) (node (lf 96217938911371) (lf 135804116066455) (lf 17047486560) (lf 96217938911371)) (node (lf 237588) (lf 15638241445) (lf 114360215797796) (lf 237588)) (node (lf 97318457409680) (lf 1153061709118619870) (lf 140753327652932) (lf 97318457409680))) (node (node (lf 1006706695) (lf 1663115) (lf 117658348617814) (lf 1006706695)) (node (lf 936828446616682632) (lf 1728715) (lf 15570526312) (lf 936828446616682632)) (node (lf 1466531) (lf 16577781959) (lf 114362363281476) (lf 1466531)) (node (lf 2056371) (lf 3260743) (lf 2056371) (lf 2056371))) (node (node (lf 9740205138888510980100) (lf 6510223433) (lf 139649654947868) (lf 9740205138888510980100)) (node (lf 99516071190661) (lf 14967038111) (lf 127552476479496) (lf 99516071190661)) (node (lf 860199) (lf 16040911023) (lf 17181573200) (lf 860199)) (node (lf 1026937276696404162) (lf 12080930968) (lf 1026937276696404162) (lf 1026937276696404162))) (node (node (lf 3020038157) (lf 1744981) (lf 2080926) (lf 3020038157)) (node (lf 118207768879239) (lf 1925349) (lf 135249326424076) (lf 118207768879239)) (node (lf 6936768500368374268044) (lf 17114783975) (lf 1062957275205369892) (lf 6936768500368374268044)) (node (lf 44535120453701) (lf 2080963) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 4630683653) (lf 114912455614601) (lf 12080775184) (lf 4630683653)) (node (lf 10671480967) (lf 1108003719927611542) (lf 138004548091912) (lf 10671480967)) (node (lf 990895282651873428) (lf 16443547813) (lf 11812519974) (lf 990895282651873428)) (node (lf 16308936883) (lf 17249059040) (lf 1044949469739286608) (lf 16308936883))) (node (node (lf 4764917767) (lf 5369266188) (lf 1425560) (lf 4764917767)) (node (lf 1543675923) (lf 15101305045) (lf 2097307) (lf 1543675923)) (node (lf 810742502000967812) (lf 15638257865) (lf 135253084520516) (lf 810742502000967812)) (node (lf 12684992669) (lf 3285391) (lf 12684992669) (lf 12684992669))) (node (node (lf 110511187370117) (lf 663569) (lf 1425566) (lf 110511187370117)) (node (lf 117110136348821) (lf 1843297) (lf 792724803009429512) (lf 117110136348821)) (node (lf 7046733833) (lf 901200) (lf 2097240) (lf 7046733833)) (node (lf 1026937276495052932) (lf 10940022812) (lf 1026937276495052932) (lf 1026937276495052932))) (node (node (lf 95117487743109) (lf 1098999269653364932) (lf 139653010407520) (lf 95117487743109)) (node (lf 963853893275631750) (lf 1892547) (lf 17181032462) (lf 963853893275631750)) (node (lf 8707709976289488437388) (lf 17249001717) (lf 140753327407142) (lf 8707709976289488437388)) (node (lf 57729796874311) (lf 139651400097864) (lf 57729796874311) (lf 57729796874311))))) (node (node (node (node (lf 1335429) (lf 44535120437257) (lf 954846693550620688) (lf 1335429)) (node (lf 774704907278172292) (lf 1761367) (lf 2080942) (lf 774704907278172292)) (node (lf 10268885128) (lf 8929278100447367282850) (lf 114359276273686) (lf 10268885128)) (node (lf 792729753094504590) (lf 16510779624) (lf 1062958376864497732) (lf 792729753094504590))) (node (node (lf 13221568645) (lf 128107132035209) (lf 117657408552976) (lf 13221568645)) (node (lf 9346855575561) (lf 1827037) (lf 13154607172) (lf 9346855575561)) (node (lf 122056462254222) (lf 6912794663) (lf 17181229094) (lf 122056462254222)) (node (lf 9002857884217955877012) (lf 3277079) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 10134610055) (lf 16040648847) (lf 139652205051988) (lf 10134610055)) (node (lf 86321931657363) (lf 6510338135) (lf 1130511269750145062) (lf 86321931657363)) (node (lf 1035923583015338118) (lf 130307833233580) (lf 135253218738246) (lf 1035923583015338118)) (node (lf 1630403) (lf 878287698908119056) (lf 1630403) (lf 1630403))) (node (node (lf 900803497552822404) (lf 15101206673) (lf 116560313434196) (lf 900803497552822404)) (node (lf 7822230220957885309060) (lf 123709958095056) (lf 8560172030501967134728) (lf 7822230220957885309060)) (node (lf 11745452171) (lf 16443547829) (lf 2097388) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 17047249054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)))) (node (node (node (lf 1204363) (lf 57730333810761) (lf 10604380176) (lf 1204363)) (node (lf 96217938927759) (lf 65426780905495) (lf 139652205281364) (lf 96217938927759)) (node (lf 1269907) (lf 6778560549) (lf 91270471270436) (lf 1269907)) (node (lf 97318524526737) (lf 2056435) (lf 1044942872669519940) (lf 97318524526737))) (node (node (lf 11074183301) (lf 1044949476249747592) (lf 11678236824) (lf 11074183301)) (node (lf 97316511015049) (lf 1827027) (lf 13959913552) (lf 97316511015049)) (node (lf 1351843) (lf 15638257831) (lf 16510222454) (lf 1351843)) (node (lf 1548443) (lf 3195205) (lf 1548443) (lf 1548443))) (node (node (lf 13356032135) (lf 1071978771065159822) (lf 139648581206044) (lf 13356032135)) (node (lf 86321931657349) (lf 15101321375) (lf 91268592222216) (lf 86321931657349)) (node (lf 2617548809) (lf 17114718443) (lf 15839395920) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 963877532305375248) (lf 97926681115941660810297348) (lf 97926681115941660810297348))) (node (node (lf 7453250302387237781643) (lf 14295916691) (lf 13423067208) (lf 7453250302387237781643)) (node (lf 118207768879251) (lf 942181) (lf 11812306956) (lf 118207768879251)) (node (lf 130304007577765) (lf 205616661282902) (lf 17181868148) (lf 130304007577765)) (node (lf 14430036103) (lf 15033720928) (lf 14430036103) (lf 14430036103)))) (node (node (node (lf 4630585349) (lf 128106595147973) (lf 11678122000) (lf 4630585349)) (node (lf 10671480971) (lf 1108007568553951430) (lf 1144037464076976200) (lf 10671480971)) (node (lf 237580) (lf 15906676933) (lf 127554355527716) (lf 237580)) (node (lf 11879694480) (lf 1153061709118554334) (lf 1062963874556936262) (lf 11879694480))) (node (node (lf 4764803079) (lf 5436383245) (lf 17046945944) (lf 4764803079)) (node (lf 7674638247921714299016) (lf 2056403) (lf 16846225512) (lf 7674638247921714299016)) (node (lf 10773348923200854310916) (lf 16577781927) (lf 13154058308) (lf 10773348923200854310916)) (node (lf 1126003272882405530) (lf 3342663) (lf 1126003272882405530) (lf 1126003272882405530))) (node (node (lf 84122371432583) (lf 663625) (lf 98967590518828) (lf 84122371432583)) (node (lf 117108257235077) (lf 2089183) (lf 135249057988616) (lf 117108257235077)) (node (lf 7046750217) (lf 17114718383) (lf 15570108504) (lf 7046750217)) (node (lf 954873085387358340) (lf 116561320018004) (lf 954873085387358340) (lf 954873085387358340))) (node (node (lf 3020136461) (lf 64327403610181) (lf 139651399794760) (lf 3020136461)) (node (lf 118208171532435) (lf 1990885) (lf 17181016076) (lf 118208171532435)) (node (lf 8707655931444491223180) (lf 17114783959) (lf 1044931881714122790) (lf 8707655931444491223180)) (node (lf 48933166964805) (lf 954873085252239432) (lf 48933166964805) (lf 48933166964805)))) (node (node (node (lf 4630814725) (lf 128106595147913) (lf 900818891184865296) (lf 4630814725)) (node (lf 11745222791) (lf 1108007568553853078) (lf 11007123492) (lf 11745222791)) (node (lf 990895282651873420) (lf 15369543845) (lf 108862791794726) (lf 990895282651873420)) (node (lf 134702322458773) (lf 3285391) (lf 129756331442256) (lf 134702322458773))) (node (node (lf 4765048839) (lf 14027415751) (lf 117659422359638) (lf 4765048839)) (node (lf 10134659219) (lf 15101304989) (lf 2097403) (lf 10134659219)) (node (lf 1026915284114751620) (lf 15638241481) (lf 17181474884) (lf 1026915284114751620)) (node (lf 103915929829532) (lf 3277175) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 110511187435657) (lf 5436416017) (lf 109962841014344) (lf 110511187435657)) (node (lf 6641530511650192507012) (lf 6510329936) (lf 1153012773199069192) (lf 6641530511650192507012)) (node (lf 860169) (lf 852048) (lf 15839592552) (lf 860169)) (node (lf 1630279) (lf 900827138327379996) (lf 1630279) (lf 1630279))) (node (node (lf 95118293082253) (lf 990909030104334484) (lf 139649655078956) (lf 95118293082253)) (node (lf 963857191810515078) (lf 1892515) (lf 114359142055956) (lf 963857191810515078)) (node (lf 131403519221931) (lf 17249001705) (lf 129755526856772) (lf 131403519221931)) (node (lf 57730333745223) (lf 86871620321296) (lf 57730333745223) (lf 57730333745223))))) (node (node (node (node (lf 1138823) (lf 57730333745221) (lf 963853892805378064) (lf 1138823)) (node (lf 96216999387275) (lf 65426915254343) (lf 1008916279371497544) (lf 96216999387275)) (node (lf 10268868744) (lf 1876069) (lf 10067050518) (lf 10268868744)) (node (lf 1071953480082866342) (lf 17181884648) (lf 936856480538820676) (lf 1071953480082866342))) (node (node (lf 10000375941) (lf 1044949476249747652) (lf 123154966773776) (lf 10000375941)) (node (lf 44531361898505) (lf 1810643) (lf 16845930564) (lf 44531361898505)) (node (lf 999886538786652302) (lf 16040927463) (lf 13960085584) (lf 999886538786652302)) (node (lf 1098981675319459988) (lf 3195173) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 11208351879) (lf 1071978771065159878) (lf 139652339269718) (lf 11208351879)) (node (lf 99516071190675) (lf 15101321431) (lf 137999850078246) (lf 99516071190675)) (node (lf 126455045701766) (lf 15906717868) (lf 17181491270) (lf 126455045701766)) (node (lf 1663171) (lf 10939924496) (lf 1663171) (lf 1663171))) (node (node (lf 900803498022609030) (lf 123709085524113) (lf 117659825061974) (lf 900803498022609030)) (node (lf 1237015) (lf 140752589668572) (lf 936823495189987336) (lf 1237015)) (node (lf 1417261) (lf 16443416757) (lf 135255903092846) (lf 1417261)) (node (lf 14430052551) (lf 1474723) (lf 14430052551) (lf 14430052551)))) (node (node (node (lf 7158066364012550996100) (lf 48933703852041) (lf 900806796556959760) (lf 7158066364012550996100)) (node (lf 10671497359) (lf 118211661586583) (lf 123158724870216) (lf 10671497359)) (node (lf 1269899) (lf 15906709733) (lf 11812503588) (lf 1269899)) (node (lf 97318457409680) (lf 2056427) (lf 129755526135876) (lf 97318457409680))) (node (node (lf 13221666949) (lf 1044949476249731208) (lf 1294488) (lf 13221666949)) (node (lf 97316510998665) (lf 1827019) (lf 1269848) (lf 97316510998665)) (node (lf 1368227) (lf 16040911047) (lf 2097328) (lf 1368227)) (node (lf 2056381) (lf 3162439) (lf 2056381) (lf 2056381))) (node (node (lf 7305658333200028598407) (lf 1071978771065127054) (lf 954858788983832604) (lf 7305658333200028598407)) (node (lf 99516339658901) (lf 1827031) (lf 11812274184) (lf 99516339658901)) (node (lf 7046750245) (lf 16040943791) (lf 134154378182736) (lf 7046750245)) (node (lf 117111478853765) (lf 1008913528579162128) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 1155085) (lf 16309215443) (lf 14362591318) (lf 1155085)) (node (lf 87421443301511) (lf 942183) (lf 114358605185036) (lf 87421443301511)) (node (lf 130304007577741) (lf 205616661184598) (lf 17181884534) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 15033983072) (lf 8486466154191170060422) (lf 8486466154191170060422)))) (node (node (node (lf 2483134469) (lf 110514274869385) (lf 1008901983707070480) (lf 2483134469)) (node (lf 11745222795) (lf 999917328870719638) (lf 1130493675550572552) (lf 11745222795)) (node (lf 846763051944411276) (lf 15906676901) (lf 135250937036836) (lf 846763051944411276)) (node (lf 11879678096) (lf 1148555360443678942) (lf 129755660353606) (lf 11879678096))) (node (node (lf 4764852231) (lf 5369315396) (lf 11543969836) (lf 4764852231)) (node (lf 936845489248256136) (lf 2056395) (lf 1933467) (lf 936845489248256136)) (node (lf 99517413499013) (lf 15503777959) (lf 127556503011396) (lf 99517413499013)) (node (lf 12685058221) (lf 3211609) (lf 12685058221) (lf 12685058221))) (node (node (lf 110511187370119) (lf 794705) (lf 963864888861179948) (lf 110511187370119)) (node (lf 117110136316053) (lf 1826975) (lf 17180983304) (lf 117110136316053)) (node (lf 303113) (lf 1144045712696983726) (lf 1933400) (lf 303113)) (node (lf 1026930679425286276) (lf 123158389784672) (lf 1026930679425286276) (lf 1026930679425286276))) (node (node (lf 95117487743115) (lf 48933972254741) (lf 139652205101140) (lf 95117487743115)) (node (lf 118208171532423) (lf 1876163) (lf 140753327194124) (lf 118208171532423)) (node (lf 8707709976289488486540) (lf 16577781975) (lf 1062957275339587622) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 963880284506996808) (lf 57729259987013) (lf 57729259987013)))) (node (node (node (lf 9463472261) (lf 128107132035269) (lf 954862086713409552) (lf 9463472261)) (node (lf 11745353871) (lf 53332287332425) (lf 16845668388) (lf 11745353871)) (node (lf 8117414155484147122316) (lf 7449927751) (lf 114360350015526) (lf 8117414155484147122316)) (node (lf 1098981675319574692) (lf 3178761) (lf 140753327751248) (lf 1098981675319574692))) (node (node (lf 10134560903) (lf 16040730823) (lf 109963243618376) (lf 10134560903)) (node (lf 12013707411) (lf 14832803997) (lf 1130511269615927332) (lf 12013707411)) (node (lf 1026919682161262724) (lf 128108541542600) (lf 114362497499206) (lf 1026919682161262724)) (node (lf 565315) (lf 3342711) (lf 565315) (lf 565315))) (node (node (lf 684626317392527492) (lf 6510223377) (lf 117659422408790) (lf 684626317392527492)) (node (lf 7822230220957885309074) (lf 6510280784) (lf 1044931879700856840) (lf 7822230220957885309074)) (node (lf 11745468587) (lf 7986913395) (lf 135255500439656) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 12080930974) (lf 12027736550504451858498) (lf 12027736550504451858498))) (node (node (lf 95118293049477) (lf 1098999269653364884) (lf 123157383331936) (lf 95118293049477)) (node (lf 84122774184073) (lf 1925315) (lf 135249863294996) (lf 84122774184073)) (node (lf 97318524477583) (lf 17248985321) (lf 129755661074502) (lf 97318524477583)) (node (lf 48933166964745) (lf 98966248226832) (lf 48933166964745) (lf 48933166964745))))))
set_option maxRecDepth 524288 in
private def p10727 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17da016c48306c2124c24585f90b7e0ccc1bd837d0356065c1b98441030e00b40d0805703d213b20d5c5f90b7e0dec0cb83730c0906860d881ab033d024e049800e805b0be417b81b1035605940d0819f005a18f6063800e8c0b061c0d881ab0c090d861aa84928337066c1b04605833e068409ec02d027917e61aa8471013f192c0af809f0c7a06d60e6818a830f061c0da8188805300a430244ed8bf208aa0dac047028d02a605484ec834b19140d24163836a16e40b183048c970b641cb4649832a14ba323c25b06b90a0606b82808c8b06c40bc417582ea05e40af81948c870b3c126464183ce0a6a087c209021d074e18c81d28c4f09c4313462b84d618aa306c3110c19180600d8600802b082400a4279803609e231ec2d70c7917e601885f88be7088c2f9463f84ae0b7206cc0d9023d18f604f812680fb01f40dc463b85ae023c2d6463980e20452259c01d061a06fa07dc03f017a03fc07d44a9894a12bc0fa84a8894307a41144171805205c218bc32d0bb105c618b81710279127625986070942052c24e44b38966056424ec49d0c6a128a31bc03f01f118d601186248c170c3c305462582da189218ac3750529088618a80250442075a25bc4b705fe0bdc1a14633843a0cfa1b6c32b06d918c618b834281ef03d407b800e81e30b4c07881268c5f0b4c07880de87270dd416883928c4f0b3c0768298837306e4313462d86ea0cca315c0d104f918a615e85b282d30084031407580ea05a21adc34b06b5189e06781168c4b0c5c09e4623857a069a30fc2cb07320b9a0bbc23302ed01ee03d861e8c43057c0c6809106aa062230fc077001d18761cc861882ef022403641738632075a09fc07d022e05dc0b980cd062e04fa30dc26b052d186613282e88c2f096c1ad4615858e0b9a309c08d0ba1184615d82e6827700b409d43b784ee006c1db81be8beb0c4c011813c864f087419345af808a16ba13cc2790be9060e023818286db0c441b6419d805a0c6c0ce813e8c1f00ac0ea431d863a00c40ed436f8622087c1b743af86220eba306c21f067d182e195833e875f08540eb4011802202940f1c03303c60ebc0294609854a0a62303c0410be11816189813c8c070ab4172460184ee06fa2ffc0ff00bd17f6112833e8bf7009411080628bf30c7409e41c183820a241cec39d07650cc6021821d00c5060e0c18330838300ec0e045f785b216b22fac30b037d17ce01285e78622075a0c0c2af05c905160c08144864f010c19345d9861e0cfa197c32f03dd174e15682b30491174616685ac8b9b0e6417445c782460b241d545c383020cc619885c2877b0b5c2d64327865607ba0a0c12f0b8d04d6193833e825304a409a412b825605021ddc3bb0779078e01b81e28b8b07142f34145825e05122ddc03d0bb1110e0e185d2876b070c2e6438d8386174208dc10902350d861c6836087230e2c1c8439387160e4a1cac38b0729045e08481168233042408c411f8212047a09fc12d027d04f6096813c83ab070c0ea41ef838a07ba09dc12d0275049e08581268243042c09041d78386075a0e9c1c303a5073602481cc86670b541da424f8666093a1e1c0490be105fe023817e81cb0e2c0724337809a0cda1dcc1c3088505ee075800e82eb05d40d5817a87570aa412643a9854a0aa412441e587560ea20e6c12f0b8907060e081e4837f06fc0e641498092052204bc097001d079614481e4876b0d541cb424f838a012c14981ee8497092c157824e8747014c1d183ab076a07860e081e0850704bc2dd428185020a9c14141d9838607621d6c2b3055e0a52177c3ad078600f4177436f838600ac0eb417f82fe0ee20f1c31f03c50db610a833e85df0ec42ec429d86de0bbc1b64015802a0a722f8c32d028d17be0e08321050e07922f6c181077117ae2de83b0853b06fc185827503990a6e14d82ad053917a613582988bcf0ccc02181ee874b000c00080f883530eec1d241a784ca048a0d1c1a70352068a2f2c2cf03ce0a522f1c2bb0bc30b1c17245bb809a16ea2efc0d1057e09fa1a4c12d005204ea1a3c2bb05c90bce1a482f3068d01ce0398168812b025400742eb80d602820a4c12f066a0522123c2a50552091a174c2eb054a0ba22eec2bd02450476084811c8bb701ac04045d9864a078e0e081e28783070401e81e4828b0cc40208144875f0ebc1e0839e861304a400b83090269077e0e081de8baf0f041d745d58a1e14a40a7851a82470b2417240e585b20e5206fc10b024501a606f800301c9019e034800100cd174e01781d48ba30c440e945cf86260cfa0a3c12f028d0ee6097832d02890e761ce83b905410e5e1c58396828704bc0a141db8386076a2e6c31503a5110e18e803103ad0e9e1e183a6821f09dc22140bf817e06d2036c10f00d9172e1dd83b88b93003407e45c7871605241988335072d171619a81468b8704bc0a445a9817a03e208dc2bd0b5103560dd811a8193032406a800e82370afc08d45c18482091429f412585ae042c04f81248b7f0e2c16a835507290cde0978337029116f61e183ac8b770cdc0a343b785420eb41e183b68b7304c409981b48b6f071c0e482b88b6b057c0db81b48b6706e406785a68b63035c08345af817a003a2d6c10b024916ae135827e8b5306ec08e411b8212034408d45a78212046a2d2c231048d) (ReplayFast.packedGroup 6 0xa942b242ef825e04b40d142a586020a92005c3f107320ba4132800a85c309942e342d9857a092a002c2bd0496001216bc2d905ae028c005c261000b0bf417c812f000a002c0968063067e055216cc2d90bba0f6216cc63905ad05560aa82d90a42053428a42d7878e0f7c30c83990c261212159c2d106a909ee05284d684b304bc09682b30a350206022804b0751001e00380010101035e12c83b901ad08861cc82cb06ea088430f82e9054e09ea161c08f02410ad60468120852f0af430f40f584e203d414c428983ce0ab213dc23f05290886168839081570b342e880ab01bd06fe1a8834d036501ae02d8057001d006600c81be804f01ac01380aa814f154427c80a709a902ae05585ae82c702ac0b140658156019204dc0ab013506160558184826f02ac09b40978156025a04ac0ab0129024e055809281ef02ac07b40c98156032203dc0ab00f506ce0558304801f02ac00741af804a07520adc15b02b20a5a0cfc2210ac5056e25a82c30be606cc25a84bd05860dfc303815b035e067c155838b056a09ec246828905ae0b8413a814b09910b860a584c685af052c26242c3896a0b0c16b831709350b5e0ad849702961262161c15b02ae127a0b4c16902050a9617c8342852f056c24f428d87da0cfa145c28d0a810a260ad84c1097e09d42614281846a13c213ec08d077909661b382808387017408340ab838602ac1f783eb046f0b1431f41c383860fca0e4c2870a0d071e1638296838b0a942d341c385a20b5a055c23705fe0bdc0e281c3038e072412c82bd068608a429c854d046a096c27883c501560ea212cc1c70245072612c85dd07b9071e1308259046e12dc1ee82bd038e072413e82c9057109f617f82f7068612e212cc1c5038609f412c84a9051109660e284ab03ee096425a428985120a2c0e2825903f50a2e0e381c905c20b8c15c428984fa07142a381f50ab509f614481c5038614c40fc8534846f08dc0e281c304b209f4298853703fa14d213ec23704fa07dc12c82ff05ee0d0c2ae427d846e071412c8543040e150212cc1f105f60bdc19f423784b20b0c11b833304fa07140e1822900ba0f5a13ec2c3046e0ccc1318258846f0bbc12c831504ce152413e8259062a07140e182670452017411b828b07a90c5613e823705de0d041c7828b06290e3e2a482e30ab50d0611b8341051612c425782c90b6d0d0613e83158c720f2a13ec27d05860e3c177825905fe0bdc13183430a990b5e0e281c906290b0e177825905ba0b1416181c503920d0416b83c9052a0dd431c83d0879318e41e642d784c60b5a1a0c1c503920f8c18a83e4846f0bbc12c82890792098c1c7863f054608da144c3410512070c17082e3094e12942db43c985de0d060e1853285af07140e382d7011e0922177c2ff05ee0d0c1a082ee871f18e41e74333879e00b41f442ef838614e212cc2ef07f20ccc1e4825905de0fe40e281c905ba0b0c16283f7062a0fea1a0c23502290cce31d83e085df09f41fa82ff05ee070c1a18557051614e213ec1c303920aec13e80c302250a2e13b81128513070c29e41fb85de15542a481fb0a810a1e143850305161512143c289050e142213fc27d02e609fa177c2ef0a9607f429f42ef841a07e42a142a186820ccc1a1415b82b612e213cc03f0bfd0796177827882b70e3c318412b83ca04aa0aac2d902b605542864199833205440a584d882d70a24150402982d600a21e0c3250781007600e812887db0df4187c30f0ac9092e130812283df07bc125413f837604fa16ac4e3040613aa15bc00700020212158c2c508f1093615882b704990ab6167829684a30ab412841ef8c8607ba127c24f0805020e0e68294805700ac0ea400d801a000c041420b8416161a127c29f080900ae018802a834b0b54325824f01bd058e0db816280cb008431e8064805706dc015802f034902a629380a9099d0eae1d5857502ba136a1d5c15102a6137a159c14b0a1d0946159825081e3023c078437b857e18aa12ec2bf02390026004825c819b01fc0668116814300b42454009801a002405043738296144a1b1c2450482089a18cc31906d10d8624e817881b30afc0dd807f01b109be1b8826f05290bae16782eb0c850d561ba85e886a70a941d5434f84d20922199c2f106ad0bae12881e704d106260038001010506161a783530609051e0a380490309051e0a3818885b3134c266814f0995036e1b382bf01b50abe179852a81b7036c2d5425d808a03e20f5c39b0a5d06d6134855283630bac00085da828f0d4c0a38184822301c408841ab855e01e4036419b84de0dc41b1819a83170d540c541a38346055c0a8850c834713340a584ca834306840a9815109a50686290815d0999066626e81570ae104de16b80df026e16b20bdc1590a19050602485c2808301040a3402d805a110206bc36701ae068a09bc0eb0129026616c8140805b028c01684930906028c04c8197091e16fc199837d067214a2093c0f303d60a6a077c1cb04750266051802d0132125419c86468133028c016848308e20fb41f7848f013209741ad409f86aa027a04dc0ef02f5025604d8094813b09ac2ef4097813a025a085c33d06ca0e1204cc10b071616d40cc815f05b20394325837b026e024c0da8126812702640494137826e034c0d1418785820ae20a0c141008e)) (q (ReplayFast.packedGroup 6 0x241de82eb01f20d34024803f0066042418e815480130024325804f04820d3404a81d10066089a030c2db06ea095c134843f00c2152414f843080c30ef432580f70b8207ec2a4838d03ea14ca025c1bb0096018413582bf01b2034404e811f00f202a6066828881070c440ed407f812a0e5a030c0eb00960dd4313862f00fe018409380a7010604d2030c141012d012e075804b00c1025e16d809681370b6c127809784d2095c2a4407f81d606ec03f82bf01b20acc02580d1019a01e408f404b85660dd4168826b052a012c15f80db01b206ec04b80cb0135025e0dd85a680ff03ac1ba80610c4e01fc14d813703da04fa03fc0eb06ea018431380f3010601fc09a85e480ff03ac1ba80610c4e03cc041862d05b601fc07f8269032a02a203fc0eb06ea018431380f301060472030c0eb06ea0b4416d814d012e0324134825701c2012c08b807f0c1e018427e854909a2043c299411781d6053404b80c9023903860dd8295022e09c42e980450105032616d80c9009603dc2d440c986ea0b4414a8135000a09a42e9409786ea06ec2f282a704e2025c0708083007e012406482d103ce09bc1ba83ad05b60bac1a68095006604e40aa414d81d60dd4168829b026e0a640f68271027d051614f825305bd0506207829f082104fe0418096813b02741bd4137854e182204ec173013904d61538096826709ac156403386760cf4019412f86fa0a6a084c3ad04560d3a066c0f30199020e03c808281c306ec1538271012e169c03f80e081d703ac21a82db0736049432440eb8c5e11ca066c0ed001d031627a816f0a5d020e03f800e809b18fc15182388027057c0dd80cd002604240268083035616b2009c0eb018a004a04fc025020d014e237812508be014c0c982ae80a7027c029812f08a1014e02980cd83760332049c2bd012504c61cc861706960e5204fc433084a111c21e809f00e610e2097c639084904b61bb83710065048607b8294823b06ec08b4109809a048207dc043065d03de1de82450349039e0ad82b8812706ec08d80790b4e01fc04940dd83ce17941be822c819300142d340ab854e0ab2053c3750bc900f601e81f50bde17ac25940a582ca01b204dc00f01ba038403c825c812f06ec08e402786520fb42fe4005800a009a035c00500d5025600281be812700140554065800a0192041c005013501ee002818480a7001409b4051800a025a027c005012901360028092808f001407b4035800a0322019c0050365003e0078005800a0962005c3750c95001600282ef015e00cc01a800a806700cc1778047001500c62a682810a71002e00282ef015a0644018803300160e6a023c005015a02c418082fd05f20c0c099818d008e0d5c1cd824d02c60b5a023c13305fa0be4181838b02c60f9a01ac131025a06b41b04033800a04bc096803506020be41a18033025a04c40bc81b705de0014097812d008e013c28c404785fa0be419f805d07a500ce002830105fa0be402380b1015e00cc19f8223068a167c27b82350b2500ce019804c809f15840a7852480670c0417c8345006501360968518808f04b40978198806b02bc0cc40338066053c2d14033825e15ea018c12f0262062a00dc25f05b9001600283c70c720f6a002c19703760424152800507360e2c2dc401989f609ec27a40158506020a009c1c501bd004629680110abe04fc17b40118026148c008814b0a2d00462ac801509aa00a42a285f5025a006c0098523002214ec01884ff033a00cc2b5828505360c2c13a83c1007e02f413c83b100f616f400c40318062006c008853b0ad60c2c1db82850069006600c84f2806b005426a80130a4600a42a2801b002214ec01984ff006207942b540338026148c00a84d500521514192801b002214ec0ce856b04ea070407d850880530c4c19586328037004429d855903ea15140f882fa802b0bfc009c60709aa004c0ab8516802714b4009860709aa05fc01484f9014a13ca009c0130c0e1354008853b002a13fc00d832d0a5a05fc27c8033006a0e842e581570a2e173c0f882190ab2151413b816b03c614240a08566806b004429d805304121562009c52d002214ec30384d50aa2055c28b80290025005619680150082135200ac0150aa2004429d81570a2e08d409a4015802a00d410c80a70ab1005600a8035865a17642b14015802a151402685f080630dfc2b740158c0e135401a81f1002214ec2ac81e1076216f400a81570ad6067428b4013846a13ca008c01109aa004c2f9855e802700c428b8011028a1352008c15d0abe004428483c305fd00460ae855f0022145c02880e7020a054429185f1008e013c2964011829a05742af855900260f0c296817f060a0042018c52d006218942b141458a5a053c29181450ace0d640cf8550826b13cc0b88562814f0f0c143401189f20c44053836f043e04d41b684f30ace15140ff8010814f13e40288551014e083c10a803300a60e7c2eb85bb03c6148c2f68566829b0534291430589f200cc028832d009a18342a28287014e07fc1d1404f800201442ac84f9005213cc05283af009e0a6c143832d080e183405942ff82a2148a10ac545042a0bee3058562842f0094021821700c50bde0ae84d4827f056428b86350ac501f603e813e84f3008413c40f585a603d200ec30d003900ae1da802a854b) (ReplayFast.packedGroup 6 0x3c0188035057609b413f4031815a02c4003804b031a018402c805d015e0754058803080df0aa40c0406d826e048a030c2a10b8d012e00380b10b99012602780f1009209940254049824a0122025c061034d001605b80050171006e025807904c6070c03680d303d2006c2504037806e189a012c223004a0762003c00700f5013e003804e80d7001c2134051800e120a026c007091d01260038486805b0af42d98048802f001c31d84690c3a18ec2354011850e0a2c008400d800e0282001c003002e003402882050b190036108820a801300240928013009a033c142800d0205004e003804d0c5200b4003804d0012004c3148412809b0134024c049001204940398454809b013414b84208093013408d806f01aa024c035846504b6012411d406b823601bc06a841f05b201c420e404d800e122a004c0090c520a5c240404985b20122004c00700d6105c01680078012001c026400b869204ec08c400980120134005818d00fd002e03b807d001601740488263016a01bc08a407d80fa013403b86210c7611dc0a2847480fb013403b86210c7618fc158808108d501de31d845a8017002c026807d00fd002e026800b00fe0134310844c80d701fc23f404b80ee01aa005c04b001500160028106809b0134043808500fe18b42354085810e013411b846680eb000415b85c90109013603f800900ea06e40378257009901d603a812508b2049431f82c50c5a115a03ac12500ea1122006c1b9001a062407e4009810e08dc004843280830a0c02083350535021e092807e81070bd41788378801f01640074005800a0412040c0d704d60b3c0f3826300ba08a40e780a904660224124407f8016116a00dc0830459002e31d800b000f08dc003400b882a01fc12f800b00a60b1400d400b86b6002a03fc19305b607aa001c01700fd0006001800101f9005e040801700a10206100820d041e139203fc2d509cd01f60c6815f00f9012e0c6815f009501ee03d807f0912057c0c6804b08f501fe310848280f701ec13e8470801f0154007407b85e60644295407980ba16c2038c25501dd01b606380d3001d01ae0b0817680d309840f382470bc10186161808f01020d4c19783a880bf0e6407240518b12166c10484e8809f1104027843b0c2610ba027c42f00a2013c21b405180e61002027c093080218e4215404b811a051c15a40098012049421a862d001101260e58462807b021c045800e800f001c0294009885a18ec0038009083201cc23e40098c760e4c1678051009e09bc02582db07360dd4053864104e200241de825101f218dc1a68049007901460f3804f85b609a4025800704ae0bcc2c0404b800e063a023c3730a3d01160b0806c807700fc021861a8073079c1d4403786ee0a32019c03302a605ea019c51502961482015c6390899007608680be802f084c10384e0800f00ec015800703360a1401c81f103ce0b3c2a3803707620e9c29781670aca05b40628519002e0c2400e81290ac214f41838033043e01ec2d2403b8c9200ae16d8045000e00ec015804b01ae011a025c0070216066c16d82cf00fe0e6a023c0970c5e050201dc03b00560ff201ec033075500ee015803b0726102201dc03b000e066c16d804f073500ee015803905a60b6c025809a805700f4028803d08c20b6c015826b04be029c134803a807b0494015848505a609ac1ba829503ce011a015c03d005601463168472807b116c015c125090a02641ba864b077a001c0cd8095009e0914120813906ca095c015853f0a26153c16f85330022147c13a803c809f079c1ba83bd0c5a190407a862f0011001e0038273050a013c01c81f103ce156c2a3839d006f07842dd81df006e149418f84fb030615a201cc2db0071013e003826b05b6013c053839a809f0b6c12b8269073618b401d404b84d60e6c023c3750241001e003841a8073095c0da4019804a00bc08040078032001c0258039051209c4082810300b6038a01cc019059e00e4003804b05b612ec25e80470522061c07681e7059e09bc1188233025a00cc03580cd03a208aa023c007003200e40f380ed059e09bc2f28649008e0944028805b009e0cf41b48382809f0e0418c822a808f01ec19e83868073006416d80390c8201161ba839a80730b6c01c82db0736001c00c81e7059e09bc0798375028606541cb834d012a00cc1c2831b0ba900e6316839a80330b6c13482570aa60b6c003804b07360b6c1348257050a0dd431680110032141414d8039066e147a01cc03906460a7409583be80770654293401985b618bc13482570a92006414f8639089d006616d82c102b60b3c00c83ad049206c427780710895006625682cf051e0ae41218396800f0ffc02582db00c2079c027839b0a8e01a428081f1050a001c28580bb007607841d981a901d1001e02582db058201840f3804f073612ec25e855b059e09bc0038019074a03e41388295057208c401981cd00be068200cc04b05b60b0403081e7009e0e6c2a384bb097a01a428081f1059e0a1409280190ade05241488525057216ec1188233076204b402385bd060e0744300853c80330c840ef83b1076616f41dd807906d5001e0038045007e006203cc2ed06be18042b683190a79018602782db0736156c21f829f0889013e03081e705b60b3c1ba862d0c8217941d6826f0182))) (q (q (ReplayFast.packedGroup 5 0xbc303814b0a3900be02d802e8077009402c800f00c6089400d402580b2003c012805d007617ea012c31d00b2003c10b8511004a0164007821702b2150a00ac055001d003600a800c800f001c006406d80da0032037c5cd0019017e02f800c806300c4006406b8c2a0032016c02d001901a6314800c80cb184400640618c3e003202ec5e300190166163800c80ab0b24006405185760032025c2cd00190116130800c807b0e64006403985d2003201bc2e70019005e15e800c801f0034007805d0006005c2a0808f068e152404680770a69005e006800f00ba09940068003068e023400b853f00f214ca00bc07d00e214c2007c00d00720994037832700ba0cac02c85e700aa00dc2ec800f0112005c0f74039801a0174001808f068e0b940468072805308f41d6401b8036003200ec0030a5d006e01c836300d1005e00b801b0052155c01e8607003900f62b980710a2500760a5857900e215da00dc01b011601c403e8584803716742c780770b2d005e00d8003044a08fc00b401b84c608fc00d8085012a01fc2c2401b8b1e168403d8596802f15f42bf80790b05005617180e6800f0b1c1418015038d000e003804f0036000c02e8044800700f400b800700d6023c2f185e10556007408280510006012c03081a2803b001c0378017015a02bc02c8055014a0b8400780cd02fa0074081400380a2110c001401b809e024400b801b015e041403a803d8c46001a00dc04f007a017400d401d80ca06f400e401b800e006c0d3403d809e001c0358091020a014400080bd007a024a04ac0850b21024e13280b281230494035408f84ca001a024c53d0ab6012426b408d8c1e06bc05c4073811a0b8c039808e810b021403c859880130024029402f810200bc04f408f8a6e023c2aa408b8b2a01e42c5406d8536086c03640818116150c2aa80790a6d01ce0398081010a1522039c53500e614ca047c0710a9502362ad853d010a1582045c08b00fe0214298408b8a8201ec29a40398496098401c40878022014a024c2090091021610380488103080c024407f83fa012203ec1f9009101ee0fb804880f307d4024407783e60122039c20d0091006e058801a805b028c016402586220092038c201009100d6110803480d7064400b819480c30c4c09e401180220722028c107009d000e001822f0091013612a804988da0124211804d09220b2c098404b858e00c400a40358c5a0142006c00d000e01aa018c2a70c05006e05683a901f60d4a00bc04f006200d400d8016808b092c153826701ba0ba201ac035067209541ae4035831a18ec22e4031800e02b405780b100ba016402a806f008a) (ReplayFast.packedGroup 3 0x3e00a800f008605a2007c005001e0df400a8010801f005400780118536021a007c005010200640ea81d7026600f404140078096037a002c039008a0014003805500ca06bc04085c5070d001e01c801d000a0c9c029802700210016003806b03ba02aa001c04f011e000c00a8004801b04140274001807e0004031400780b2007c0068025007200c4003801b043a0df414a4007803e003402c800f00c6008c0188007009a011a00fc02500b200fc0218057055a0a9c01b812f0101003601d80210206007c02d802300b2003c017828f05060a4c0198059065600a42ec833f061e00340d684a302ea065a017c0230a22)) (q (ReplayFast.packedGroup 2 0x18e4229400f801618e4092806108990036005802d009d002e00184290012000c206400980be0ef4120806e800f0e340e98388800b000c0068067001e016c00a8005000e0cc41be806d010d001e00a8007002e002403480130016065c02085d4800f001401e810301860054003801102221132008c1130815) (ReplayFast.packedGroup 1 0x1a014400b800b001200ac001806f007a00d40228007009200040024009824a0024008400d80c2003400780118016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10727 : (runProg 5 (evenMask 217) (s10727,get4 s10727 0) p10727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h38 h56 h62 h64 h80 h84 h91 h96 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u32 (R u20 Z1219 20) 32) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u190 := (R (R u62 (R (R (R (R Z3182 u30 30) u46 46) u54 54) u61 61) 62) u64 64)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u176 := (R Z3759 u208 208)
  have u184 := (R Z3827 u208 208)
  have u31 := (R (R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64) u160 160)
  have u28 := (R (R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64) u160 160)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u32 (R u28 (R u20 Z1418 20) 28) 32)
  have u26 := (R u32 (R u28 (R u20 Z1424 20) 28) 32)
  have u12 := (R u32 (R u28 (R u20 Z1430 20) 28) 32)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u95 := (R u31 Z1553 31)
  have u23 := (R u32 (R u31 (R u29 Z1555 29) 31) 32)
  have u15 := (R u32 (R u31 (R u29 Z1556 29) 31) 32)
  have u63 := (R u32 (R u31 (R u29 Z1557 29) 31) 32)
  have good : Claims4 f s10727 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1829,(R (R (R Z4739 u12 12) u27 27) u91 91),(R u65 Z19 65)⟩,⟨(R Z295 u102 102),(R Z2186 u108 108),(R (R (R Z5520 u23 23) u26 26) u63 63),(R Z295 u102 102)⟩,⟨(R (R Z613 u80 80) u108 108),(R u113 Z2517 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨Z1181,(R u124 (R Z3099 u108 108) 124),(R (R Z7662 u24 24) u54 54),Z1181⟩⟩,⟨⟨(R u65 Z63 65),Z1857,(R (R Z4837 u26 26) u63 63),(R u65 Z63 65)⟩,⟨Z347,(R (R Z2266 u12 12) u60 60),(R (R Z6298 u16 16) u80 80),Z347⟩,⟨(R (R Z771 u80 80) u95 95),(R u49 Z2589 49),(R (R Z7417 u16 16) u80 80),(R (R Z771 u80 80) u95 95)⟩,⟨(R Z1356 u92 92),Z3355,(R (R Z7818 u54 54) u108 108),(R Z1356 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u103 Z2013 103),(R (R (R Z4997 u12 12) u27 27) u91 91),(R u65 Z117 65)⟩,⟨(R u65 Z447 65),(R (R Z2381 u102 102) u126 126),(R Z6376 u108 108),(R u65 Z447 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R u113 Z2708 113),(R (R (R Z7454 u16 16) u80 80) u108 108),(R (R Z962 u23 23) u27 27)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3866,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨Z189,(R u103 Z2061 103),(R (R (R Z5234 u15 15) u23 23) u63 63),Z189⟩,⟨Z509,Z2469,Z6840,Z509⟩,⟨(R u93 Z1076 93),Z2942,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),(R Z4216 u15 15),(R Z1787 u39 39),(R Z1787 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1833,(R (R Z4750 u12 12) u63 63),(R u65 Z25 65)⟩,⟨(R u103 Z330 103),Z2198,(R (R Z5580 u23 23) u63 63),(R u103 Z330 103)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u49 Z2526 49),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1198 u95 95),(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7742,(R Z1198 u95 95)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1866 u108 108),(R (R (R Z4848 u27 27) u63 63) u91 91),(R u65 Z67 65)⟩,⟨Z366,(R u109 Z2315 109),(R (R Z6314 u16 16) u80 80),Z366⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2603 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z3506,(R u93 Z1485 93),(R u93 Z1485 93)⟩⟩,⟨⟨(R u65 Z128 65),(R u103 Z2025 103),(R (R (R Z5061 u15 15) u27 27) u91 91),(R u65 Z128 65)⟩,⟨Z489,(R u109 (R u103 Z2410 103) 109),Z6440,Z489⟩,⟨(R Z988 u91 91),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z988 u91 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4012,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z2082 u102 102) u120 120),(R (R Z5242 u15 15) u26 26),(R Z193 u84 84)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z2486 u80 80) u108 108),Z6857,(R (R Z534 u12 12) u15 15)⟩,⟨(R (R (R (R (R Z1119 u21 21) u24 24) u30 30) u54 54) u150 150),(R Z2997 u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R (R (R Z1119 u21 21) u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u103 Z1798 103),(R Z4452 u26 26),(R u103 Z1798 103),(R u103 Z1798 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1837,(R Z4777 u15 15),(R u1 Z36 1)⟩,⟨(R u103 Z336 103),Z2231,(R (R (R Z5671 u27 27) u63 63) u91 91),(R u103 Z336 103)⟩,⟨(R (R (R (R Z693 u13 13) u16 16) u46 46) u142 142),(R u113 Z2551 113),(R (R Z7402 u16 16) u80 80),(R (R (R (R Z693 u13 13) u16 16) u46 46) u142 142)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z3258,(R Z7754 u54 54),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u109 (R u103 Z1911 103) 109),(R (R Z4930 u12 12) u15 15),(R u65 Z71 65)⟩,⟨Z398,(R u109 Z2320 109),(R (R (R Z6324 u16 16) u80 80) u108 108),Z398⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2614 113),(R (R Z7444 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z3644,(R u93 Z1493 93),(R u93 Z1493 93)⟩⟩,⟨⟨Z141,(R u103 Z2029 103),(R Z5109 u23 23),Z141⟩,⟨Z498,(R u109 Z2420 109),(R (R Z6785 u16 16) u80 80),Z498⟩,⟨(R u28 (R u20 Z997 20) 28),(R u103 Z2830 103),(R (R Z7466 u16 16) u80 80),(R u28 (R u20 Z997 20) 28)⟩,⟨Z1754,(R Z4048 u63 63),Z1754,Z1754⟩⟩,⟨⟨(R u38 Z262 38),(R u109 Z2122 109),(R (R (R Z5253 u15 15) u27 27) u91 91),(R u38 Z262 38)⟩,⟨Z545,(R u113 Z2506 113),(R (R (R Z6941 u16 16) u54 54) u80 80),Z545⟩,⟨Z1140,(R u124 Z3028 124),(R Z7500 u64 64),Z1140⟩,⟨Z1818,(R (R (R Z4510 u27 27) u63 63) u91 91),Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1850,(R (R Z4825 u23 23) u63 63),(R u1 Z42 1)⟩,⟨Z343,(R Z2238 u108 108),Z5980,Z343⟩,⟨(R Z719 u80 80),(R u113 Z2556 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1286 93),(R u124 Z3296 124),(R Z7782 u54 54),(R u93 Z1286 93)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R Z4960 u12 12),(R u1 Z102 1)⟩,⟨(R Z405 u80 80),(R u109 Z2328 109),(R (R (R Z6332 u16 16) u54 54) u80 80),(R Z405 u80 80)⟩,⟨Z927,(R u56 (R u20 Z2647 20) 56),(R (R (R Z7448 u16 16) u54 54) u80 80),Z927⟩,⟨(R u93 Z1532 93),Z3729,(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩,⟨⟨Z178,(R u38 Z2045 38),(R (R Z5221 u15 15) u63 63),Z178⟩,⟨Z503,(R u109 Z2424 109),(R Z6805 u64 64),Z503⟩,⟨(R u28 (R u20 Z1004 20) 28),(R u56 Z2846 56),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u28 (R u20 Z1004 20) 28)⟩,⟨Z1762,(R Z4138 u26 26),Z1762,Z1762⟩⟩,⟨⟨Z281,Z2156,(R (R Z5302 u15 15) u63 63),Z281⟩,⟨(R Z559 u91 91),(R u113 Z2510 113),(R (R Z7080 u16 16) u80 80),(R Z559 u91 91)⟩,⟨Z1146,(R Z3051 u91 91),(R Z7607 u54 54),Z1146⟩,⟨Z1823,Z4572,Z1823,Z1823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1830,(R Z4741 u12 12),(R u65 Z21 65)⟩,⟨(R Z296 u102 102),(R Z2188 u108 108),(R (R (R Z5527 u23 23) u27 27) u91 91),(R Z296 u102 102)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u113 Z2519 113),(R (R Z7298 u16 16) u80 80),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1193,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R (R Z7668 u24 24) u54 54) u108 108),Z1193⟩⟩,⟨⟨(R u65 Z64 65),Z1860,(R (R Z4839 u27 27) u91 91),(R u65 Z64 65)⟩,⟨Z353,(R u45 Z2303 45),(R (R (R Z6302 u16 16) u24 24) u80 80),Z353⟩,⟨(R (R Z773 u80 80) u95 95),(R u49 Z2590 49),(R (R Z7421 u16 16) u80 80),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1357 u92 92),Z3359,(R (R Z7836 u54 54) u64 64),(R Z1357 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R u103 Z2015 103),(R Z5014 u12 12),(R u65 Z118 65)⟩,⟨Z459,Z2382,Z6392,Z459⟩,⟨(R (R Z983 u84 84) u91 91),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7455 u16 16) u80 80),(R (R Z983 u84 84) u91 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3868,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R Z190 u84 84),(R u103 Z2063 103),(R (R Z5237 u15 15) u26 26),(R Z190 u84 84)⟩,⟨Z510,Z2475,(R Z6841 u108 108),Z510⟩,⟨(R u93 Z1077 93),(R u124 Z2976 124),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),(R Z4232 u15 15),(R Z1788 u39 39),(R Z1788 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1834,(R Z4767 u63 63),(R u65 Z26 65)⟩,⟨Z332,Z2199,(R (R (R Z5593 u26 26) u27 27) u91 91),Z332⟩,⟨(R u109 (R u93 Z660 93) 109),(R u49 Z2530 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1200 u95 95),(R u109 (R u93 Z3147 93) 109),(R Z7743 u54 54),(R Z1200 u95 95)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1868 u108 108),(R (R (R Z4909 u12 12) u27 27) u91 91),(R u65 Z68 65)⟩,⟨Z380,(R u109 Z2316 109),(R (R Z6316 u16 16) u80 80),Z380⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2604 113),(R (R (R (R Z7429 u16 16) u24 24) u54 54) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z3613,(R u93 Z1486 93),(R u93 Z1486 93)⟩⟩,⟨⟨(R u65 Z129 65),(R u103 Z2026 103),(R Z5063 u15 15),(R u65 Z129 65)⟩,⟨Z492,(R u109 Z2411 109),(R (R Z6779 u16 16) u80 80),Z492⟩,⟨(R u28 (R u20 Z991 20) 28),Z2787,(R (R Z7462 u16 16) u80 80),(R u28 (R u20 Z991 20) 28)⟩,⟨(R u38 Z1723 38),Z4024,(R u38 Z1723 38),(R u38 Z1723 38)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z2110 109),(R (R (R Z5246 u15 15) u26 26) u63 63),(R u65 Z221 65)⟩,⟨Z539,(R (R Z2487 u80 80) u108 108),(R Z6863 u108 108),Z539⟩,⟨Z1133,(R (R Z3020 u60 60) u63 63),(R (R Z7486 u16 16) u80 80),Z1133⟩,⟨Z1800,(R (R Z4492 u27 27) u91 91),Z1800,Z1800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1838,(R Z4779 u15 15),(R u1 Z38 1)⟩,⟨Z340,Z2235,(R (R (R Z5701 u27 27) u63 63) u91 91),Z340⟩,⟨(R (R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46) u142 142),(R u113 Z2552 113),(R (R Z7403 u16 16) u80 80),(R (R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z3260 u95 95),(R (R Z7762 u54 54) u64 64),(R (R Z1251 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z89 1),(R u109 (R u103 Z1912 103) 109),(R (R Z4931 u12 12) u15 15),(R u1 Z89 1)⟩,⟨(R Z401 u80 80),(R u109 Z2322 109),(R (R Z6326 u16 16) u80 80),(R Z401 u80 80)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2615 113),(R (R Z7445 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1495 93),Z3647,(R u93 Z1495 93),(R u93 Z1495 93)⟩⟩,⟨⟨(R Z163 u12 12),(R u38 Z2041 38),(R (R Z5114 u23 23) u63 63),(R Z163 u12 12)⟩,⟨Z499,(R u109 Z2421 109),(R (R Z6787 u16 16) u80 80),Z499⟩,⟨(R u28 (R u20 Z998 20) 28),(R u103 Z2832 103),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u28 (R u20 Z998 20) 28)⟩,⟨(R Z1759 u102 102),(R (R Z4070 u12 12) u26 26),(R Z1759 u102 102),(R Z1759 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z2136,(R (R (R (R Z5257 u15 15) u27 27) u63 63) u91 91),(R u38 Z263 38)⟩,⟨Z547,(R u113 Z2507 113),(R (R Z6944 u16 16) u80 80),Z547⟩,⟨Z1142,(R u124 Z3030 124),(R Z7526 u54 54),Z1142⟩,⟨Z1819,(R (R (R Z4512 u27 27) u63 63) u91 91),Z1819,Z1819⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1851,(R (R (R Z4826 u26 26) u27 27) u91 91),(R u1 Z44 1)⟩,⟨(R u103 Z344 103),(R Z2239 u108 108),(R Z6012 u54 54),(R u103 Z344 103)⟩,⟨(R Z720 u80 80),(R u113 Z2557 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1287 93),(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7797 u108 108),(R u93 Z1287 93)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R Z4967 u12 12) u23 23) u27 27) u91 91),(R u1 Z103 1)⟩,⟨(R u1 Z408 1),(R u109 Z2356 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u1 Z408 1)⟩,⟨(R Z930 u84 84),(R u124 Z2662 124),(R (R Z7451 u16 16) u80 80),(R Z930 u84 84)⟩,⟨(R u93 Z1534 93),Z3823,(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩,⟨⟨Z182,(R u56 (R u38 Z2046 38) 56),(R (R (R (R Z5223 u15 15) u23 23) u27 27) u91 91),Z182⟩,⟨Z504,Z2435,(R Z6806 u24 24),Z504⟩,⟨(R u20 Z1005 20),(R (R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u20 Z1005 20)⟩,⟨(R Z1763 u102 102),(R (R Z4142 u27 27) u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩⟩,⟨⟨Z285,(R Z2183 u108 108),(R (R Z5306 u15 15) u63 63),Z285⟩,⟨(R Z562 u91 91),(R u113 Z2513 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z562 u91 91)⟩,⟨Z1147,(R u124 Z3079 124),(R (R Z7626 u54 54) u64 64),Z1147⟩,⟨Z1824,(R Z4588 u63 63),Z1824,Z1824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1831,(R Z4744 u12 12),(R u65 Z22 65)⟩,⟨(R Z298 u102 102),Z2189,(R (R (R (R Z5531 u23 23) u27 27) u63 63) u91 91),(R Z298 u102 102)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R u113 Z2521 113),(R (R Z7299 u16 16) u80 80),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R Z1195 u95 95),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7736 u54 54),(R Z1195 u95 95)⟩⟩,⟨⟨(R u65 Z65 65),Z1863,(R (R Z4843 u27 27) u91 91),(R u65 Z65 65)⟩,⟨Z354,(R u109 Z2313 109),(R (R Z6310 u16 16) u80 80),Z354⟩,⟨(R (R Z774 u80 80) u95 95),(R u49 Z2591 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z774 u80 80) u95 95)⟩,⟨Z1358,Z3427,Z1358,Z1358⟩⟩,⟨⟨(R u65 Z125 65),(R u103 Z2022 103),(R (R Z5041 u12 12) u63 63),(R u65 Z125 65)⟩,⟨Z486,(R u45 Z2383 45),Z6412,Z486⟩,⟨(R Z985 u84 84),(R (R Z2783 u102 102) u120 120),(R (R Z7459 u16 16) u80 80),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R Z191 u84 84),(R u103 Z2065 103),(R (R Z5240 u15 15) u26 26),(R Z191 u84 84)⟩,⟨Z511,(R (R Z2483 u80 80) u108 108),Z6842,Z511⟩,⟨(R u93 Z1082 93),(R u124 Z2987 124),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u93 Z1082 93)⟩,⟨Z1789,(R (R Z4252 u15 15) u63 63),Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1835,(R (R (R Z4772 u15 15) u27 27) u91 91),(R u65 Z28 65)⟩,⟨Z334,Z2209,(R (R Z5637 u26 26) u63 63),Z334⟩,⟨(R u109 (R u93 Z663 93) 109),(R u49 Z2532 49),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1230,(R u109 (R u93 Z3150 93) 109),(R Z7748 u108 108),Z1230⟩⟩,⟨⟨(R u65 Z69 65),(R Z1869 u108 108),(R (R (R Z4923 u12 12) u15 15) u23 23),(R u65 Z69 65)⟩,⟨Z385,(R u109 Z2318 109),(R (R Z6318 u16 16) u80 80),Z385⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2605 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),Z3633,(R u93 Z1487 93),(R u93 Z1487 93)⟩⟩,⟨⟨(R u65 Z130 65),(R u103 Z2027 103),(R (R Z5072 u15 15) u63 63),(R u65 Z130 65)⟩,⟨Z496,(R u109 Z2412 109),(R (R Z6780 u16 16) u80 80),Z496⟩,⟨(R u20 Z992 20),(R u103 Z2827 103),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u20 Z992 20)⟩,⟨Z1736,Z4028,Z1736,Z1736⟩⟩,⟨⟨Z244,(R u109 Z2116 109),(R (R (R Z5248 u15 15) u27 27) u91 91),Z244⟩,⟨Z542,(R u49 Z2492 49),(R (R (R Z6934 u16 16) u24 24) u80 80),Z542⟩,⟨Z1134,(R (R (R Z3022 u27 27) u60 60) u63 63),(R (R (R Z7487 u16 16) u64 64) u80 80),Z1134⟩,⟨(R u103 Z1809 103),(R (R Z4494 u27 27) u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1847,(R (R (R Z4814 u23 23) u27 27) u91 91),(R u1 Z39 1)⟩,⟨(R u103 Z341 103),(R Z2236 u108 108),(R Z5782 u63 63),(R u103 Z341 103)⟩,⟨(R (R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46) u142 142),(R u113 Z2554 113),(R (R Z7405 u16 16) u80 80),(R (R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R Z3261 u95 95),(R Z7771 u54 54),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u38 Z1937 38),(R (R (R Z4936 u12 12) u15 15) u63 63),(R u1 Z92 1)⟩,⟨Z402,(R u109 Z2323 109),(R (R Z6328 u16 16) u80 80),Z402⟩,⟨(R Z908 u26 26),(R u113 Z2616 113),(R (R (R Z7446 u16 16) u80 80) u108 108),(R Z908 u26 26)⟩,⟨(R (R u93 Z1499 93) u95 95),Z3651,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩⟩,⟨⟨Z172,(R u56 (R u38 Z2042 38) 56),(R (R Z5209 u15 15) u26 26),Z172⟩,⟨Z500,(R u109 (R u103 Z2422 103) 109),(R (R Z6791 u16 16) u80 80),Z500⟩,⟨(R u20 Z999 20),(R u103 Z2833 103),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u20 Z999 20)⟩,⟨(R Z1760 u102 102),(R Z4096 u12 12),(R Z1760 u102 102),(R Z1760 u102 102)⟩⟩,⟨⟨(R u38 Z267 38),Z2150,(R (R Z5276 u15 15) u63 63),(R u38 Z267 38)⟩,⟨Z551,(R u113 Z2508 113),(R (R (R Z6945 u16 16) u64 64) u80 80),Z551⟩,⟨Z1144,(R u124 Z3031 124),(R Z7572 u24 24),Z1144⟩,⟨Z1820,Z4564,Z1820,Z1820⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1854,(R Z4828 u26 26),(R u1 Z45 1)⟩,⟨(R u103 Z345 103),(R Z2240 u108 108),(R (R Z6294 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R Z721 u80 80),(R u113 Z2558 113),(R (R Z7414 u16 16) u80 80),(R Z721 u80 80)⟩,⟨Z1353,Z3324,(R (R Z7798 u54 54) u108 108),Z1353⟩⟩,⟨⟨(R u1 Z104 1),(R u103 Z2004 103),(R (R Z4973 u12 12) u23 23),(R u1 Z104 1)⟩,⟨(R u65 Z434 65),(R u109 Z2359 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨(R Z932 u84 84),(R u124 Z2668 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z932 u84 84)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3855,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨Z185,(R u56 Z2049 56),(R (R Z5225 u15 15) u23 23),Z185⟩,⟨Z506,(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R Z6817 u64 64),Z506⟩,⟨(R u28 (R u20 Z1009 20) 28),(R (R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u28 (R u20 Z1009 20) 28)⟩,⟨Z1765,Z4152,Z1765,Z1765⟩⟩,⟨⟨Z287,(R Z2184 u108 108),(R (R Z5430 u23 23) u63 63),Z287⟩,⟨(R Z564 u91 91),(R u113 Z2514 113),(R (R Z7194 u16 16) u80 80),(R Z564 u91 91)⟩,⟨Z1178,(R u124 Z3083 124),(R (R Z7647 u24 24) u54 54),Z1178⟩,⟨Z1826,(R (R Z4734 u12 12) u15 15),Z1826,Z1826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1832,(R Z4745 u12 12),(R u65 Z24 65)⟩,⟨Z329,Z2197,(R Z5546 u23 23),Z329⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z2522,(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1196 u95 95),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7741 u108 108),(R Z1196 u95 95)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1865 u108 108),(R (R Z4844 u27 27) u91 91),(R u65 Z66 65)⟩,⟨Z360,(R u109 Z2314 109),(R (R Z6312 u16 16) u80 80),Z360⟩,⟨(R Z776 u95 95),(R u113 Z2602 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z776 u95 95)⟩,⟨(R Z1359 u92 92),Z3489,(R Z1359 u92 92),(R Z1359 u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u103 Z2024 103),(R (R Z5046 u12 12) u63 63),(R u65 Z126 65)⟩,⟨Z488,(R u109 Z2409 109),(R Z6424 u108 108),Z488⟩,⟨(R (R Z986 u84 84) u91 91),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z986 u84 84) u91 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4002 u27 27) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R Z192 u84 84),Z2074,(R (R Z5241 u15 15) u26 26),(R Z192 u84 84)⟩,⟨Z512,(R (R Z2484 u80 80) u108 108),(R Z6856 u108 108),Z512⟩,⟨Z1095,(R u124 Z2988 124),(R (R Z7484 u16 16) u80 80),Z1095⟩,⟨(R u103 Z1796 103),(R (R (R Z4422 u26 26) u27 27) u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1836,(R Z4774 u15 15),(R u65 Z34 65)⟩,⟨(R u103 Z335 103),Z2230,(R (R Z5667 u27 27) u91 91),(R u103 Z335 103)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2549 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1248 u84 84) u96 96),(R u109 (R u93 Z3151 93) 109),(R (R Z7749 u54 54) u108 108),(R (R Z1248 u84 84) u96 96)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1870 u108 108),(R (R (R (R Z4925 u12 12) u15 15) u27 27) u91 91),(R u65 Z70 65)⟩,⟨Z391,(R u109 Z2319 109),(R (R (R Z6322 u16 16) u80 80) u108 108),Z391⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2613 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1488 93),Z3642,(R u93 Z1488 93),(R u93 Z1488 93)⟩⟩,⟨⟨Z139,(R u103 Z2028 103),(R Z5108 u23 23),Z139⟩,⟨Z497,(R u109 (R u103 Z2419 103) 109),(R (R (R Z6781 u16 16) u24 24) u80 80),Z497⟩,⟨(R u20 Z993 20),(R u103 Z2829 103),(R (R Z7465 u16 16) u80 80),(R u20 Z993 20)⟩,⟨Z1753,Z4032,Z1753,Z1753⟩⟩,⟨⟨Z247,(R u109 Z2121 109),(R (R (R Z5252 u15 15) u27 27) u91 91),Z247⟩,⟨Z543,(R u49 Z2496 49),(R (R Z6938 u16 16) u80 80),Z543⟩,⟨Z1137,(R (R (R Z3024 u27 27) u60 60) u63 63),(R (R (R Z7488 u16 16) u64 64) u80 80),Z1137⟩,⟨Z1815,(R (R Z4496 u27 27) u91 91),Z1815,Z1815⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1848,(R Z4821 u23 23),(R u1 Z41 1)⟩,⟨(R u103 Z342 103),(R Z2237 u108 108),Z5976,(R u103 Z342 103)⟩,⟨(R Z718 u80 80),(R u113 Z2555 113),(R (R Z7409 u16 16) u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R Z3263 u95 95),(R (R Z7777 u54 54) u108 108),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R Z4954 u12 12) u27 27) u91 91),(R u1 Z101 1)⟩,⟨(R Z404 u80 80),(R u109 Z2325 109),(R (R (R Z6330 u16 16) u54 54) u80 80),(R Z404 u80 80)⟩,⟨Z926,(R u113 Z2617 113),(R (R Z7447 u16 16) u80 80),Z926⟩,⟨(R u93 Z1531 93),Z3726,(R u93 Z1531 93),(R u93 Z1531 93)⟩⟩,⟨⟨Z176,(R u56 (R u38 Z2044 38) 56),(R Z5216 u15 15),Z176⟩,⟨Z501,(R u109 (R u103 Z2423 103) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),Z501⟩,⟨(R u28 (R u20 Z1003 20) 28),(R Z2835 u120 120),(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),(R u28 (R u20 Z1003 20) 28)⟩,⟨(R Z1761 u102 102),(R Z4104 u12 12),(R Z1761 u102 102),(R Z1761 u102 102)⟩⟩,⟨⟨Z276,Z2151,(R (R Z5297 u15 15) u63 63),Z276⟩,⟨Z556,(R u113 Z2509 113),(R (R Z7030 u54 54) u64 64),Z556⟩,⟨Z1145,(R u124 Z3033 124),(R Z7592 u54 54),Z1145⟩,⟨Z1821,Z4568,Z1821,Z1821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1856,(R Z4831 u26 26),(R u65 Z62 65)⟩,⟨(R u103 Z346 103),Z2253,(R (R Z6296 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z722,(R u49 Z2587 49),(R (R Z7415 u16 16) u80 80),Z722⟩,⟨(R Z1355 u92 92),Z3351,(R (R Z7811 u54 54) u64 64),(R Z1355 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R u103 Z2009 103),(R (R Z4981 u12 12) u26 26),(R u65 Z116 65)⟩,⟨(R u65 Z440 65),(R u109 Z2362 109),Z6364,(R u65 Z440 65)⟩,⟨(R Z933 u84 84),(R (R Z2677 u84 84) u120 120),(R (R Z7453 u16 16) u80 80),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3857,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R Z188 u84 84),(R u56 Z2050 56),(R (R Z5229 u15 15) u23 23),(R Z188 u84 84)⟩,⟨Z508,(R (R (R (R Z2461 u16 16) u46 46) u64 64) u176 176),(R Z6823 u24 24),Z508⟩,⟨(R u93 Z1070 93),(R u49 Z2895 49),(R (R Z7477 u16 16) u80 80),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),(R (R Z4202 u15 15) u26 26),(R Z1786 u39 39),(R Z1786 u39 39)⟩⟩,⟨⟨Z290,(R Z2185 u108 108),(R (R Z5516 u23 23) u26 26),Z290⟩,⟨Z593,(R u113 Z2516 113),(R (R Z7200 u16 16) u80 80),Z593⟩,⟨Z1180,(R u124 Z3089 124),(R (R Z7655 u24 24) u54 54),Z1180⟩,⟨Z1827,(R (R Z4738 u12 12) u26 26),Z1827,Z1827⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10727 ok10727)
