import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s19659 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855220865286147522584) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 135249863294996) (lf 130304812884109) (lf 130304812884109)) (lf 1108007568621060246) (lf 3195157)) (node (node (lf 9597722763) (lf 123157382692916) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 130855037943876) (lf 65424767508519) (lf 65424767508519)) (lf 1585320401457348696) (lf 3309933)) (node (node (lf 99516071190675) (lf 8855220876281263800364) (lf 99516071190675) (lf 99516071190675)) (lf 516151) (lf 15638257865) (lf 15033720928)) (node (node (lf 319523) (lf 91268592222216) (lf 319523) (lf 319523)) (lf 15772246155) (lf 16443662515) (lf 7527046280379342618640))) (node (node (node (lf 4630683653) (lf 7822320290746845429784) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 118759604551736) (lf 855780147877691534) (lf 855780147877691534)) (lf 15101272277) (lf 3211559)) (node (node (lf 7527046280383705464964) (lf 16107044928) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 129757942218856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990887) (lf 3441021)) (node (node (lf 87421443301523) (lf 1008901980485582894) (lf 87421443301523) (lf 87421443301523)) (lf 46734412161093) (lf 110016824881924623630630988) (lf 1080950779504255006)) (node (node (lf 125906229502117) (lf 135249057988616) (lf 125906229502117) (lf 125906229502117)) (lf 1062970472097415308) (lf 1135041812513849524) (lf 79170072215568))) (node (node (node (lf 1543626759) (lf 10603839518) (lf 1543626759) (lf 1543626759)) (node (lf 1369155862459154448) (lf 8707836070477622345764) (lf 1369155862459154448) (lf 1369155862459154448)) (lf 1558297154291384394) (lf 3375425)) (node (node (lf 96217938911367) (lf 16912449614) (lf 96217938911367) (lf 96217938911367)) (lf 12416639129) (lf 15906709733) (lf 10939990040)) (node (node (lf 1253401) (lf 7822320306140008218676) (lf 1253401) (lf 1253401)) (lf 1630279) (lf 8855504637150434525356) (lf 83572547584016)) (node (node (lf 8486322024707295297670) (lf 81373390077966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 102762974726248130400632900) (lf 7852597305) (lf 98966247473176))) (node (node (node (lf 40133852274697) (lf 98967723868206) (lf 40133852274697) (lf 40133852274697)) (node (lf 93089501971846011145191444) (lf 129754720993336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101305037) (lf 3424597)) (node (node (lf 9731932296) (lf 6715425577628246376478) (lf 9731932296) (lf 9731932296)) (lf 4362575925) (lf 6912794663) (lf 12214362166)) (node (node (lf 828746454143238280) (lf 1135017065582280776) (lf 828746454143238280) (lf 828746454143238280)) (lf 57730333745161) (lf 131957436268718) (lf 112159850332176)) (node (node (lf 11745468587) (lf 82473304375316) (lf 11745468587) (lf 11745468587)) (lf 9003002017000365523092) (lf 210014640652350) (lf 9297870665461944008728)))) (node (node (node (node (lf 1204357) (lf 810731501045317656) (lf 1204357) (lf 1204357)) (node (lf 1062952877763674252) (lf 7305658333195195957270) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1777753) (lf 3490073)) (node (node (lf 909820592747806859) (lf 109963377180726) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730989123407855654) (lf 118760544075846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 193520556818520) (lf 3482023)) (node (node (lf 117108257235077) (lf 9297969755648862617644) (lf 117108257235077) (lf 117108257235077)) (lf 12819292335) (lf 1080992019110461640) (lf 16107044931)) (node (node (lf 1368227) (lf 7305793433487435923464) (lf 1368227) (lf 1368227)) (lf 12249052438445024641036) (lf 8389566549) (lf 9297933711458680799248))) (node (node (node (lf 11074084997) (lf 954846689524039704) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664227982) (lf 1622086) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15101272217) (lf 3244337)) (node (node (lf 1171471) (lf 116561655005256) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 130857722298476) (lf 35737953558581) (lf 35737953558581)) (lf 1925315) (lf 3383707)) (node (node (lf 100615985504407) (lf 954858784151945262) (lf 100615985504407) (lf 100615985504407)) (lf 97926681115941660810297348) (lf 139104127639757) (lf 1080958479508570156)) (node (node (lf 10846928735012479320070) (lf 101164465455116) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12322920488879339945998) (lf 974963) (lf 918813494055895056))) (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 118758396592166) (lf 12282405043) (lf 12282405043)) (lf 1827027) (lf 3522881)) (node (node (lf 783713206245908614) (lf 131956428636256) (lf 783713206245908614) (lf 783713206245908614)) (lf 499763) (lf 16443613413) (lf 10940039198)) (node (node (lf 31337759285257) (lf 100060793143350) (lf 31337759285257) (lf 31337759285257)) (lf 15503777927) (lf 1957999) (lf 6715299469142098378768)) (node (node (lf 15637880999) (lf 118756785979406) (lf 15637880999) (lf 15637880999)) (lf 102762974726248130400518164) (lf 1693418338862694456) (lf 112160387203096))) (node (node (node (lf 9731907719) (lf 112161863598126) (lf 9731907719) (lf 9731907719)) (node (lf 101716973740197) (lf 8560262128882793775160) (lf 101716973740197) (lf 101716973740197)) (lf 16980353229) (lf 3391835)) (node (node (lf 10134659219) (lf 8264961087021922041886) (lf 10134659219) (lf 10134659219)) (lf 8389107765) (lf 15638257831) (lf 1597504)) (node (node (lf 972878684850667656) (lf 9298239993616737894484) (lf 972878684850667656) (lf 972878684850667656)) (lf 119310502109321) (lf 62129856946281) (lf 131951059927056)) (node (node (lf 15772016811) (lf 118757188632596) (lf 15772016811) (lf 15772016811)) (lf 14967054487) (lf 2064624) (lf 7527046284777389129752)))) (node (node (node (node (lf 1335431) (lf 819738700300075032) (lf 1335431) (lf 1335431)) (node (lf 3154436111) (lf 134150485868566) (lf 3154436111) (lf 3154436111)) (lf 5973385289) (lf 3473695)) (node (node (lf 112709673787531) (lf 123157516910646) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107957927) (lf 134153707094086) (lf 101717107957927) (lf 101717107957927)) (lf 123709958095064) (lf 3424633)) (node (node (lf 954862087250813074) (lf 9298077842039919706156) (lf 954862087250813074) (lf 954862087250813074)) (lf 565315) (lf 16040943819) (lf 16913031292)) (node (node (lf 10773348927599370608674) (lf 108860778528776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 130305886871693) (lf 139104664576181) (lf 8264925050528321617936))) (node (node (node (lf 13221601413) (lf 9298113859841822457880) (lf 13221601413) (lf 13221601413)) (node (lf 7583686701) (lf 1949806) (lf 7583686701) (lf 7583686701)) (lf 119311307448473) (lf 3391797)) (node (node (lf 43432789794827) (lf 13690847308) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362543159) (lf 9076843038133824847960) (lf 4362543159) (lf 4362543159)) (lf 8929278100447367282850) (lf 3506559)) (node (node (lf 12282175639) (lf 819754092523339828) (lf 12282175639) (lf 12282175639)) (lf 117111478853765) (lf 132507057823917) (lf 1135002771931029550)) (node (node (lf 12282355879) (lf 7969732107153134878732) (lf 12282355879) (lf 12282355879)) (lf 16309199059) (lf 135805928259766) (lf 1008885487811280912))) (node (node (node (lf 10134610055) (lf 11543248940) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 134151559610406) (lf 16308953267) (lf 16308953267)) (lf 1810525) (lf 3293509)) (node (node (lf 1140973581) (lf 6715389548831227346974) (lf 1140973581) (lf 1140973581)) (lf 1564861) (lf 16443547813) (lf 13087637548)) (node (node (lf 10330573028832560988168) (lf 954873077803057216) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 57729259987013) (lf 7449960527) (lf 9297843639466133225488)) (node (node (lf 15637717129) (lf 7969741115451901263886) (lf 15637717129) (lf 15637717129)) (lf 121510599237781) (lf 1711436585662906428) (lf 131951596797976))) (node (node (node (lf 9731907717) (lf 131953073193006) (lf 9731907717) (lf 9731907717)) (node (lf 6936804533563976614036) (lf 9076843020541638803512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510338079) (lf 3375457)) (node (node (lf 14161207443) (lf 1134993975837982750) (lf 14161207443) (lf 14161207443)) (lf 16980091053) (lf 16577781959) (lf 13690830915)) (node (node (lf 1288081174635470862) (lf 82472499068936) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1044945627757707400) (lf 1657386792662171752) (lf 6641539514444890226704)) (node (node (lf 7315234859) (lf 7305739396888977145876) (lf 7315234859) (lf 7315234859)) (lf 16577618119) (lf 16913400032) (lf 9297933715856727310360)))) (node (node (node (node (lf 1089541) (lf 954846689523925016) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 1359910) (lf 96218744414351) (lf 96218744414351)) (lf 53332287234073) (lf 3227941)) (node (node (lf 112711552868493) (lf 13690830912) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968320663) (lf 129756868477016) (lf 135801968320663) (lf 135801968320663)) (lf 1990885) (lf 3219847)) (node (node (lf 17044108140563) (lf 819750793988456494) (lf 17044108140563) (lf 17044108140563)) (lf 1614019) (lf 68727060930637) (lf 900827138461597726)) (node (node (lf 11611185285) (lf 127552476479496) (lf 11611185285) (lf 11611185285)) (lf 1062970472097464516) (lf 139104664330421) (lf 810727102998806544))) (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (node (lf 4362444817) (lf 134154915053656) (lf 4362444817) (lf 4362444817)) (lf 761939) (lf 3424567)) (node (node (lf 87420906365063) (lf 138552156323916) (lf 87420906365063) (lf 87420906365063)) (lf 3825639449) (lf 7315693605) (lf 13087408144)) (node (node (lf 100615985488007) (lf 98961281515572) (lf 100615985488007) (lf 100615985488007)) (lf 7822338331541218279556) (lf 139104127590573) (lf 1135007169977540662)) (node (node (lf 15503646887) (lf 118756651761676) (lf 15503646887) (lf 15503646887)) (lf 1744981) (lf 7986815065) (lf 9298239956233342550032))) (node (node (node (lf 13355901063) (lf 116559775957036) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412517) (lf 9076680890955053170744) (lf 64324987412517) (lf 64324987412517)) (lf 6241820749) (lf 3359055)) (node (node (lf 79724123619464) (lf 783713200876404766) (lf 79724123619464) (lf 79724123619464)) (lf 1564843) (lf 7986864231) (lf 13087653934)) (node (node (lf 119307280507017) (lf 123151745400896) (lf 119307280507017) (lf 119307280507017)) (lf 57729259986953) (lf 132507192058031) (lf 98965710602256)) (node (node (lf 127554490237064) (lf 127552879132686) (lf 127554490237064) (lf 127554490237064)) (lf 134704470204565) (lf 16980484317) (lf 711652308303462424))) (node (node (node (lf 110511187435657) (lf 109963242962996) (lf 110511187435657) (lf 110511187435657)) (node (lf 9002857884217955877012) (lf 8560181070686570725444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843423) (lf 3539297)) (node (node (lf 10182981059645284720658) (lf 1080950779504345118) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4362592303) (lf 7047258185) (lf 1597518)) (node (node (lf 122058542669974) (lf 101164197019656) (lf 122058542669974) (lf 122058542669974)) (lf 1663051) (lf 16175177961) (lf 8855148803294062952464)) (node (node (lf 59926403915789) (lf 108861583835156) (lf 59926403915789) (lf 59926403915789)) (lf 14966907031) (lf 3482023) (lf 7527055291976643887128))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297942723055982067736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 101165136543766) (lf 846771849111306380) (lf 846771849111306380)) (lf 1108004269683425430) (lf 3277077)) (node (node (lf 11476770955) (lf 131953475846196) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508503) (lf 134153572876356) (lf 65424767508503) (lf 65424767508503)) (lf 1585320401457348696) (lf 3162479)) (node (node (lf 117108257235091) (lf 810742495222071340) (lf 117108257235091) (lf 117108257235091)) (lf 4228243487) (lf 16175145189) (lf 15033172035)) (node (node (lf 352291) (lf 7231952413996934955016) (lf 352291) (lf 352291)) (lf 1053954476615417994) (lf 1108019665060905138) (lf 774698305979777040))) (node (node (node (lf 4630814725) (lf 8265042148516679974936) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 127555697705016) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14564368585) (lf 3309863)) (node (node (lf 918828891648401546) (lf 16912449600) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651826838) (lf 130857453863016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892547) (lf 3506557)) (node (node (lf 100615582834835) (lf 1080959575597252654) (lf 100615582834835) (lf 100615582834835)) (lf 46734143692805) (lf 110016382146554406048989228) (lf 783720904101576748)) (node (node (lf 125905692565637) (lf 8560262102494514708488) (lf 125905692565637) (lf 125905692565637)) (lf 61028197523471) (lf 1103514964915290292) (lf 954842291477413904))) (node (node (node (lf 2617368583) (lf 116558836432926) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 101166210285606) (lf 1466419) (lf 1466419)) (lf 1827037) (lf 3408193)) (node (node (lf 711647915559436422) (lf 123159530176596) (lf 711647915559436422) (lf 711647915559436422)) (lf 12416622745) (lf 16443580645) (lf 10201096216)) (node (node (lf 13745439023113) (lf 8265042163909842763828) (lf 13745439023113) (lf 13745439023113)) (lf 12027736546106338197510) (lf 9298240007368015970476) (lf 5829855753602429288464)) (node (node (lf 12416508069) (lf 90169483231246) (lf 12416508069) (lf 12416508069)) (lf 102762974726248130400632852) (lf 7852466233) (lf 100065759117336))) (node (node (node (lf 9739988966106397196292) (lf 100067235512366) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 93091568025198314593337380) (lf 130854232637496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16980386013) (lf 3539285)) (node (node (lf 1204243) (lf 7822230222052832739358) (lf 1204243) (lf 1204243)) (lf 4362575917) (lf 16040927463) (lf 13087719478)) (node (node (lf 972861642219094152) (lf 9298113886230101524552) (lf 972861642219094152) (lf 972861642219094152)) (lf 128106595147973) (lf 131957436235950) (lf 9664315408)) (node (node (lf 11611234443) (lf 82473304375316) (lf 11611234443) (lf 11611234443)) (lf 14564352199) (lf 210014640521278) (lf 6420241640352802766872)))) (node (node (node (node (lf 1335429) (lf 8264952076524132401176) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 91269531746326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332287332425) (lf 3359007)) (node (node (lf 1155085) (lf 112162400469046) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 127556637229126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 193520556802136) (lf 3252619)) (node (node (lf 117110136316053) (lf 7822239236948668891180) (lf 117110136316053) (lf 117110136316053)) (lf 12819292319) (lf 7449976939) (lf 16107724912)) (node (node (lf 1400995) (lf 107761266884616) (lf 1400995) (lf 1400995)) (lf 12249124504285601153036) (lf 8389566517) (lf 783705504295010320))) (node (node (node (lf 13221568645) (lf 1008889885857792024) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 1769560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14564270233) (lf 3195187)) (node (node (lf 25840603766799) (lf 123158724870216) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772813337) (lf 134156257230956) (lf 31339772813337) (lf 31339772813337)) (lf 1925283) (lf 3408255)) (node (node (lf 10671562903) (lf 1080959575597367342) (lf 10671562903) (lf 10671562903)) (lf 97926681115943859833552900) (lf 139104127639725) (lf 878300895061114926)) (node (node (lf 10847144912193109418018) (lf 1146892) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 12322920488879339913230) (lf 974903) (lf 8855355968876922372112))) (node (node (node (lf 9597689991) (lf 95669054717996) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 127554489745446) (lf 12148170899) (lf 12148170899)) (lf 1827019) (lf 3547567)) (node (node (lf 783713206178758790) (lf 138553498501216) (lf 783713206178758790) (lf 783713206178758790)) (lf 516147) (lf 15906676933) (lf 10603749406)) (node (node (lf 48929945329673) (lf 1008906378532094006) (lf 48929945329673) (lf 48929945329673)) (lf 1035937878814244998) (lf 7584211023) (lf 684626312492679184)) (node (node (lf 15637733513) (lf 129751902421006) (lf 15637733513) (lf 15637733513)) (lf 119311307530437) (lf 1693418338057388088) (lf 10201186328))) (node (node (node (lf 10268778631) (lf 11677581358) (lf 10268778631) (lf 10268778631)) (node (lf 103916265447573) (lf 9002983986652628320312) (lf 103916265447573) (lf 103916265447573)) (lf 1826911) (lf 3440987)) (node (node (lf 12013707411) (lf 8855256897381701435422) (lf 12013707411) (lf 12013707411)) (lf 8389107757) (lf 16577847527) (lf 13422362691)) (node (node (lf 972878684850651272) (lf 76974940848136) (lf 972878684850651272) (lf 972878684850651272)) (lf 128107668906121) (lf 7584211053) (lf 138548129792016)) (node (node (lf 1417261) (lf 134150351650836) (lf 1417261) (lf 1417261)) (lf 16577667271) (lf 2064608) (lf 7822194189957278826520)))) (node (node (node (node (lf 1204363) (lf 8264961083723387158552) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 101166076067876) (lf 7449468967) (lf 7449468967)) (lf 48933972287513) (lf 3490079)) (node (node (lf 112711552835723) (lf 131953610063926) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091735) (lf 135253218738246) (lf 105015777091735) (lf 105015777091735)) (lf 106994141370981130044981282) (lf 3449251)) (node (node (lf 954862087049461892) (lf 1008900880974069804) (lf 954862087049461892) (lf 954862087049461892)) (lf 581699) (lf 1071986469458493610) (lf 878297595452440606)) (node (node (lf 10773348923200854310916) (lf 7969885227341442498568) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 130306960629957) (lf 134706483601589) (lf 8855220860888101011472))) (node (node (node (lf 11074183301) (lf 94568603549726) (lf 11074183301) (lf 11074183301)) (node (lf 4362461201) (lf 1998964) (lf 4362461201) (lf 4362461201)) (lf 123709622395033) (lf 3424565)) (node (node (lf 43433863667727) (lf 116561923440716) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655833) (lf 9076897081329353392216) (lf 3825655833) (lf 3825655833)) (lf 1876069) (lf 3539327)) (node (node (lf 100615985488019) (lf 819754093462863924) (lf 100615985488019) (lf 100615985488019)) (lf 125908377247941) (lf 139104396091597) (lf 878301994975412276)) (node (node (lf 11745419399) (lf 101164465455116) (lf 11745419399) (lf 11745419399)) (lf 14295916691) (lf 7986913385) (lf 1080943082922950672))) (node (node (node (lf 11208351879) (lf 109962706092076) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 8781623047872106397734) (lf 16308920467) (lf 16308920467)) (lf 6510321749) (lf 3293511)) (node (node (lf 1140973577) (lf 774706001621647390) (lf 1140973577) (lf 1140973577)) (lf 1548467) (lf 15369543845) (lf 11677319203)) (node (node (lf 10330573028832560971784) (lf 1008916274136809536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 40136939708425) (lf 7449731119) (lf 86871082516496)) (node (node (lf 15637880969) (lf 107761669537806) (lf 15637880969) (lf 15637880969)) (lf 134704738771141) (lf 1711436585126035516) (lf 138548666662936))) (node (node (node (lf 10268778629) (lf 138550143057966) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759972) (lf 9076897063737167347768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778319) (lf 3408225)) (node (node (lf 945853788350218387) (lf 8265042151815214858270) (lf 945853788350218387) (lf 945853788350218387)) (lf 138551150149804) (lf 16577781927) (lf 13691805772)) (node (node (lf 105014031999119) (lf 6124994647185017716744) (lf 105014031999119) (lf 105014031999119)) (lf 8560262138234951729288) (lf 132507192107241) (lf 6715326490739862650896)) (node (node (lf 3020201997) (lf 8781478922788425629716) (lf 3020201997) (lf 3020201997)) (lf 14161600663) (lf 3293443) (lf 6715398552731947221016)))) (node (node (node (node (lf 2483101701) (lf 1008889885857677336) (lf 2483101701) (lf 2483101701)) (node (lf 105015105872015) (lf 130853024677926) (lf 105015105872015) (lf 105015105872015)) (lf 6510288921) (lf 3260709)) (node (node (lf 112711552835717) (lf 639040) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 130856380121176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876163) (lf 3375485)) (node (node (lf 17044108140551) (lf 819750794927980590) (lf 17044108140551) (lf 17044108140551)) (lf 1630403) (lf 68727060930605) (lf 86866653634590)) (node (node (lf 15369347237) (lf 129751499767816) (lf 15369347237) (lf 15369347237)) (lf 990904631520952460) (lf 134705544077493) (lf 7822230214356251344912))) (node (node (node (lf 1543577607) (lf 10603724830) (lf 1543577607) (lf 1543577607)) (node (lf 7583834157) (lf 134155988795496) (lf 7583834157) (lf 7583834157)) (lf 761931) (lf 3359035)) (node (node (lf 96216999387271) (lf 14227767374) (lf 96216999387271) (lf 96216999387271)) (lf 4362543129) (lf 7852564549) (lf 774708755769425936)) (node (node (lf 10671546503) (lf 954862082686713908) (lf 10671546503) (lf 10671546503)) (lf 8412634141899923931268) (lf 139104127393965) (lf 131952334995520)) (node (node (lf 100617059360903) (lf 127552744914956) (lf 100617059360903) (lf 100617059360903)) (lf 64327135158341) (lf 7986815033) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 123156845821996) (lf 13356032135) (lf 13356032135)) (node (lf 31339638464533) (lf 108863999754296) (lf 31339638464533) (lf 31339638464533)) (lf 8389369941) (lf 3408207)) (node (node (lf 79724123619464) (lf 8264925058224903012382) (lf 79724123619464) (lf 79724123619464)) (lf 1466539) (lf 7449927751) (lf 12080930868)) (node (node (lf 101715094446217) (lf 1008922871206674496) (lf 101715094446217) (lf 101715094446217)) (lf 57730333745221) (lf 131957436268774) (lf 100065222246416)) (node (node (lf 127555698213000) (lf 129751902421006) (lf 127555698213000) (lf 127555698213000)) (lf 9003002018649834406084) (lf 16980484285) (lf 7526983234382605828120))) (node (node (node (lf 13490069641) (lf 112162266251316) (lf 13490069641) (lf 13490069641)) (node (lf 9002857885867424645268) (lf 118760409858116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101321375) (lf 3260771)) (node (node (lf 83418980840614172431630340) (lf 9298113863140357341214) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 4362592287) (lf 7584161865) (lf 14228414548)) (node (node (lf 122058542669966) (lf 1114120) (lf 122058542669966) (lf 122058542669966)) (lf 5302231115) (lf 132507124990184) (lf 6420241635954756255760)) (node (node (lf 95119232770189) (lf 118757188632596) (lf 95119232770189) (lf 95119232770189)) (lf 16577519767) (lf 3547567) (lf 783709903281045528))))) (node (node (node (node (node (lf 1106053) (lf 6715425574329711493144) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 1228822) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1108007568620961942) (lf 3211543)) (node (node (lf 13624254603) (lf 138550545711156) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 135253084520516) (lf 65424633159703) (lf 65424633159703)) (lf 1585320401457348696) (lf 3285391)) (node (node (lf 117110136283283) (lf 810742496161595436) (lf 117110136283283) (lf 117110136283283)) (lf 516143) (lf 15638241481) (lf 15033983072)) (node (node (lf 417827) (lf 7305739390291907379208) (lf 417827) (lf 417827)) (lf 1679437) (lf 2007157) (lf 7822194185559232315408))) (node (node (node (lf 9463472261) (lf 918817892102406168) (lf 9463472261) (lf 9463472261)) (node (lf 1071952929991475342) (lf 129754720993336) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564368537) (lf 3178801)) (node (node (lf 918828891447050372) (lf 112163608428616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653868811560468630) (lf 134155988795496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892515) (lf 3539325)) (node (node (lf 10268893331) (lf 9298059828740921819182) (lf 10268893331) (lf 10268893331)) (lf 55531042086981) (lf 132507057873101) (lf 94568939257900)) (node (node (lf 8412526040113556504708) (lf 78074720927756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12322920488879339946054) (lf 1135041811574325428) (lf 1080943082922835984))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 107763280150566) (lf 3691421747) (lf 3691421747)) (lf 1810643) (lf 3440961)) (node (node (lf 783705509597364358) (lf 131955623329876) (lf 783705509597364358) (lf 783705509597364358)) (lf 101717040857240) (lf 15638241477) (lf 13087473688)) (node (node (lf 48929945346069) (lf 9298059832039456702516) (lf 48929945346069) (lf 48929945346069)) (lf 15503794375) (lf 9298226494919463764140) (lf 6420151563962208682000)) (node (node (lf 11208532105) (lf 91268994875406) (lf 11208532105) (lf 11208532105)) (lf 102762974708232082422267924) (lf 7047159865) (lf 10201071640))) (node (node (node (lf 9740205138888510980100) (lf 11677466670) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593337364) (lf 134152767569976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832804045) (lf 3211609)) (node (node (lf 1543675923) (lf 8264952079822667284510) (lf 1543675923) (lf 1543675923)) (lf 8389140541) (lf 16577798375) (lf 1335360)) (node (node (lf 972878684850667668) (lf 954875276826361932) (lf 972878684850667668) (lf 972878684850667668)) (lf 128106595147913) (lf 131407344877742) (lf 116557896908816)) (node (node (lf 15772000427) (lf 101165002326036) (lf 15772000427) (lf 15772000427)) (lf 14564352151) (lf 210014103650366) (lf 6715389545532692463640)))) (node (node (node (node (lf 1138823) (lf 819738699360550936) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 107762206408726) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510288981) (lf 3408159)) (node (node (lf 42334217707533) (lf 12214452278) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104703966975552176150) (lf 129755660517446) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101321433) (lf 3375481)) (node (node (lf 810731505810817156) (lf 954857684640202796) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819226783) (lf 16040960235) (lf 16912769148)) (node (node (lf 1466531) (lf 7969876220142187741192) (lf 1466531) (lf 1466531)) (lf 130305886871749) (lf 7852433461) (lf 7527055287578597376016))) (node (node (node (lf 10000375941) (lf 1080947480969461784) (lf 10000375941) (lf 10000375941)) (node (lf 4362461229) (lf 1900648) (lf 4362461229) (lf 4362461229)) (lf 123709622493385) (lf 3277107)) (node (node (lf 43432789811215) (lf 131954818023496) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 135255903092846) (lf 3825655861) (lf 3825655861)) (lf 1990851) (lf 3441023)) (node (node (lf 100615582834823) (lf 1135002771931119662) (lf 100615582834823) (lf 100615582834823)) (lf 117111747322053) (lf 130307900154029) (lf 819750794189783086)) (node (node (lf 10847144907794593103878) (lf 129751768203276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 100949364644899552838074382) (lf 16577880247) (lf 9298077826646756917264))) (node (node (node (lf 10134560903) (lf 98967589650476) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 129753513033766) (lf 16308936883) (lf 16308936883)) (lf 1728715) (lf 3178821)) (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 417835) (lf 15906676901) (lf 11544059948)) (node (node (lf 48932092846101) (lf 1080963973643763766) (lf 48932092846101) (lf 48932092846101)) (lf 1646665) (lf 7584210991) (lf 7379382255796850196496)) (node (node (lf 12416491657) (lf 130851414065166) (lf 12416491657) (lf 12416491657)) (lf 134704470319301) (lf 1693417238545760312) (lf 116558433779736))) (node (node (node (lf 110511187370119) (lf 116559910174766) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702591025301) (lf 9076770962947600744504) (lf 134702591025301) (lf 134702591025301)) (lf 6510338127) (lf 3490139)) (node (node (lf 14161191059) (lf 918821190502973470) (lf 14161191059) (lf 14161191059)) (lf 12685058221) (lf 16040911047) (lf 13423370312)) (node (node (lf 1302559) (lf 81372987424776) (lf 1302559) (lf 1302559)) (lf 1044953874296258756) (lf 7584211049) (lf 6346391609265000529936)) (node (node (lf 3020251173) (lf 6789149498030877360148) (lf 3020251173) (lf 3020251173)) (lf 14564253847) (lf 16913400032) (lf 8264916047727113371672)))) (node (node (node (node (lf 1335435) (lf 918817891968090136) (lf 1335435) (lf 1335435)) (node (lf 7449468943) (lf 1343524) (lf 7449468943) (lf 7449468943)) (lf 5973385241) (lf 3178789)) (node (node (lf 95117487743109) (lf 138550679928886) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107859607) (lf 8560262136579375169606) (lf 101717107859607) (lf 101717107859607)) (lf 1892581) (lf 3539321)) (node (node (lf 954862087250813060) (lf 1135001672419491884) (lf 954862087250813060) (lf 954862087250813060)) (lf 614467) (lf 1941613) (lf 878300893987373086)) (node (node (lf 10773348927598900822020) (lf 8560181037701221892104) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 121509793800333) (lf 139104664461525) (lf 9297942718657935556624))) (node (node (node (lf 13221666949) (lf 95668115193886) (lf 13221666949) (lf 13221666949)) (node (lf 7583834159) (lf 2015350) (lf 7583834159) (lf 7583834159)) (lf 1008925627771322520) (lf 3522869)) (node (node (lf 87420906365067) (lf 123158993305676) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953542169) (lf 9076897090125446414440) (lf 35737953542169) (lf 35737953542169)) (lf 7047258149) (lf 10939924496)) (node (node (lf 10671546515) (lf 8264961099116549947444) (lf 10671546515) (lf 10671546515)) (lf 117111747289221) (lf 139104396091565) (lf 107214463942708)) (node (node (lf 15503581351) (lf 107761535320076) (lf 15503581351) (lf 15503581351)) (lf 1990867) (lf 7986913369) (lf 1134986279256702992))) (node (node (node (lf 13355835527) (lf 112161729380396) (lf 13355835527) (lf 13355835527)) (node (lf 8929043885775664726162) (lf 7305793459875714990136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510321741) (lf 3391821)) (node (node (lf 1140957193) (lf 7822194193255813709854) (lf 1140957193) (lf 1140957193)) (lf 1548459) (lf 1892455) (lf 11678277678)) (node (node (lf 84122774184073) (lf 112155421147200) (lf 84122774184073) (lf 84122774184073)) (lf 57730333745223) (lf 110620845065368920025317422) (lf 94567664025616)) (node (node (lf 101166211170440) (lf 108861181181966) (lf 101166211170440) (lf 101166211170440)) (lf 119311307415701) (lf 14020088509751603462204) (lf 6346391613663047041048))) (node (node (node (lf 110511187370117) (lf 100067638165556) (lf 110511187370117) (lf 110511187370117)) (node (lf 9002857885867424759956) (lf 108864805060676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6375989279) (lf 3490145)) (node (node (lf 1220629) (lf 9298077834343338311710) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 15503777959) (lf 1335374)) (node (node (lf 104464276177038) (lf 7305586267904576503816) (lf 104464276177038) (lf 104464276177038)) (lf 1044953874296258696) (lf 16175194349) (lf 711647910256951312)) (node (node (lf 7315234853) (lf 9076626827968315326484) (lf 7315234853) (lf 7315234853)) (lf 16577618071) (lf 3416479) (lf 783709902341521432)))) (node (node (node (node (lf 2483134469) (lf 1080947480969347096) (lf 2483134469) (lf 2483134469)) (node (lf 131404458746023) (lf 107764488110136) (lf 131404458746023) (lf 131404458746023)) (lf 5973286937) (lf 3309861)) (node (node (lf 774698310208405636) (lf 14227767360) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651925158) (lf 134154915053656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876131) (lf 3391869)) (node (node (lf 30238650343447) (lf 8264961095818015064110) (lf 30238650343447) (lf 30238650343447)) (lf 1663171) (lf 62129722466349) (lf 107212987547678)) (node (node (lf 12148056197) (lf 130851011411976) (lf 12148056197) (lf 12148056197)) (lf 1062962225558880396) (lf 1135041812513980628) (lf 9297969740255699828752))) (node (node (node (lf 2617319431) (lf 109961766567966) (lf 2617319431) (lf 2617319431)) (node (lf 7583670289) (lf 130857722298476) (lf 7583670289) (lf 7583670289)) (lf 778323) (lf 3391803)) (node (node (lf 96217938927759) (lf 15033172046) (lf 96217938927759) (lf 96217938927759)) (lf 12416639157) (lf 7852564517) (lf 89619861864464)) (node (node (lf 12282224791) (lf 1008905279020466228) (lf 12282224791) (lf 12282224791)) (lf 8412670170696942895236) (lf 9298240007368016167116) (lf 116553870327875)) (node (node (lf 127005875364007) (lf 129751768203276) (lf 127005875364007) (lf 127005875364007)) (lf 64327403610181) (lf 7986683961) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 131952938975276) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 118759604551736) (lf 64325255864357) (lf 64325255864357)) (lf 8389369933) (lf 3457359)) (node (node (lf 9731948684) (lf 8855220868584682405918) (lf 9731948684) (lf 9731948684)) (lf 104466222563498) (lf 7449927719) (lf 12080144436)) (node (node (lf 119307280490633) (lf 1135023662652096576) (lf 119307280490633) (lf 119307280490633)) (lf 48933166948361) (lf 1080995317913796782) (lf 9664200720)) (node (node (lf 127555698196616) (lf 134149948997646) (lf 127555698196616) (lf 127555698196616)) (lf 8117540287063797563540) (lf 1139544861982818492) (lf 711652309242986520))) (node (node (node (lf 13490135177) (lf 12080234548) (lf 13490135177) (lf 13490135177)) (node (lf 1499191) (lf 127556503011396) (lf 1499191) (lf 1499191)) (lf 1826975) (lf 3309923)) (node (node (lf 10182981059645083369476) (lf 783720897457799212) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 532543) (lf 132506789404873) (lf 14227767363)) (node (node (lf 999903581552427150) (lf 118756383326216) (lf 999903581552427150) (lf 999903581552427150)) (lf 15772262603) (lf 16577896691) (lf 6641602564839673528336)) (node (node (lf 130303739125901) (lf 127553281785876) (lf 130303739125901) (lf 130303739125901)) (lf 1108007568621060294) (lf 3211529) (lf 7822203197156533583896))))) (node (node (node (node (node (lf 1138821) (lf 810731500105793560) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 118757322850326) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1108007568218308758) (lf 3375385)) (node (node (lf 13624270987) (lf 12214337590) (lf 13624270987) (lf 13624270987)) (node (lf 93694038668630720082395158) (lf 8560262135479863541828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 193520556818524) (lf 3375473)) (node (node (lf 99516071190661) (lf 7822230229749414133804) (lf 99516071190661) (lf 99516071190661)) (lf 516127) (lf 16175145161) (lf 16107462768)) (node (node (lf 1351843) (lf 101164197019656) (lf 1351843) (lf 1351843)) (lf 59928551661581) (lf 8389566565) (lf 8855211853688846254096))) (node (node (node (lf 10000343173) (lf 9298077831044803428376) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 1605700) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15101272265) (lf 3211569)) (node (node (lf 918828891648401540) (lf 13422411848) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515577) (lf 135255500439656) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 3359103)) (node (node (lf 87421443301511) (lf 9298077843139431333934) (lf 87421443301511) (lf 87421443301511)) (lf 46734412128261) (lf 132507057873069) (lf 94568939372588)) (node (node (lf 1368103) (lf 90169349013516) (lf 1368103) (lf 1368103)) (lf 12322848423038629232654) (lf 2023543) (lf 8265042144118633463824))) (node (node (node (lf 4764917767) (lf 131951999451166) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 108862791794726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810635) (lf 3506497)) (node (node (lf 783713206245908618) (lf 138552693194836) (lf 783713206245908618) (lf 783713206245908618)) (lf 516157) (lf 15638241445) (lf 83568118751256)) (node (node (lf 48929945346057) (lf 9298113875234985246772) (lf 48929945346057) (lf 48929945346057)) (lf 13490512007) (lf 9298240007367613317292) (lf 6641512492847125954576)) (node (node (lf 12416508041) (lf 1163278) (lf 12416508041) (lf 12416508041)) (lf 102762974726246480931749908) (lf 1693418338862825528) (lf 109961363914776))) (node (node (node (lf 84122371432583) (lf 109962840309806) (lf 84122371432583) (lf 84122371432583)) (node (lf 93091568025198314593222676) (lf 135252279214136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16980353237) (lf 3359067)) (node (node (lf 3422740499) (lf 9297969747952281223198) (lf 3422740499) (lf 3422740499)) (lf 4094074925) (lf 15638257863) (lf 548928)) (node (node (lf 7969822186296669536392) (lf 1135019264605536332) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 128107668906181) (lf 1974385) (lf 123154966773776)) (node (node (lf 11745452171) (lf 1212436) (lf 11745452171) (lf 11745452171)) (lf 14967054535) (lf 16980517089) (lf 774702703086764056)))) (node (node (node (node (lf 1204359) (lf 7527091320773662916632) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 129752439291926) (lf 1433647) (lf 1433647)) (lf 53332287332377) (lf 3440927)) (node (node (lf 95117487743115) (lf 116560447045686) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730989123407757334) (lf 130855172161606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15101305049) (lf 3408249)) (node (node (lf 954846693886673028) (lf 1080958476085624876) (lf 954846693886673028) (lf 954846693886673028)) (lf 1441187619047702584) (lf 15906726091) (lf 16912449603)) (node (node (lf 1351717) (lf 8560172030501967134728) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 139104664576213) (lf 783705505234534416))) (node (node (node (lf 11074117765) (lf 1134990677303214104) (lf 11074117765) (lf 11074117765)) (node (lf 3154485265) (lf 1933420) (lf 3154485265) (lf 3154485265)) (lf 123709622493337) (lf 3375413)) (node (node (lf 43433863553039) (lf 138551887888456) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737953558553) (lf 9003056061838852423768) (lf 35737953558553) (lf 35737953558553)) (lf 1990819) (lf 3473791)) (node (node (lf 10268893319) (lf 8855392014166615818286) (lf 10268893319) (lf 10268893319)) (lf 112713432342661) (lf 132507057823949) (lf 1008913530592428078)) (node (node (lf 10847144912192639614982) (lf 130851279847436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1745107) (lf 16577781943) (lf 954842291477528592))) (node (node (node (lf 13355786375) (lf 100067101294636) (lf 13355786375) (lf 13355786375)) (node (lf 12282388627) (lf 130853024677926) (lf 12282388627) (lf 12282388627)) (lf 122060556353738) (lf 3195205)) (node (node (lf 9346855575561) (lf 6420241643651337650206) (lf 9346855575561) (lf 9346855575561)) (lf 1414164371881738282) (lf 16443547845) (lf 11543273516)) (node (node (lf 48932092846089) (lf 8265042165009354391606) (lf 48932092846089) (lf 48932092846089)) (lf 48933166964805) (lf 62129856700463) (lf 684626313432203280)) (node (node (lf 15637880997) (lf 91268994875406) (lf 15637880997) (lf 15637880997)) (lf 117112149942421) (lf 2072701) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 123156980039726) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702322458773) (lf 9003056044246666379320) (lf 134702322458773) (lf 134702322458773)) (lf 794719) (lf 3318163)) (node (node (lf 12013723795) (lf 86866653610014) (lf 12013723795) (lf 12013723795)) (lf 16980091061) (lf 16040911015) (lf 13691543628)) (node (node (lf 1288081174635470870) (lf 81372987424776) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 972888033719779464) (lf 7584194665) (lf 6420178585559972954128)) (node (node (lf 3020251149) (lf 91269397528596) (lf 3020251149) (lf 3020251149)) (lf 16577667223) (lf 1966304) (lf 8855211858086892765208)))) (node (node (node (node (lf 7158066364012550996100) (lf 83568118726680) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 129753378816036) (lf 61026049777679) (lf 61026049777679)) (lf 6510288969) (lf 3195173)) (node (node (lf 112709673787525) (lf 13422362688) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669463) (lf 127557845188696) (lf 135802102669463) (lf 135802102669463)) (lf 1925349) (lf 3187075)) (node (node (lf 1237015) (lf 7822230230848925761582) (lf 1237015) (lf 1237015)) (lf 680003) (lf 68726792478765) (lf 878301993499017246)) (node (node (lf 12148121765) (lf 118756383326216) (lf 12148121765) (lf 12148121765)) (lf 130305886822541) (lf 139104664461493) (lf 810727102059282448))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (node (lf 7583686673) (lf 127557845188696) (lf 7583686673) (lf 7583686673)) (lf 778333) (lf 3359031)) (node (node (lf 96216999387275) (lf 131955086458956) (lf 96216999387275) (lf 96216999387275)) (lf 4362543157) (lf 7315693637) (lf 9664225296)) (node (node (lf 12282159251) (lf 918833285130879028) (lf 12282159251) (lf 12282159251)) (lf 8412670172896167502018) (lf 132507057627309) (lf 954870335466537012)) (node (node (lf 12282290311) (lf 108861046964236) (lf 12282290311) (lf 12282290311)) (lf 1728659) (lf 7986913337) (lf 9298113855443775946768))) (node (node (node (lf 11208417415) (lf 11543363628) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 107764488110136) (lf 1482805) (lf 1482805)) (lf 8389402717) (lf 3490125)) (node (node (lf 79724190736521) (lf 8264916051025648255006) (lf 79724190736521) (lf 79724190736521)) (lf 1564851) (lf 7047274535) (lf 11677491246)) (node (node (lf 101715094462613) (lf 116553870327872) (lf 101715094462613) (lf 101715094462613)) (lf 48933166964745) (lf 132507192090799) (lf 95667175669776)) (node (node (lf 127555698213028) (lf 118756785979406) (lf 127555698213028) (lf 127555698213028)) (lf 121510330671253) (lf 16980549869) (lf 6420178589958019465240))) (node (node (node (lf 10268844169) (lf 12080119860) (lf 10268844169) (lf 10268844169)) (node (lf 9002839869819446395028) (lf 7969885260326791331908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 778271) (lf 3514795)) (node (node (lf 46732801155093) (lf 1008893184392675358) (lf 46732801155093) (lf 46732801155093)) (lf 4362592311) (lf 1908841) (lf 639043)) (node (node (lf 122056462221454) (lf 82472499068936) (lf 122056462221454) (lf 122056462221454)) (lf 1044953874296242312) (lf 16175194345) (lf 8264852992934283558928)) (node (node (lf 7315234829) (lf 107762072190996) (lf 7315234829) (lf 7315234829)) (lf 16577716423) (lf 3449251) (lf 7379481339386699038744)))) (node (node (node (node (lf 2483200005) (lf 1134990677303099416) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 1507384) (lf 131403384938639) (lf 131403384938639)) (lf 12691792317210304249880) (lf 3162407)) (node (node (lf 918813498284261508) (lf 15033172032) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 135254426697816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925351) (lf 3416479)) (node (node (lf 10256632912558071889926) (lf 95662746632238) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1728707) (lf 68726792233005) (lf 954870333990141982)) (node (node (lf 99517413499013) (lf 134149546344456) (lf 99517413499013) (lf 99517413499013)) (lf 1062970472097464460) (lf 1135041812513980596) (lf 900799095143661584))) (node (node (node (lf 4764803079) (lf 112160789856286) (lf 4764803079) (lf 4764803079)) (node (lf 7583834129) (lf 9076626836764408348708) (lf 7583834129) (lf 7583834129)) (lf 778315) (lf 3522875)) (node (node (lf 96217938911371) (lf 16107044942) (lf 96217938911371) (lf 96217938911371)) (lf 101717107974297) (lf 6778560549) (lf 1080953530431176720)) (node (node (lf 6715326495144419672198) (lf 1135006070465888308) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8412670172895966150788) (lf 9298240007368016167084) (lf 138546787237955)) (node (node (lf 127005875298439) (lf 8707836057283482812428) (lf 127005875298439) (lf 127005875298439)) (lf 64327135043605) (lf 7852597337) (lf 95667712540696))) (node (node (node (lf 40133852209159) (lf 138550008840236) (lf 40133852209159) (lf 40133852209159)) (node (lf 64324987297813) (lf 127555697705016) (lf 64324987297813) (lf 64324987297813)) (lf 15101305045) (lf 3391829)) (node (node (lf 9731948680) (lf 9297942726354516951070) (lf 9731948680) (lf 9731948680)) (lf 1548349) (lf 7986798631) (lf 12215148598)) (node (node (lf 119309428007061) (lf 918844280381472840) (lf 119309428007061) (lf 119309428007061)) (lf 57729259970569) (lf 1080995317913796782) (lf 109960827043856)) (node (node (lf 1400875) (lf 8781623034677966864398) (lf 1400875) (lf 1400875)) (lf 9003002018649834406036) (lf 210014640652382) (lf 7822131139562495524888))) (node (node (node (lf 7379382255801213173892) (lf 116560312827956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339772796951) (lf 129755526299716) (lf 31339772796951) (lf 31339772796951)) (lf 1843297) (lf 3244397)) (node (node (lf 10182981059645284720644) (lf 783720898397323308) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 4228309023) (lf 16175145191) (lf 14228676692)) (node (node (lf 303139) (lf 7305658325498614562824) (lf 303139) (lf 303139)) (lf 13758980235) (lf 16443662547) (lf 774698305040252944)) (node (node (lf 130303739076749) (lf 129752305074196) (lf 130303739076749) (lf 130303739076749)) (lf 999917878626533526) (lf 3293449) (lf 8264925054926368129048))))))
set_option maxRecDepth 524288 in
private def p19659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfc044422b861208aa33ec0030c4519ee0218b7c8cef132c19d467596162d32337c47b02f519b62b58b76832316cc34b417f82fe06420cac17f03290cae188832a8cd70aa457141a9830206a20d6c181035906ae0c081aa86870c4c1a1462d8cee18b2334c6770ce9195e33b86568c1319dc30440038cde000a329c66f0ca518ce34986328c571a7c31542cf8d3e0b3a32ac69f0ca918f6354863c8c6f1aa431b45f38d0a17ca123c699048d124e33e84928ccf19ec24944418cd6110231ec667088118b633684408c5719a422042cf8c7a0b3a123c62b048d17ce3168246800717cc00149038842240a13dc31b04f52d860c38b60968b11d45a24b4186322d0259bc187166d2cd618c8b3496730c6459c4383863a0e0a0d2c18703490ce618c8338867f0c6419f4255831a095219dc31906750cde18c83369633016c58c4b3186322cc257dc46915f52e0e16d82d905392e061d783fc841b048400b4207840e0b541064b7f89da2c9a51bc2d705a228da5b9c4cb16e52bae1848aea89d70dfc1cf43e989d60fa45834b3f810e031232fc46f167d0f5e34f865e879f0f5c1e742178302085c0d6432986220ca20d7c181035d0a662b385e88383015c0c4829903812db62648b6c96d306045b44b7d89ae2daa1f8c3f707e12dee1a68b2686970c6c027834a96f315dc2844b7783ee12dc1c385228c3f187c12043d187a2123c21a463b8d5218ec1674b6b83022daa5bac02700fd18962be85b086cb0c6c273836506950cf618c833c8c3f189430f4b73863200c45b945238a16148a5b9c39706752dc61ca838f089d0fc61f8844e8f37060401e84df0f352dbe202853c96db15f42eb859c96d708440d640e9805a03a251bc30b146d0fa6253856487cb0fa41f2844e96d3084c0d64405894e1672201c4030892101258fc05b163d2d9e2128b65875e100256dc4cf07a60da22ffc31915b50a8e33785fe85430a8416b82a296c71674126854692130024002813e84f701541a5427784f60b4c13b490388be2d5a2d2c12b08fa10020a7c14f127e0bac481414f85ca0b841718908829305244f2814b144105260a4814f13d1168622f842d0921151e2d284990b41150e2a384970a8525762c5858d12b92d8626981a4879f0f3c2274b5f810202725aec5650af5299623185e8946f09e41624a2386120a6a2aec495092e15722e2c40d0f9916fe2df8a23154916fe2df8a37153916fe2e285bf14c92d6e2be8b0696b302040504af195e2113a0e0c4f303812d5e23c849096ab0c6422f8461067d192e359863f859e192c31f4b5385161ab431cc6930c712ace102820d03c6027a14bc29707fd29a623d84908f6f020404f43b18762160a3cec18b03c6005a3cdc281035d17063cd85c10b7e29b23cdca730b8a2aca34bc5b70b6a29a2345c18909de12c230bc6170f3a16243cd46178b1616343db45fd8c2e1a642fe46298d1618a2312c6970c492d460078013018525361e086a10cc31a4c330436986320da4015833c8d3b0aec159894c8beb1a742fa867309091a4635085c90bef17dc348419382fe064a5a7c04d00fd2d362718508969715fc22740d1935603444e340e981d2043a5a4c37b08aa0e22053c12b08fa05f2051c0a3000e029a56fc30b15bd2d1e17f811d02dd2d1618180b302e116562ca858f09612d0e175851f0ba5102e33a86770c8d0456229840b09010446088800902292d0601a8338967f121c59ec5e516772b043384b39898a0cda553c25105b9299e124829c94bf2a9c52e8a5f0b72299a553cb39152e16f45534b398b8a16ec54f4b3785de0bc40d24b3589960e4c19f4b3383c2080a300c6990c011a0e34b86829663134c01b833a8ca319bc3284b2f8d32185a596c4e7164d2cae04380c2964f0c6c1a54b1f86362c9a305cb1f0c151a262a482268c2317e4308465d8d121972594c3a70cb21a6a593c4f506952c960c481c0964703bc09f4b2181d204fa58fc6a90ce104260818109002d2c760f08226963711941ee4b19831213d40e046598d521962301c6850c0519fe345867e962f15f42ce463588c20e6a2fdc5fb0c69193e34c864e8bf317e432e4b15959a19ca589c6510cde1872353c58b05d21742317c6a70d5218ba588c1e104452c3e2728508961b12542d84a378b822882511ca230b8628da585c495092e156a584c47315a52c1e27585b08d0f1a9c3548686960b2b0434d45df88e6152c2ef422b854a0b6c1154b038316063416e4b0195fa0c3a57fc1e104112bf655e85e48c9b187c34b864c95f70bc429d85dc95f316d457bc5b3146d2b8e17b8ae295eb2b941874af3832e0bb41014af181e205e2318c69f0c612bbe18e831f089d2bb604d819f04152bae1248ae695d30b944574ae783c20bb416e4ae5959a190a571c24505152b86160816895bf04a40bc4add8986142256dc4cf06792b6630a85638d2e187a2a7c0b30a9d15862b0849f0ac5153e2a789cc819302b456340c7818e003406446498bf6192256bc54b08e616ac2ef46898d121aba56ac4770bc92b4e2a585e495a303a400b4acf875e0f7a566c69f0d392b2e3208ac98d52182a563c4750a960c1c2f28ac582e22b0e35886138cee184a560c6a90d4d2afe1768204957b1a9c3548640957711b42434ab988e20bec0b74ab780fa05aa245c37d0731122624584370911) (ReplayFast.packedGroup 6 0xc41bb4cb585f60bdc4744cb185f232c2659cbef051932c617b891c995f093416e4cad815605c2581c2dd16060794258426985da09a2655cacb168d32a60f180c4994f00c419f4ca595b205fa651c0ad08ea05c2134c20504d20b72650c1971879327e0d8807d03b5306e0468c1a993b07945cc4c9b8c920c3a64cc2fb02e1325e0cb8c7b04e1144e0f28512992b0aec1874c89889a0e62610c519184131ae0f3804498af01f41c941a185da068461ec1e1040930b62ab8559096130061728c5697cf11b461e42cd85ce0b325eec46317b92f361828c00975308cc635422980d608a25b5c0bb18592d8623b8bcc94d70bb45f3432980460ca22f9c04316d517060c285f2848f061412345bb88ee32222aac0491751136e1d1856b09b6085428585548b6717042d985bb0b7229aa1c6c4cd07190f6626783d8806f00dc5b04c93860e2b245608477191205bc2d381170801324622a8486991f2cc45b98202991b11dc34d8ac9158205c4645c21515a9322618385e2944706c45114c8788ee2b24560816f0506178a642c46f0909320e0da85591621320616c82d1040931fe2428c7d9676178a022c309008931ee16d82d317c131e61728bbc879f00d41e78bf88727065c0ee438d805e07fc0d2428f871a0e4c227428d851e0b2c14643d9806a0f625b7c4c916dd014602880ca8ca7008c25f81928687194c1a1406581a6019263bc13102c903ee25e825f01f531d656c819298e700b404e4c7188ee05c2637c0050195014e02980ca95972b2c1874c6d88ee2fcc5618b468c4f189c1204c698ad61e96109861f16d1157e05d855e8eff31a4635877f04621e92635c22d046a1e1a634c77b18d21e4a602cabb180a19c2634c23b0f152f0e2608bc30a81319e56c8b6898cb129c2a2450d8a1a1a2a631c19f0405318624f85448c4f2cbc3134c5f88e230da62ec03d16d1316e03d850706e1316617d830e8a5f06c416081da8a4b149429784b098af115c57a85d28c8b0bdc143830f0c721912288c511089d04ee09a813b002d31562998469075e108c1968c3907b6122c2ca4c53875e108c1ee4c5183720762627c455183531362c885970961312e2378c0b16761212624c30b08fa04f40bc4c47894212542d14c45861604a40ba4c4388fa04ac0bb4c4188fa04ac0bc4c3f861604e40ba4c3d815a05c461dc60b091130e627e834506d9112e226844b080130de0b88c358c161212619ca7d13320d4c5454c3183620892617c50f070530b603480de96c72d8c1384c2b83660752114c2c1036e0752112c22905b208925f1c53307312e0e18481b11706088a5dbc5e3176e0adc5f1463388f210a424845d58b16175434d86a10c7618cc1664c2988c22d5a4b1c58b0b1a258a613c4570d4d30961db80f295ab0c1c56a4c23848a0a1a610c45d0ba5192e2d582450c96178a130c1ed04c1307e5608ad3114d1a262e48bb70bc510fe054868887170e2c21f8480983b114c20684808bab147c22e85d4968711745a142cd859a07b41314c1b86f60e2a60cc43d0785305e0dd8a22982b14c429384b0982701bc0704c1185fa178a5f6c58b17d9303e3388c0d9582302e2378bb0981316ac2e44c0788c212425ffc09517fd30165608ad388ea0c1c5694c0388c61242600c54d0bc92ffe047801697fb17a45fdc46316ad2f7604c853b17b92fe6265833c97ef169c08b82a097eb1a6c5608bf388ee2ec25f8c44d073d1a1e04c80e08ae31a1c2b84bed848a0ba45f64bef8c72183a1d9c3b301e51a56324869497db099431986a10ba12fae0cb8be717d3175c1024be7832e09ca5f2c3af07fd2f8e2c685c897c3065c1024bdf86f60ea25eec699073d2f6e03b80e084eb042c13a4bd980d607724a0c5890b1625025ebc2b30b562ec42c4841517712f5629b809904112f4e22d86a697a3152c4534bcf84da151a308c61107512b7e23d8ade975f0c345d74bcd860e2b142f14bcb8cba0e925e4c473178f0dec5df4bc58aa617925e1c49f0a112f0656686a6977f179432e83a8977b116c2c485d097772c142e84bb98b922ede2fb86ac976b195c35843c18cc20f025d9c47317630c042d585e2975f02f43374bad817a089a06cc07701b12826278834a92ff195c35149758bee17324b9c383089d14f610181e50a790f7e1ef83db006a19da023c1170b4e0a7a022c1b1044100fe01f80450092011c4b94045807e25fc0228974807f00ec01e803f1411007625f801c975700e4069806295a301445684ba989c206b210fc053043d2e7e02a8b7e89a7134c5cf45fd8bfa06525d3c02d02252e9601883389747134c01b833e9743129c24b85a2973f00dc19e43e787ce0f8c22740fb81f606521eac3d516811a4e01a869296d313745b44b9b84ba2e6a5cec05916592e6e25e819497330df42894b9784920a7a1d0c4e704f503ee1d080fa969f05645a7401d803a07cc0c94b9584920c2414f4b93888610025c8c2ed15fd2e3e04c839c971b042c5674b8b824a03ca224c44909212e2602484e116d12de62718b78865312fc0c98b1306510d9602783648743180c30d439d873a111c1d04b878a6e15ea10fc21f09de2c925c2c4850c5619ca1ecc3d9067d2df624f853c96ef117c1ee4b4d88c20e62571c2d105491aa612780f28d3f11841cd86998896124234bc47b02ed1a4e1ec85fe8d0b)) (q (ReplayFast.packedGroup 6 0x26aa076c0ed021d3686182865e9b2b061c6ca4cc585da081466282089b3f10c41ba4d9d97460dc26cdc2fd0cbd366660588949b2f115c3b5474d882e106c3a64a9588aa1d82543c35f14f512b629a8d1c880f0c7c25684a30b62101a53bca77150e0d4c54a4d95831608124c9c351132529de1ac835f14ed3446269839c96b334445ac4d938e96103c3d1424b876e092a6c8cd9110a208cc4254d918472363e11788649b1b105c3764d8b882e22926c4c41710cd361e098829a937b07d40f989bc8a8b2cc419b8b41099e09da202c4c9080a151221ec469073210f41cf4d85898a0cf26c1c45508a622ca6c0cc4b0eb535fe1778c4d0bb931fe2378c7e873311a41cc4c65893231926becc3518b12ade161810b156d35ce0c38d729717025c00b424b84962e2a630c49518c135ee069897a9af3115c22a88b896070bb45814d7788ae114c4634cd999b229826bac2d701e535ce0c481d49ae32a2454b8359132d35be2658336994f132c6534b6385da2d8a61ac2e305ca217a067c9c71356033c4bd477588e230d40b7476d8eda1dd206ac9ab01aa25ea6b6c2db05aa09e26b5c12b08560ffa47ac45708aa23d26b4c04f01bd33261618cc8943708541088a1a91a719a4243477591a62364117877494a708541088a529acf128424a859c84e7061c0c684af093a09ca57acc7905ca2bd26b2cacd16851db66b288cf04661db26b2c22d04721dba6b1c47105f63586243860b02e1357e17b82889ab7106c6ad4d5d8606317a4a8c417081a25426adc40d103130de23882fb186d356627b857a9aaf0ac43a4443f95822b240f08309087d355600780050225354e03b80de9aa30ebc6494d3b83da0b3a49ecd3b1a9a24f2686c0071a19030e00380050185353e161819d00e6075266fc473015e337a695cd2b0d5534ce0918d32978f11cc2a58bc6995b0c146564d2f88fa2d92679c3091a5d33c617285d2897b12f40c942ab99e2183c31c85ab048a0aac6794cdf8aa62f7a14ec30903620c1c23b8a2319be0a726a6cd3b0576202a55bc431156d352e17882dc99fb140c67e4bf3957a2fca49acd4b126a24f26a5c2b7055a252a573c1b106122b9a6a4c24504c52c060d883091621191617e8b0085530914154864484a7094c16e40098026002404f4d478026027a6a2cac9158210fa6a1c2e11a7935060cc809b040d34fe012809e9a7b0bf469a46098c121ac233ec3130cf934ee15b82b9103524d6158893482fb0c2c0be4d39836208aa33ec0490cfa155269bc04505b6288a69ac2b7061d34ce1278a229a63093c16e4d2f95922b0402382db087d34b626382069a5718c41314d2985ee0c3a21fc307087d349e24a859e9a4b339c2f74d2385fa2c224adc95b12b2252c20a8bb3177316ac5dc4d21800a043a050c00d000a0282670c19d19c1347e23b830702dd3476177859908ce1772643c307190d31c61838c708e5f1cbc11c889e9027204c44f4d1b868a0dd268cc2fd08e60c3c55e8bb09a2f152405482249a2b108c1d78b1b865a2c6a29fc4c90a7d2fbe0c5818904450a1e5f78286958b2b541838477158906d60da82249a270ebc211813988ca0cb41ed4133827204cc00b4d11805a00bc13b4d0f800e01fa686c00501891cbe397885a9a17224463688448afb15f4586859c9a130edc227404788ee0c1c5648ac1008d341e1838ca299cf11a429985dc887b00c45af43d788ca0e620bec47d027a05f21e1c43d07ae0f0a66bc3b707fd1cbe3978ce70a6a335c44f4ce785da065c61e8ce7113d341615d8a1e982f28ac51983bd144d13f627e857a977f11cc5df412d825a305a254c4a30952156a681c2ed033e33da66fc5a7022e337a680c55313993376183847719ba2b5267fc35113212b9e1838ae68537092414d472f8e5e227a654cca9040509ce2ce827299fb13fc2584cfb8b562d8267cc02500fd1536181854c99ef00941014ae783c2088458880a90a922b9c6384cf5804e09da2a6c54d195a2b9e5618ad48a630c3457341a18a620682679c11d051533c623b8b468e5f08fc464872f19ce15ce18481e105da065c15e81b1040a2c442b981d68e5f232c67381e105da1cbc3e78be105ca145429b8cbd0ba61a94324889119df0bdc157830e99cf08cc4374ce383ca081266dc2db04f12fae17285d08e5f1cbc66d4bd985c6216a397c2c3047e232467380cd19c614d411982ef15f6065c6778ce9040a09c45f5809b0126062c0f281010e5e313400b84ff17b133be29a8c7a99db11cc2f14ceb821609da674c197040d339e66988ca98ef0afc63b4ce58a6e081a5f5c1e105de2faa671c2ef032e14d45598c7b19c3041c1384bc588e62f1264dc2fb194503fe64d86b281f304bc1a38402800303fc00080f899bf16ec66ecac302dd011e2dd804702dd336e11c885a9977063465d4cd185fa334221fcad5087e31c266cc38714ad335e11f88c899ab14dc3db4cad88ee32b2669c5cf0bd5334634d86a5199f321c64d420d824e0832666c58514d5332e21288c29993065c0eb4cc1860605c260dc24b15cd03060608cc092ff2d0c4bf8c1a998f0ac44484cc5833e1eda62bc50718ad204e15d82b11025327e2838c9e99870cb41ce4c1b88ba147c60d4cc1817e005a65fc6090c8d32f622e88b49977092c00b4c8988ca0cb464483da9973021c040839a996f) (q (ReplayFast.packedGroup 6 0x1fa286c96312822512254c3af08420f6a251c2db05aa09c2203c31901222e2a1f0ca0312f2050c4f243d786321334286431f953226e41c38a7a86370b24187431987ae1c142548d8d0636169c25186e907ae1c1418c83e10dfe0bf43ba8117063e16ac20386d10dc5101e1eb870507c21bfc2038dcb090a19c456086f887c312a418f84251b790c6e37483d70e0a101c6e583e118210c662d383190b561b14399431989460c6418d870b0d8a1cd2385cbc515862d1218dc6c50e550c6618d831f0262100c21284a30dd20f5c38283190d8a1cdc2298d63015234e2362c3d70e0a1b6437444a389521ba417e83d70e0a101c18f87190946109438f84531b2e31fc33885a70d8a2b04098871d178a1c4c36887150db30b841be46d1857e2e52362c4070b561c5a254c31f0856376a203c407063f12a436286e9063e1b4411f870a8da30c6421e871115de19c45608c0b04721b8c11986d116021b62577cbe319091ae65188aef14510c7e18f86b89bb30b846ec4cff95922b0455c8cff1821376615a830e98b70c145d6c55314a51bb61868bac893711f46ef431f863e1bb424d8dd8863f0c7c62d85ee9bcf11bc5e64de5881a312a6f1c46f090d378633485829b9316246d446f98df22f1436c4d5d860e2f9a577c3a3138d17d62fa85d28d8b106c36246f3860a154c0578bbe863f109c18f4319863212a638283d795de0c7a18cc3190a921bcc6cd86e8863b02f40be4319895237242378549063a0c6438884570cbe121c1638673159a17442e9851507ae35726efc0bd1b0d37761538b969b47289c6d18a2e9bb70c6c18c807d06dd376618d83191baf289c514835114591bfe22986fe9bab0d644c54dd388160c3a5f1c45117c61bca6e8c07901bd373e2408bc1978219ca6e6c6710911372e23684710e391bce22a86f2880f0c6c23e812b1892101a6e4c46917c5371e29a8c3c94ab2b9462c498393060d641af8a549ad711f46b54c7b98f629aa6e2c2e519dd33fe08b85a708052f8e18e831917c50c7e18f8cff1b790c7e2f48463063a0c7c23c844e9b8711e41ff42ab85fe0aaa6dec4a30dd936de16c82029b6307d43294a79861a31024dfc1f3137d29de53b835706c20d7453c498f869e0d544c7499586b626526c3c30d02f533fe18d83190a0e0db2251c31b1b6e126e18d8a291b7a0d4c1a684a3093614245bc8579146225ec51781d1039612dc50a8a19004601246338db099b70d7c67f42cf85da065c66d8af2830b0afc6c34183830606141674dc195822f126dfc30d02f1316e18d831918b536f618c8a2695df123c2468aee9b770bf41874cb7877e0caa012c025196d36e624a849f0a8109d62cc82749b6f36dc51544b9897236c26dbca2d06aa28a233ec45f092106060c0867c9b6b015406244e189c217cc6d9cad90ca536c60fa8192936300341c147b983ea26c23d5c4cf0ab1146e28d87b90a3e1eaa28dc51d0a361eb221ec2fd08ae10f26cbc40d08a6321269dc47108ae3582694c0ad1ac52e1e1588d288d032e1c34047a580921e92690c04b00fd31f6011869098e7097454148d391a630425ccc47917c92e1e328832a966f11bc63e4b1388ca0f6a567c00f1a412a5604c82068d232c4c19545838836122208ec11d05fe1dd22acc45f08422b3a21ec2e5190a31fc3398679159a19245f585b7061d09d612482bf04e90ec63488bea87330c3c131c40b091100de3b18daf08a61d946cb8a950a6634743ac80370eaa0b9c131875d06fb12242058d3c84c7114c3b286b50d72365c1318a94806f114c3b286b50d72365c54a803704c7105c62a875e806f365c54a875d05fa114c3b285331a3a1d6415b8afb0b0a10ec01b82630eae2f142a986ad177e17dc05985c90ea616ac12c426385e214cc61e4037952a00dc0c7826309fe2e1a131cd97152a1d7417e84530eca14cc68e8759056e0b8457d8585086e10ec2a48559177e17943ab86ab016618c43a98263048a0966624875a806f114c3b28d97152a14cc68e87590d6a1ae4228843b07320ccc196875f04b2163c2ca83d3082e00dc17881e517321d742a48c2d056e0bf45df8757040a297410881c3149100de54a8d970a66114c3b284510d721ad41cc825907a60cb43af8417153234743aa803703ea285212cc37d08a61d9454a84511b2e1ae435a853307320cb43af8335066634743ac8ce715f60b4c16f82d5166e1d5421e875d142a105c12c85a70b560ec43ad84b102fa2e643a9854915aa0f8659d848884b30bf415b843704b230421bec4530eca2a542288d970d721ad42998399065a1d7c19a83331a3a1d6421b844d06fa16542588ce715f60b4c16f8b370eaa160c3ae8a150b4e0adc17e8c11082e096635586ad0bee172412c8d3a87330e641ce848b089a0dfc2ca83e115f631ca294c529173134d61708d349b5f11fc2f74dad860a31fa64fc2c1193d34ce1608d32997b115c65e4bc5860a2f126d5c01b1429175617585d48c970c043254bb785fa2eda646c30112312cf617c8c8c94a711bc4efcb3d0909274652989d10426277a6d4c2eb0ba135ee2068842849704041254d5d8dfe16243884cc1899e0cfa653c0ab1ab9268e0558cc093270e5c65349859af6271a4c1c98306a226124c6ca77131a264c4d14da785de1772469c8d30d6131f663e84869b4b11bc6084da3870e) (ReplayFast.packedGroup 6 0x1bdc3848ad30a962f2a39bc2e518b11cce15d8af48e4f2b2430986410d6231642de8c1087830f04373462b88c21bd21e0c4770e1e0f0431584510de91c7e03c816282731bc409c86fc8c570c5c18a863d0c561a6c3558beb0b6a16ea38ec0a901bd0f061e0870e81b701e406d43c192061bf423b83c088830c4418b858908b6253463c443985ca2fac2db8c58879303d40b143c188b60c4418b83150b120f0422043c588fa2f92142c3c508720f220eec1dd015e02ac47c41dd925602b446e401b850a006a0cdc19b0a06077238cc59301f51c5e20d88168de70c240d88223031a0b6c153829c84172b24560820a88771b7c21d86f28e2b0ac415982ad100d1c0623185dc826711ec09981788dcb0bf4172843d08ae0c3c2de85c31776369236fc3050aa6197a36dcaef12851b0613b81d102d515c6691854b0ae106ee10880430351000600081ba80cb0004032406d800201b2203c001080d0c6600083188b2b00043994133800204ca106c0010419030600080c08a4b000438f44b180021c7209dc001027504260008108894b000438c4271800214920fcc0010e2d06260008714830f00042ca40fb800212c200bc001002d004600f80fa8017115c20b846d1b9d0006393800100161b942528701030e07e436082bb061e1904560801103f21b0415d830f0c822b0423785e5172a15245f74011830e302c5ca83090dbd002e37282710bce0042000c0010dca062413840018dca1c9c36d8b170016000236dc2a705861cdc38086db05c2167c187473785821b7a394c42f0cf91c9e17e86e48e4b115c55d472395822b2423b816f17ee16ea386c3af08421002383c19b18791bee23485dc8deb109c5ab46ef833e1caa017c02f0f6d1b562eb8b6e8d9b093c6124627897207d431340fb81ca03ea148c295052203ca1ebc1e1008906ee18481e1044206ec17883d71a621c521ebc2f10612078455383d68d9310943c34021804232da35dc357131d1ad623e89628953117c254427585de09d2332c3910e6d14b62968c9c85530b841544565858633822adc4170db1153e6e98484835f06bc338418780220bc40c344ab81323392252c2710dc906360c68c588417322c63841f985c61b320c4c4630c65004600886e500161c9436a82350e0d004625584a50312156c008822501521c1c37a8ac70d91005650d86ba8023004400a80cb095612942ad854e8017002c35a41878a6a3652005c0cd0cca061c0058a1703170bc46e3400b819a002c00a86fb03161bd405786d48317062c0668011002a07e437780c5134907e60c580cd095612940088187002a14cc06289cb138626940fc85650e463404393418b8316061c178853504151aee4e28213139909b613682c48ccb002c00a870d0cca1aea152c30905491c360c581870d760bc410146fb813a19965c0809e8a9f1c1c36a86c90a9e1bd2300c46314d1167e6068640895f0bf457a449d827a34ba20fc2bd0f0109ce23d817884e309c448182fd00021b0415d872884e31c3400086c10d7e1c020c6c64115922b045f1400184e61b7c0c685ab0001063613984a5095e16c2000cc2d04e61b7c158870d05ee05040c68187147e167c12b849d077210940858a6d04e227d417680010d9a1804332841f03ea300220fc3b9094a0044380841f16f61e7224ec70d093a12bc37d859d1359167e24e84af0b3e1b6c5c58a72989b10bc22f8a6897eb2fd463c4c2d8e1a30b43808457189930b66168c4d858609cc36f870d05ca1b6c35386a50c922e1a139c2c10e1a3124364813104e61b6c60a870117160b940c482a10b4e16ec3558acd0ba230b6228863284e706240c68187057e0a6c1688271021609ca60ac45714ab0b9415b8a550d4d26b62c48a7283e707cc4d689a783ee07d44d34bff88ae2faa5f1cc711a2e2b525cac6cd045a1b525c6cacd184d2bf6238841b0e77115c24247298df62bd438647258312062c1868b8c8d7f106c21e46bd85fa2bf469e4695861e1a542e546bb8d7a1ca435d823b0d7d1af635e873b047a1c925c6c0bd04412e2e2c5870c970314ec1788d94963b190423c8d508e5308e411f8728962f01dc6b94ae585fa2f4c5728dd8960725bc4fc835313ed1bbe366808d0ddd299e08b8d1e942f1b3411c86e483e707dc0f98a168f1301cc0cc81d48f0f16645c647818362299a28dc51b0f021e1c28c878895df1cbc3d34989931e2622568c22717de0302565c00d000a027a561cacb02dd14a6186866e83d307a42944175861a02f40ba4a03857631624f2c4c3162d182e683860b1575258e1db813508010f5e0f08b1d04422bfc1eb8202928b054c65f830e835f2b245a2407585fa31fa00dc01b007a31d40d7406d80ea01b400b4065810200b418c4039807201924a0c0e704fe091c302811e919f114c242479d88f22e023bdc03113260cfc26785dc8e6f143c042838286330c64568473586322c0a399c3191afd1cae18c8cba82670c64099420d86320832060c31901811c7e18c8c148e3b0c64616413b863204ea084c31902111c6618c8c548a4b0c6429247178632313238ac31917fd1c4e18c879c8d170c64345459586321652258c3190961005e18c80168beb115c23785f48e2300ac19c470594120ffa37fc3191ae633f237cc5030bd11ba66b286428dc723fc3bd80ad119d1b16013804d02aa)))) (q (q (ReplayFast.packedGroup 6 0x211a370c2e10dae0adc23f884108e2305462c88c10c8e19a44a684868daf0b8415b86d70dc231643ce88428dc311b43208647159219a460e8c9b10851b5e42088bb08e20bec2298389881a153a0c3c47f10fa20dc694845708aa114c442887b0e4a21fa017c25908fe0e2421185a505e2119c5c0812b0bde14d401781870bb90e2636b83891b5e1b842298b5c8dc31b8436c843b083621b401787cc8dc335dc5ae46d7871211fc3708885087621842f7818b033205ea363c3410d8d0e2612c847f10fa0e24460879d11761b5c4a6c45511621c9625285ee8daf253443e438988ae1a9c36b86a484b30e243ae8389006e096423882fb090e19e43248d350eb10ed6624874884b30e2401b87590ea61d7c3b182e1056e105c236854f05ee09621c4c389076a225c44d84171ab9156e43b88a30e4a226a1dac389076a20ea1c4c55b05f60e242448be70cf2271443e438985f6105c453838910f1156e1da855a96bb1b7455d455b906e156c41e4b15909220dc4208725984e2c543924b539a6a21f259dc45711452736229889c926702ac48f43b5876a36bc23f85eb0a6a119c17885dd17021094095802f030d0ed66d785a5170200bc1da8951091219c45608919989214b64e6843b12310ed62d28b811b5e00bc1da840916a500be178830d0a5a062c4d6802f014d0ed66d785a517020bc429a893302fa0eb422283b50bba168c6238ba109862d72499cb3b091219c433c8ac10c921b64499843b10c1169623f85ea875b04ac23e83ad0b492e0662489308f3f105c3cf4b7b98162dbe624888696a71b641198860967708cc6c448d388de234a58bc02b0ced2c4e015803502c5285e50b8093002d2c161618c5695df2c7c5244ad185f634d24aec4711ac124c638a8805858a287a400c233047e200238ac8050e2a24c2402c71505760adc4024931901a0ae4498493b92ba24fc2c4893a954f0bf43388ccf0cf129ce2228b9294db0af45cb4a17942e005a1e7c2fd1bb10e6e1cd83cf073d1cd612485af0e6928fe2f289cd0aa624666058918943730cc66d8dd514e90e061828c8c830f11f41d78d2f078a163c22784f10b62061c0be83811b690cce1998b12942f1c4c34249f580260edc4b949cd981625224e5c1310da12726161819700d630aa499c2fd1a6a302c49949c58c9234d23cec40d0db104be097879c938710344ab49ad8a6a2bfa4d2c12f07fe013c0b1482988361034414498f849e352a4b2c40d12c9258e0cb818a929b1b746f148078706129c24f85b0881f0ad4207854e82f711f4186817b02f204d4060479d824a005a39fc34706dd1cf6181873b81661bf22c0c5ab16a6302a251cb3b0b0509de2518be904ed00ce01981a4854b09240de82a487130e24651452d95f6062c26881e1061a352c6418581096214b407d473988362722398c5390a5603ea1c4cac90625041619083888007000c082472d97822aea390c2eb08de1baa38dc54918611c3e22d8cf08e1b11cc3224493832e2afa082c1050925199e082866680070414001409b861a14dc17681e103422e44657809b0962306c56846e18dc21c92220c44119bd1c261578caa8e0725342e8466f861604cc040866e8dfb154c5e446f7977a2c14605461188de0dec5a280b30aa61842378c2bb0a9d1bae5de8b1518391b9e2a98d9a8dc3102c37246dd8cf21b5e3248d428d9f0c0c0598d3a8c7b1904338869b061e1cec2e18bfe8c03092415e829c8b6b0b945d88abd170d099e0c78266808f0b6402345598152310a208c4cf066d0e960c38d12862f16d42e8431585f62bd2082c4110dce0c5422986fd020a105c37584570e1e115437884a5074a1c2218ac6f708da121c3388317062a18f2220c5f90d5e2f121bec4f70b95041608287030ab2115c38784530dfa115437886e708821bdc30087090a6634741be86dc8ab30414381846f0ab11b2e1728b868d8f11b41d346c3817202d400b465d817230fa2acc317062a2e12220c2e105c61b741e386ce88231c0c082c1050dcd0f2623c870c878f166457d43c188c229a2082c90302090eb61ff84f104f504161d686fd020a104437543ad8dfa0e9438485e708821c3a1d2c2fd074a1bda189c6411a850c4653286f4820b0f04189871b062604143738311062e11ec2ac85a10e7e1cf422d844118f2162420484150d420eb436343138ab20c4c3ce43ad8cc201e409583c9078d0c4e082847b1bbe1b9c189831508e619743988bc50aa61ab435786390bf20eb4054866f0d2e0c2c08b87390b560ac435bc21105191976082847b0b42377c3738c490cba1aac5e28bb30e5919765668c790df9156623186f4820b1b9c1e081050e1e156438d86010bce1c82300c2fd0749156608284270c021c3a198c33118a504162138104874b2c2432e83a4820b1adc08286e707821b2c3618c41061a08cc36b413985622bd2082c6e705fa041437382bb15ea1bf2082c4790dce0bf41728105086e0aec187864115822ec460885a716ca201c3ce41058dce0bf417283c105760c3c32086431582196456685d10b0a1a9c36584a9066215641d783b902721b74082896302fa1b845d986f692c7030437b8cdf0dad25362c285d30a2a3222403c13d0dc11e761e086ca874b11cc18983150a960e92245c48b030d1e1e24580fa8f03152c5df43c18782179c23b8313062a) (ReplayFast.packedGroup 6 0xe192800308aa21a2001c325064e1b7c17d87bf08e2366c46984871ac6136433886730cf22b2432a864902de376408d811910d221841cc85a905c6212c01786e7095a21b443586d3015202c42a880031692022c06e46e793ba21aa36fc32505d220d2193c865064b1b7c1748325064e115441f43278836082c6e64325864a11bc24386711b36154c10582e910810c96174832508aa23b43858954864b1b9c23784870ce22b245a2889a80070c9c19280028dcf0ba423784870ce22b045e288ee8dbf1b7c17486e70e2e115438588248e2f1b7c17486e71ac602cc3e546e78fb6115437387dc8daf078c0f28382890716ac59b4381845a1fba174c6d707021c5c17489270d7e1fe2174c2f905d2120c5368966890711b46bc848285d3209417486e68e2f1b5c1c087170f7e28fc17e8a6d125928fe22a846d090e19e43248873147e0b9417e88d31bb20c3c185813d0b4e3774430471785f22acc38b8aae95671c5c3e54aaf918229b6172839988360aec1cc4a3f90e6371443146d78dae21a43e488b1142f128c5e246d787021b5c22a8a1710d611b424386790c921efc42582e305fa325250bc71713bf08b442b46d788aa0e044ef82fd10d61b5c3e5846f11a6121c2d386790c92376443e84ad1052312c446830b027a29b24efc45507021c5c3df841b0dbb312c36e49dd88aa11b4243867115821c5c69188708e2f115437346d7846a22fa241c6d7090d0e0644c84550dbe1c5c48f841b08da120c3388ac118920e0238bc6df1892106c22a8c5b0e2d1b7e40b87f5102a115436f49c5827605e235bc2b105f216ac37e8bc501521ab40bb8639022e1ada4e1c18915e525e609d817692470624104490f860a154c4ef438188de0e0451f48fd981e1222117c22f124608f447e422f846e08bc487471792921c5c62549738b56234a3d4c7a90a3e1e0a480c23f175208e4480414f986a02bc0a749518eae1c2c3b1493389ce0ff248dc5b3155d2466015833e8f1f30143c748fb9662323c102401b89be006a47cc71304052376264827891b32b6425c45d98bb214ac4b947a18b1a23ea3c5c4c11a591cd606989dc8d9b126458646c98ada28c2141c28312351a4e0cc8cf68c4b16bc15043dd875e0f74312807e8cb319dc34985dc87bb00ac01383dc8c4b01340278be48b5b0b6c0f2829f0b5a03ea0e0c1c107fd09de0cb82768b372c7c50482a08adf15ac54d4137826e1b3229ec909159614f2194c35d065114f66a3813e8a5b00ac660414d973a0ff20a4c14912da25e40a6897c81f303e446e4469892a2df2225c44b154215b4554444b8ad615bc55143458a7a081a174c45708aa209a0d0c45708aa249a07cc43b11f102be17488a281370d841ad898a80db103444e402f80da36bc017847f0127258c2f5406d805e11fc6d781a1013601b401b878b0f461e84182840d175901b66d7847f0bd614d432c809b005e0d142348afb0b22165c36480af0856092c07c844b0c4a13c42cd8d6b00da1134049839e868b36bc23f85eb0a6a196404d802f1b061b242158735091219c4560886511b214b46d681310b4e0d1246cc5491b411cd64e1843b10c91b2604d8951015e12243388ac10136246232cc02f1b5e196404d86c9006e1e2c6c98c5b0f411b5e6e086708d93026c6ad84890ce22b0448c80ae835f06bc55d43c588ce1b22057c0c7138e02bc49988ee815f02b405788d884b30db401583748137096404d802f08fe36bc2f584ad006e2bac1e28d808a271394312425981360962225c30b0e6903e60958a73089614dc07c839f0a26092c17680a7142e0b6457645138126031212cc03704b21d8a201c2ed192d0d16539844b080617ac6d383450a2607e22cdc4f109ca0dd2199c59b0665026e017809b1b5e196623f81a1895a17aa04dc02f05da19640d0809b1b5e14dc65086d708a634a44e2409b834219640178daf0a6e026c36b8453157619c45608233032e33a46a08da518162afc04985a710c60b6409d8a6c8daf10ec43641a18cb200bc6c18abb1a5219cc56681a1108631e442486d712c6271636f88348daf08fc42341a18cb2360c55d8673159a19c4560802f05da36bc36b81e1061a068465784b10446089c66285150a6a149467881bd1b311b5e32c8d83157636bc3398acd0ce22b0401782ed0dae14d4119819718162acc4318d0d02f91e7620688c68e4b0ac444a4659805e19643388ac90e4a22ec420818708a632b44358c4b0f391c96392802f1b5e026c119886a8e4b19643398acd0ce22b2401787251176210463c8cad118221ac4b1894d847e22fa3cecaeb11191c966c181870dc3312c624888c8dbb312443146d7846621b463c88728d8f08cc438459588d2165232ccd971175061e20688ba805f00bc0c3875c874f11b41bd83a6830f061c32c802f0dba11b401b84868cb300bc3b14647856e156e17e854e878b10343b242598dce1d5a0c3c759005f096401783c5030e226c41d855b0c1611fc22a87251131061e323846d08fa09641e28423075e00bc23f855b08ce113c1bc8725113211542438671158219646058187110d191e017889a878b00bc1e2889b113a20ec229860a878b00bc44d846d113a30743388ac116f5061e0be813d01521b1c1e2402f84b200bc0c386d70dc2350c3208647159219a464d8abb162a115411f883f094a)) (q (ReplayFast.packedGroup 6 0x92c1da404785b6011a06cc175017a0484093818901b10f5e0d88d3307ae0b0405d80b70f12005a1dac1e1076904060808107002d0ed64e489c287032ed408243438b0a25d2082c45906f60412130c26107022072130c23504621f9a10ec2fb048a1752105c47d138904ce325824504c101163e7821d041604cc3e287c90686117417e81e1160201142a487da8687179c3e9431b88ee0bec2d582b116c2304405486ad0d66089431c8649034e0c6c14441338f921f141a187cf043a082c2f383b50fa60bf43dd8133012a19bc3e182b115ea240c3e6413381c2037403880b5026611763e586230f850ed62f387d308ba11dc2da8a5505ca1efc3e087c3167a0af41248ccd0ba1082e3e7821d04161f241da87e70a3e179c29246a5818634821dac3b50f79188e23985b4876b179c171851f04721d445a186230d4a1d0c3248b870769188e31186411a862e1c3a386010e91188e5648ac10b762f8c2d581b10e91147e3e487c50f7a0b8c5d785e70fa611745a187bb19a229543e186010f81082e10588150fd208b43fc420b8c46082c22e87b70fea1f8c172851f0ba61a943248b8718921fca3dbc7bd045a2d0c34d8ac1178a205a105c7bf0f7a08b43ec8b4304161a6a311c7cf043a179c40f87f1045a200a2b8cbf31a8503fe07f8c10843b1f3c10e88ef0fa110e611d87bc86871efc3e584410e8108763e8821d0871094e51a8af9147216e451d421d86220d0a0d9c1e103660874129818889ab0bc429c84c30bb90d0e0f587b70f8e1d2c06684fb145a23ec27484e709aa138c50c8a291462209402481ad18d21fd431185710685258e53e8a9706ba266247dc2f10a122b7429c87008f6f0bc40f088fb12c61f1c51384fb145a23745bc8509160213a42738931044a28a457987b706a6340c4bd48dd85e223724b1c46317f6123417881e111f6262404787c7144e258c24f838307ce375c51484e909c60d4c11280d712f5258e178898f12c6375a4c7cb2704f635a24c4c1e105e22bfc10180dd01c214ac05b80bb005227d400b49638a12237629c870690ab0784184898e904f263453b898889db13b458f8224901f0ddc273836e8fdb204415888168e971d2c3fa88010e891d2e11a82370e951f6e3e580a917910d161a282db11b910e621c87d10fa61f6c3e287c905ca308411d869b046a2b0469187ed0f7623bc57387be8fdb1fec5d780bd07ae1fb23f2ccf30fb910e621c87d10fb71f1411f874088731f4421c87cf0f8a2ebc11a87be88731f6c3dd87c30fa61f443e2845d05ca334421c47db904e205440787db0f2f11dc2da477f88ae33c2117c22f0efd0a6e15e829a881711b42058c908dcb08d442e466785721e5a2e0c5c10ccd167e2bd85350bd5000e00189ac862f0b9417e846f087a1b9431e864315822b3418b8da48127167c5c340038fca000c0498761005e08e442a47e581262262001c47f000617ba2f2cac9158205c40b785bb0bca02a408b85a70a9234e2001c0030126258c3f280bd02fa2264445885505760b8c6058abd1b751f964b18003012620fc3f288e10c82226442a82e31405258e00185a50002258c49849ad81261f224b9cb8d0ce51f96049883f18da222a292c8170e9625fc40f4093812626b429289dd0fca28fc2368c910cf2192417182391aae36ea3f2c9dd012626b4017852508aa25cc3f24a3f84721d3a3bec2e305c21df2292c9dd135a00bc049852493bb26b401780a313ba28fc04689aa947f26b4017885093bb26b43ae40939892024a4d6c09308fa377c001452588aa1494171845512a9149620d852492cf062425d495588de0bf4174465780f60382049c0930cae1eea477c7bd04761f1232bc00301260c1c2388455090e197c59b895d0ce215240548ac91a3e045c2d38d390b561f0a049c967012600bc4aa8093005e000c477865692cf115420d8c84924f02dc05d801691ff0b9442440939b5e024c49389548caf106c63688870576259a049c00308fe024c47f892708de324433886791582192432b83cf1075249e47f892708e2287c6488671190e0aec4434927800623fc16282a708fe024c49382a70836259e2388455023a121433c8649110e36ec171884e91ff000c47f85a50002255649382bb1075249e20d846f08aa121433c864910760bf4187890185c620ca47fc41b000611c422a848511df19c4470cac1159206c45f140018612078417884bb0002025404780bb1a62005a32bcc0b11c10e2e22a86690cae0e2a476cbb918151fae20d840d0fd5237e20d87bc8a4b312c427429f88361f2a128c07101c106e614f82a105b6093c12881b9036e149449148259462084c50c47318836105c3fb41a383121cc4104820703ca1c4c0d180fa838307041fe4821906a2b4c435433188ce0cc23f7c46d19211c5e20d8417081a208237ec40d0ff9196601a8658860b0c1437e458186021602117c22f019a2402099c30b026502be17080ae89770bc44d6441f8612107a010c4bb0041175615b85d48de30bec56146e788de33fa36fc2f10a6a1772369c09501c10c9622b83248d7f115c172854e8237046c174432785ca22e2192c2e505d3106c37841a18836294a001c325064e000c17481a08873146467841a183421efc35f8471090e19cc33c88d3159a192421c88728d7f1afc46f455185c2191208dc2e311fd) (q (ReplayFast.packedGroup 6 0x1f14001847f0b4a0bbc1458d5b0bde339c2c2889b178a1ab42fb848116dd11b6080846c89030acc604446d8eba10ec44d43819bce22fa080c10110c204041c0848110fa11b40cf822d10991206080887d142e1f02236cc4310f602a4182419f81322f6a08ac0990a6e34442554101870204040cf812910c611bc60586b10cd201bc1dd842b10da0454433419f8006067c094886310d611b423f8c0b0d6219a4240854510e5120660586b10cd21aac566846d08ae0b9437b8bff0efe21b42c2851508b236242404545983a0a2c43643bb884a01ba0cfc3bb0f7e11fc145886d08a62554171884b033e17ba080c10107010be620d85c4823f0aec3f6410185f2040408f44bb856223b208fc06f023e10242128d8318b6277a080c2f9058604046a942f988fe17bc00182f9033e169217cc0030b4a14cc68e82f9045a1ef217cc46f03430684229822d10b1068617c82e903420b8c2a98856833f14d404c8ce8824308d4116885c823f0bb408f8c41012a067c6db4101816a02e40808bdb080e035c090816080df047c083811f025601bc0b1438187021d5c0178d90895b08e4425441988a625521ddc28510e50e9622b8884870308cc1c0438d806e0e342378485045a19c46e08782871b10341e2837c870300bc169437d845a1e12169c22d0ea90aae58288a685170bbc2cc8d24850b115c18b426588321222123c2b904c907b604d899683c70b4c571409b8136258a0d9c9e913c2051c4b6418f933235c41aa89908317001c637417585e22f540f180990a762bfc05ec0e101ba01a40654033806602f40cb81750bde14d42498ce91902078c04a820a82eb21140ba83bb017a00cc57581ed108902f6019818b02ea17bc0008891017a0aac44040bd8976078417886ed017a0c342ab822103662374345418b913e220443782fd02ea19bc6ec4175806617bc29a8175013233a42f7803302ea14d404c82f115fe2f6c40d882b0ffe353440584730aa615420bac033008a05d406c8845006617bc0c7817515d6011425d808b031612b45d1824b12ce06fc44885ab0b7622d446188bd070222aa0dfc06708561cfa0c2c2d9057e04c412581850b5a06fc38941b98a6a124c03b82c3051631ea0c7c033008a17bc0ba818b031e000449a80d90372119c44f85ef00661b7c2c2828511d223dc4728473048d0a16448888108ee17bc01986df0b0a091e17085ab1a9218bc60841b9806601140ba80d90bde000449a818b031e227c422888105c211dc44888c30b5609142c68d2b182105d644f81b91169047e621824b0d8500ce42d817502820e9401982ef023e339c2c285331a3a091c409895b050a05d4123822d0a8a0e32123c89f18920b8c11681750576211417e830f0c822384437417590b600cc08f83a50a660bbc673824702ea206c0948959129616ac53c824b188628d449086c316b6154c04b89af03ee28f20bac24702da1f3c0ba837c8a8b00cc1d282ef023e147e67385910b2e14cc25881e90af613fc2ca43b39592011c3918c71036e02a42038685002d091e44f8033074a0bbc08f8ce70b22165c1238891045a211443784b10635091e01987cf108a1acc0f6c86f0e1622f208fc85b023e227a0edc0bd1aa5047e142811e82533114094865d057e174208fc1db113d039e073830708ee178c08f85a9048e18120edc1ed0282076a0f6c04503da342a1c6c8db18da24720f6c045045a21bc15d8544806700cc42d4133849e040c1d940339102227c019822d126a07b4099886e80670e340f683a5006621ba1c6c22d113d0c4e684840683b7076c45a42ab855621120f6c85b1102227c0f68285845a0a120f6c89f0a3e204c16281ed196a0b9c44882450c760c4a0f6c1ef03e207b44d48a25071a284a2e4c47d12f1147e28f889e8ab30c1c2f2451f8a3e0c7428f893d0a8b06c45ec818d1089147e44f8c4910de0df428f452f80ee2b8228fc5d511ad11662188c88877731b444843a5874a227a1d4c2f70e110e96464823b10b50df6116886e859b169c4e5422b83d208ac0de83a5163d0a1624d886e837317bc0ed81b905090a2e1c981e50b221bfa142c04505e214d4440886f050a21146218c41049602e416c8922850b0be439d88bc84cf0eb462141b984ae06e449a8cb1112221bc12285ab117a0dec2a98bc508e61ab435786390bf20a2410883a88487161436f41b98bde076c022855908ee0adc17082f10a6a01dc160813102d20584204842b084a03d445588c3064216345db82850b4e198c0dc85fb04ce32020edc0450a3e14bc1668175112211dc44082ef198e16ac2dd86ad0d6218e42fb807705860f14461845903b6090c2b288bd06f618b41be81690516102421585c90a8a0eec52c437d825e02dc6a9428b82d20584204842b07d62d042e589831155076e17b828b1abe045c0d3816903b610241be42cd90b6095c49a813380ee22440ba85ab05c211dc2dd864b0d561ab431886390cd6045c09982cd01ea163466581628a5f01142f7851f0a5e2204359c2bf049204c4511452f84ae00ce0988077058206c4297816103aa140c019451f8a3e21ba198c01702120cc2337c64115822f1445e46238212058a2eac70b1225174605a8077020205822accc4910891496560863b0b7616a44a0451f845a216a22ec0a9178d0ed62a58559179105d653c8844824f) (ReplayFast.packedGroup 6 0x227213fc471090a19cc56682eb0ba636a43388ac905f630dc35f8ab903e202a408b863b06fa09fc138438d88e2121433c86490ce22b2445182e3186e2ae4054811706fa2e1c44a43099aee1e7418b806c85d3212439088428557103442c42a597ce226a0c2c1190216102463b81848517115c42f42718b12223a0dec5891139061659d888705fe04a444d418387960a3a094c0ad12b904761868c410233000c08c8257016604740178118823b078404c8af28233000c6d78119023a105c094840904e21f1a094c2f9023b11fc08e828b0bd5047608c811d03060aac12b80b3030a11c42428673159a04a40c18471090a19c41838c350a9e2a9c1538cf30f85060e22b8453106104766d78257071a02ca08cc41b023a060c21e8c6d04ae02cc443830910a2095c08c80b2830704746368183023a0c1c6d78257016611fc0de82a5051630d41cc42a588a631b40f4c601111d06f6636830708e2317c52982e90152152461a82e303d214cc4278225037a16520c1c47f03060a2c4514183823a0c1c6d782570166228c4e685330eea294c63f81170a92169c0f48887054a165208ec1830239077e20f883883070aac21e883a823b0aac0c1847f051623c414f811c8307041441d811d85fa11bc48082e88233115c23884850ce22b042dd85a90ce62b3408e82eb1b5217d42c3851715822b241838d451a3e2b542dd81df023213640c185c10c7512ae0f380b706fe024404444a1931a209c53b86bb1329100e2228bf0833b067467a438d85de147a1bec2bd1a6d03ee280850501f507e6177853319ce165c2c884b103d208942bd84e903f10c9e0f082ed18c50b4e0f38684855736bc23f8257016605ec2f5800304ae02cc23f82ef0a660a2c67385970b2212c40f481f905560b4c38b832f18710c9625b850b0d021482169c00305de339c12b80b30b2e164425881e903f211fc145853314560aae27e84348503115c3e941bf8502224a0c3c88d030e312a0dcc84f1bca21620dbc0a900cf037c06e8067080d06be38588be833701940b441858faa1f8439087de820310ec42040db8e1622c2059c1bf05a6011c06d8003020202cc0db81b9005e11540d782ab057e0924176824b032e01dc0cd856503090aae22a8325082e0aaa192c471090a19e4324888d0d9623020dcc455035e08b418b8914836f06dc0dc802e836f11540d781b7095502ce0df82d3008e036c080837d064a0e34017800306060c9c2018ac9094202ca201c10b0c820c3c1538197080601dc1c9819b19d6149c27f87188943000c5a28b05082e257a0e0cb1903810e361938047060611c41c68ac9168a22c21c6c22d0c7a2442192c325008d02ce6bc80b286fb000c1e283259b0602cc385896481670c0c62f80b311610b4e0df80db008e226c39e88988413105c44b41bf81b601bc023820905a606fc47a831685a721240dfc003078a06fa104c06f10750686385882e81b712841048101008e01bc23f85eb08fe0a2c0d082d301b61c2c0c342d388a61c2c45d40db994e30dc05482d30956026406d832485a700bc1c641a188fe0a2c23882d302ea06841be84aa8343114c0d087cc895730dc05989de85a700bc169837d845a1faa169c2d308a608cc1be42d3994e0b4a250c209008e1694181847f051612ac229840d094112ae38589568943317c059889a8833106c3e242098202011c0378208864b0454017429f88ae2122104c2090b4908a620688d4841314cc68e81bf908611bc229840d121e2102082c453108504060238101020a06fc11a8285119906fe02388a30d9e226a082c101008e04140df8209083610343e883c51189082645f8209016622dc22a8c36841322fc0598c3708a608b446283c710b906fe11a8046836f061c1e2829e820b011c0808105083610342a287c4820b226c61d8b44820301bc023883b046a211a023c04710c1039e305886a808f011c22b831710c9011e0808047045221ca023cdaf00de20d44398101078a11c443283b3090a19c43398655064a312c0738535078a0bbc125886d10c60afc0238bd504122afc434808b03122e8c43581bf020a219a073c101078a0ecc238848518960c943388ac1186e0bec3ba80410282039c17d83c5076611c424286730cf2312c32a867105de092c425886305c6092415f863f03e207bc2b281b710d2313c4354325805e0c921d9c45310d90c96256875684530f14206886c830b061411489c28203040443041b7860e0eca080c06f0202000c43281b7064a0a144014325864a20d20dbc4ab10ca0bbc0ba853319ce34742c282fd094210643eb87fd0fc611c422982e30976294c63f8c370eea153c3f985490b4e02a408b82a705421fec2bd81b70d72141c59644198a663474425886d05c61062255c47f095617c2192c47105f60c9443944ab800612ac04c853b19d1154611d87e289572194199c84b047621c2080c06f020200bc00184ab08121cc4250827188ca0cb41d78d1318720ccc2c982710f0d12ae24486710cf22b24324886505fa1db425584710dc605c2255c2e304720c3c15d87448943106c37e4101805e08ba037c06f02022192236c4a11a4d01be037810110ed0eee6868d208253207c40c8dc90fcd01be08084ab08da04a403783bb08122734237890f189625221c0cbc5070115161e2889c8a6f1c0c44e44ab8202))))) (q (q (q (ReplayFast.packedGroup 6 0x29c0f4819f01b2105c13f886911622264445800b18b612ec45c8451048509fe20b80a701b211543708455082e316c36e42778b56222208ec86508aa0472104c41718950476104811c84eb011c6c486d884cf219c453883d0c2222920f7c0a703d207bc41b42558ace1d2a04dc409013508a604a832683f311dc39341f785da09da0f4c0d900dd077e0ef81f70f71077e4df8a40837304940988254833701dc5ed8d5302fb066c0b5416f88de156a062cd351209029e06281b9014e05f40b780c316be226c3ae883b04ea182c18389cd16762f9c2998cc30411061e5508a7d070e26ea0bec0c502fa2264053883b060e06e4054845512b905f605380c5107606e40548c710c261ac40b78471008221dc42882e711362f1443281f918e22b24338860d159a0c1c238817d1676228c62f8bd3081214da0bec229183a22720b7c0c50372029c41d88a101522b1c44d4133860e1e02091c1230265031606281b902de11c405482fb02e22b243388641008205f43f78b5282fb010469a887a82df03140538041030d053e41a8305108104260ef8c4b022e10243118d7a818b06e40548041018a042423882fb02e22b24320814f05c608e462c82b70eb10426053883304ce03160dc80c508e202a417d817115921904084816f10961c2c42b416f845a350c023410988e202a417d8171159219040208109029f34d4426410988e20bec0b88ac90c82010469a847105f605c4564864105c6184c358816f15aa152437940c5814e20cc0be80a7008220dc084814f018906e60dc80a71aa607a413ac75d1076226c44c84550c1507a66a981b9014e010413a81e904fe08e442b427f9936182c56484550c82350c43d41e985f6010401b81e90efa1d8c3b087ef154e197c38d875a84eb1d4c11c88328373029c6a981b90eba20ec44d822b815a271a0dcc0a71aa6010423781b90eaa20cc426885705f60b84683872717cd06e611c8d5304ce0b8c2378041006e07a43ac81b90eca15c418b82b71a8610941d7875b0ed619143208c930262152437383f7045506e60208759006e0bec17181b884cf029c11c8752845301e4218832d101e1194299848b08b107e610484890ce22b042ac810481b7036c43441ef808e1c2c43e4187906e20fc420840b1a8505f611688348213029c255817d0812042420b883c82fb029c02086d9106d042603c832d1a2a0dbc1a3810882df2e1c43a414f814e35ea082cc0b110d0316053810505c211bc32340a782de11f40958b67014e03140a78d790b4e11bc020848711a619cc566885104ce309c114414f814e05bc0f780c51af201040a7847d02562d9c2d38425075e0ffc1a0846f188602a46208a7905ea061c2f186ab0d5e2b342fc85d30f520eac2a983a70f1903160b7817d014f05bc0f78c43014e10941d7847d02560ffc23283ad00aa03141968cb8814f10941d7847d02560ffc18680a7075a015405f81f882fb11f40958b67084a0ebc1ff846707e209d40be8133075a0154043833084eb11f40958b67084a0ebc1ff846707e213c42d884a70706021c6214267847224dc49c897f127d08a611c88a283f3042458d41f183ea29820f7c16f03b7310c05c80b5021204ac212871f03b5077e15682450b01076e1d78266830f1ed43ca83050f5905be0ed81df14f205bc0c341df94f20bf40ef41e98eaa08b43ab416f82de076e53c886d10b208b444e416f9892076c229816e83bf01bc170846f08a606e615b8388830f1d740c2cd8f10a105be206846f18962234487886282cf2b04605886282430484199412d8b5623aa08ecc5b1135019e25580670176101c60980168167095c059406d88a6273411987648083095c059806d00820474096883305c6059c14f83171091059e08c8275012620e2096c06d023a20ea036c18500da04b408c406d82ce05bc036828505c6024c44a416f82ce061c08c804102de0a2c18b885e82df347413a85750636213a0b3c11900820614238810b058601dc0968851110e0bfc21283c502ce2cec451811702de1dd43068209159a34545a18898825b0b0c12481b11a6604b46a78017016e31aa0c3c119030a01dc161804108e2042c21283c50d66059c08b818705f630d455c8ac9037208ec31e88cc83732b2461a863d10bd061e08c8041078a061c2388b3b090d061e238867115922ae40b782ff110d06160c2806d0082061c56486411afa046435981b908ae1c920dcc04100da06140c38ac90ce211c42428c350e4d061e08c82c302162ae408b842502c906160c3811900da11c40208b3b156e12140c2879e830f19c4564811900821094161810b14ce0592036c041078a0462020c11d008201b408281190452312c35988d080db0104155804110b2114c08c830718fe0b340dc4041823a01040828d7b023a20ec17180750126169c0ef404180da0b8c020840d030d010603682e30082061e04981e880830ba403682fb05c611c413f82570232050422988cf186e153c3ba86710ce602a415380410caa07e45538cf3111614940f781f1189e061a174c06d05d208ec462406d913a114c08c806d060e31fc62587750b4e221c08b86d085d3114c20682fb05c611c42428c370a9e1dd433c823b01520a9c08b86491a6e2e1c449427f84fe35dc174831710a10ba642f827f823a0ba41848d77071a0bac238827f0dd6) (ReplayFast.packedGroup 6 0x10a431985bb0b4e29ca0fcc56702ce06143de8a650c6507b62308632830b21440f6884d18da213c0c2885d046a1804425418585760bec0b381850842179c42c8af510bd07b623b82b505c20bec0b38dd907521bc43228641109e045c2a48ac9158231c42dd80a90b4e0f2442c8ae510be179c42e82351a72212a0c2c18510b2214417d8167057607b461a8b1d061d07b62f38166830b214417d816705762bd42f3885e823701bc08d82b10165046e037811b056e014a08dc0a71892061430081ed0e16046a019c099073a134c54a4001800200ca022c001008907be00086da83db00043c841e98002253a0d0c00111e506460008844830b00043bb41758002254a0b8c0010f9d05be000882282cf000442d414f800222aa09bc001116904a600088c2824f00043b3411d800222f208dc0010f61046600087a6821300044a141058d9a2c3a080c9f713fa0d444fc40f9822204da073c42d1745031604080d71a7d001600380050452032a059c0011121029e000872e81370004465409380022322045c00110dd01d62498cd515e501be000889e80db2bd4454405380022202023c43f0c81010623b8c98806f00dc471858911cd00de2c587a0805f00bc48d85b314de16f455a402f8b0a06442d98ab10b8629c200cc1ed01362a1c4b1400b860e02b45e3400383c20bb429886ef040500060008041008e0462000c00310ee000c0178003003200043e080530016022c426887705fa0b8c1cc40198006006443b402f874a0c5c442401980061d6401782391099000e001803700da106c08440038006024c01b4003806e01d4053806d05c211bc2e7800b0e2a0b143228daf0ace00bc0018533144a0be400c817b00dd00661dc838500320cd41928a1c814f00dc017841b029d01d601b80750127024c00084190836002c029808b0002237c20b87c7047612943e8409380020be203ac06d005e3124037c03711be0b9c20c841b05fa1d043dd81f919461f2a01bc037000224c401b800b063a01d4037800b08de20ec24485590ce101d601b80010db21f12037c263079d00de01b802f00de12243388679158219241e7810480df01b43e1806f029d00de36c8037189220ec18382a4806f00dc3ae82fd05c2002c03a816f14a6169c15385491705000e036800280f31934195406f85c2024a005c07900de002c20d84890ce231240b3407980de01b43df406f80f2002c053806e81572cb42bd40a78b0619c433c8ac10c922f141e7889a80f3002c037807900da11bc17087cb0aa61af203cc7c500db029c023c001005d002e0238835008e02cc41b800b08de011c41d82e1056a19142a988408017011c00580010f75011e00580ab00da01e408e804680db0314055800b00a601b443980e7094a09d443240e78156031443884a3104101b61d98307008e11c4436806d10c903160558079001502ae38580ab001602cc062812710f902ae005870b01562304029870b02ea277c44d40ab8e16002c05584a30701031638580ab80021f2a036c2e1081d002e0058835001604043a9400b818a01b4005887308ae039a005c06d016600bc005406d8eae05c405980c501f1002e6568ac90ce2183456680c7014e0314036870b02362bf46568ac90ce2029c3068acd0e16046c13280ab0016108c39c411b9012309c0d040f98e161ed43cc811d0e9d031603680f9018a011c01780a703d2129439886d910c9031603680f9005e010418181e9094a1c2c08d8cad159219040c2822d0189046e0538303006e1d3462f821514a501b64a8802f00da0ecc08d406d814e10ec414806d194d046e053830708e204a43fd811b123d03e60f7820901f200bc0f78835014e379c3588de10f75082623781ef0ef21dbc5e686b10cd200bc05385830e8507be104887103de0324104886a841b1634123420983de32b42a6843b02e22b243388489083620b20f7c1ef0f2600dc3c741ef8e161ecc017870b04621e0a0f4c00302e300bc053414f814e1f12093c841023b25cc57e410985021f4c39687ca81b703dc44e40d98a762e3a045c0990a760bc457f407980021efa029c0010005002e492870b12c100060008053014e36bc005807901c2026406c883f1ba202a464f8b610b56222a029c001014e36bc005807901c202640478dd101b6014c06580550115036e03c80e1011e025404c8dd103d202e41068127116610342c6889909763124445408b8a0e07646cf8d9c8003000408e80a71b5e002c6e880a908fe226c1bd883b060e2efc2a485070b3d000608e8455014e002c03c80e1012a3744054814f124e00046b1824b106d000612b80a71b5e002c03c80e1012a3744054811d029e249c05d8455011e022c6b1884106f6042417e8bbf1072152400081231af6036a0a7c46f05fa053c0b88ac90166190469a81ee824f10c4311411d814e36bc005807901c202546e886c301b211fc283859f189210ac1f486b481b730dc4248837056e1a9c2c586a10d4617dc1c585cd0a2a3562005c0a700ee002c34380db107a099c452830715ce1154241888881b7029c03b8687001604746c580db07ae23f444540db81b620fa08ec11d014e0f5c22a8127110e11541044127814e0f5c20b8c4b0db2049c43a411d823a105c05986d903dd002e05380d9033e3124005888910ce229c452889708fa1ada005cc491b5e)) (q (ReplayFast.packedGroup 6 0x53c00f88af0bce22b43e38025183e1902012c031107a053c00f88af0bce22b444b823510ce31b444483071bb20092018c14f003e22bc01888970ebe179c1464031803e22bc0a782470bce22b200fc897003e1d7c036805700722224018883d0b9e2ba41868c410f8e0abc07f8473114d01b6119886680af09dc01cc031107a173c02b803910cd015e00f82330ebd00e60a78adf0f8e04f41858ae90362229c14d8473057621e407f82ab0b4e10846974031803e1d7c11988670f2e08e44448ae710a500963008878803f007c444814f189220f423c80250f8e0bf42e78ae905763164125806c804b007c444814f085204c4297401f829e173c5748797107a2ebc433801f0f8e33bc3208ac1178a229a00fc2f7029e313409c88a88007045c0d38057052a07240e38003024a007c07080df0312101c10f8081002e009401880190586042431984790502090c23181c10af631941798219043606e416e401f800604ac0e381c9052a069c08b82a7003e00e431984790e52114423182c301121d7430b82fd017e1a6c5608637013e1dcc6118770813f11dc5d8875a8113151c06a899300320ddc2868a328073000c09581c703920a540d38117054e049c04480d5007204ba00fc003024a04ac0e381c9052a015c0d38117054e007c00b80890c6611e4394845108c60b0c121857b0a92027c58f802501aa0302044c12701aa00940188019034207bc0f483071a3e0914143401f838e007c09380d5007302040ba401f8072007c16d800303920a5431984790502099423081c1038630f412180a30af6087c0444039838e072414a80570072071c0e48295043e02042bd80d517fa049a01cc2d505be0b441538039044e152405240c18eba185c17e80bf0d362b042f08ad50b561dca05fcbeb0ed502964c287630e1a1d7204fc18f06ea337441e4039964a13bc01c401f838e0a5400f80830102070c10281751852028a01cc1750af62ff200fc0d5024e11e414082650382079c044821b05b9000e04f81c9038e03c41ba83f9003e0a5402b8003027e004c4848377053e2c9437a8c0701c2240c06f8b35014a086c10c82690589007e14f81c7039203c41ba8003052a015c09f8b51013e0fe4603853d019e0ddc48481c3120633040228b2116460d3459282a7058a095c13c8d6d003e0b4416f8227007205bc2a4870c80070a540e480f1053e015c5928003004a05ea001c0f1038e07241bb837507f20fcc14a809f0182015c14f8b2507f6080437a85291206118c05f82c5000610141294201838e072414a809f00ae0a7c5928baf0a52035410f857b08961da20b7c4150f4504d617e828a81830cbc2308b71051e13ac09d409f852a07240e380f106ea0fcc1fc837700ae0a7c592809f065e2dc40b7813502760304169416f852a015c09f865716a2033c093409f838e0a5402b816f0402242409f8013013d080609381c7039203c414f829500ae2c940bd802501a905be0e380e10392071c078837507f20a7c14a8057164a00946ef800103920a5402b8b23027e004c05281e101be087c10d82dd040215ec2f640f1838e07240788b1f031d027e093809f01a9046619d87ab067103c658f829500ae069c08b82a7023203c42d3883d0f8e222423b8cb3168d046614a8057053e2c9423e816f0552377c08c42a9975e1d7a0b7c295034e045c153816f014e04220b7c0cd02de225a14fc1c703920a5402b81a71a3613d4279818f01e211f41fe844508fa12440a7416f8ebe2224453816f051b08fc456416f8bce2ba468c40f1822e0a9c09f80f107fa11ac23c81a102de07a45a3860f0c720a7c1464039882a1eba00fca97142a27ec4eb8997096a007c2fe803882eb037c4c28126821307a40ba82a902110c9e65e86a6864b334c18142e985d2220a18ec42902c50c6e64d811c862f11d408e430386060c5c03780cd023602cc1708d1902390c5e053805286070c0c04d430988fa361a182c0a7024d0c0e000812685730ae444142ff89da0d2a17dc56b145d09462558b6b080e094400b422980e208a217cc58b05eb163446342e98b1616344b442e788c6000210bc4dd042d0b362d5888681b7036c43b42ad95ea1daa155c8af112e2b9445442a594ae296c1a98986853f16ac0f4408d811a059a145c2e30dd20c3a142c0010ace17b2101c2ed040e0d14101418f831e35c41b0835715150a06222844884ff240c37a833c84eb2b6c57d41b388c61352073c0e7166105160d981450286052c503414592fa05144b8426797f20ce42ff86fa84cb111c34c426394e618ca07bc88301ee231207fc2fd01fd092e32083af0842324a123c897029e08d40c2424394ca1242118c3f5100e113a114c03101c107b62398bd6830b06145d7890310d906160c28baf03da312411480450fe611841e086f508121fdc27d82b10b56172c3468ac115ae1fea114c1ed175e31242b38863055e21ac69184150b561ab42fb85cb09f60c44433421585fa1e020f6cbaf10c906160f68185175e21a20c2cadf175e218c5d7886b06020ed20b3c16710be215c2398851030a20cc62485b5109d059e4288167030a20cc2f3885d042a2ebc11f8754842b212c42881670bce1b92104c58908b60ec20fcc421093906160b38185120621620c2c16703f221742f3885f10a206143de8bf518f2213c34d81311582) (q (ReplayFast.packedGroup 6 0x4fc4bd408195322a341f68a0e80df00042308053008a123c01c8a2a80cf139c4c74053800210a409882bf02ba05a2023c161145901062218445052e0ff2000c325008209240408191023a000438582a7053a022a020c05300de029c0b882b500030c940408191023a019c000809b0082059c037870b0e6e011c04540a780a6019c059808b023a000404d804102ce2f1405386aa81670c94033804107ae059a053cacd033e0c9a040cc490649019e192806f024e029c0298d430c822b24624814480830104029830500de0784020805300ce02cc0378191045a18040454041810201bc17e804102e237643208ac10206126c0b7808a820701bc020817105fa37643208ac11592019c059819118e22b540e080a90a9230c4045404180de0adc03380b300de0204000809b05fa0b8c18781350c82190c09b8ac9159a2f4c09481db024606440db804081d701840a8408180de08e4093406784fa0c0c03782e303ca06440338171062e0ea2033c06700de07940c8842517ea04a2033c06f0562070c093819b03ce01dc1618bdb1aa6014c04b8081025e08b40b1808b01ea019c5f6810301d5079e03781e5032204dc10e82c300a5066e0e1819b024d079603781c3024e078624d822d0115070e11c806e83831c2c08e41bd882a00c20dcca29144e041451640b984c202e43fa41b184aa1da4400881c835f26d44dd81391371068e5a88112834310a408d4199950a2a4c08489a0827f28b409f8a268237033408d8a1f05820c920c7c1d11429062653c81890317228411b8864831308fc05d418585d208fc49d417d951a040453f417385d6059a0b7cbc5023905865138139145505762228a731412370a0a7c765062a1daa0a6c1bd1145052623c82810e0a03da0a2c31b0321007e1ae801e827f0d7c00f413986b6007a095c323003d017e02f801e824b0d6400f410f86ae007a086c355003d04261a9801e820b0d4400f4101869e007a07fc4f9003d03ee1588d1881ef10a413140db81b61f12060c3670181010e021821681e3179c00040ef830a0a12055c0ab1b4d03b629d85d881d7116c09440d996ca0ebc0a640cb8826007a060c045085e2ce205dc6c711410186030801e817309842a840b796aa09fa04ac1ff0a81016e15d8666801f01c40348016800b000402d8095000200142f382e708f2109c05b800f0ac201c403480b913ea0edc28840b98312249c06e40b7800211e404a80050bce0b9c17884d503a214240388069093e27d405b400f804e003a05ac4fb003d009e3648a2c801f00042f38005012a003c013852d116e0b9c17884790bae368c034818913ea07945f08ba080b70b9c5ab402780020b9c5ab82e705e217740078095000a000424680b5004e057408780ed00b502d60008427016a000417882e7091a003c00280950bba14e448c852b0bce007c038806900ee01144fa8189002e0374167808701ee0f9c08040b585ce0bc42ee85390002003c04a80050bce03340f5836503a60dac5bc807703ee072c02280f7016902de0c488f8816b0ae44f689f30f4a27c204ac00500022f7413a80d8811f021c06e405190e206bc4234025828e0ca4506400f92060002002c2e7000a2d5c000400581be000417386d30c66001400780bb016e000401280d9002e215402882c50e2a03bc21383ed00b30a9400f4051801e02ec05b801700b2009406c82e713ea003c0f082f10a562f82002c05900a2003c05d80b703c2126c01280d900020b9c178808f022200143958017063203b422783830a1e1c040608204811f0004173863280b311e4000405188420002007c0010842009406c800105ce01640c5800f011e014406580550c661bd4022810f003e2c0c502814312f5023e04780e0801f004c00780ca80b3009406c800105ce0bc423d80b5017203840c48059012a0b5c0b980eb0bba14ac4fa40ef82c2011438a83e081d70b9c17885d7040a13440608b4b032e168a060c44d070603cc1378ba0812b00046a580ef04e5016616c86d715e10096012805907a60252012c0df004a025607082e705e202643bd402580020b9c5348025012a34742cc83c70a56001433b8a6b0726093407d40958002009407882e714d20bc40758095018103c60be80e081d700041738a69004a0bc4070808f013201140a483d9021a177400780eb03fe07f40658d4b04360752012c02501c103060cc8b330315016e00985d8804b0094178809505ce00042ee853904fd016617382f10bba2bec000848d01c2023c3bd83cb0bb1009617382f1004a0f4c343877b01c10096267800105ce0bc40708099012a1dec1ec833b079a16642c78633058a030404f805b038603c40c48059004903c6354824f052603c202dc2f103b2314402d8291034503c606081d903f6352a060c2f1039e03ec2958ce2804b0264012401980320ddc00f40ab85ce118c18240a596fe02aa04fc375031e007a044c3711436007a036c4a1003d015e190801e8073107400f403186020acc2d584810d121a3c21b83c2804b0514022401f829e007c4578031107a179c44b88ad08ee009443c82e1056e2f443224025804a00c441e814f003e22bc18384770bce225c01c8889056216ac51a8c1101fe041435682c905c618e41448853034e332201cc031107a053c00f88af0bce22b444b8601046a219a012c031107a) (ReplayFast.packedGroup 6 0x4098814880a704c402982c10b35014e0988b1f00a6078c53980f702c601bc00c84e7013901be03785eb0bde339c32c40538b5e2c9c029809d84f605d2029c1310c66240c0b180531aa900360068b0e805700ac133406f800211e43948001085211e40378c030a8d01be000806f0c6502560068b788127133404a408182fa2a62031c00d0a11017e1ca831280430284541400d801a131c26284c10986140c2828a150042072c58f812f013a016412e8675004a15ac4418049815617a201ec151144d009609a899c8043131c50a800d098a130426185030a0a12540108a6114fe2aac5268023173618542b18025069609ec4ed8b0b0079009600684c1004229842618aab098e28542628a7f00462e6c30a8563149a140c54680490aaa2da4012403d80862674531879b003e2ab41f58a9a807706444c04021898e285400684c50982130c2818505092a12cc0ea834b007603345858021041e00540638189077500860fa80210c2a158c01e8a430aaa296a01ec0cd03ea008430c867f0c2a1a0c2b1803d0aaa29d45488a8f04ba010c2b5866d0a46275444189b7070a31ec5ac403d819a29145288a47149e040412e84db0ad629244e7888303420674690403b8966130c26084c5001a131c50a81f50042186431486150ac6125428281d50696140c5858825048215ac5478555149d0086010817f18e6295a012c20f0aba2aa2010c0230ca607c45cd81f51555006e63e8db08023077c0b3400d8392074c26384c50982140c2828a15023a004404e84b90c2a158c0b885050a0613140e981c9098e2854012805f0022130c097811d0982027425c86150ac6006c30e8651021227e41df802101d20e14006811b00c2011200dc98b148a29d462e855502de2a02008c025098e28540e481d3098a130425983ed002229fc4c58a45141a07d400d83eb1509004601283ed0682017c20484c7142a1304261809300762aac040801113fd00ee0e4802507da024c01d805f098e074c262811d142a130c28284b3097207d430e82a30ca2032c031800d06560fac01e83bf02ad00f64f789e300362802006c137001a049a01dc03d0076282a065c4950966068403080d3008a0e14195827b13820efc39a4093804a017c26381d3098a047450a84c10986266c4cf896f12ee12e412f83bf01ca186c30180fc804b131c0e984c5023a28540e484c10986140c2828499096601e401280a10196266c4cb84b9077a1874328832b026e003404981270ad626745cf89848197009403c801f14922a6425c86150ac6317454d8b9f13ae06ec2f9827d09be2c1c54f402580f229ec53f898b148a12e40fa86150c3a158c1518c5d15022e7c4e985f31756137c0658a8507f6009203cc07914f6262c0878a7480f301e400f8109151101e64c88101132d017e0af815d00f2017a074c4c7142a074c262811d0a0a130404e84b90c3a1944259800d0655017e2638a1503a6131408e85050982027425c86150ac6017c022409d82c229fa02fc1c903a61314281850502e2141428181d3098a072402f819118ba04d42ae820f035a06a426f827d030a066203cc15d02be131c0e984c5023a28540e484c10a0614141ce807901d2027203cc38509660ee403c81910326188462e81350aba083c2aa8a8d14ea1a4425c41938c9e2cbc19584b914fd01e6259898b00f205c204ec1c902ba074c01f84c1098a131c08e8a150a06141404e8193133623640b84193807e01840c88a2702c204240fa8c690cea2a3a0c8ca450212291a0c2c49918ba2c1c09ac135150105c64c58991130205142aa816f841e157204ec4c509820e740af8505086a2d34042815d098e074c08e8a150392140c259809d019a00cc0888257032a098430a861d0ac60a8c03189910aaa260204ec02d0982140c04e811104d61c1c0d8415d8a0a05bc1f6815f098e074c262811d142a07242818505092a05741c28b2707d605c40af84950966024c21a83b9030a08f44c78126830b064c30e86510656262c5228a0d00362a120b8c3c9159d05762828497092a05720b7c15f07a100461df81430021055e0a18a108143267c00f8a9c801b04dc1c281c903a6131c2818505142a02840f586530c2a158c0ab800d0cea0512006c497092a2c9c23c800d07060f9c248415d964e26c41f341578a0a140c0e981c9026e02840d9845f0a0a140c1c28137098613140e984950f162b2c593812f098e28540f586530c2a158c0e484c1028a157438382ed030a185a0a2c145132226045c4899c828b042409a8c5d148d0286263838500ae131426084c3092a0514050870105a20b545858223045d02861c383850a360284051815c814309ec59380a1019d05164cd816104f62c9c25489db0142034c0f98784826f04dc26184c101561be209bc137000104fe24a898e826f131c50a81450a0a015c0e984c50982130c23c84a9027e058409783870a3214740ae816f026e00b408881130852055c66b416f928e00144834137826e097c084896e827f14140e98495027d05865468109133505764b58109136d05464bd81091451051628180930a0a015c26284c30952231209fc27b01bd04de4fc825f152104d60848a8e825f2a444cf8109150504a62eb83de82470bd4442411d942a36ac011898a82070fec01740b3824a25ea053ccd91365026e17181668117)))) (q (q (ReplayFast.packedGroup 6 0x1d5a014c00d01c604cc01f8579020a00a40dc805516560f9a014c0290371011e51b8178807f011c006813301c6023c05080a3012e130458780951786018c27481eb08d200fc2eb85db017e0664012803b025e16dc02c81cf18ce030608e84bd142902fe073867716e62ccc68640a381422c5c023808f0372012c5e1806303a211a406285db166632a2050c047001a28140508b1703721304587809500c613a40e98a35002a1ae40da82a10506287a050ca2902a225ec513812507aa28b44f381430181025e0448d6f0cee0f2c003815a811f025c02380d3037101ce332808f185d011e0ca800d026235bc023804f0692018c0454047801a04c46b7805307c604cc5968b2708d236e40458d0f01d900a60ab817900aa0c3459f83e680370d2c00c400d803600a40be800c8053006c0a486d5005202fc02381130032013c50480728053044c02b401b808e044c2bc81090aea043400d8057009e052403f8cf916ea00a41a58b1f18c2359c05180a1059e0eec0688616808f044c0948579008d04a6089805f012e263c02b4113962e04346b7811b0bd205f4094410d8af20064082c1491add034e1148676814f2a5c4eb867b1491028e59982d1162101ce03f80a100e6011401c8af7153d025e2bc805f00c50236021807880af015c0824083812e28aa035c13501d205f41b6813b0d9a0ff2021c01b00fa052438880b10139006e513805300fa04d407480b9017e0524021804703a2285425f8a2f0036305c0aa85468023081c0084057821a061453e404380ee010c03e80570ec9010e03e83850e2201dc03980bf00a6010c0e881d303962854513805700d6320410380091a7e0314041819b040a088408982f1143e02344eb8a4913f6096c1088916811b170c069406b80fa02fc03b83850e22010c0e881d3144e015c02080a303e6029c48582b11219010e03e83850e2201ac0298043011a2dfc086408d80a601f41c28711008601ac54b8a7d02022dfc545404380fa0e143888041017e014c02180c5063e06bc0c3808d021a04e458f8a09150229fc5228a850ad2081c0e68a570af606fa021c07d070a1c4403b816f142a05c40218b1f020a04340c2c1011515010e1c281850272061c5518a4b008627620c2c38515360c7c52489d70087028c02181eb1b6505c653d8a7d021a28242dc8a8482df01f41c28711038a15ec1128015089624bc02b89d303120772086c105021a04e453a415580a604d40b88507020f041c02982c302aa0d940834155973a05a2083c149026a014c0be83fd013a02e44f2810705861b02083c053026a041c0be83ff02aa02dc1b78078816f131405b400d826a018c006893282cb0ebc0c2415b985e113a081c5471276008205fc053017e15e4063c13502e102fe04e8149017e067c029801902b6055407b8b6d00a616fa05fc0c7099206a405f816f013a02c405c814902062d8c2024103818e05240d4809d016202e40cb8404818f02fc0b7805302ca02740588149018e02e40d68102835302fc04e80b1017206a40d6c57908d201f403141a9813a02e40a48547017e05bc02981650162031c081c04702060db20b7c09d01620524063805300fa058e0e98046817f014c0b1816b000605bc05f809d016205240d0cba303b102fe0b78149013a2cd41148993016235bc5d1805302d60a9c05c845102fa04d427b83630af20ff42a185a7040603543ae86170b8e1a3c56680be82df014c04e80b1017200642bc84c108d205bc284419f806a2cd20b7c57902dd066e0518083157d065602f898e820b29ec5448105152d00060fc800083270c740004191973200020c2cb77000103060608000830718ac0004181969a000208cc119000103de07b800081cf039c000417f8d3e000205bc0b7000105f6140800082eb09940004171848600020b7c31100010586603800082bf19f4000415d95be00020abc69700010526481800082772d5400041378b42000209ac479000104ce246800082631084000412b885e0002093c4270001046e22f8000821f10cc00041098bce000207ec47b000103a6248800081c7123c00040b988c60002058c4610001025e5148101144d005e00b87d080bf36e40028468802f0004022862b0002011400b80e101be118423c8c0700be01541f18b7f165a113c332844a80bf00040228903002e017c3e5809501ca02c202fc00108f2038404b80df0ace022405b8397071e125424b844b0abe017a058c54b004902660c18bf8802f0004022846108f21bd400b80d701720bfc3e580b504a234241bc838f013219944ed8aa1151a0e8c04a8aa88133000402284610dea005c04b809101ae172405a87cb01720bfc10780991206094407184390fce07d450a81d101fa2a2c53e87d910321f9c058812b03ea060450a81c5149502e60748017808a037402580b9021e11341bf8109017a01c400b820b027635d2084c045021e0374054849b0211043e000890308c21bd431a839f04522fe2084c37901f902e6000804508c21bd423c839b06f2037405485670532001407e849b017103f63e5821502661f62074c567008a026405c406d86e601b2072c2291b09034e2a38a328197015459540c789962462055cb61006d02865528a8302722a72037cb1f0c4a2c9a020c04100a710a400040418262014c037816900820276319800080df) (ReplayFast.packedGroup 6 0xc22002c00d01c2037c0078a2b12f600140a3814b140a01944f34013803622fa002c035008a060c002400f824e0012006c07b000b008400680e3002a04d41f1844f000a003c043804e800b003400a898f093e04c4071813513ea004c00281150bd1004e006802101c6005409a898f093e27d4009849507c601a458f83ed165a01c400e81d7034a1cac07980f5002a0084034800d07da01bc5bf8b2d006a009400b8a1f004e1a72012c00d004200540348b2d01c604d41f1844f16fe15ec1c880dd0152003401080f1008201a400a8b7f165a15ec28a801b07da01bc0248035004a015415d82b10f8500960068131001a03c42048035029a1f14443803111390076006802101c6005409a898f093e27d4009806900e20f8c22783ed07d600d415380250e560af4079826d01ea00cc28a839101ba02a400e80f1003601040248055059a28d202ac015163e0bf424d802100ba00342048035128a06343dd4049808200340718135002a0f8c227837902620d04204804900b2015c02a816680af1c3c350866108b6162460c805680b3059c116886c80af2ca45de4049801a04c401a88a30f8a221c0f6889c803b003401080e3002a04d44c7849f13ea01a403883e3089e0a9c012803507da004c39580f3057a09b407a80330722012424d801d01de0084034801516fe2c7c59680b5012d012600980bd006a005c0068021002a01a45bf8b1f165a0fac02e8409146a009c0a9860715922b045f1812c806700840348015014a0122012c00d026200d407c82c48043008404580150742037a00ac021002a00f200ec1211141005600e803300ae018c00a805f09d219d406681d1143220945188a29142a155417d81f50c3d0076019805700c6005402f8a2e802b005402b803300c613a433a802101c228644128a27145226ac0e88555003a285200ac03300ae19d4058806309d2008409a8091004a035c0078225002a0edc22783910d7228c417d892a80af00840dc404f810a0372019c021037215e401981d1031e013c10389bd02cd013e019857701ae1ae400d4033807a0086010800d07aa08a408c40218042003401981350452026420183b70122003a019c135051e013c2698033145e2dc44d38166809f04c400640218042013c01d4021801a04c409f8020809f003409880e4805303f40144043821223fa01bc617015a00da020c173186a228a01fc03901d500d600185e901720272017c0fd1b7d009601e80250115006e00d81091181006e44d82fd0292042400182e5006a2bd45de802f054e0aec08f869b003631243f24035829222ea017c2e505fa2bd45de82bb023e2cf462487dc80371fec4968733125100660018045024e0582001c13500a6058400180410032052419b86cd0032000c0a484111672014c12940198036000c0298019005e01e45968b9d00a604d40be89a502d20b0c6aa402f8006006402983650119006602980430031006e029811b075e0f6c0018041026a006c28980d88037014c001802f0212006a017c165001a0644362806c8037014c0b2810b02360ebc1ed846d0006006a004c2ad0ec9000e08781490306000c03e816b02d200241fd8507003200d4660802e8013027c1b78035016d000e0c18149021e01f400180f70012057428386cd00322c4c19f40098212052403e800303262f3c16180f70b4e060c01f8ba70012037c05480ab146500fe070803f019e030c0d1403f8c2e28ca001c10f0006060c0a4807d0a0e068400c403b945202cc516402982ee05e41868d0c80470be443f858911090086114833c803f08ec0b3401180a61d02006c011001a04d40a481610e21004600680e1009e046c0588ba4801b003400884e7010500460088063001b003400880230031003602b8019003e00444eb8a9701ae2e7c0bf8a9b001a15b418f88b6803f1c74014801f034e02a40088a7b042200ec010849f09ce138c2728a89044a2a6c54f83a3125615bc54c81d103a6285452e85b709c22a740f585d70a7d0086010803b803e00a453d80110e3a015c1a581a70152029c3108b2f09e2297c0e68a151b62013c54c80b100bd00a6054802901bd00763108b2f003900a6008802380ee00a2010c01100c5007e05480210046007c52281390202292c1b28a46803f291400f89808047037c0e58b1f00ad00865778057002200ec5244011804605d42bc81810042011401c801100ce01e2010c0f102fa01dc03c80df029200fc08383ad0082008408180370246162c1388bf510fd008e011804f826a03a2011c01900ae013c058800d014900462b3857706ca008c0e880108047074406b8081019a072c4e88a150c4e008c53d403f821205244f284c3026a16742bf8b9d080100ee2748062805300e400b402589ce018a006c00d01c600a4012807307c90096014800d07da023c014800d169e00fc33b8089012a2f0c03184e903d6127c23485d7025e00943108b2f0182024c0e7819701aa016402d80a10089009601d8025028a31744c540a1825605646b78a2707da0542047c029001a038c04740979496084c551408f800e30bc1f2403f805200340718579007e04c41f28d6f011201cc5a78007185d01561168872807f00a41f6800c805300a401f800d01c615e408281b900e60f9a014c105007e15d42bc800d01c600a40dc83e7163e199400a822501a2)) (q (ReplayFast.packedGroup 5 0xc45688601003500fe024889a807b02d4516400b8082005401e400980160022000c001001100a601f80088007000c34e4005800a00a2024c00900062532023c0030fa1010e002800303610106001818b001100f600180bb001100ee0018050806f01840044035826a08c2019c003018d00c60018120805b001467c4027800a04d41ee40259a0e0022011c0c900110086002807e803f02b4004401d8006224a00dc0031105006600188a0802f000c4234015847e0022008c135009601340bb4009800a1d7401a8003000a004400480450ed21d4c63682350eb61d5c00180050ed22b9c00f40118006001400487690ec2004417e830908ba1d8a008c003000a1da411a8756801304d40b080110006001400a8127001210243b480b505761d8c11d8d2302ce1ab41a18afa801304c400280530e82005415d8008802300140084015800a1d72007c0030bd1003609a813680070054007800d0212000c44388a30292227400b801902e615cc4328c4910761c2c00d4019977a1a6c6248ac9107611dc30089a310c9005e08880db0a8e24ec4f5400f826a005c09a801d0006008c022801902c23124010800f0f75008e08480250a8e008c5194025803a0af4682400f802a006c115800500061a94061800e804302c4624814907c60fac1f68135000a042400d8b1f05420af42278547019628cc01b89c6803b04d40068109003a006409b8895111e0aec257401d801a000c3e1801500c20034001897b0576287c16281c703a6073412b8a19145a2854119823909ae06ac07f8ca4802b0014006875b000a1d7400280030e82042400a8c4905fa052400e82bb000a053a00ec7331085005e098815e802b0014084876a801b16ac09a8015002e007451a8149056209f408486cd0afa00840b0802507f6003401c8061066e28840b1897c801b005400e8c6d002e09f400185070b7e006c16280fb013600340214025826a05840a480250a0e09640354025866e020a010c1490212005400b801d146a09f42be86cd18da0ac417b8409024e0fac1f7802109ee1a5417280af0136010c0068884804300ec1b481b8803b04d400a82b10212000c0228161081216ac0a487cd04121f4a00bc00502121dac00a82e501f6006a00ac5ab002a052444e4015877209f40848a350afa00542c48a32802b0424451400d800a04d40bc82d905a20b5c0ab8003032e01d4535869301aa00b40234009800a0bf4004400b88e6152c005844117be20ec00688648003226c11e81670bf21abc32d8631070a177c5848ad30882169c16682c7059620ec432815d0002011444e8aeb10ee036c106400f807602dc01e400d8152) (q (ReplayFast.packedGroup 3 0x11c09e83e506f2000c18087810f95000e00080471022085440640018002046c0a08003007200dc098802712f9000e0068001801e000c00288990032226c0008008800b001400180150172312400e85ab146a002c0bd802f000e00d2002c01b0009000e0a080110006004c44e887701b616340de8b6e8027050415d8c491009004600d883b000b005400b40039892060c1778141004600ac0088021005a001408b801f0032000c00e801305fa00a42d5860919d9007e01e801f03a60672011c03712f5007e2eb839c8037008c00c803f004600945648641003e33ec00e8ac50a9205b401d8b010035008e011803e8037) (ReplayFast.packedGroup 1 0x19800100a6010c02980030002006c02380150fb1000e01783090152000402980450162))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19659 : (runProg 6 (evenMask 217) (s19659,get4 s19659 0) p19659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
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
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s19659 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4975,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1141,(R (R Z7270 u40 40) u104 104),Z1141,Z1141⟩,(R u107 Z2238 107),Z3413⟩,⟨⟨(R u65 Z221 65),(R (R Z5122 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R (R Z7744 u40 40) u104 104),Z1369,Z1369⟩,(R (R Z2456 u40 40) u64 64),Z3816⟩,⟨⟨Z488,Z5427,Z488,Z488⟩,(R u63 (R u29 Z1566 29) 63),(R u84 Z2664 84),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6810 u40 40) u104 104),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z1917 109),(R u113 Z2928 113),Z4804⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5014,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),(R (R Z7437 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u107 Z2269 107),Z3500⟩,⟨⟨Z296,(R (R (R Z5144 u14 14) u78 78) u96 96),Z296,Z296⟩,⟨Z1410,(R (R Z7803 u40 40) u104 104),Z1410,Z1410⟩,(R u113 Z2512 113),Z3876⟩,⟨⟨Z539,(R Z5537 u96 96),Z539,Z539⟩,Z1723,Z2755,Z4239⟩,⟨⟨Z927,(R (R Z6861 u40 40) u104 104),Z927,Z927⟩,(R Z1976 u104 104),(R Z2995 u124 124),(R (R Z4851 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R Z1224 u20 20) 24),Z7547,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3614⟩,⟨⟨Z343,(R (R (R Z5170 u14 14) u78 78) u103 103),Z343,Z343⟩,(R u84 Z1447 84),(R u113 Z2549 113),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z565,Z5610,Z565,Z565⟩,Z1765,Z2783,(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z988,(R (R Z7045 u40 40) u104 104),Z988,Z988⟩,Z2157,(R u60 Z3067 60),(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5102 u14 14) u78 78),Z159,Z159⟩,⟨Z1328,(R (R Z7707 u40 40) u104 104),Z1328,Z1328⟩,(R u109 Z2357 109),Z3710⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5235,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u29 Z1501 29),(R u49 Z2591 49),(R (R Z4143 u14 14) u78 78)⟩,⟨⟨(R Z612 u80 80),(R Z5766 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1838,(R (R Z2837 u103 103) u127 127),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2187,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4983 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u88 88),Z7323,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2242,Z3437⟩,⟨⟨(R Z244 u77 77),(R (R Z5128 u14 14) u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1382,(R (R Z7769 u40 40) u104 104),Z1382,Z1382⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3830⟩,⟨⟨Z500,Z5441,Z500,Z500⟩,(R u93 Z1590 93),(R Z2675 u124 124),(R (R Z4175 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6839,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1946 u40 40),(R u60 Z2958 60),Z4811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5029 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u107 Z2275 107),Z3547⟩,⟨⟨Z300,(R (R Z5150 u14 14) u78 78),Z300,Z300⟩,⟨Z1414,(R (R Z7808 u40 40) u104 104),Z1414,Z1414⟩,(R u113 Z2516 113),Z3881⟩,⟨⟨Z544,(R Z5559 u103 103),Z544,Z544⟩,Z1736,Z2768,Z4354⟩,⟨⟨(R Z957 u20 20),(R (R Z6935 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z2001 u40 40),(R u63 (R u60 Z3000 60) 63),(R Z4868 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5071 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z7605 u40 40) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2318 109),Z3619⟩,⟨⟨(R Z351 u103 103),(R (R Z5183 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u29 Z1469 29),(R u113 Z2553 113),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z579,(R (R Z5655 u96 96) u103 103),Z579,Z579⟩,(R u107 Z1811 107),Z2787,Z4739⟩,⟨⟨(R u84 Z1024 84),(R (R Z7075 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2162,(R (R u60 Z3075 60) u64 64),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5106 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1335,Z7712,Z1335,Z1335⟩,(R u109 Z2363 109),Z3735⟩,⟨⟨(R u65 Z434 65),Z5253,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1507 29),(R u113 Z2605 113),(R (R (R Z4148 u14 14) u78 78) u96 96)⟩,⟨⟨(R Z616 u80 80),Z5848,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1859,Z2841,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u107 Z2222 107),(R u128 (R (R (R Z3312 u96 96) u124 124) u127 127) 128),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4994 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1154 24),(R (R Z7374 u40 40) u104 104),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u60 Z2256 60),Z3464⟩,⟨⟨Z277,(R (R Z5133 u14 14) u78 78),Z277,Z277⟩,⟨Z1388,(R (R Z7773 u40 40) u104 104),Z1388,Z1388⟩,(R (R Z2483 u80 80) u104 104),Z3860⟩,⟨⟨(R Z508 u78 78),Z5479,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2719 113),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨(R Z905 u20 20),(R (R Z6848 u40 40) u104 104),(R Z905 u20 20),(R Z905 u20 20)⟩,Z1960,Z2979,Z4821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1205 24),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2283,Z3564⟩,⟨⟨Z315,(R (R (R Z5157 u14 14) u78 78) u103 103),Z315,Z315⟩,⟨(R u60 Z1420 60),Z7821,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2521 113),Z3885⟩,⟨⟨(R u107 Z548 107),(R Z5587 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1753,Z2773,Z4415⟩,⟨⟨(R u84 Z967 84),Z6952,(R u84 Z967 84),(R u84 Z967 84)⟩,(R u109 Z2115 109),(R (R Z3047 u124 124) u127 127),(R Z4878 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5091 u14 14) u78 78) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R (R Z7609 u40 40) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2329,Z3639⟩,⟨⟨(R u24 Z356 24),Z5210,(R u24 Z356 24),(R u24 Z356 24)⟩,(R u93 Z1484 93),(R u113 Z2557 113),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R Z590 u16 16),(R Z5710 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1821,(R u63 Z2801 63),Z4749⟩,⟨⟨(R u84 Z1031 84),Z7100,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2175,(R (R Z3181 u61 61) u64 64),(R (R Z4917 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5111 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1354,Z7721,Z1354,Z1354⟩,(R u45 Z2386 45),Z3758⟩,⟨⟨(R u65 Z447 65),(R Z5266 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1535 93),(R u113 Z2615 113),(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z6764 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R Z1867 u104 104),(R (R Z2861 u40 40) u64 64),Z4771⟩,⟨⟨(R u24 Z1099 24),Z7239,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u107 Z2229 107),(R u128 (R (R Z3316 u96 96) u124 124) 128),Z4964⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5005 u96 96),Z35,Z35⟩,⟨Z1186,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z1186,Z1186⟩,Z2260,Z3491⟩,⟨⟨Z289,(R (R (R Z5139 u14 14) u78 78) u96 96),Z289,Z289⟩,⟨Z1406,(R (R Z7798 u40 40) u104 104),Z1406,Z1406⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨Z513,(R Z5521 u96 96),Z513,Z513⟩,(R u113 (R u65 Z1695 65) 113),Z2748,Z4216⟩,⟨⟨(R u84 Z921 84),(R (R Z6857 u40 40) u104 104),(R u84 Z921 84),(R u84 Z921 84)⟩,(R Z1971 u104 104),Z2991,(R Z4830 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5061 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1215 24),(R (R Z7471 u16 16) u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u45 Z2298 45),Z3575⟩,⟨⟨Z331,(R (R Z5163 u14 14) u78 78),Z331,Z331⟩,(R u60 Z1429 60),(R u49 Z2529 49),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z555,(R (R Z5600 u96 96) u103 103),Z555,Z555⟩,Z1760,Z2778,Z4507⟩,⟨⟨(R u84 Z971 84),(R (R Z7009 u40 40) u104 104),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2136,(R u60 Z3060 60),Z4899⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5095 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1316,Z7695,Z1316,Z1316⟩,(R u45 Z2334 45),Z3680⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5224 u96 96),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1490 93),(R u49 Z2586 49),(R (R Z4136 u14 14) u78 78)⟩,⟨⟨Z600,(R (R Z5727 u96 96) u103 103),Z600,Z600⟩,Z1828,Z2820,(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z7146 u40 40) u104 104),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z2182,(R u128 Z3198 128),(R Z4926 u96 96)⟩⟩,⟨⟨⟨Z185,(R (R Z5117 u14 14) u78 78),Z185,Z185⟩,⟨Z1358,Z7735,Z1358,Z1358⟩,(R u109 (R u107 Z2409 107) 109),Z3764⟩,⟨⟨(R Z482 u14 14),(R Z5288 u103 103),(R Z482 u14 14),(R Z482 u14 14)⟩,(R u29 Z1555 29),(R u60 Z2642 60),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z6782 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1871,(R u128 Z2877 128),Z4780⟩,⟨⟨Z1114,(R (R Z7257 u40 40) u104 104),Z1114,Z1114⟩,(R u107 Z2233 107),Z3335,Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4977,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),(R (R Z7296 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u107 Z2239 107),Z3417⟩,⟨⟨(R u65 Z226 65),(R (R Z5123 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,(R (R Z7745 u40 40) u104 104),Z1370,Z1370⟩,(R (R Z2457 u16 16) u40 40),Z3818⟩,⟨⟨Z489,(R Z5432 u96 96),Z489,Z489⟩,(R u29 Z1567 29),(R u84 Z2667 84),(R (R Z4171 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6829,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1920 u103 103),(R Z2942 u125 125),(R Z4805 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),(R (R Z7438 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u107 Z2270 107),Z3505⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5146 u14 14) u78 78) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1411,(R (R Z7804 u40 40) u104 104),Z1411,Z1411⟩,(R u113 Z2513 113),Z3878⟩,⟨⟨Z541,(R Z5538 u96 96),Z541,Z541⟩,Z1727,Z2757,Z4314⟩,⟨⟨Z928,Z6863,Z928,Z928⟩,Z1996,(R Z2996 u124 124),(R Z4852 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5066 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R (R Z7580 u40 40) u104 104),Z1254,Z1254⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨(R Z348 u103 103),(R (R Z5173 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u84 Z1453 84),(R u113 Z2550 113),(R (R Z4051 u14 14) u78 78)⟩,⟨⟨Z567,Z5612,Z567,Z567⟩,(R Z1791 u43 43),Z2784,Z4734⟩,⟨⟨(R u84 Z1017 84),(R (R Z7068 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2159,(R u60 Z3068 60),(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5103 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1329,(R (R Z7708 u40 40) u104 104),Z1329,Z1329⟩,(R u109 Z2358 109),Z3715⟩,⟨⟨Z406,Z5240,Z406,Z406⟩,(R u29 Z1502 29),(R u113 Z2602 113),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R Z613 u80 80),Z5772,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1847,(R (R Z2838 u103 103) u127 127),(R (R (R Z4760 u14 14) u78 78) u103 103)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7180 u40 40) u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u107 Z2217 107),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4986,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1146,(R (R Z7324 u40 40) u104 104),Z1146,Z1146⟩,Z2253,Z3460⟩,⟨⟨Z247,(R (R Z5129 u14 14) u78 78),Z247,Z247⟩,⟨Z1383,(R (R Z7770 u40 40) u104 104),Z1383,Z1383⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3854⟩,⟨⟨Z501,Z5447,Z501,Z501⟩,(R u93 Z1591 93),(R u49 Z2682 49),(R (R Z4176 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6840 u40 40) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1948 u40 40),(R u60 Z2959 60),(R Z4815 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5031 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z1200,Z1200⟩,(R u107 Z2277 107),Z3555⟩,⟨⟨Z308,(R (R Z5152 u14 14) u78 78),Z308,Z308⟩,⟨Z1416,(R (R Z7809 u40 40) u104 104),Z1416,Z1416⟩,(R u113 Z2517 113),Z3882⟩,⟨⟨(R u107 Z545 107),(R Z5562 u103 103),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1737,Z2769,Z4372⟩,⟨⟨(R Z958 u20 20),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R Z958 u20 20),(R Z958 u20 20)⟩,(R Z2002 u40 40),(R u63 (R u60 Z3006 60) 63),Z4872⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5088 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),(R (R Z7606 u40 40) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2319 109),Z3620⟩,⟨⟨(R Z352 u103 103),(R (R Z5185 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u29 Z1473 29),(R u113 Z2554 113),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨Z580,(R Z5658 u96 96),Z580,Z580⟩,(R Z1814 u103 103),(R u63 Z2795 63),(R Z4740 u96 96)⟩,⟨⟨(R u84 Z1025 84),(R (R Z7077 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2164,(R (R u60 Z3077 60) u64 64),(R (R (R Z4913 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1345,Z7715,Z1345,Z1345⟩,Z2382,Z3737⟩,⟨⟨(R u65 Z440 65),Z5254,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1509 29),(R u113 Z2612 113),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨(R Z617 u80 80),(R (R Z6723 u40 40) u104 104),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1864,(R u24 Z2844 24),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z7199 u16 16) u80 80),Z1095,Z1095⟩,(R u107 Z2223 107),(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4997,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1155 24),(R (R Z7400 u16 16) u80 80),(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2257,Z3465⟩,⟨⟨Z283,(R (R Z5134 u14 14) u78 78),Z283,Z283⟩,⟨Z1392,(R (R Z7774 u40 40) u104 104),Z1392,Z1392⟩,(R u49 Z2505 49),Z3861⟩,⟨⟨(R Z510 u78 78),(R Z5483 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2731 u125 125),Z4200⟩,⟨⟨(R Z906 u20 20),Z6849,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1967,Z2982,Z4822⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5058 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1209 24),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2286,Z3566⟩,⟨⟨Z320,(R (R Z5158 u14 14) u78 78),Z320,Z320⟩,⟨(R u60 Z1423 60),Z7830,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2522,Z3886⟩,⟨⟨Z550,(R Z5590 u103 103),Z550,Z550⟩,Z1755,Z2774,Z4424⟩,⟨⟨(R u84 Z968 84),(R (R Z6984 u40 40) u104 104),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u109 Z2116 109),(R u60 Z3054 60),(R Z4879 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5092 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),Z7614,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2330 45),Z3649⟩,⟨⟨(R u24 Z359 24),(R Z5211 u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,(R u93 Z1485 93),(R u113 Z2558 113),(R (R Z4133 u14 14) u78 78)⟩,⟨⟨(R Z591 u16 16),(R Z5712 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1822,(R u63 Z2807 63),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R u84 Z1035 84),(R (R Z7129 u40 40) u104 104),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2176,(R (R Z3182 u61 61) u64 64),(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5113 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1355,Z7730,Z1355,Z1355⟩,(R u63 (R u45 Z2396 45) 63),Z3759⟩,⟨⟨(R Z455 u77 77),Z5272,(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R Z1552 u78 78) u96 96),(R u113 Z2616 113),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z767,Z6766,Z767,Z767⟩,Z1868,Z2867,Z4772⟩,⟨⟨(R u24 Z1107 24),Z7244,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u107 Z2230 107),Z3325,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5007 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,(R (R Z7419 u16 16) u80 80),Z1191,Z1191⟩,(R u60 Z2261 60),Z3493⟩,⟨⟨Z292,(R (R (R (R Z5140 u14 14) u78 78) u96 96) u103 103),Z292,Z292⟩,⟨Z1407,(R (R Z7799 u40 40) u104 104),Z1407,Z1407⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨Z517,(R Z5524 u103 103),Z517,Z517⟩,(R u113 (R u65 Z1701 65) 113),Z2749,(R Z4223 u103 103)⟩,⟨⟨(R u84 Z922 84),(R (R Z6858 u40 40) u104 104),(R u84 Z922 84),(R u84 Z922 84)⟩,(R Z1972 u104 104),Z2992,Z4831⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5062 u14 14) u78 78) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1216 24),(R (R Z7476 u16 16) u80 80),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u45 Z2299 45),Z3589⟩,⟨⟨Z332,(R (R (R Z5165 u14 14) u78 78) u103 103),Z332,Z332⟩,(R u60 Z1432 60),(R u49 Z2530 49),Z3990⟩,⟨⟨(R u107 Z556 107),(R Z5601 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1761,Z2780,(R Z4538 u96 96)⟩,⟨⟨Z979,(R (R Z7010 u40 40) u104 104),Z979,Z979⟩,Z2144,(R u60 Z3061 60),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5097 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1321,(R (R Z7697 u40 40) u104 104),Z1321,Z1321⟩,(R u45 Z2335 45),Z3682⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5230,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u93 Z1493 93),(R u49 Z2587 49),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z605,(R Z5733 u96 96),Z605,Z605⟩,Z1832,(R (R Z2834 u103 103) u127 127),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z7147 u40 40) u104 104),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,Z2183,(R u128 Z3199 128),Z4928⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5118 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1359,(R (R Z7741 u40 40) u104 104),Z1359,Z1359⟩,(R u109 Z2412 109),Z3771⟩,⟨⟨Z483,Z5296,Z483,Z483⟩,(R u29 Z1556 29),(R u60 Z2645 60),(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u45 Z1873 45),(R (R Z2889 u88 88) u104 104),Z4799⟩,⟨⟨Z1127,(R (R Z7265 u40 40) u104 104),Z1127,Z1127⟩,(R u107 Z2235 107),Z3339,(R Z4971 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4979,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u107 Z2240 107),Z3424⟩,⟨⟨(R u65 Z227 65),(R (R Z5125 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R (R Z7746 u40 40) u104 104),Z1380,Z1380⟩,(R (R Z2458 u16 16) u64 64),Z3823⟩,⟨⟨Z495,(R Z5435 u103 103),Z495,Z495⟩,(R u63 (R u29 Z1568 29) 63),(R u84 Z2670 84),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6830,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1924,Z2946,Z4806⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5021 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1197 u88 88),(R (R Z7439 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u107 Z2272 107),Z3545⟩,⟨⟨(R Z298 u78 78),(R (R Z5148 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1412,(R (R Z7805 u40 40) u104 104),Z1412,Z1412⟩,(R u113 Z2514 113),Z3879⟩,⟨⟨(R u107 Z542 107),Z5549,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1729,Z2763,(R Z4326 u96 96)⟩,⟨⟨Z934,(R (R Z6886 u16 16) u80 80),Z934,Z934⟩,(R Z1998 u40 40),(R Z2998 u124 124),(R Z4855 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5068 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),(R (R Z7589 u40 40) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2314 109),Z3616⟩,⟨⟨(R Z349 u103 103),(R (R Z5174 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1462 u96 96) u124 124),(R u113 Z2551 113),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z569,Z5615,Z569,Z569⟩,(R u107 Z1799 107),Z2785,Z4737⟩,⟨⟨(R u84 Z1018 84),(R (R Z7069 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2160,(R u60 Z3072 60),(R (R (R Z4910 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5104 u14 14) u78 78) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1330,(R (R Z7709 u40 40) u104 104),Z1330,Z1330⟩,(R u109 Z2360 109),Z3726⟩,⟨⟨(R u1 Z408 1),Z5242,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1504 29),(R u113 Z2603 113),(R (R (R Z4146 u14 14) u78 78) u96 96)⟩,⟨⟨(R Z614 u80 80),(R Z5789 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1854,(R (R Z2839 u103 103) u127 127),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u107 Z2219 107),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4991 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),(R (R Z7354 u40 40) u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u60 Z2254 60),Z3462⟩,⟨⟨Z263,(R (R (R Z5130 u14 14) u78 78) u103 103),Z263,Z263⟩,⟨Z1384,(R (R Z7771 u40 40) u104 104),Z1384,Z1384⟩,(R u128 Z2467 128),Z3858⟩,⟨⟨(R Z506 u78 78),(R Z5457 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u93 Z1593 93),(R u113 Z2708 113),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6841,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1956,(R u60 Z2962 60),Z4817⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5032 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1203 24),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2279,Z3559⟩,⟨⟨Z309,(R (R Z5153 u14 14) u78 78),Z309,Z309⟩,⟨(R u60 Z1417 60),(R (R Z7813 u40 40) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2518 113),Z3883⟩,⟨⟨Z546,(R Z5564 u103 103),Z546,Z546⟩,Z1749,Z2770,Z4375⟩,⟨⟨(R Z959 u20 20),(R (R Z6941 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2003,(R u107 Z3041 107),Z4874⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5089 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R (R Z7607 u40 40) u104 104),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2322 109),Z3632⟩,⟨⟨Z353,(R (R Z5188 u14 14) u78 78),Z353,Z353⟩,(R u29 Z1477 29),(R u113 Z2555 113),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z581,(R Z5659 u96 96),Z581,Z581⟩,Z1818,(R u63 Z2796 63),Z4741⟩,⟨⟨(R u84 Z1029 84),(R (R Z7078 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2170,(R (R u60 Z3078 60) u64 64),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z5108 u14 14) u78 78),Z176,Z176⟩,⟨Z1349,Z7716,Z1349,Z1349⟩,(R u45 Z2384 45),Z3739⟩,⟨⟨(R u65 Z441 65),(R Z5259 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1531 93),(R u113 Z2613 113),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z724,(R (R Z6749 u16 16) u80 80),Z724,Z724⟩,(R Z1865 u104 104),(R u24 Z2847 24),Z4769⟩,⟨⟨(R u24 Z1096 24),Z7216,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u107 Z2224 107),(R u128 (R (R Z3314 u96 96) u127 127) 128),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5003 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1158 24),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u60 Z2258 60),Z3488⟩,⟨⟨Z285,(R (R Z5136 u14 14) u78 78),Z285,Z285⟩,⟨Z1394,Z7776,Z1394,Z1394⟩,(R u113 Z2506 113),Z3864⟩,⟨⟨(R Z511 u78 78),(R Z5486 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u49 (R u1 Z1678 1) 49),Z2734,Z4204⟩,⟨⟨(R Z907 u20 20),Z6850,(R Z907 u20 20),(R Z907 u20 20)⟩,Z1968,Z2989,Z4824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5059 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1210 24),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R Z2294 u124 124),Z3570⟩,⟨⟨Z328,(R (R Z5160 u14 14) u78 78),Z328,Z328⟩,⟨Z1425,Z7840,Z1425,Z1425⟩,(R u49 Z2526 49),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R u107 Z551 107),Z5593,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1756,Z2775,(R Z4440 u103 103)⟩,⟨⟨(R u84 Z969 84),(R (R Z6993 u40 40) u104 104),(R u84 Z969 84),(R u84 Z969 84)⟩,(R u109 (R u107 Z2121 107) 109),(R u60 Z3055 60),(R Z4881 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5093 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1304,Z7688,Z1304,Z1304⟩,(R u45 Z2331 45),Z3672⟩,⟨⟨(R u24 Z365 24),Z5215,(R u24 Z365 24),(R u24 Z365 24)⟩,(R u93 Z1486 93),Z2575,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z593,(R (R Z5717 u96 96) u103 103),Z593,Z593⟩,Z1826,Z2810,(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z7137 u40 40) u104 104),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z2177,(R Z3183 u61 61),Z4922⟩⟩,⟨⟨⟨Z182,(R (R Z5115 u14 14) u78 78),Z182,Z182⟩,⟨Z1356,(R (R Z7733 u40 40) u104 104),Z1356,Z1356⟩,(R u45 Z2397 45),Z3762⟩,⟨⟨Z459,Z5283,Z459,Z459⟩,Z1553,(R u113 Z2617 113),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z6770,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1869 u104 104),(R u128 Z2868 128),(R Z4773 u96 96)⟩,⟨⟨(R u24 Z1108 24),Z7246,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u107 Z2231 107),Z3331,(R Z4968 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5008 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1192,(R (R Z7434 u16 16) u80 80),Z1192,Z1192⟩,(R u60 Z2262 60),Z3495⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5141 u14 14) u78 78) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1408,(R (R Z7800 u40 40) u104 104),Z1408,Z1408⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨Z518,Z5527,Z518,Z518⟩,(R u113 (R u65 Z1704 65) 113),Z2750,(R Z4224 u103 103)⟩,⟨⟨(R u84 Z923 84),(R (R Z6859 u40 40) u104 104),(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z1973 u104 104),(R Z2993 u124 124),Z4836⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5063 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1217 24),(R (R Z7479 u16 16) u80 80),(R u24 Z1217 24),(R u24 Z1217 24)⟩,(R u45 Z2302 45),Z3591⟩,⟨⟨Z334,(R (R (R Z5167 u14 14) u78 78) u103 103),Z334,Z334⟩,(R u84 Z1441 84),(R u49 Z2531 49),(R Z4006 u96 96)⟩,⟨⟨(R u107 Z557 107),(R Z5603 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1762,Z2781,(R Z4623 u103 103)⟩,⟨⟨Z980,(R (R Z7011 u40 40) u104 104),Z980,Z980⟩,Z2150,(R u60 Z3062 60),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5098 u14 14) u78 78),Z141,Z141⟩,⟨Z1322,(R (R Z7705 u40 40) u104 104),Z1322,Z1322⟩,(R u45 Z2337 45),Z3684⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5231,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u49 Z2588 49),(R (R Z4139 u14 14) u78 78)⟩,⟨⟨Z606,(R Z5736 u96 96),Z606,Z606⟩,Z1833,(R Z2835 u127 127),(R (R (R Z4757 u14 14) u78 78) u96 96)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z7149 u40 40) u104 104),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z2184,(R Z3209 u125 125),(R Z4929 u103 103)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1360,(R (R Z7742 u40 40) u104 104),Z1360,Z1360⟩,(R u109 (R u107 Z2421 107) 109),Z3773⟩,⟨⟨(R Z484 u14 14),(R Z5420 u96 96),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u63 (R u29 Z1557 29) 63),Z2660,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R Z776 u77 77),(R (R Z6786 u16 16) u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u109 Z1905 109),(R u113 Z2921 113),Z4800⟩,⟨⟨Z1131,(R (R Z7266 u40 40) u104 104),Z1131,Z1131⟩,(R u107 Z2236 107),Z3352,Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4980 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),(R (R Z7300 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u107 Z2241 107),Z3432⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5127 u14 14) u78 78) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,Z7748,Z1381,Z1381⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3826⟩,⟨⟨Z499,Z5436,Z499,Z499⟩,(R u63 (R u29 Z1569 29) 63),(R u84 Z2673 84),(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6831 u40 40) u104 104),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1943,(R u60 Z2957 60),Z4809⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5027,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u107 Z2273 107),Z3546⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1413,(R (R Z7806 u40 40) u104 104),Z1413,Z1413⟩,(R u113 Z2515 113),Z3880⟩,⟨⟨Z543,Z5557,Z543,Z543⟩,Z1730,Z2764,(R Z4338 u103 103)⟩,⟨⟨Z936,(R (R Z6932 u16 16) u80 80),Z936,Z936⟩,(R Z1999 u40 40),Z2999,Z4863⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5069 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1278,(R (R Z7597 u40 40) u104 104),Z1278,Z1278⟩,(R u109 Z2315 109),Z3618⟩,⟨⟨(R Z350 u103 103),(R (R Z5176 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u29 Z1468 29),(R u113 Z2552 113),(R Z4091 u103 103)⟩,⟨⟨Z574,Z5636,Z574,Z574⟩,(R u107 Z1800 107),Z2786,Z4738⟩,⟨⟨(R u84 Z1023 84),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2161,(R (R u60 Z3074 60) u64 64),(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,(R (R Z5105 u14 14) u78 78),Z172,Z172⟩,⟨Z1333,(R (R Z7710 u40 40) u104 104),Z1333,Z1333⟩,(R u109 Z2361 109),Z3733⟩,⟨⟨(R u1 Z420 1),Z5245,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u29 Z1505 29),(R u113 Z2604 113),(R (R (R Z4147 u14 14) u78 78) u96 96)⟩,⟨⟨Z615,(R Z5794 u103 103),Z615,Z615⟩,Z1858,Z2840,(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u107 Z2220 107),(R u128 Z3304 128),(R Z4955 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4993,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z7372 u40 40) u104 104),Z1148,Z1148⟩,Z2255,Z3463⟩,⟨⟨Z276,(R (R Z5131 u14 14) u78 78),Z276,Z276⟩,⟨Z1385,(R (R Z7772 u40 40) u104 104),Z1385,Z1385⟩,(R u128 Z2473 128),Z3859⟩,⟨⟨(R Z507 u78 78),(R Z5460 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2713 113),(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z883,Z6842,Z883,Z883⟩,Z1957,Z2978,(R Z4818 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5034 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1204 24),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2281,Z3563⟩,⟨⟨Z310,(R (R Z5155 u14 14) u78 78),Z310,Z310⟩,⟨Z1419,Z7820,Z1419,Z1419⟩,(R u113 Z2519 113),Z3884⟩,⟨⟨(R u107 Z547 107),Z5568,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1751,Z2772,Z4404⟩,⟨⟨(R Z960 u20 20),(R (R Z6942 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 (R u107 Z2110 107) 109),(R u107 Z3045 107),(R Z4876 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5090 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),(R (R Z7608 u40 40) u104 104),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3633⟩,⟨⟨Z354,Z5208,Z354,Z354⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2556 113),(R (R Z4131 u14 14) u78 78)⟩,⟨⟨Z585,Z5667,Z585,Z585⟩,Z1820,Z2797,(R Z4743 u103 103)⟩,⟨⟨(R u84 Z1030 84),(R (R Z7099 u40 40) u104 104),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2171,Z3158,(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z5110 u14 14) u78 78),Z178,Z178⟩,⟨Z1353,Z7720,Z1353,Z1353⟩,(R u63 (R u45 Z2385 45) 63),Z3756⟩,⟨⟨(R u65 Z446 65),(R (R Z5260 u96 96) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1533 93),(R u113 Z2614 113),(R (R Z4154 u14 14) u78 78)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z6756 u40 40) u104 104),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z1866 u104 104),(R u24 Z2853 24),Z4770⟩,⟨⟨(R u24 Z1098 24),(R (R Z7219 u40 40) u104 104),(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u107 Z2225 107),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5004 u96 96) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R (R Z7406 u16 16) u80 80),Z1167,Z1167⟩,(R u60 Z2259 60),Z3489⟩,⟨⟨Z286,(R (R (R Z5138 u14 14) u78 78) u96 96),Z286,Z286⟩,⟨Z1396,(R (R Z7797 u40 40) u104 104),Z1396,Z1396⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨Z512,Z5514,Z512,Z512⟩,(R u49 (R u1 Z1679 1) 49),Z2743,Z4208⟩,⟨⟨(R u84 Z920 84),(R (R Z6856 u40 40) u104 104),(R u84 Z920 84),(R u84 Z920 84)⟩,Z1969,Z2990,(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5060 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1211 24),(R (R Z7468 u16 16) u80 80),(R u24 Z1211 24),(R u24 Z1211 24)⟩,(R u45 Z2297 45),Z3572⟩,⟨⟨Z329,(R (R Z5161 u14 14) u78 78),Z329,Z329⟩,(R u60 Z1426 60),(R u49 Z2528 49),(R (R Z3979 u14 14) u78 78)⟩,⟨⟨(R u107 Z554 107),(R Z5599 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1759,Z2776,Z4444⟩,⟨⟨(R u84 Z970 84),(R (R Z7001 u40 40) u104 104),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u109 (R u107 Z2122 107) 109),(R u60 Z3056 60),Z4887⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R (R Z7689 u40 40) u104 104),Z1307,Z1307⟩,(R u45 Z2332 45),Z3677⟩,⟨⟨Z380,Z5217,Z380,Z380⟩,(R u93 Z1489 93),(R u49 Z2579 49),(R (R Z4135 u14 14) u78 78)⟩,⟨⟨Z594,(R (R Z5725 u96 96) u103 103),Z594,Z594⟩,Z1827,Z2817,(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z7145 u40 40) u104 104),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,Z2180,(R u128 Z3195 128),Z4923⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5116 u14 14) u78 78) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1357,Z7734,Z1357,Z1357⟩,(R u63 (R u45 Z2398 45) 63),Z3763⟩,⟨⟨Z475,(R Z5287 u103 103),Z475,Z475⟩,(R u29 Z1554 29),Z2628,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z6771 u40 40) u104 104),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1870 u104 104),(R u128 Z2871 128),Z4779⟩,⟨⟨(R u24 Z1111 24),(R (R Z7249 u40 40) u104 104),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u107 Z2232 107),Z3333,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5010 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z1193,Z1193⟩,(R Z2264 u43 43),Z3498⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5143 u14 14) u78 78) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1409,(R (R Z7801 u40 40) u104 104),Z1409,Z1409⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨(R Z536 u43 43),(R (R Z5534 u96 96) u103 103),(R Z536 u43 43),(R Z536 u43 43)⟩,(R u113 (R u65 Z1705 65) 113),Z2754,Z4228⟩,⟨⟨Z926,(R (R Z6860 u40 40) u104 104),Z926,Z926⟩,(R Z1974 u104 104),(R Z2994 u124 124),(R Z4849 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5064 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1221 24),Z7520,(R u24 Z1221 24),(R u24 Z1221 24)⟩,(R u45 Z2303 45),Z3596⟩,⟨⟨Z340,(R (R (R Z5168 u14 14) u78 78) u103 103),Z340,Z340⟩,Z1442,(R u49 Z2532 49),Z4034⟩,⟨⟨Z559,(R Z5606 u96 96),Z559,Z559⟩,Z1763,Z2782,(R Z4643 u103 103)⟩,⟨⟨Z982,Z7017,Z982,Z982⟩,Z2156,(R u60 Z3066 60),(R (R Z4907 u14 14) u78 78)⟩⟩,⟨⟨⟨Z150,(R (R Z5100 u14 14) u78 78),Z150,Z150⟩,⟨Z1327,(R (R Z7706 u40 40) u104 104),Z1327,Z1327⟩,(R u109 Z2356 109),Z3708⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5233,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1500,(R u49 Z2590 49),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z607,(R Z5753 u103 103),Z607,Z607⟩,Z1834,(R Z2836 u103 103),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z1042,Z7154,Z1042,Z1042⟩,Z2185,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4930⟩⟩,⟨⟨⟨Z189,(R (R Z5120 u14 14) u78 78),Z189,Z189⟩,⟨Z1363,(R (R Z7743 u40 40) u104 104),Z1363,Z1363⟩,Z2435,Z3813⟩,⟨⟨(R Z485 u14 14),(R Z5423 u103 103),(R Z485 u14 14),(R Z485 u14 14)⟩,(R u29 Z1565 29),(R u84 Z2661 84),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z1906 109),(R u113 Z2927 113),(R Z4802 u96 96)⟩,⟨⟨Z1140,(R (R Z7267 u40 40) u104 104),Z1140,Z1140⟩,(R u107 Z2237 107),Z3357,Z4974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19659 ok19659)
