import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20498 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 963853889584152600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 90169349013516) (lf 100616656707719) (lf 100616656707719)) (lf 13758980237) (lf 3178773)) (node (node (lf 7379454317793767399558) (lf 94568603549726) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049777679) (lf 129754720993336) (lf 61026049777679) (lf 61026049777679)) (lf 778315) (lf 3490135)) (node (node (lf 79724190736521) (lf 95669054717996) (lf 79724190736521) (lf 79724190736521)) (lf 9076626847213796245654) (lf 6912794663) (lf 918823944785068062)) (node (node (lf 1261038683667202056) (lf 864791190456238134) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 12819292319) (lf 202317723697256) (lf 6420169578360718196752))) (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 90169483231246) (lf 57728185999399) (lf 57728185999399)) (lf 1071978770662473870) (lf 3473695)) (node (node (lf 42334217805837) (lf 7379562407478526738462) (lf 42334217805837) (lf 42334217805837)) (lf 12282388627) (lf 1810637) (lf 3457393)) (node (node (lf 46732801155093) (lf 918828888426643500) (lf 46732801155093) (lf 46732801155093)) (lf 31339638497305) (lf 7047028777) (lf 11543273516)) (node (node (lf 10537304204) (lf 918839883542921280) (lf 10537304204) (lf 10537304204)) (lf 1614019) (lf 7852679253) (lf 7379472327789397770256))) (node (node (node (lf 2617319431) (lf 810733701276532764) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 135250937036836) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14430134419) (lf 3522869)) (node (node (lf 7526974222789667537028) (lf 8855401012569777553438) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 134702591025301) (lf 876645) (lf 878294295977984016)) (node (node (lf 1237015) (lf 105564793733166) (lf 1237015) (lf 1237015)) (lf 864792845495992488) (lf 62129722712109) (lf 12215148598)) (node (node (lf 1351843) (lf 13690994764) (lf 1351843) (lf 1351843)) (lf 12027736542807803314182) (lf 135805928128694) (lf 900799096754339856))) (node (node (node (lf 40133852274697) (lf 10469769244) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 135252279214136) (lf 59926403915789) (lf 59926403915789)) (lf 16577650887) (lf 3547567)) (node (node (lf 96217938927759) (lf 7527136365566029725736) (lf 96217938927759) (lf 96217938927759)) (lf 93696104703966975552176150) (lf 8929278100447367282850) (lf 878294296783290396)) (node (node (lf 118207768879239) (lf 819754094670823476) (lf 118207768879239) (lf 118207768879239)) (lf 4362575917) (lf 15906676909) (lf 688195)) (node (node (lf 125906229502117) (lf 101164197019656) (lf 125906229502117) (lf 125906229502117)) (lf 1646729) (lf 3162371) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 6198817663272125448220) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 108861046964236) (lf 127005875364007) (lf 127005875364007)) (lf 130305886822541) (lf 3408153)) (node (node (lf 11476770955) (lf 783713203023888414) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 8560172056890246201400) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810643) (lf 3408225)) (node (node (lf 10109185075051545919507) (lf 98967589650476) (lf 10109185075051545919507) (lf 10109185075051545919507)) (lf 35737953558581) (lf 15638257831) (lf 10940039198)) (node (node (lf 10268893321) (lf 918834385984782390) (lf 10268893321) (lf 10268893321)) (lf 1441187619047702584) (lf 16175194345) (lf 702640712344371216))) (node (node (node (lf 4630814725) (lf 774704903452196892) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 134149948997646) (lf 57727112224777) (lf 57727112224777)) (lf 1974473) (lf 3227941)) (node (node (lf 112710479093899) (lf 864777996316704798) (lf 112710479093899) (lf 112710479093899)) (lf 1482805) (lf 6510338135) (lf 3252619)) (node (node (lf 86321931657363) (lf 117659287601196) (lf 86321931657363) (lf 86321931657363)) (lf 4362543129) (lf 1080992019110461608) (lf 963877534318641198)) (node (node (lf 1288063580368977934) (lf 117660629778496) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1613893) (lf 16443547829) (lf 95667175669776))) (node (node (node (lf 9597689991) (lf 864776896805077020) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 135251071254566) (lf 1400875) (lf 1400875)) (lf 12544200348022960848916) (lf 3506487)) (node (node (lf 1171471) (lf 7527046293573482151976) (lf 1171471) (lf 1171471)) (lf 1098979476296319124) (lf 1925349) (lf 107212048072720)) (node (node (lf 47832447000599) (lf 7896125293534955274286) (lf 47832447000599) (lf 47832447000599)) (lf 516157) (lf 13429734148749317144620) (lf 12886237248)) (node (node (lf 1351717) (lf 16107044948) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 7986913337) (lf 79171280338960))) (node (node (node (lf 84122371432583) (lf 6715371534432717832222) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532865973856059404) (lf 91270471270436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 135804116164759) (lf 3342663)) (node (node (lf 10671480971) (lf 900812290893873192) (lf 10671480971) (lf 10671480971)) (lf 135802505339063) (lf 15906709733) (lf 864780749122306076)) (node (node (lf 100615985488007) (lf 864790090944610356) (lf 100615985488007) (lf 100615985488007)) (lf 4094009373) (lf 1957999) (lf 786467)) (node (node (lf 8412490009117514285188) (lf 135249057988616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7181279307) (lf 3293443) (lf 7084360455804573614104)))) (node (node (node (node (lf 1335431) (lf 711654508668895260) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 101164465455116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1958087) (lf 3375389)) (node (node (lf 1155085) (lf 7527082316872943042590) (lf 1155085) (lf 1155085)) (lf 8781505959233624260750) (lf 122060556353738) (lf 3514795)) (node (node (lf 12013723795) (lf 7527136367765052981292) (lf 12013723795) (lf 12013723795)) (lf 35737953558569) (lf 15503777959) (lf 878297596123529256)) (node (node (lf 12416393353) (lf 117659958689846) (lf 12416393353) (lf 12416393353)) (lf 175926223028280) (lf 1974505) (lf 711647911599128592))) (node (node (node (lf 13221568645) (lf 7084333436405832597532) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 101165002326036) (lf 101716168335525) (lf 101716168335525)) (lf 16174915729) (lf 3375405)) (node (node (lf 95118293082253) (lf 918821191039942686) (lf 95118293082253) (lf 95118293082253)) (lf 93091568025198314593337380) (lf 14967038111) (lf 3449251)) (node (node (lf 99516339658901) (lf 810743596881182766) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974297) (lf 7449976939) (lf 13087653934)) (node (node (lf 105014031999119) (lf 109957605916744) (lf 105014031999119) (lf 105014031999119)) (lf 97926681079912863791333380) (lf 7986896951) (lf 98965710602256))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 1900648) (lf 11745468587) (lf 11745468587)) (lf 1761367) (lf 3506491)) (node (node (lf 25840603766799) (lf 783718700582027304) (lf 25840603766799) (lf 25840603766799)) (lf 31339772698647) (lf 1925351) (lf 13087408144)) (node (node (lf 84023517546404981246148614) (lf 95663954755630) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 516139) (lf 15906726093) (lf 112163272949836)) (node (node (lf 88255274414894044227608610) (lf 16107044960) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 57729259970569) (lf 206716105719864) (lf 131951059927056))) (node (node (node (lf 110512261111941) (lf 7895963155152276619294) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739125925) (lf 127554355527716) (lf 130303739125925) (lf 130303739125925)) (lf 1753288) (lf 3490125)) (node (node (lf 11745222791) (lf 963862685006069800) (lf 11745222791) (lf 11745222791)) (lf 100617327796375) (lf 15906676901) (lf 107212853379100)) (node (node (lf 6715326495144419672198) (lf 918833286473154612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362592287) (lf 132507192058031) (lf 16107044931)) (node (node (lf 30239724216359) (lf 6789149491433807593480) (lf 30239724216359) (lf 30239724216359)) (lf 1925323) (lf 3514795) (lf 100065759117336)))) (node (node (node (node (lf 1597579) (lf 6346436651858344083484) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 90169483231246) (lf 31338833174565) (lf 31338833174565)) (lf 1958031) (lf 3490077)) (node (node (lf 42333143965709) (lf 98966650126366) (lf 42333143965709) (lf 42333143965709)) (lf 7717969971) (lf 6510321693) (lf 3211625)) (node (node (lf 46731190509587) (lf 7527172396562072010796) (lf 46731190509587) (lf 46731190509587)) (lf 3825655833) (lf 7584161893) (lf 783720904101576748)) (node (node (lf 1279072875734867988) (lf 7896107289032050409536) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 565315) (lf 16443662515) (lf 7379454313390888255504))) (node (node (node (lf 11074183301) (lf 783712103512260636) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 135249997512726) (lf 128105521160357) (lf 128105521160357)) (lf 5839167571) (lf 3506477)) (node (node (lf 112710479093893) (lf 86867861733406) (lf 112710479093893) (lf 112710479093893)) (lf 101716973740181) (lf 193520556818524) (lf 3219847)) (node (node (lf 810733705035423890) (lf 819750796135940142) (lf 810733705035423890) (lf 810733705035423890)) (lf 106115288703145) (lf 16040943787) (lf 12080144436)) (node (node (lf 122058542669966) (lf 963882476215369804) (lf 122058542669966) (lf 122058542669966)) (lf 8412634141899923931268) (lf 135805995245751) (lf 7527136352371890192400))) (node (node (node (lf 7305658333200028598407) (lf 112160655638556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 2015350) (lf 15772016811) (lf 15772016811)) (lf 16577650899) (lf 3440961)) (node (node (lf 9731956875) (lf 98967321215016) (lf 9731956875) (lf 9731956875)) (lf 65424633258007) (lf 1990891) (lf 10939990040)) (node (node (lf 87421443301511) (lf 11677728814) (lf 87421443301511) (lf 87421443301511)) (lf 1564843) (lf 16175177933) (lf 13690830915)) (node (node (lf 95119098552453) (lf 82472499068936) (lf 95119098552453) (lf 95119098552453)) (lf 13490512009) (lf 1941725) (lf 86871619387416))) (node (node (node (lf 110512261243017) (lf 7084324430306089467934) (lf 110512261243017) (lf 110512261243017)) (node (lf 129753983303820) (lf 135251071254566) (lf 129753983303820) (lf 129753983303820)) (lf 778333) (lf 3490133)) (node (node (lf 9346855575561) (lf 117659019165736) (lf 9346855575561) (lf 9346855575561)) (lf 135801968320663) (lf 1892455) (lf 13087506460)) (node (node (lf 1253401) (lf 12080382004) (lf 1253401) (lf 1253401)) (lf 12953575607) (lf 1080995317913796782) (lf 684626313834856464)) (node (node (lf 88859811120685952352403462) (lf 7305739390291907379208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12249052438445024641036) (lf 3457297) (lf 918817893310365720))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 91268860657676) (lf 127005875314855) (lf 127005875314855)) (lf 13758931085) (lf 3211543)) (node (node (lf 7379454317793767399556) (lf 6715398556030482104350) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 96218744414351) (lf 134152767569976) (lf 96218744414351) (lf 96218744414351)) (lf 680011) (lf 3391835)) (node (node (lf 9731940489) (lf 7084360466799689891884) (lf 9731940489) (lf 9731940489)) (lf 9076653869361651826838) (lf 16040927463) (lf 89620801552414)) (node (node (lf 84122774184073) (lf 105565330604086) (lf 84122774184073) (lf 84122774184073)) (lf 12819226783) (lf 132507192107241) (lf 6641530507245635469328))) (node (node (node (lf 2483101701) (lf 6641602571436743295004) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 91268994875406) (lf 57727112241161) (lf 57727112241161)) (lf 1679561) (lf 3522847)) (node (node (lf 86321394720907) (lf 7527136360068471586846) (lf 86321394720907) (lf 86321394720907)) (lf 16308953267) (lf 14832738461) (lf 3482023)) (node (node (lf 46731190509573) (lf 112161729380396) (lf 46731190509573) (lf 46731190509573)) (lf 3825639465) (lf 108807456308923179341512744) (lf 13087637548)) (node (node (lf 14765236372) (lf 112163071557696) (lf 14765236372) (lf 14765236372)) (lf 1630403) (lf 64329148440629) (lf 94567664025616))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 1359910) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1089988771729391762) (lf 3359031)) (node (node (lf 7527046280383705464964) (lf 117658348077086) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 134702322458773) (lf 876647) (lf 774708755769425936)) (node (node (lf 47830433718291) (lf 900815589428756526) (lf 47830433718291) (lf 47830433718291)) (lf 864792845495992472) (lf 62129722662989) (lf 12214362166)) (node (node (lf 1368227) (lf 131955086458956) (lf 1368227) (lf 1368227)) (lf 14430052551) (lf 135805122822326) (lf 109960827043856))) (node (node (node (lf 40134926016521) (lf 131951865233436) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 108864805060676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 14430036119) (lf 3260741)) (node (node (lf 10671497359) (lf 864783493874843688) (lf 10671497359) (lf 10671497359)) (lf 93696104730989123407757334) (lf 7047258149) (lf 774708756574732316)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 4362575901) (lf 130307497500845) (lf 1597524)) (node (node (lf 125905692565637) (lf 107761266884616) (lf 125905692565637) (lf 125905692565637)) (lf 15638012041) (lf 3195139) (lf 783709904489005080)))) (node (node (node (node (lf 1597573) (lf 6641539521041959993372) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 129751768203276) (lf 127005875298439) (lf 127005875298439)) (lf 8707854107422429315212) (lf 3424537)) (node (node (lf 13624254603) (lf 95668115193886) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 8560181064089500958776) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1810635) (lf 3440993)) (node (node (lf 10134659219) (lf 7896026213243641315372) (lf 10134659219) (lf 10134659219)) (lf 31339772813353) (lf 16577847527) (lf 10603749406)) (node (node (lf 12416393367) (lf 112162400469046) (lf 12416393367) (lf 12416393367)) (lf 1441187619047702584) (lf 1974511) (lf 85771570872336))) (node (node (node (lf 9463472261) (lf 7895981168451274506268) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 1212436) (lf 57728185999369) (lf 57728185999369)) (lf 1646737) (lf 3162407)) (node (node (lf 112711552835723) (lf 105563719991326) (lf 112711552835723) (lf 112711552835723)) (lf 31339638464533) (lf 6510338079) (lf 3277175)) (node (node (lf 99516071190675) (lf 11543511084) (lf 99516071190675) (lf 99516071190675)) (lf 3825541145) (lf 1049465172316979368) (lf 1080971124630487086)) (node (node (lf 1288081172555022350) (lf 12885688384) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 46734412161093) (lf 134706416615604) (lf 7084360451406527102992))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 1507384) (lf 3154485291) (lf 3154485291)) (lf 12544308438262509879316) (lf 3522871)) (node (node (lf 17043571204107) (lf 774711501327269928) (lf 17043571204107) (lf 17043571204107)) (lf 1098977826827436180) (lf 1990885) (lf 9663963152)) (node (node (lf 30238650327059) (lf 918829987938271278) (lf 30238650327059) (lf 30238650327059)) (lf 499763) (lf 13429734148749316948012) (lf 12885450816)) (node (node (lf 29140078370853) (lf 1080981565830070358) (lf 29140078370853) (lf 29140078370853)) (lf 57729259987013) (lf 7986815033) (lf 9664364560))) (node (node (node (lf 92919001325703) (lf 7084306415907579953182) (lf 92919001325703) (lf 92919001325703)) (node (lf 90673421238057828838834188) (lf 6789149506826970382372) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 135804653068487) (lf 3457353)) (node (node (lf 11745222795) (lf 109962437656616) (lf 11745222795) (lf 11745222795)) (lf 101717107859607) (lf 16443580645) (lf 918823944650850332)) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (lf 1564735) (lf 62129856929839) (lf 1335392)) (node (node (lf 8412526037914533249156) (lf 6125057697579801018376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1679563) (lf 3326211) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 7895918118056491204636) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 127552744914956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1630351) (lf 3391773)) (node (node (lf 24740152582155) (lf 7896017198347805163550) (lf 24740152582155) (lf 24740152582155)) (lf 1466419) (lf 1810525) (lf 3539297)) (node (node (lf 14161207443) (lf 864785692092792876) (lf 14161207443) (lf 14161207443)) (lf 35737953558553) (lf 9076870068535266164902) (lf 11274616867)) (node (node (lf 828746454143238280) (lf 12214599734) (lf 828746454143238280) (lf 828746454143238280)) (lf 175926223011896) (lf 13651122103080490516530) (lf 711647912404434960))) (node (node (node (lf 10000375941) (lf 7527055294175667142684) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 1228822) (lf 92919941079177) (lf 92919941079177)) (lf 16174882961) (lf 3391789)) (node (node (lf 112710479126669) (lf 7896125284738862252062) (lf 112710479126669) (lf 112710479126669)) (lf 93091568025198314593337364) (lf 1826975) (lf 3506553)) (node (node (lf 99516071190661) (lf 98967723868206) (lf 99516071190661) (lf 99516071190661)) (lf 106115288719529) (lf 13355938164705535279146) (lf 864790095440904244)) (node (node (lf 104464276177038) (lf 13422461000) (lf 104464276177038) (lf 104464276177038)) (lf 125907840311429) (lf 7986798647) (lf 819734303461523472))) (node (node (node (lf 11208351879) (lf 918820091528314908) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 1933420) (lf 11611234443) (lf 11611234443)) (lf 12618104422856248672326) (lf 3350935)) (node (node (lf 25840603750411) (lf 95668786282536) (lf 25840603750411) (lf 25840603750411)) (lf 65424767508519) (lf 1990887) (lf 878287699444989976)) (node (node (lf 87421443301523) (lf 11677630510) (lf 87421443301523) (lf 87421443301523)) (lf 417835) (lf 15906726061) (lf 112161125564492)) (node (node (lf 88255274378863047984037892) (lf 76974940848136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1477237857281687560) (lf 206715971502136) (lf 702645111196188696))) (node (node (node (lf 92919001391241) (lf 756691605259616286) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 8560118002699601379364) (lf 130303739076749) (lf 130303739076749)) (lf 14362935448) (lf 3391829)) (node (node (lf 11745353871) (lf 92365419872296) (lf 11745353871) (lf 11745353871)) (lf 135801968418983) (lf 16443547845) (lf 89620667432988)) (node (node (lf 7895918115861830975622) (lf 112162266251316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228309039) (lf 16175194287) (lf 16107724912)) (node (node (lf 56628540203047) (lf 8560036922513145774088) (lf 56628540203047) (lf 56628540203047)) (lf 1663115) (lf 3547567) (lf 864774697781821464)))) (node (node (node (node (lf 1335443) (lf 7379454319987958022172) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 1163278) (lf 22542605918217) (lf 22542605918217)) (lf 13624729743) (lf 3522845)) (node (node (lf 42334217707533) (lf 7084369466302363254814) (lf 42334217707533) (lf 42334217707533)) (lf 12282405043) (lf 6241820749) (lf 3359083)) (node (node (lf 46732801122323) (lf 109962706092076) (lf 46732801122323) (lf 46732801122323)) (lf 35737953542185) (lf 7584161865) (lf 918828892922937388)) (node (node (lf 1279072875734867980) (lf 900825485033406528) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 581699) (lf 16577880243) (lf 7527028265980833103888))) (node (node (node (lf 13221666949) (lf 95667980976156) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 1343524) (lf 128105521160329) (lf 128105521160329)) (lf 7718215763) (lf 3375413)) (node (node (lf 112711552835717) (lf 1080950779504394270) (lf 112711552835717) (lf 112711552835717)) (lf 134702322573477) (lf 193520556818524) (lf 3416479)) (node (node (lf 810731505810817156) (lf 100067235512366) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115288703129) (lf 1071986469458493610) (lf 13087703092)) (node (node (lf 999903581552427150) (lf 112156629172300) (lf 999903581552427150) (lf 999903581552427150)) (lf 1026930679425286276) (lf 135805189939383) (lf 864770298930003984))) (node (node (node (lf 1122313) (lf 85768350105628) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 107764488110136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14430134423) (lf 3473729)) (node (node (lf 87420906365063) (lf 819747497601056808) (lf 87420906365063) (lf 87420906365063)) (lf 65424633159703) (lf 1925315) (lf 10201096216)) (node (node (lf 100615985504407) (lf 131953073193006) (lf 100615985504407) (lf 100615985504407)) (lf 1466539) (lf 16175177901) (lf 13691805772)) (node (node (lf 125905692598437) (lf 90169080578056) (lf 125905692598437) (lf 125905692598437)) (lf 1646789) (lf 16376496348) (lf 756688306724732952))) (node (node (node (lf 6198790635083801870468) (lf 774706002963824670) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062944631225090188) (lf 8560118003799113007142) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 761939) (lf 3539285)) (node (node (lf 149534722342924) (lf 11275075624) (lf 149534722342924) (lf 149534722342924)) (lf 7010591510958326464662) (lf 7047274567) (lf 774708756708950046)) (node (node (lf 31337759301653) (lf 131953475846196) (lf 31337759301653) (lf 31337759301653)) (lf 12953575599) (lf 1974385) (lf 83572547584016)) (node (node (lf 100617059377319) (lf 8560117987306438590472) (lf 100617059377319) (lf 100617059377319)) (lf 12249124496039062568972) (lf 3490065) (lf 112160387203096))))) (node (node (node (node (node (lf 1138821) (lf 10201333784) (lf 1138821) (lf 1138821)) (node (lf 127004935774343) (lf 1146892) (lf 127004935774343) (lf 127004935774343)) (lf 14832738445) (lf 3277079)) (node (node (lf 1006739467) (lf 783713202218582046) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 135252279214136) (lf 105015105872015) (lf 105015105872015)) (lf 1558297154291384394) (lf 3318163)) (node (node (lf 79724123619464) (lf 7527082324569524437036) (lf 79724123619464) (lf 79724123619464)) (lf 9076653868811560468630) (lf 16577798375) (lf 963877533244899358)) (node (node (lf 10268893333) (lf 900819987475267638) (lf 10268893333) (lf 10268893333)) (lf 864796144030826654) (lf 16175194349) (lf 7084252365015470014480))) (node (node (node (lf 1409392645) (lf 7379472334386467536924) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 101164599672846) (lf 31338833158153) (lf 31338833158153)) (lf 1974477) (lf 3178789)) (node (node (lf 95117487743115) (lf 864777995511398430) (lf 95117487743115) (lf 95117487743115)) (lf 16308920467) (lf 1810589) (lf 3506545)) (node (node (lf 46732801187861) (lf 94564443127852) (lf 46732801187861) (lf 46732801187861)) (lf 3825639449) (lf 132506789159081) (lf 810743601377476654)) (node (node (lf 14765236364) (lf 105559559405632) (lf 14765236364) (lf 14765236364)) (lf 1663171) (lf 7852433461) (lf 7084333429808762830864))) (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468488) (lf 101166210285606) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 64327135043605) (lf 3408183)) (node (node (lf 7527046286980976582794) (lf 10603986974) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 828761849185206420) (lf 106994141370981130044981282) (lf 878296495001272336)) (node (node (lf 30238650343447) (lf 109962840309806) (lf 30238650343447) (lf 30238650343447)) (lf 833265998702641304) (lf 62129722662957) (lf 13087719478)) (node (node (lf 1400995) (lf 14362001492) (lf 1400995) (lf 1400995)) (lf 118210990497927) (lf 1112522164304265398) (lf 918813494458548240))) (node (node (node (lf 79791760605864921497911300) (lf 6420223629252828135454) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865973856059428) (lf 127556503011396) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 16577650839) (lf 3162439)) (node (node (lf 11745239183) (lf 105564391079976) (lf 11745239183) (lf 11745239183)) (lf 101717107957927) (lf 7315693605) (lf 810737553593761820)) (node (node (lf 118208171532435) (lf 7379562419573154644020) (lf 118208171532435) (lf 118208171532435)) (lf 4094074925) (lf 15906480301) (lf 14362001475)) (node (node (lf 6641602578041397330052) (lf 108860778528776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15638012041) (lf 3219847) (lf 95667712540696)))) (node (node (node (node (lf 1138823) (lf 6715326497336932417564) (lf 1138823) (lf 1138823)) (node (lf 6715398561535624495238) (lf 90169349013516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1958091) (lf 3490073)) (node (node (lf 11476787339) (lf 7084360459103108497438) (lf 11476787339) (lf 11476787339)) (lf 1071961176664260750) (lf 1827019) (lf 3473761)) (node (node (lf 12013707411) (lf 819749696624312364) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 16040911015) (lf 13087522846)) (node (node (lf 10268876937) (lf 12214501430) (lf 10268876937) (lf 10268876937)) (lf 1441187619047702584) (lf 16175177961) (lf 6641539514444890226704))) (node (node (node (lf 10000343173) (lf 774704904257503260) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 101165002326036) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1974417) (lf 3326247)) (node (node (lf 86321394720901) (lf 900806793335734302) (lf 86321394720901) (lf 86321394720901)) (lf 64325255864357) (lf 6376054815) (lf 3408249)) (node (node (lf 99516339626131) (lf 131952938975276) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719541) (lf 1080992019110232232) (lf 11678277678)) (node (node (lf 1288081174635470870) (lf 131954281152576) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 55531042086981) (lf 2023543) (lf 7379508356586416799760))) (node (node (node (lf 11208302727) (lf 7527172387765978988572) (lf 11208302727) (lf 11208302727)) (node (lf 3020251147) (lf 1605700) (lf 3020251147) (lf 3020251147)) (lf 12544308434414017740820) (lf 3359035)) (node (node (lf 25839664226315) (lf 94569274638376) (lf 25839664226315) (lf 25839664226315)) (lf 1098979476296204436) (lf 1876163) (lf 10939924496)) (node (node (lf 47830836371475) (lf 112161863598126) (lf 47830836371475) (lf 47830836371475)) (lf 499755) (lf 13429734148748914294828) (lf 13087801408)) (node (node (lf 29140078338053) (lf 14362083414) (lf 29140078338053) (lf 29140078338053)) (lf 40136939708425) (lf 206716105818216) (lf 117657408552976))) (node (node (node (lf 84122371432581) (lf 7379454321087469649950) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865973856010252) (lf 8560036937906308562980) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 9076798001593970114710) (lf 3391821)) (node (node (lf 96217938911367) (lf 918826689403387944) (lf 96217938911367) (lf 96217938911367)) (lf 135802102669479) (lf 15638241445) (lf 918841536836894748)) (node (node (lf 118209782210711) (lf 900818887963639860) (lf 118209782210711) (lf 118209782210711)) (lf 4362592311) (lf 62129856897071) (lf 786499)) (node (node (lf 8412526040113556504708) (lf 6789140484234552836104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15772262603) (lf 3449251) (lf 7084369463003828371480)))) (node (node (node (node (lf 1204363) (lf 8855148809891132719132) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 81373390077966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1958111) (lf 3440925)) (node (node (lf 24740957888523) (lf 810734800788160542) (lf 24740957888523) (lf 24740957888523)) (lf 3691421747) (lf 6510321749) (lf 3309923)) (node (node (lf 945853788350218387) (lf 864785692898099244) (lf 945853788350218387) (lf 945853788350218387)) (lf 4362543159) (lf 1908841) (lf 11275624488)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (lf 12953575609) (lf 16577896691) (lf 86871082516496))) (node (node (node (lf 11074117765) (lf 783712102706954268) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160359) (lf 91269531746326) (lf 128105521160359) (lf 128105521160359)) (lf 131955087179920) (lf 3440941)) (node (node (lf 112711552868493) (lf 918821191845249054) (lf 112711552868493) (lf 112711552868493)) (lf 93091568025198314593222676) (lf 193520556818524) (lf 3539321)) (node (node (lf 99516339626117) (lf 7084369475098456277038) (lf 99516339626117) (lf 99516339626117)) (lf 106115288719513) (lf 16040960235) (lf 98966986031156)) (node (node (lf 122056462221454) (lf 13422559304) (lf 122056462221454) (lf 122056462221454)) (lf 1026932878649893058) (lf 7986667575) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 7896125283639350624284) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 1949806) (lf 15772000427) (lf 15772000427)) (lf 12618104422856248672278) (lf 3375425)) (node (node (lf 25840603750407) (lf 7379508369780556333096) (lf 25840603750407) (lf 25840603750407)) (lf 65424767508503) (lf 1892547) (lf 878296495538143256)) (node (node (lf 100615582834835) (lf 963865984212058158) (lf 100615582834835) (lf 100615582834835)) (lf 1414164371881738282) (lf 130307900154029) (lf 112163273048140)) (node (node (lf 88255274414894044026257412) (lf 78074452492296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1477237857281671176) (lf 2007277) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 92369580261406) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119165653132) (lf 101166210285606) (lf 95119165653132) (lf 95119165653132)) (lf 1753240) (lf 3424597)) (node (node (lf 6420178585566483398790) (lf 11274977320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 135801968418967) (lf 16443547813) (lf 10940022812)) (node (node (lf 7896026202252887867526) (lf 12080283700) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4228309023) (lf 16040943791) (lf 5756068777307456864272)) (node (node (lf 88859811084653856798556166) (lf 101164197019656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1679437) (lf 3178761) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 7527028272577902870556) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 101164599672846) (lf 57727112241189) (lf 57727112241189)) (lf 16040681615) (lf 3359007)) (node (node (lf 24740957888517) (lf 819742000042917918) (lf 24740957888517) (lf 24740957888517)) (lf 12148170899) (lf 6241820701) (lf 3244397)) (node (node (lf 29139004497941) (lf 918828887621337132) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542169) (lf 7584161833) (lf 11543085091)) (node (node (lf 10478164998020038557708) (lf 109964048269376) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 614467) (lf 16309182643) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 7379508363183486566428) (lf 13221798021) (lf 13221798021)) (node (lf 828755251310133384) (lf 101166076067876) (lf 828755251310133384) (lf 828755251310133384)) (lf 5704933395) (lf 3391797)) (node (node (lf 112711552966797) (lf 10603888670) (lf 112711552966797) (lf 112711552966797)) (lf 134702322573461) (lf 23623114846) (lf 3383707)) (node (node (lf 810733704834072708) (lf 7527136368864564609070) (lf 810733704834072708) (lf 810733704834072708)) (lf 101716973658265) (lf 1941613) (lf 864791194952532022)) (node (node (lf 303139) (lf 13690896460) (lf 303139) (lf 303139)) (lf 1026932878448541828) (lf 135805928259798) (lf 105562780467216))) (node (node (node (lf 13745036271623) (lf 10469670940) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 108863999754296) (lf 1417261) (lf 1417261)) (lf 14967038151) (lf 3506497)) (node (node (lf 96216999387271) (lf 100066832859176) (lf 96216999387271) (lf 96216999387271)) (lf 93696104730989123407855654) (lf 1990851) (lf 13087473688)) (node (node (lf 118208171548823) (lf 7084369478396991160372) (lf 118208171548823) (lf 118208171548823)) (lf 12752142506) (lf 132507057627309) (lf 10939531348)) (node (node (lf 99517145063557) (lf 91268592222216) (lf 99517145063557) (lf 99517145063557)) (lf 13490495625) (lf 1974465) (lf 92369177608216))) (node (node (node (lf 7379382255801213173892) (lf 774706003769131038) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129753983254668) (lf 107764488110136) (lf 129753983254668) (lf 129753983254668)) (lf 761931) (lf 3359063)) (node (node (lf 149534722342920) (lf 131952670539816) (lf 149534722342920) (lf 149534722342920)) (lf 9076653869361651925158) (lf 7986864231) (lf 810737553727979550)) (node (node (lf 10330428896601853558792) (lf 7379562420672666271798) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953575583) (lf 202317723713644) (lf 6198808649475800924176)) (node (node (lf 96218610196615) (lf 78074720927756) (lf 96218610196615) (lf 96218610196615)) (lf 12249124504285601153036) (lf 3522833) (lf 83569326850072))))) (node (node (node (node (node (lf 1204357) (lf 131951596797976) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 101164465455116) (lf 100617059360903) (lf 100617059360903)) (lf 15906480269) (lf 3375385)) (node (node (lf 9597722763) (lf 7895990176750040891422) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 7305793459875714990136) (lf 855780147877691534) (lf 855780147877691534)) (lf 1827037) (lf 3375457)) (node (node (lf 1543675923) (lf 810742497369554988) (lf 1543675923) (lf 1543675923)) (lf 1515577) (lf 15638257863) (lf 10603487262)) (node (node (lf 101715094462601) (lf 109963377180726) (lf 101715094462601) (lf 101715094462601)) (lf 1581121) (lf 16175194345) (lf 7379400270195359711248))) (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 127552879132686) (lf 57728185999397) (lf 57728185999397)) (lf 1679505) (lf 3195173)) (node (node (lf 95118293049483) (lf 7896071241543333707806) (lf 95118293049483) (lf 95118293049483)) (lf 8929043885775664726162) (lf 1826911) (lf 3506547)) (node (node (lf 83417800140907063963435012) (lf 11543412780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4362543145) (lf 1080992019110461640) (lf 95668451049518)) (node (node (lf 120956816359564) (lf 12885590080) (lf 120956816359564) (lf 120956816359564)) (lf 1728707) (lf 16443662517) (lf 783705505637187600))) (node (node (node (lf 4765048839) (lf 7527136358968959959068) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962452104) (lf 127554489745446) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 12544308438262509879364) (lf 3424567)) (node (node (lf 7527046286980976582788) (lf 131951999451166) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 1098979476296319140) (lf 1892581) (lf 864780748316999696)) (node (node (lf 47830836387863) (lf 918829987132964910) (lf 47830836387863) (lf 47830836387863)) (lf 864792845495894168) (lf 62129722466349) (lf 105564055699520)) (node (node (lf 1466531) (lf 786516) (lf 1466531) (lf 1466531)) (lf 14430036103) (lf 7986913385) (lf 112159850332176))) (node (node (node (lf 79791760605869320014209030) (lf 6641584558137745408030) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532857727317475340) (lf 127556637229126) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 135804116164807) (lf 3211591)) (node (node (lf 96217938911371) (lf 7527172394363048755240) (lf 96217938911371) (lf 96217938911371)) (lf 105015777091751) (lf 6778560549) (lf 819744752848519196)) (node (node (lf 118209782145171) (lf 7527136372163099492404) (lf 118209782145171) (lf 118209782145171)) (lf 4094074909) (lf 8855504637150434525356) (lf 14362894422)) (node (node (lf 8412526040113757855906) (lf 127552476479496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1663051) (lf 3260675) (lf 6715425574329711493144)))) (node (node (node (node (lf 1204359) (lf 7084261378811794538524) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447522) (lf 91268860657676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1663119) (lf 3522841)) (node (node (lf 909820592747806859) (lf 7379508364282998194206) (lf 909820592747806859) (lf 909820592747806859)) (lf 1071961176664227982) (lf 1728715) (lf 3490145)) (node (node (lf 14161191059) (lf 100067101294636) (lf 14161191059) (lf 14161191059)) (lf 3825655861) (lf 16577781927) (lf 878296496611885096)) (node (node (lf 12416393365) (lf 963870382258569270) (lf 12416393365) (lf 12416393365)) (lf 175926223028284) (lf 1974509) (lf 7084261372214724771856))) (node (node (node (lf 11074084997) (lf 94568469331996) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378424328) (lf 108861583835156) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 13758963857) (lf 3457321)) (node (node (lf 95117487743109) (lf 109961766567966) (lf 95117487743109) (lf 95117487743109)) (lf 93089501971846011145191444) (lf 1827031) (lf 3424633)) (node (node (lf 86321931657349) (lf 810743596075876398) (lf 86321931657349) (lf 86321931657349)) (lf 101717107974313) (lf 1080992018976014504) (lf 11677491246)) (node (node (lf 1288081174635470862) (lf 112163608428616) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 46734412128261) (lf 7986896983) (lf 810727103401459728))) (node (node (node (lf 13355786375) (lf 900805693824106524) (lf 13355786375) (lf 13355786375)) (node (lf 7181033515) (lf 1622086) (lf 7181033515) (lf 7181033515)) (lf 12544308438262509764628) (lf 3391803)) (node (node (lf 25839664226311) (lf 7379481348182792060968) (lf 25839664226311) (lf 25839664226311)) (lf 1499191) (lf 1876131) (lf 9664225296)) (node (node (lf 47832447049751) (lf 963865983540953134) (lf 47832447049751) (lf 47832447049751)) (lf 516147) (lf 132507057873069) (lf 13423370312)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 57729259986953) (lf 206716105818168) (lf 9664462864))) (node (node (node (lf 92919001325701) (lf 756691604454309918) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119232770189) (lf 101166076067876) (lf 95119232770189) (lf 95119232770189)) (lf 14430052505) (lf 3440973)) (node (node (lf 10671480967) (lf 112161460944936) (lf 10671480967) (lf 10671480967)) (lf 135802102669463) (lf 15906676933) (lf 89620667334684)) (node (node (lf 118209782145159) (lf 109963242962996) (lf 118209782145159) (lf 118209782145159)) (lf 4362592303) (lf 132507192090799) (lf 1597536)) (node (node (lf 1368103) (lf 8560027915313891016712) (lf 1368103) (lf 1368103)) (lf 13758980235) (lf 3482023) (lf 819738701508034584)))) (node (node (node (node (lf 1335435) (lf 86871887822876) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 82472901722126) (lf 1384489) (lf 1384489)) (lf 1826959) (lf 3473693)) (node (node (lf 24740957921293) (lf 8855247890182446678046) (lf 24740957921293) (lf 24740957921293)) (lf 3691405331) (lf 6510321741) (lf 3342691)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 3825655849) (lf 7584161895) (lf 13087604776)) (node (node (lf 1279072873654419468) (lf 900825484228100160) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 12953567416) (lf 16443662547) (lf 6346436645261274316816))) (node (node (node (lf 13221601413) (lf 7895990175650529263644) (lf 13221601413) (lf 13221601413)) (node (lf 101716168319113) (lf 101165136543766) (lf 101716168319113) (lf 101716168319113)) (lf 1728595) (lf 3457325)) (node (node (lf 95118293049477) (lf 112160789856286) (lf 95118293049477) (lf 95118293049477)) (lf 101716973740197) (lf 193520556818524) (lf 3187075)) (node (node (lf 702645114753925252) (lf 7896026214343152943150) (lf 702645114753925252) (lf 702645114753925252)) (lf 101717107875993) (lf 15906726059) (lf 12080930868)) (node (node (lf 122058542669974) (lf 131954818023496) (lf 122058542669974) (lf 122058542669974)) (lf 918844288368394372) (lf 13798700558169410289718) (lf 7379562399781945344016))) (node (node (node (lf 13356032135) (lf 918820092333621276) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 1998964) (lf 11745452171) (lf 11745452171)) (lf 14430134471) (lf 3408193)) (node (node (lf 87420906365067) (lf 810740298346299432) (lf 87420906365067) (lf 87420906365067)) (lf 65424633258023) (lf 1892515) (lf 783715955561054232)) (node (node (lf 118207768879251) (lf 117659421818926) (lf 118207768879251) (lf 118207768879251)) (lf 1564851) (lf 132507057823917) (lf 13690830883)) (node (node (lf 99517413531813) (lf 81372987424776) (lf 99517413531813) (lf 99517413531813)) (lf 1646791) (lf 2007261) (lf 711652310450946072))) (node (node (node (lf 110512261177481) (lf 6641602572536254922782) (lf 110512261177481) (lf 110512261177481)) (node (lf 129753983303844) (lf 127554489745446) (lf 129753983303844) (lf 129753983303844)) (lf 1638552) (lf 3473749)) (node (node (lf 1187857) (lf 963862685677174824) (lf 1187857) (lf 1187857)) (lf 135802505322663) (lf 15369543845) (lf 10469531676)) (node (node (lf 7896026205551422750854) (lf 117659824472116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4228243487) (lf 16040911023) (lf 6641512492847125954576)) (node (node (lf 88859811120682653817520134) (lf 7231952413996934955016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 59928551661581) (lf 3408145) (lf 900803494800850968)))) (node (node (node (node (lf 7158066364012550996100) (lf 756690505747988508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 135249460641806) (lf 31338833174537) (lf 31338833174537)) (lf 14966907023) (lf 3440927)) (node (node (lf 42333143932933) (lf 100066161770526) (lf 42333143932933) (lf 42333143932933)) (lf 16308936883) (lf 6241755165) (lf 3285391)) (node (node (lf 46731190542357) (lf 7896125292435443646508) (lf 46731190542357) (lf 46731190542357)) (lf 4362543157) (lf 62129453998121) (lf 11544059948)) (node (node (lf 121506572181645) (lf 918839882737614912) (lf 121506572181645) (lf 121506572181645)) (lf 680003) (lf 2007157) (lf 6715389541134645952528))) (node (node (node (lf 1105927) (lf 810733700471226396) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 127554355527716) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 16309215443) (lf 3424565)) (node (node (lf 6346382602072256233604) (lf 963857188119035934) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 134702591025317) (lf 23623114844) (lf 878285499884830736)) (node (node (lf 810733705035423876) (lf 864786792409727022) (lf 810733705035423876) (lf 810733705035423876)) (lf 106115288604825) (lf 62129722712141) (lf 100066497658934)) (node (node (lf 319523) (lf 117661435084876) (lf 319523) (lf 319523)) (lf 1630279) (lf 135805928259766) (lf 7527172381168909221904))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 127555697705016) (lf 59926403964965) (lf 59926403964965)) (lf 14967038103) (lf 3522881)) (node (node (lf 9731956871) (lf 7379562412976084877352) (lf 9731956871) (lf 9731956871)) (lf 93696104730989123407855638) (lf 1990819) (lf 734173611149213724)) (node (node (lf 100615582834823) (lf 7379517383576880857140) (lf 100615582834823) (lf 100615582834823)) (lf 4362575925) (lf 15906676941) (lf 1335380)) (node (node (lf 99517413499013) (lf 1114120) (lf 99517413499013) (lf 99517413499013)) (lf 1908937) (lf 1966272) (lf 774702705234247704))) (node (node (node (lf 7379454313395251101828) (lf 8855211861385427648542) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433647) (lf 127555697705016) (lf 1433647) (lf 1433647)) (lf 778323) (lf 3424599)) (node (node (lf 149534722326536) (lf 7895990184446622285868) (lf 149534722326536) (lf 149534722326536)) (lf 9076653869361651925142) (lf 7986798663) (lf 819744752982736926)) (node (node (lf 1261038683667218452) (lf 7527136373262611120182) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12819292335) (lf 202317723713640) (lf 6346382602065745772560)) (node (node (lf 127005338443943) (lf 81373255860236) (lf 127005338443943) (lf 127005338443943)) (lf 12249124504285601103884) (lf 3391763) (lf 10201235480))))))
set_option maxRecDepth 524288 in
private def p20498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107a5abc4eb0a4d0ec627383b096ab0fb429d4b5385360bfa5a8c10b036d144628882108313062457d4b4f89ea07aa5a6c29b06fe0bfa5a5c4c703d12cde0ab81148d37140c34d44f789ee07aa565c39706b209e2560c4f703d12a3e025818700f529c601781e48d7b04c4331c4a30345191632282de8c9f193c33146bb866a0e5a29bc5370d4d121625c84850d111ade14d82c48d63143c10846ab84b21382353c08904b5160e28184e90b0614a2351c38103651a7e14e81148d37161c29346858d0a29ba34bc3ef011d1a5625981b483eb07d41e0469187e6007a347c0a3003d07d6334862d03e91a16538822114d11a0e1c084b30371044e55b81128cf30da4547450b8a162cda0e9c1bd03a519862518aca83a306f40e841d5837a07520fcc309158106fe0df81f883eb06fc0fa464b8cc2192a30dc6610c35183e330860e8bfb19842fe46718d221a3a336c6910cf1194e34886708c1b1a4430645eb8ca617aa2f4c6850bd119ae351866a8c5f1a8c31745f98d4617e231fc6b10c7d121635d84848bcf1aec2f341098d760422328c6bb0cd914ce35e85328c871af4321464f8d3e1aaa2f0c6b70bc1164e35385928a671a6c29944c58d2e13122ffc69509891216341848486ab19441aa45e78c9e0d52084c5ff021100062f380008bc3178400045e98bd200022f5c5eb000108ee0c8823a842b070c10a43c1808e0f022f2c3a10bc90a0e029828284b7071412d421183860842107c1c3041d07b60e081ec83d707040f541e78382079a0f4c1c103d108360e1820c876f0e841db43bd87420ef2153c1c7054d110e1d3844283cb07040f243b987420ee2354c0570d511ae61d086b8958b12845624b4986b60d6417e4b47803e13541084b4582a6007a233c4ef08cd2aae1bf8aaa8c5b194c3164b4385ca0d725a0c50b0b792cfe247846c85db070c176850f041d11ae0e1846a967b111c59dc6890ce71aec3394b398c260e22089c0c70922044c2214b3788be16f20fbc1bf03ed2cae075801e88d7143c59542f788d60bda20fc41f09212cd61f5845a8c9b1af43268354966716542de4adf83862b7a1ddc3a107752cc61bc839688cf0e8401b8466965f166c2df4b2d961a2c52233c40907710bde233849085e70bcc17b835c8427070c1094b2b85da084a594c50b15a6117e26c857888b7117c22d8490954311dc1e18474806313cc018430387422a82180c30106ae0c0a593c02b0202170a302c007000605c21f2c69f0c0908ee11d83e501012b7e02b8ade93b7276c5938a3f044a297a593c229045628f24edc9e713c2089c4ed4b25838200d40f2463786e212ac33f42f98d4618da177c2f905de08fa591c5350af12c8604380be963f03a400f421587020e0c10a4b1d86fe0bea58dc10b02e52c6626384c90af1215e04d8856962f042c09d4b15810e03d2589c4af0921170e04380c28b83170426985c295772aec2484b118386143c10a4b0f86f62b92586c4b3036d191e3588646961709dc13e825301812b861c18ae08beb0dec2bc44ff810e0302033c1c504a6007a021c4ff00860e6c2fa806680cb010c0324b0986f60e5a583c01109c10f06280839b87360f021dac3a107692c1614d835c8ccb070c28684e080cb0e6c1e080650beb199435b85f49607094414346758d6219d2018c3a107ba00c41dd4b018a0614a257fc36f07151abe34484b88bdb17b435743b187320ec257eca3b14a208745214afb809601f257cc1c30a1a13840098212818f165c248408d84a2023407a40c5818a00140634aa387022a8a57bc375028a06b233fc4bb08fb0e3c1ffc68f0d2219721fdc3fb08fa0ffa09fc495096904e622a867f0c3d020e09c8007027d020604180030101179601d83b68bc700042f285e295eb11a42484af38d16182e358860a83a7138c0e94283811a0a0c07a4af185460d72577c29b05f91a661d083bd08460eea313c6270d311ae627b803d0771189e35c862695cf04341ae462383b2007a208c41308220a322f9c623097617cc349461d95ce1872576c1c304290446088817095d7042c0b84ae981e60a32573c6bd0d0d2b96128828c95c7286c2098a4e95c312cc07981b88d53070c28882148d3b1aa434e46418be6190256fc511042519f635e867c95bb17ec34446338d7618ca33fc5ed0cfd1a0634086910c912b6e25181a495b312842054a9389462a4a56bc63f0d62185256ac4a50349158e12882888a5f09442b181db04ed14b629684c70a5d2b4e28585be8d43017c4ef45ef8bde1a82568c33f072d2b3e19d8396959b0d6c1484acb81720692564c1c5038e0d72563c25104f12b162b285da958714742bf4ac186da2a92309c6570bf71aec30945f18cba03ec2f885fa957f0d0c5254abd83ae09d255dc113036d2ae632b863d8d7618f255bc3a5074e124255ac30f15670a541594ab18872112a557c43908a92ab615b8aa895570a6c554c25106b92a9e09881a2954b0a5416f4aa382b606da550c4f3077518ae35b862a953f034450d465f8be6197a54ec10b003d2a6e32a8a998d7a187254bc09104f12a5619c8396952702f40d24a9186de18661b1838f012e19740cd85f10c312a3e04b819b0bef03ec30986bb0bed0e4e26c84c9094a068c2ed81310b550e461c9834907212a3624c8363033112fe2558371035912f625f84790979) (ReplayFast.packedGroup 6 0x195c2fd8cc899970d8c3c14cc990c2331e4958c41138d08b60f8822c998b234406888729987095c1ae4cc1884a270265fc489091e102a65ec327072132ee0e38c8a997305743ba4cb784aa0d725a2c159168932d6024807e963f03bc58f4cb380c614841174cb186ee06ba595c0f1165503b614e8aa881cf03b40734caf83be04cc1664cad826a0d32655ca25179e29d2654c2f90c2d329e0ef84fe994b2c5400185c299470ca418a87ee9943184c1c74c9f82b61dd264eca9b071d326e19383290fb532661b78371111114d629a8276992f07c41888a74992b20040a787d699270d6c16340e781ce007a648c4cf099a0d6c12b82c9058e00e4095801e984b0e946124c8f8fde263c0a3889c8c1b0b1c164803903d114ee306865c87e30fc429d4c8b853a007a1f7c28919160a321f6c3ed07de096a355cac90d560d72646c37106da227263fc36f18fd11ae029846a9917014c1094c89834a068c01985c2990f184c1c84c859436320e471893f13022f3c640c1f1148531fe1b6893898fb0a7c1ae4c7b90b61e0c4dd4c7998b60b2a3cdc79b15ed31de2518407034931d64ef8a4318e701341064aad84a22ab413a4c7183be09f2637c27718db0adc1ae4c6b84aa2d52634c4ad035d319e1b881ae98cb03240dc4c6381a205140d44c6183ae2dec1624c5f860e0e4262ec14f095a06b262dc35b04f531660eb824698af078461ec25104ed15c604d8c088adf15bc2b884e0972330f45c84c55892a112a5f8c4f317e1314e2548aae97b701ac5ed4c1f895a307a5bfc36716fd30fe1b48c1c87b3013c1ec43b180520ec23bac4b3187d0b8e27882e2857b0af43ba4ac1807a2b02628c37d17fd313e0ff8562976f2edc1314c1d893e3072626c49f071a184c60e4c4b893231261b384b915ba305a233c6b908ce09d2623c1a5182a030a622c1fb1639310e1b0838897e30ed42518bf0988312745f64783893e1e0a61fc38301e606ea61ec0b1178130ee0ff85710ac530e6254849909711a8e194839082db05b43514139827206b261bc311072130d62568147035930ce1f58ac50aca2b6413e84f3007a1a62618c4b3185f038c0dc4b6986fe2da2615c15b07020bea5bdc35b160f075c13b47a196f60b1a3c1c09903351dde24b84ba85c700d413981ec85c30b8c1a782e0842b08540db4775821a13221ecc3d90f41189e19f823c83eb011c0fa44ef80262c1a0fac50103e910262048777023e1e0a204c12502421dd21dec4ef006e10241de41d38c4e074a3cbc4e90f2d232627783b4903b13cc61547bf806602fa3d0c103005601fa3bec77d1192025c40e479b95360e32288c0570a211e5e2c685288f0f1efc3c380a10f411df63be879b01421e5a616c33d047930ae1ed83b4982300e46084c298a6a199248cc1df04e9209641280991231309e255826c984b0e8c2104c238856149a610c3710719307e0a381aa983b02840cd4c1b83f60cdc1224c19838a070c1434c1789322dfa60acad500662f8a609c16502d6007a608c2c317c1303e12b828c981b169c2d484e0981716c42d085ce9813017c07f4c07870212c40b681b6980b134c26385aa98070e040ad81b2980312c40ae81b497ff12c40ae81b697fb0e040b481b297f712645f64bf989322fb45fbcadd09752fd625e80fb0bfb17f43494bf380c603fa5f8c4f306060eec1a6c0b9034d09b62f981ae84cf09b41a6826697df03242104b3f895e2cfc2104bed86d2025c0cd4beb895622aa5f4c37d0bbd2f9e0fd828a97cb0804180438b8cae0e2a5f1c4a503452f8627a81ec97bf12945534bdd83fa08f25edc337040208f2147c4af078e1082145c28f06b20a2a5ecc1fb0601257e18f831512bd2d260fd8b4905112e1618f8b8497af14542e64bd58a1e083a5e9c129022b110408a4bd186f62b425e7c05304192f362d2851d0ba52f2e5d485d297932a042ea8a82978f0d940e5832305692f161f9808e978707240488262978304c40d04bbf86f62b3a5dec10d0275117e269845e977707f4103834497730ff424084b4976f0d4c1584bb5852a0c3c1584bb383ce2ec627a84f10bb502ce0598ada8c770acc326863a975f092c1344bad869e0aca5d5c11708912ea632086b481b30fcc06c4ba7840e2c725d2c5e90bfd153e2ab854f09c11aee1bc86ba974703941434ba186660e5a359c6710d652e4605881a1025204bc034807300ce2e425cec0af17392e7e0eb82c4973b029400f40d981b2023a5cdc29b05912e6627783ba83f3190c2da81f8972f190433d46478c8e187a5cac50d041d186e30d867a972302c40d0827904ea04bc5c84b9384f209d45c8c4f103d52e3e28e8580971b075c5c48b8b8baa09da5c4c1d7058d2e1e0588ad4970b16942e742dd83e20b725c1c0b103412e0605a8278818f031c2d54b7f823a06625bec2cb16f70d6c13b4b7986ca126c0508b77824a06725bac509041d2dce2f685d296e302c40d24b6f8bf618225b6c379065a0e5a5b5c03903c921fe43f80a110292da60fd828696cf13b40f3462181f617e43104b6582160614019813a833f00cc09e819f09212a760288a9c96c72c142d54b61821a0a9a318c64d0c6209a25afca9302792d7601a81e896b712c40dc4b59800607aa264c599054d11761bc8ace88af136426485aa883f117422b8490860700ec181441b8836)) (q (ReplayFast.packedGroup 6 0x231230fc61f18c7182c0bf4755980e11d23a9c7530eaa007a084c29702112d765f78b5d05892fbe16284f505912dbe21484769603194433983f90906111a1f8c63307e2179a53bc11717c52786163835d0392092413247f388de10d2306c2c709e218321f6c3ed06b91f5e631899287bb0f744304683894215642ed4625995209a22a6c05102e10fc61498cc904c506ee25881ba87bb278401380f712b2249404b807b07ba26ac1b78625053615346668a07143a29dc32b8b21070218cc01983f08a9b26ac194880487bb25641b480c901a20f741b7854d0d06189604b8ca30c4915363eb854d0c261a8a1eec7f307ba269445482cf09661a5430a81b90282182c1c0817f06322602492c02712b224544928c5f06c60dbc3ef838f0c260b3a53bca07143a2c540018b2091a3017c4684a5586fa06e24f9c51b0b01278667589e093e30dcc4c949eb89662a8a4f0c62912b2231443080d1138e127433c49dd8b6a10e40a784548d3b143c2df4629804e24aa113c22714ed160e0ad829b0b0633bc17f454986ee2312298c861012e24aa272c9f113d6089c4f941d193ba2784522822314bd00b625285db0ab6177a013c02d004e075c2ad857b042e09741548a53147613940e886290d3a1524298858b14a921ce32885f907fa03ec1f38bee8c572184312c363071a195c2fd819b093a271a261c033161513062da8439027312b409c43dd8fe63214424434796de0602167c49d16010ade58a800309fd009e013855b005b00b42ef41d58fe633e4424402790e6009c020c4a517c60b042ed4027856e21cc1838cdb004e2b142ed8a5709260e4432b86590bf6182c63d881f10b61f4c02f89df030211dc1ee84451499009e0168873056e0d1c1678a5304ba0aa407b82c10b4e16a415f8a2b1476009c27281d50c4a18a4315869d008207de2bd85de8083294c51d84e504ee095413e825d098215241fa84c30a622c2c52a800b005619944ef8a43043601040fb4cdb856e21cc01680f711c61fcc424805f13be33e456289a101322694502811f19ee00ac66d8a2a99f30b045158c85823e2692641cadf084132064c088e3127e320c6428c8101a208344548c9b82b21a5263dc36318f606643c1811f0ff12c3624e83631603047c0cc4af98aee084c1434a8f82be2e9a15dc35b057609da439c02d14960adc165cc9b11c60cac3f942b7805a01ee62f89aa805b00b419c839706720d5c1ac8b8c805b23ec439802d06f6094463785530ac217741968aa9056e0a7c03d8b0115f22bf203dc873005a0dec1288aad067603dc1448b0f00a633dc67c89de805b23ec439832d067607bc4398d05065a0cec3508a8f00f6175415b802d0596340a0f7c1ef19f231d2547c8731a0a0cb419d86a100f6077c015827c8d43277c350805f0fc501ee43980f7151e2c3403d42b7856e09c2683c11f156134161ca8873961221ca681c1df0f41340618c88da99f3017c4024cdb801e04da3f7c31706561fba4aac50d0af121ce67588c510e62db44c9487391f60b3c4aa887293ab0c5c525495583de1aa41078b9517aa2f3c1068c730a1201544ea80d112a9331604c8196891b12344ecc0a7011d24e658f8694911304c40c9487391f632044ac458385360bea138c27106b901ee03d832d06720cec2c1888910e6012450d8cc501a2320444e458380960144681407b865a0ce419d80f71a0a01ec4ec827504fa02342c1888992721f8c66d88888b070a0450d858315fa33124ecc0f7162a33dc68088d112721f8c444805f028a276203dc33b06720cb468280f703be01ec67c88738d421f6c46d8cdb10e5341607b860502e201ec00a80f51a0733e4680c6a1198a286a350cc810d421fba67fc1b700a206e267ec135016e068267dc02d03410a065218a1b0502295267cc8d10d421f8a596cb2d036533de015807a99eb121c24584208d231a44210495591a224e418b8a850b6a2cfc4aa4cab87d610824eac9d5195608ac5134cf3811a2c5413c4cf183e20c5c53a4cef8a1e014c1084a47809201fc00280f493bb2774110821f13cd2776523822b13b933b621188ec99ab12cc0db8cd503711e86015827483c307843d04ceb86fa0e5a674c51b136921f6128887c99cf0e0c5544c578aae315a43ec38310f933961ad82c499c701840c04ce185da2e54354820d179e337e02a8b3e99bb017c03088e899b7051451947f780be018c3fb4cd9853a042c16242cb86b60b2a1f8c36107e12ba6128855b0bb60afc13b487d8ae62ba22a6c87d188222e22a5cb1f037113062a684c10a952dee2ad8b7a98b7316c1624cd783ae09f266ac153163d0fc6162835d03920924131425984b20fc262fcbdf18bd334e650878299a307741624ccf8a7a17541328cc983920b1a62fcc5f0bbd331e1b68b390f05330628e8a5096eb2dd45284c7f96ea29fa62fcc5f0662330262fcccf060e31fc62f899310c224ac1b68c430c26331a62fc2510ab62b1c13b8091057e176c430849306c6066c3098c5e98ff333c1838c7f19a233246664cd1999e0c1c430839106c6195c2fd87831382156c56282bf138e12740cd809104f93306667829b10c20d8c6608aab1256271c62085fb0cae0e3c1c88371064e231447d81fb18553306430836312b20dbc1c786570bf61e0c6604ccf93260c545254ccd8712310c1b1882c9993) (q (ReplayFast.packedGroup 6 0xb72136c4ab06e209b2689c4a90cfd34460718c009a1f30fc3098c7a9a1b137426685aa9a170e046184cc386e223123fbc0a10a8e1fda617c5a519852e8e259837d185d2dae0fd8ba2964b2c945b581a0991f0d7417282868eeb1dd464742f385060bca684c33306720a9a277ccad09de138264ac05515d91536509854c8eeb1dd464a42cb8596236c46b830911c5341605b8d03825e068207cca0513be03e450d4187830e06da509c015001e03d2277c4ef003203d2507c23f047a01e429349d3941e274c1118a1285df0dd41774cf981e20a2a5bbc36716ed33765f1812919ba300a67bc1cb11c52dde24e8b7698e708346398055032533be0648c02869b128c097834c8abf05542af4bbd977a068a676c0550221317608e8c5c8567024456a4269839628ea126c35f0565024e126809304d133ae06488f299bb30540734c0f878e01622e1cad5182a311c2e18c0e99372c7c64d801e99b704845584cd386ea264a2f3c24b06ca179a479c4af11e533460028015027533365f18c1502752aee2598ac9094619841f58abb0a95328e0ec8ca29993076c13e4cc386ce0a7c27b4cad802e004407a45178ada145c2bf4ca98b6a173a28ac51500b60902651c0bb04e916762ce8441054d323618487da990b15940b48ac48ff332143fc8968990b0c7c187898099070a8c17e4c8183f60dfc2b142a5854a0d7263bc015000e030263ac01501812da60458b6898cb0de45d04c6386c6334a62fc55b04ed3176090885a988b184c27b4c1d863a2ce45bf4be18382070c11f429f824a0a7a5d3c1d9017609f25b4c1d901812d7601580c096430df45684afb85420bfa57cc36d132517c62f883908a9308fc2a4824495af0dec5d049f1824a22fe2d282b28ff30c544b047f7975e32a460e45958b2a30142df47df810628aa3e9c4a718c91efe5b486a186b63112323cc630c2918ae18f838c8abf0a846224549805e2f82178c2f1050d14c6150835c89ef0d9c24e812503310fc61ba8c5c862317ec0cc430b807a13da177c14f095a0b7c32381ac85970b2c4b0831b13010b2e185831112d10a7e56b82b282d309e413b8035169d01ee00b80090181009e07b802702d201ec14d837f053e12945f1835d04ae311c165832d05820fc2165c0f7004e0a7c252816900f60dfc14d835d04ae311c5f182cb16da0bbc1f8c6830bbd0bbe1bf829b03f60bf46228c110bbe164417742cb853e01ec5ef8b6d05950a7e14f807b16da177a165c2cb14950f7601a803305890a7e01385490d4101ee0b48ae100f50a464c981778b6a273203dc1770bbe109403d8ad5004e0f74502407b82ee177c03d81770ff20a445f184a507e2292a148c09100f605dc3fc8291191a18aa148c9ab02ef05dc0138ad50a6228120bbc16906f6009c07b87f702ee12945f182c10572176c1ae825718ee311a0bbc02700f61fdc19c80f7018a0fd43ef87d313bd01ee03d8993004e0cec0b48bd102ee2f7c1488531140d0a4618b88fa82ef01ec0b4837b06762f4407b8bdf004e031425087bf053a0a7c1488003026600ac0c98b3502ed0a7e07b802702d22f7c1bd833b17a21efc14f8ac9018a128445f89f10bb6157c17449f1804e03dc45f81690b520ba2148c0f7004e05a45ef837b06762f443df835b017e2c8404580c50522108c492c4af08e11efe66187be91e710841e1843491a30b2401c82c68f7f1efc5ae48cb801a000c06148bf8032002c05f43bb87d6108c1dd8ad88a6f14dc01782c490af04c45ae8bc08ffb181457d47f98ff2328c4c047f993560c4c40247f7961205a2148cc8305211f8e12b80a90d2d1f6e1b683888fa71f4c66e805f19d91f4e3ed87f908461fda3bac149028a22fa325c64b0d6918a60e281c30511171e1038ba700a20a2a0f7cb2b03dd14de1628bef03d10ba62ba857709c10afe079877504b7075402a828683df0a2c6078207003d075657c828c82d3009c0b481ef05360cb40ea84a517c62b5416085db14ae14dc1ae82e90bbe29642c685c714a10756013816903de0cb42ef81d5140a0f743418559057e294c51d826104b507560b481ef065a03dc013832f0662177c06287df0d06277c0ea86290fc61f4c548849d11e6017c3fe482d87e6311a12dc027124a20b20f7c1ef004e177c12d8ad50d43281421283dc84b705a40f785df04b612945f183f18582163c2ed425b804e05a40f783f10bbe03dc06286830582096c51541ef82d20cec19c81ef00b631d44c988fb03e225620f7c8fb03de1a823f1c8d10fc50f761ee882d013224823e9c7d300be207a3efccf70056003405f46298fbe017c4654549804e03dc21280c487e305a462f833d19010f7604b885685b3128c656425b90c2201408f89c682d315241ee84a5004e2f8c56a8c15025a0b6414d8381180e2b241ae85370112176c12d85a709b6134400f85bd02d20bfa16cc62907ba2b540488be3022e2f7c642895913e2092c4d5836118f6328c32b86590bce182c2f683f10b3e20144c9817f05b2173a652c441092104d609a8cd0990b15241ee84a506fa2f8c60a8ac9025a152e2598ab70a9515262a485df12b20f742a48ad5004e01ec46280f701a220144d58329143a10946524c7b86c20e3a2a4c8c512b20f745f18117094a2a9c4028b6d1326152418c81450c0e05fa3ebc4af195515262a48a990fae) (ReplayFast.packedGroup 6 0x34ee255870c9537006400580c109b613542bc8ae10e1a1be43ad84ab0eee1a242fd8415187e2adc39185d9158d08961128a9b184134e62498ab691371264394c3630c6d1c16382889b0e511bc624c84950de10d1e167811f068d34de064826c975b16945d6838c9a6b0ffc1c6486b90d61a22699c4990cf133160908cc48c3b187425e4d31874612c40ae8c07050934be2598d289a5b1274695c5a515612a1e2ad8c4693f7006462349e789ee186c22543b793ce0edc4fd49f78ab630f24f3c9f7079e0f4454343cd879a279a177c295061e16d417740b5874a0e842b280b515b134a62528ab69a4f184c0cc4d2585360cb41644d2385360cb41bc82fa9a4303240d54d1f8e1a03443984b5b86fa2d6a581c37b1605309624381a2841f1cec37c8125041d2d0e161827c8a3f0c7c61040638a3e018c2bf80fd0ad20324612495f894e12ea316c6150cea1122291c4b909c712a43b342e785ce2d0a268c4c709a2159a119c4e30a4506fe31681be82eb143c2de410b92be25f41878964809b042c0c28174805f0134017823300fd140e281850d04810bc61ad82f09a3b047c32382ce9a2b0c543ed4ce195ba30e2662c14515ee0c3430f4ca199422a32622cc4507112fde5fb8196996b1254658c4a91562329e59d84b699230514645c37513dd31ce28e83170ba5305e2be8bb78bde1a325b7c38d16b30ffc25e4b558aa22d525a3c35f0c55083e1b3819883cf083c10684c716b107960f281e70006131c10949dd895a277259cc49f1989157e19b855e8aeb0d9c60b42598aea0962574c365176d1a461b1869083c313ac0f04a8986de0db449d4a6b86d2066a079c42d01e524d62fd822a9063070c5a347879096245c61f89a28d232ce40cd43dd82560f722f2c4ab0952230a079c58b01e5171e17f879509721a1c54c877b15ee1ed2230c0d111350bfe2558794844b0dc461a40f396de089419d8a6b17be0cc419e859101e61094214858f097a1a2423885fb05fe118467085c704461e722e3c38518de338401e80f904de2bf43c3446185162ba456f8cf485ff031407c82fe844b1644079822518b22f7c21284bd018a1a2407c85fb05ff1e8c3c58c3f0f8d08962ee8a6b17be164407984250852163c25e86870d1211c42f2803d153217ec17f85c7044a1a440b181930586176c67a851108c20c02348c69103a21e743c3c875151224d2348c6a918e5171e0628a5113be293450280f90f0d0bfe2578c25051609640e1869105360dfc0b182ff0b7616e42e3828d181a324427046918516070c12c84af184a2f7c56f8cf51062143c59f8141030a1a4415d80c501f21e543c587a3097e30fc3dc4c7398e62f540c28b3e98f312bc2104a8b81a232c2544c0d111a51a4625783dd02c2309434849f989562fda4fbc9f7079627e21dbca89079a2a2a01bc037076d29ae079842914d531361b1867e966f0da40cc4ae3940a294c1fb8a4c8f0f0f443c34a6b88ee300423848e7897a22261ff839090a7005400380c283bb07040ee479984ee329c13c477d894a176a358c0530d61088e4ef8a510446290a110c369189903ce212822101e610a42c7877d08ee0cec5848acb19e60adc02888888efb0df4567847684431094079855b08522dbc5ef877d14d6105c2c88220882f03ac1288417158d1df65b78bdf01e6156c21480e908e22ffc1ac8279082f09dc01a80c08577077c65782bb05890a161d384dd09aa16fc236422b86c6066a0eec1c504ed06c624b8495133d03ce212842916de1df40798bdf007a1774064859111ce0cf41228053048e07741418413082e00f406484bd0d1211c42fd81b101d6306c14281ff191631f42df83a708da05041158852836312f434485fb0d0e2a643cc885281e712cc55180ef01e60cf42f98591048a091c57681dd09aa06c21eec44107b929ee3d18c3f109b17ec412c68909791df62128b6f085216445ef803d0192031450289df14a22b8c3be83cf0f0d1ac65e786b116a51df625e868d0bf21df45fa80fd109a018c41247c5892e12543e2484d897a1a342fc80fd00c619e468a884c8bcb1ae41da85e509e60b32539c4a5191129b642589a301321ef20d8cc790362064a49ec4470cdb19b432e485391022fb440b403d8932125c24a8852806f00f401b4751892e12543a848e78f2a09b43de4831981a176a0d8c0e9168a06c4564481b893212543c44819894a12423d2c14113dd17ce0e08a6c87bb0a7459b422b895617cc0d5422584fa09dc585835b07b9088625e86930cbe1a242fd8687153203240028cb50f32089452889df15c60e441e7822b04411e6625581af06920dc41bb893d10621e0c3d24005800a000c07a477d97ea1df404c809b10310886110881b11ce02643cc4a6d838608f2435c5fb187d21a64358327062a21a2535ccd703ae30f415b404f809e00bc03f49ef895617cc0d649ed805e32d2272c4a909710896451878f101e02645fa422197ea1e6210fc21f0442089410e822909c9088610f822b04421392112c9ed044629aa10fc21f13de086411284e493df29ec10d89fa843f29cc536821f13dd31e6099812b163d00de01b803b18f1346e10c8a3a99172b24645835c9a3312ac25d4935926a309a616c1d7185924d6136837706ea24d244dc377184d21ae43583171135345e32686549a2b026c5fa42dd86e6)))) (q (q (ReplayFast.packedGroup 6 0x6b2282c49d024a279a169c5050b360e92043c2d505a229e2019ca3905a628d2005c0870066002a2e4cc8717d9002e0058a9c8b8b002c65d456f8016326a2a7c00b168914ae00589388a47002c66e41ef801607ba174c00b05d113c60058cd489cf002c59544e380162c7a073c00b01cd138600586aa89bb002c61444db8016153a26ac00b0add13360058c128927002c606445d80162e72217c00b1721019e0058066874f002c33243a58016138200fc00b003d0e8e11e852a8743043c0d142f386c612644fc819a844b0c741124267823e065a107c00b04f209dc0438622837b072c13340bd801602b43474063801613c4614402982622e7a00ec3311699004e0de84e700522e92005c0bd003a1c341b8876f00161b443b1849500261d9c4f7826d097a053c68f86930e8a197c394838f0e460d7c555873a80271dbc05e806307460e942578d370841002e17983a1085e02f437c836305e61dbc009800b00ea007438684bd0d121a4c2fd865f041e305c6108307064e1c5c1ef8c5887431dbc05e801d0e1a0dc40058bdf0e760d7c25e831f1a690bce05e801d0e1a0dc43b78d3b00c60e8c1d284bd0d0e2a640d780c9124a1082142c65f043b0d8c68a401d8ede12cc005801d1a622adc2508d2f0de2138c05e86f909760d8c34485fb1536066a0c5c0e11805061e33a866e80171dbc005874d097a1a4c32f86a30db902f6005874c816b0d7c05a401d8966007205ac31d0719007603183a3074a038c2104013885e1d42005c01d030e1dbc03180131a7612ec3438a9900161714167870d016a1cc40648280816b06bc1bb87308017061c0058b870df2004c386801d0ede004c69d84bb0d1217ec3438a990dba2bdc2ba874516da1cea00ec00b030e1dbc2498499092e2dc405a86ec80272e8c005c6d1001634bc2ee800b0026018c0c385c5059e2a4c26d84d5099a0e9426e84ef11e61aec14286848027002c0c3876f074a0e840098493092e1d6c05e85650815004e0058d2f0ede004c69d818b0d0e2a6400e870c831712ec3b7401d8ede12ac0318187161e032416783a3074e06bc0d5837502821b743a28c1f0ece12bc179846c80271dbc03184db09aa13341d183a509ba13bc21084af0dba148c3438a990e1a347c60f87048017002c378876e80171dbc0098d3b08ba002c26d84d5099a137436e870d0df2324462487450e760cb4584821c80271dbc22e84b30315002e26a84db0b921374266800b09de16b422e80630746007400983a50dba172c21084af050a05cc113c379044d002e22e86dd08ba1dbc2e4800b0b5a0df42e58019050a12c40c5cab7094212f434485fb031500661968aee80170df426a801d0026002c00c8aed174220c22e5c76f0e761dcc37c45c980c6061c167825106f6135400983970b920b9c10945c986f6061c1cb8251003a1374684835c88bb061c031845d0b8a0b3a22ec45d09aa004c2e482110b9616b462886c10509172e26a80130b92084403184db099a1374277828109aa177426685290e56330438845c988ba0cfc59084d509b6137426684ef1a3e177426a8a250b92172c5148a2707be2d5a22ec5c508b91a1626a84db09ba133410ec4ef00c60e8c1d28421095e16f410e45c5830e018c26a85c506f609445e88a0d07dd171626a80130d762bb222eca5908ba135426e8c510b7911760318187059e296426a84db09ba1334277806307460e9463c85bc859f0dec2b1421d9a3e287a0c3c21d0df21dbc0c3821d08ba171434286890bf61afc3628369059e1b2235fc76f09321a1434485fb17da1c8a342c4bd0edd171603183a3074a1b5436986bf09322fb433c85fb01921a244af842088bb109c22e447386d20b3a22ec76f043a12f434485fb182d089e1968b52843b136c26a84cd00261774252821d0ace176c686822717c630441608ad51612040c5b68aed047a14a40e88716844f12944fd821d9a52061c21184af08e5086629e8ad883d31a1410e8219044d061e22e800b099a2b440f48c5106fa135426e84b315461714009801d001600645708831050a1c5c5208a490432086c530818713d11b0619a815b060111762ee845d0ede34fc69e837b072e1dbc26a84cd15a214a400581e908ba018c009833504260a2c57e80c90e1e1b0469986e095a32b4469fc45d0016006456a84a517be030c2038d0d0bb52b465e88ad108ba1dbc1be8d3d8de21b4437c87231a3e19e269cc4ab17f11176266800b1a7201cc19f8d3d0b22091c22e8bbf03d9117669c833f00e6135426680130016091c12281ed08ba2bb269ecd39067e01cc26a84cd00262f4435d8aed1846091269cc4d500261aec109842d099a14a400581e915fa1c5a60bc6f90eb630fc391421d94ea087453f4a9b8eb61be404c86d0941b0cd458440638b16018a3b9c84d0ae91d3e0e58a0c841f083c3b1472986e231ea334c36f071d105660b84bc850b1d142da8766837f06fc334418b8da21d6c37c87630dba047c59c40638bbe135426d85790ede062c20a872908462b843b783a3097a1a1c3468a990bf217bc368874f0ee61c3403184ab0e2e2b5c3a2837507e206b43b3814105091ca66948a9a8317136c26a84150af21dbc570818b1a5234e43a686f90e521c320c5c4d509b615e420a842b074613741d3847716121aec569818b08da11c23fbc3690fed) (ReplayFast.packedGroup 6 0x60c00b827b0efa08fc11e859f0a4a161c03e81010066062200bc715017e01dc56a81dd038600240e080170ab2030c03d8103048101ee2c68076803701dc38a80bf0306070c00d81c1199a01ec11e82410b1a010203dc01b030633345f1811715aa00cc0e180090022071c0e08185047e0b1c292859f00fa04040e181c1047e01ec04381dd0b0e0a2c0c4c74903120acc38c836106521452159c1c3050106260e182810dad061656a8ac903ba00cc0e18041065e15642c28385164e0a2a0c1c4a503ba133c0e184df0382005c5ef85ab0efa1a0c2c68c4700e6090205fc0bf0067077401940bf8dea1d240c480bf06c606141c740bf8e2a02fc3748183060e0cdc19e873d0e660a5461787468307198c03d86c6817f0acc0c4871509ae133c0e181c1030608fc3318a0f038201ec0ee80bf0d8614ec388858d1415060e183833d03061b7c37986e509560d7c1c6865d0ce204fc377418385ae0cf418381830e6a0a54617875c83070c1c03d81dd0d9a0d8c0c186fb0442109c38042d7866e0c1c37386ff05a21cfa159c07703121c543a486f509ae137c2de85bf14b2077438f83630386070438882b31476290c529838f04be195432b864d0bf60b5c53584990e7d1c460e0858f0e450ace2ac858d05660c1c5f043a38b6a29620c4c1dd03120e8c1b68740874700cc3a4418980660624043c74907461c4404386cc8b7b135c0e184df038e0e045ff85bc8e630ca4621472d89561b52395c1db18791c9e0fe8cf88e4b12842ed42118382007c12b8067169608422f0c107008a17822b3cc25036d13660488104890f13642b341b5836a121c0d2462399c215d2143c37f18320a1a28fc65f0a3d0a1e1bf8251050e081c311853108b9188e1bf825115e2188a38dc31f01e907be1bf81ee87ff0dd41ff422586be0892133c49d04cd1c260928d2c85e30d5c17842d3838e0b4a00cc379003115562aa8c6a8c530dfc64741ef8c5207ba15dc133057500de4648036857f0e0c15f41e189d20782375c49511e91b8e18f88e68be715945c041dd83ba01da159c0090022006c00b8691056612643a9452986fe2daa13dc4a50bb6133c26f827a80ef01dc2ef42b3893e1a4213dc0410b5501de26b84cf0386070403b82170a522b241ca81e880ef2b2413d83950e2a135c2678be10be601dc293427b8d9a01ee03d86e30e9101ee03d876a838b0c2414a824c80f7071403d84a501ee005c13d8c4703bb156c0ee427b80f62b241b58a930e3e2d6463d41c58dc6177a03dc6e30bbe03dc004801700f6071421282b3140902fe004801700f702fc375807a838b07140e0855b04f51b8e371837b15911b8e37187090dc61cb407b8cad153d1c5e1b18ca08c4f0d9c3c142b38c4e0aca388c36f0e591bf6337862181a2188236cc363093e0662313c09701321c6a1e9c06107a514ee38b8a048a2b0e3432c85ed0386070429d85150ba513062558af687ff053c26042d186c6060a0c2c6570bf61b64586875e830712ac24c80f587fe0e32043c1c3038a0e0c37e4033830603d4564837b06f20df426b80110036137c0e381c10b7e1c24396803302e20cec0c282c48067070c019833906761c5436c81f1028a28d2019c2d1010e00cc51b408785b6021c53a42d1950a021c51c418395920de43a040f595920df43848ac906f60de41be81c30022070400b87370e3e1d0439687250e4e1c54313833f0e2203d436680d11442288c51282d1142e0aac0c18a148e4f070c0e081f1039629a2392cac906f21d0436c8145003600441be817114651c4603986268e07135c26785288dfb0384143421b94de27d410d8a748c4f070c0e086268dd715940ee46e386fa2b22331c0730be50e8e1b8870885671b8c04d86ea84770d9c60e4189838e070438883a30b3e0b1c39b80f703820acc38883a30e061bf411d818900f20024154801b0276198a381ca01055a281a0c4c0f70dfa00240c486fd01ee0024008807d03821c441d181c3038e30ac07b8b1d195a1c942d2872701a21c0a392ca1d055a286237ec23b0e2217ca1d1c71104760acc52b872507020dfc1d146638012005c05f866301850e8e07b86fd099e002400884df002e16ac39583a300fa04c405f8a048747135c26781c303820e8c121472b8386070411e801701ee002400d8079026e2b5421180c28dfb03dc6568009038e070400b82c517c602fc5008a0713fa27fc15586fc8e4b295c26781c509be2d8a37ec6fd01a21c92388c0f70012005c159823b065e0cdc50280bf0036333211dc71504761c44525423b81ee08ec38a42b385661c7a391ca530e2f098451d42b38566025c37a45bd82b616f4182423b8386290c0e08a3b03862bf410d823b13bd1c460e181c11a36290a387c37f04a20a341ae82a10546018c05380b7003d1c3604d8099105d137614684dd050d1c1601387c08df30a3431480e6801b003400180c08de3053c18785b506ea2a92376c29b06620b22370c49f01321a4236ec3f90906112236ac371193a2a2a369c14713dd1b4607186948d930e0c07081b28d8b125c31b46c18756126c22746bf86f62a52355c5fd01f91a3e254813e8d0b169422543ff87fe12e2337c4ab151519961be8aba80c70944031462384a22b94031c287158e018c13a40eb84a2029c0758bc48c3f0e1c2ef453b830214ec1c645cb8c3e)) (q (ReplayFast.packedGroup 6 0x7c428e85e0845b17741168b6d0cc508b642f8499139e255c4c88803192212f4461868d06fa18bc1cb822d0c9e0ce447c422d8632017c116462d8bca217c24c862d0aca2b1c04884bb09321a242fd819b06ce25da316c4990bca12ec31689be8cc7217c327c9770ee6200a316c6890bf6189c4bb42cd99ca2e2c166462b83ae2af413e85d5192517ae3158be28997311c044835d090f0af45b0877d0996121a2dec0fd08ea2f8c25281a5012216f43e685eb0c57063c58445eb939a230c37e895689e313c429145e9801e000c09d44f18bca13c43438a991186193c401418195e60602278c4f10975170e54c866f12ad16f625280fd06fa030e0d18c1509662d4406145b783f60cdc641438b863e310461785fb069e0e2a2c2c5a50ba5152e048854e8a770c7c1d5839c81fb03f44e642f38efa161416b40fd8bbe109407e41cf958a27dc27a8559158e00d4128853b07062d3c1ae8c3b0b3201dc2aa801681fb198c4d485df0f9a03f42db85eb0b86152c42f892905e618640e788c28a9726fc42f854b1a1e24a22dbc0fd0f9a16dc57089bf125217942de849706c219fa2dbc5e90b6e247c459862d129116de24b85b7118517a65ef89eb12ee152c4ab89291322162e1af862b04960a5468b40fd8f9a1a643e685e901fa156c3e689f704a22b1c2b9803509fe0a3442f85bd06fe162a34cc9bf092e0f942f288c3097609b406886930192255c32f82510ae60a341bf89910cdb0c541c846638cc626a22f4c87d0bd1198e27388028c9f2bdc4c8464d85360cc46738c0302b60e043588c2a8b7f02dc00841cf993e16fa0e6c1cd039e137a278c495092e26e21f2cbe3025e13c456a40fd81fa17ac1f2889b18c622ca1f2c83707ca204a316c3610e5916de136863701a20d8447f43e581a209b2000c15107ca00021d8c3b10c9e16da310c84d17f517fe2d2812118a917ae24c849710a917a64df854b18c6217a2a9c5610aa6005a2a1c2a11999110e05d84428a3314642a185808b1726fc4c883150dc1123614a830f185d01f61c182511a0a159c0d9807d030a12340dc456782a604a42b3424d95720932116c51d0459131e1b3819a87df19bc54c868709561dda0f5c2510b16163c1f78277098e07aa26fc56f0b0d07761a684a303ba1a5426f81a48bc7147419185d28bc331fc52245c38b86026c04c882a8b87247c04b88548b7f0db44c845bd86e2230a0fbc1f70bc1004e0fb8012800307dc000459783ee17aa2c3c1f70bfd13160fb84c48adf07dc2f4455d83ee178a07ec37106de221a030c06101f914ee1c1855d04a2315c5638c7d017614ea2a7c06101fd152e1b789568a7701dc07686f88a5701f43f1452587e6276211dc36f0475148e4c785c102ef05dc52c451586261e6a282c51d178e0c8c5e543a18d4e0d7203dc07b074113c6053847a8887128456283eb0aca12442cb8cbf09e61a64003844289d3048434244e78652239a271c37d0966199453981b889bf02a40c24493865203d21d1c36f0cfd0e7e5928a3a873321ac3bb4303817a340a0fbc4e3060607dc3b6849907320e7c3a583630ec2137c1d186db1a2232e4367872f15220dbc2678721071e1d642498ac489c7138c3854285850a1a4a181c30309c61c2c62884de860707dc3b686db0ec2047c278830289bf1db426f876489c71db40fb849909cd0e8e1d181f689b70cb458444cf86de318a1dec091022e06820e2cab9038900ee01d8bf1077a068222ec16115aa02e605480b900210f0627584e90ef90c0e1cc839f092a112201dc03b06062e643be43bd877a1df20fbc1f70ed90e761af85a507820e320fbc1f7092a1d820fbc45d0dee0e7c1ce81f70012138c385400989622d6c1be8ad517c600240db41f78e961bdc0fb84a511ce0ca426741f788ba1bdc28284db09561ce438581f70ee20d7c5f18c0715c2045c3a1872f15121f6c14a86550cae193431e85e704920abc39081c918bd141618f873888bb11743b244f18ce62092273c39f073a138e2558484836b11040b2812d0d3d036e0da80d781b6035c00840e786fa039a0d9c38300fa06ca26fc7610952125426dc39f073a121222ec76108ba1bda26bc1f105c111761cc839f094a1db42548495194e1172266c12109990fe608b8d24830f0fe40c3844889ab103c24844cf954e1b6a1e0c66d078113362d283c08927167c49e447b8252062222ecbab034511362d2850487470e641cf849d023e18b458643218b820e8a0c0c05f064206021e0c44d08f6113a1d2c59f0ba50e8612882a104ee2b1c01a8010870b188454542e995ba189a16bc4a50b850ace18a8319061e1fa213dca5b14be0f2c52e4261825202f211fc37f06662d22117c5ef0c5e17e428e805f18120cac5c78261045d083e25588bc83bb12cc1f584a3010e0e8424841c7926a1a220dfc70512d9011e1ab8acc8017011c0df83c08013002400541c380121c3a0e0c009041d02f600480bc831300242b741858012153a0c1c0090a55040e00485228203002417440e7801213c2061c0090a9502fe00484e6810f0024271407d8012039a03dc00909b501de00484d480670024266401f8012124a00dc00908b9005e00483a48023007c004c009042e00442c88702802300240e181c115f9002600d8715017e070c0048011038207745648ad517c601dc1b58383022e) (q (ReplayFast.packedGroup 6 0x76c277426f819212bc1ca81b709fe116c0ec85d904fa02445fa41159086099c3f540b7802a0cfc23b8423095e0f7c1eb83e1072a0ce41998b5b01f202dc0068171022a2cfc236818104de09042818aec822b00345888b2904822da447940b781f212bc08a80b70d2209bc1ae86a319ea2ef2351c40d10311a4625782410d2233d40d185e9162e2c4423646919652140c64a846c8ceb284c66641718c0a00340b844ff895e06dc0b2808689e71104033818083eb0a0452181f5149d05c663a817089870adc0028b92896f014c0248244854b0a9400b447d96b60052210c87508c2234a1ecc6a9179e2e541068bd519bd0ed65098005027506062ce835c811f0044292808e8183083c25d8687153219bc45e4037891a260a019c121030212da00ac5df084a00dc2ef8251002a00cc4fb844f0ab6077c0eb8799018100de2ef8037084a1ef42ef801500660ed42ad80f3006e00f42378191031a318427986aa876b177c2128033002a177c21483b4868f15a467540c18182022c25780f30ae60f64210432f994a02fa01bc5df084a00da03fc1d7065e335c2618c60806f00542ef803308fa03cc2ad834708de06440c6803718c201fc2c887c30f3a0c9c13d407f878e01fa279cbff18020d5c4f682c4868f03cc3c5877b0f96016c1b18329068d0ed607980810ab6075c66b802b161500de1da84f3006d01fe03f804f0056316a23ec675002a11f42ef84ff0932226c4fb844f03ae0244555869f10d21a4234fc36d113d19d623e84ff11360d8c00a8b590cd2221468a8cbd1106219414d832f03ae2e24162859f022e2a3430a85fb0cea1a2462a847f027d11f657084ff06c6301c544847d097913fe27f8679884a177a27fc4ff0c9f10a42ef44ff806613fc25e86930cbe1a1c54c8015086a100455584f1073913fe01984bd0d26197c603846387220c544224401902e19bc41d439d908a30dc41042c3934e25ac27b884a851b09dc13c84f50802031a017c4ed0a4d00562ef8425006600f41ce801505fe12e434486930bf6197c33c864f0f8e1e2c3d881250db100562ef842900661a8c23b80330bbe156c25782c304a215cc4fb8ac7006a13fc060828b051a00541f9802f06fe04f4210846315be08c40c9439d8bbe21f434f842900660e743dd87ab0f0a1ac642684f6873b1f2c3e3878b0f621ea43e1831f075604941b7839c8d3f00cc34f86a3897a1a242fd89a312d6189c425469f8bbe21f401982c3897a1a4c32f86890bf60b0c35184f70d3e20ea355c8ab08c22502351c84312e6133c499469f86de2d1a33cc7bb0f5e069c3c8464f8f0a13dc3d543cd8c9e0f2e33c83cb079919e653383d113c9193e5318a65079e278a1d9c0bb07d6159456284a115b20ecc063440983c609da161c9bd10ba269c2678952858325bc428812513650ace32780ab0021082e20487890ef204743d741a786e22d1a097c0110a4a04bc0d3412d825a0acc194831f0fcd04b615987ed064a2572019c0330f961ef433c82ff0f2a04fc1b886930cbe2d1c3d88bdf005a00cc3de86790f2a0dc43e582ff027e1a4c32f8b470f62169c34585ed0b3e2a4c3e38497094a1dec1948c91034606942e787b5025a0b0416185250b5a082a33cc0330f7a0f94273877a8cdb0c2407a4213854e134c109420b82de0c045a9820b06b2154c13b464f8c9e0042331c6ab097917f61ef824081ff12f42fe80fe8c9f019c34b462d8916023a20dc41b08d9170e05b81d904f916fe19e81d700d62f722a1c35f191906d6349865f168d05860b081b48a4b029c2df444f8ab62b1a019ca93006612ac22785250a860b7413684b901a21a4c32f86a30fca2aac33687f08a872a4c16e84ab09721a4c32f8371168e1fac64885c30a86258a292ca9305ba2f7c29242dd892a0b72292c033089e0dc42558a9309721a2434986510ce6197c5a3897312ea2f8c56a8117012211bc4b783ab0db9113e01984ab1526268c24b84bb0d0e2a64337894104a2113c3fa8af713062aac1bf8524889f00cc2558a931346125c25d86890ce62f7c4d38a931346125c4b585a517c6045c22783ab08de2672308caa108d9170e1b884ab0d0e1a4c54c865f0cde2bdc05a896312660dfc554452597c62b9c6664115891211040d281a3016e04ea019c115006622ac27387d88a47016c11e44f183ae27da019c033022a301c25885df1542156c5f18ad5199a1df45b284410b2a11b223dc35919fe019a1f1c495092e22c208ac115115622f425e86890d2618f432f8be317be045c44c831f06be2eb216ec497137908b618b82dc83e32eec05f8b02836b055c008416b8d160c8c28e8b72806706d467e8183010e05ac01980670a49045668280e997fe0d5c600815d01d2062423d811480bf273402f80fd0b7a1f3442f81f115c217945fc892883e312644948bed0c22170c461837d0cf21f4c5fc405f81fa07c4116805f10022834291405f81fa08b42ee89cb03e2094458487cd0a46009c19988f7190a147402f8a5113be0f8c21a422d81fa07c41168bbf0b7a1f34570862c845b03f41168b6d0c9e16f442f422d83e2094407e8b0906f616f43318c6f0aca2b8427841f181fa1f342de89cd0bba08b435d85c110be126452c89cf12ae264434f833f11f207c428e8b7514851a7e4c8869f1642292c46182d519151a7e47c8699862e) (ReplayFast.packedGroup 6 0x1f2c3d8878b091a1ed2010c77b0f2a1f2c3d88cc50f69000e00a85dd004211bc0108003002a10d401886bb07b100c60258a9310362b14001879d0a5a12bc00a802118a201540e881e9006202040278b3119560e5c22f8ad306d61e543e18a5913de09ec16a87b480ab0644111402f8f2a01541bb87a88043000c00a80210a2212bc1ec8379180e0e5c17682eb05ca11dc236848f06ba32dc1418955084623ca010c00300961e741ed84768007000c211802100060054017804900b20e5c1be856519e500be0108003002a00bc0298565174e0754679402f8006005402c8397047a0d640eb8565158a1284257828c8043000c211801518ca016401786a9000600541cb87d70a1a17d403281d70041019622b8ac4805f005463280590006005425783eb072e0d64651802f08ee01ac060402f80060164257802f022a32aa02cc015067e11da001c01518ca000a010c0bf12a900162dc8c828007008402580030192284c0028053050633cc58a808d15da2af426982a704e20dac3e28055984e1e52002c0550009000e001805587c210d2021c6b908ce09da007c3c10a4d000e21a846f002a000c1cb835906ae10d40028b8d0786012c02183c5001e17a4666806480870054001839706b20d5c0028b8d009600841b5814100aa05c457581a1103627bc3ca4005800610d41ef82448007000c00a833f07c211da001c0150042012c001833f06720ed433a80648007001421a8003002a0ce419f839500960f0c1ef804304620f142f4820500b211643488065841628aa02cc111167d010e1e184af0792085c02c84f308da2ca40fa4005802a0cfc19c8003086a0f0c18381410792085c0258b17097a1a2c232860b14b22f8c10589d7145e05fc021400380ca005419f80210c0a07640028003086a0f0c1e285fc8043301c00a837d072e005423e84b106fa06dc0b28cff0042070419c81810bb21352010c4b1002a0df40db816508f60084032c07108690086025801500123144258837d036e059423d802119fe0ce410b81eb0d522bb427c84350792020c10589d700ca28ba0f5c01509620df40db816508f6076412083df086907561be84fe811b023458a8274822315e405fc2550a69012e00a804b022207540f58bbf06f607f4167855504a23214128852f194607fc15280be83fb0054025811103aa07ac5df82510942321465184af083a0cba03dc20700f60d720f5cb03177e094425783eb076612846428ca503fa0aca0eac04b03aa0054506811083ab0054025811103aa03c45e884af16122efc128837b03020d742f584170bb2124420e82cf08d6084c0ab841a83ab2f445df825106f6075400181eb0fe5070e5818207038509be104826e81570dec2b2825118de0d7423b8181078602aa088c04b002a2c241bd825102220d74578862905ce0a8405f82cf0aee04042a9840882230054025847707862b84584837b04a20d74055843f0b3a31bc636856104ea137404880c917e902ae25782a301e20444236859b15a602ac16742a3895e2c3c581857719da2cbc236407b8546082403d40ab82221a74236404b815611bc05584290095077e6368274809702ac025801508460f5c0ef8bcf00a6301c5b6808d162a2b5426141df8156012c0ef8c07056d077e055804b002a077c1cb837d056f0f6c15b41df81560f6c0258345002a0e5418383d7095e077c0db82b683bf103c0a0854d09fe077c25e868b08b6182c2ec85d70fba05fc08b8b7c87af02ac1e1804b002a0f5c1ec8379072e0bb417282eb167e32dc4aa43d7802a012c05583d707b70f841ef822287af2d6c15bc6eb084102ee23088b6816f1fec45b8c91131502ae00a804b016e0204257840f0bba10d461984a10176329404380aa816f00542ee80b700b610d4619809101fd02de025801516b603e42ee80ab812212bc00a852d086a0fac05d80ab080a100c6528011078e0f3405b822307b21aec23b40b7919e1bf44364081948e3144040404b8096005405b839706fa0dac1ac8357171a0adc06483d715962b542b2803d184e12f445b868d0bf2032440b809901f50f5e5098b1508de3334211800c856f005405b839706b20d5c5c6804b07860de421182b708de0f841ef80f9048a0f140078ccd00190f165888aed0a1a2cfa15bc04b002a02dc1cb835906ae2e341bc837d07c2108c07c846f02e318140b88051962e2f8a025c015016e0e5c1be804b00a20adc2c78591096e33ca15bc015072e0df41ac8357171a0adc02483c519e50ade509800508ee064c5af843480a300542ee84af002a02dc1cb835906ae2e3415b805108ee01ac21a83eb0183128465282b280a307643d0404b802a177400a80b7072e0df402580051426014406083c58aca10d2025c015016e0e5c1ac8357171a0de41be82b700961ff40378157056610d215bc4af01f210d42028407051a2b12137c5bb060100be354802e80b30f1402c402f805e141c122402f848a00bc11e4115848a08f4276869a816f005419f8477085202da060c067038102de25e86890bf61a1c54c8015067e11dc1ef83d707c20f6c1ca8339066612bc21180b70832103c137854d0cea0adc27784590922176408a80c109ee1002060c03d01822b8c4a34115807a12f434485fb0a06210c4b980990229140e060892e89df11b421f859d030232dc14182410a26))))) (q (q (q (ReplayFast.packedGroup 6 0x2602585df001202240258005116e12ac1b880148113012c00289a28013139c02580890006001400487b91222211c24c8bed0bf61a245708d19114502260048089070603840dd8141016d03b61b08363104d02de02580051346216419483631a3a26f2044c04b000a268c42c88b706e20ca4168404b800a1fec0048ae1000a22dc05b85dd000a012c4e180ed095602dc00284bd0d0e2a6457b898b097a1a1c54c868d0956000c0028009124608bc04488ee81db00143e340b7800a22dc00280b7170e12ac25e80ed0d0e2a6457b898a816f001445b804b800a012c00484ab016e216462584db12e503b66328b6d12e6248c47780c183960e7a015c5470055018e18c8365052a048445f402f95c20022002c00915c20012015c3611a1e0d440174005805600143ec402b8956001424b802b00c6000c25d86930cbe1fd439487e080c700ac2558005092e00243fa877704da1a4c064865f0e521f8414382510fe2150c3f5889b0faa02c455e8c370fb900ae01584ab000a125c031800309761a2434688070ef61f8432885f90bde03b2031c00906f612ac24b88070eee1a2434685fb0ca217bc03187e1187e151c3ea84a515aa02441fe8b8f07ce1f742578a9500d7329466640638012094425587770d1217ec1bd8497170e1f5412a87f106ea322c61381410192018c21f806b0b360d72035c4af0c21018e5818b0f0a1a09441bd80630aa6024426387eb18de2c2202ac3610d8900ae00485dd095600143fa877702e20dc434386931532197c25f81af184234540a080c9060e0c9c3f887bf0fb9002e124863a800b12f402a80c10006125c344868d0ca217e42f780050016220407688c6801700140608794800b01542ef802b0d0e2a642558af70d1a17bc2fc86890ca201540608003092e002c002821101da243a002c00900061a24255868715321a342f785f90ca2125c002808900d603b604d854707fa03ec2be83e7068d01ae03588cc811312941bd8333027607ec04480c9083206ac14481410d4102260fd84af05161efc2068af480d71a2c2f6868d0bde2e3c28e832b0a7a0a32002c4af094a0dec255868d0bf21a2433986510d0e2a6424b892d013615c447e833303f604ec00285bb00d614f41fe83e7090612444e484690bfe348c4bd406b8efa096400f801707821522005c02b0d0e2a642558af70d1a17e434485fb00aa0304001800904fe03140fa806b086a0f241e18a090016280c0fd8089187e15c441040898d1617b434485fb105e24b40f180ed03d100ae0608003092e03d40608055011200241bd8687153212ac57b868d0bde000c3e887b50f46151c5c7879d066607ec002813b0b5a16ec0fe816702de0bd41ae84e104ae0f04008802b048907f60fd868b0bda348c3d883250b9e16943e5413b83f62f6417e81411a420bc2044c0c103f9015625e80550bba139c4554055818217743438a9909562bdc02a80030012129456a8c1517c6311c4298089027604542738982822b0dfc58240f589561ef43d1837101e9015625e80c100061a242fd80550d26197c34485fb0d0e2a64060800305420dc425f81150e6220ba150c0c10bba1a242fd800301190a361d2877c850710b42ef408d811a212a13ac5ef171d09c62a38b8e84231a1c54c8af7132901ae3438689153217ec57b806a81db0cb414d837b119a0cac28e85d10ba616b42cf8aef044e324c468820702ce084206ec0ed18de15845568c7d0036037426e425581ca0a1a111c3690142084e2a3820b0c722eba105c4970ce2194c5dc402f987e02843124009805e253416e80088097126442c4009818200bc0258009005e030400187c71246216405dc84d17d900263e38009017507f600181fc83c730fc3b9890880cf006c2a9827904fa095403381e3002d01ae4228c3f121d00be23b8429005d01564408c3f102d00be2158003078612bc24b84bd005e1ea44ad89010a8e026c02a8414805f10ac10584bd0d1a17bc00183c3095e125c109846103fa1f443d1802f094a01ac0648569105a23ca109c68d0bde1e54463888100d6151c04d80558ad20152105c42b0006012c00481f503fa12f434685f9095e03ec0648a5483ff205c44087f7118d07f653d878a83eb1c343c580a10f45023e033808e800f001c18141ed86fe16da014c33d005107ae5d184e282af055c22e400b8a02002a0f4c3791609077e1b8869e83ab000c02f41d1961209441bd81de802b0b7400a41b98ab6176a00ac49306c20d7c491801512e506061b78371111505ee1b787a882e30d841af83630fc21fac00a87d481eb0d8424940c789320d8c07a4015802a02c4016855b018d059624c8497106504561b18a8d02f63082088c3af075a137a063cb43034103062158476817f139c3f240ab96b201c2046cc3f122d02062a389f280f70ca45b7407186de31ea035c5470af9019628d83ab07a901661b08afe80ab1a24439868c809f06e41ac862d0349012e3278476807307b401c8035034100ae0158cfa806312bc063402184a201ea001c0150bba00540018021141a008400180150bd600540018bbf009600c2010c01500060944025802116120cb419c82bf01561f142e34021802a000c128804b009e0bfc584830700420ccc64287c509721a2c2f687d10f961ec45e6879c8043013c02582ff0041013e57080028063) (ReplayFast.packedGroup 6 0x13402780e31746059c059884a81c7013c124837d01c6030c3ea40e38492059c2ee80e310c611d43c584bd0d1a17bc07485690afe146c211885081d312f4346866b0bf2108c42880610a3603241e983bf0fad038e3328166809f01fc0b3842508ea12cc00183eb093212842488437009e24b449387e1023e12f4344868d0bf619cc2f78267089202441d4840b0a7a108c2c0851b1235013e02786210ef5013e31087cb109a11ca003c0e309661b440a98159017a001c0278188811f2e0c5b88d050252122c04740bf8b82296449d85b512ad0136088804c815726fc2da898a80ff109c0b3404d809a24cc03f804d0f5101fe026807f03aa07ec5ef83870cf2059427286890bf620ec665894c80ff01fc5ef80be80ff07ec0de883a809b013403f87b0809b01fc1c380ab009a0f94473816f0259013603f80ab094a07ec0ee89eb17c62b5460a8c89119603a4026869481570dbc05581d509520554421427396b219a2055c84309322a44484407f80fe02ac139838700062f7c07e881b06de0a5c1b18d12852f2f7c3c542738c3e0dbc5ef84250f461f1c687878a84d7206c0aa867f06c21dfa12aca9302cd07ce5f480c2815702ac0f942498cf2059a0f9c4b317d206dc23a800909422cd2055c42502cd01fe05581f30c3e2f7c0ea84a906de156c212803d00fe13940aa86930cbe118a03fc07f0c9907ce055800308e902ae0fd81f317be00f412480ab105d092654884cf124507ee0b381f3870e19e20e8c499092a21720dec499120218646998cef1511055624c8c4c826f0a541b985e70c890426378864b195103760aa8afa8017109c00580c197460a0a020c0af18e1002e060800b050601041288b0906f60372020c00b05062e1c0de80c1008205e409b81090fde3402084c5dd1326231443089d112b21da44e089c7023e042209bcb8703ae0ce431582cd015e072414e813683930ce45c68359152906f60608b6d050503064bc804100162e1c0bc80c083530d641ad833705f5062e0c9807580ea11c20a2c4af02c211b200dc3dd028a01a400d4145814a0f740b083d90566006a095c5d5195e0b1c164827302560a9c008806901bf037c0824041885a0514402800b0bbe27440c58bbf06762b3c4ac82a30081062e00581a901222e1c430899312f20a54187818b138d06a600589d10352074419d89590c5601020d4c99312f20c3c14a800b12f227445c38861085626d428d89c7055e05f65d48584828b201408886bb135504461c3828281cb064c03985368183020c060400b885a002a060cc5d1455002e00589d0808323ec34c89928017002c5d185de801724ac020800b01822efc0d440c1801601045ef82968083002c02081a917a225e447d851d04d22d9c5284041808203042508bb312f209a447d40c181820722020c00b03520cfc14b807300722f8c56a823d048e098410283c107be149a005c92b118a06a4088800b01ca20144c98145063206f44c9831902fa0dec1cb86bf008223ec268851d0f2e29420e4c95910c21fdc4e0411181ca20144ac8993028a0c6408881bd816605f643083691a3a271a088c3190ed227043fb886117c604444e3400b81ca06a40be899312f2002c0598861091a271a005c9c112f20d944028993028a334c0058861093e0952005c97913260a54402830d06f62f8c08b8487138e0d742d2800a82fb03946698959132625e414b824b052a0d940598ad5138202442a3863081cb06a45b681a903e60b44430880512f20c9407289c1138e0c9423985a50c2a17b42118ce90ba5039608e83690a8e30fc05086170c2a039417c860b037a23ec199852903f61efc124814104d605f40e4852285a307cc14b42bf864a28c214bc86112b21fdc15f41f383523194060c979018223ea0d4c61f1355044608b8109893605141ba85cb02fe07cc23f86070c1216c42d98a99049e19cc0d4844901a60354084811083e7126c0a283750b9605fc23f86070c12183c54c8643049e19cc35a81a905be0b842248c0b01a6035414b81f302210afe21389c085731c245cb82ae82ef17040bb899284130824599400182320002146c31f051900e62528bb10071036e1988b0703ae31845ed82530265036606c806d057d035e19882b880a30944028408f8162035c06d8159011d036661886d106b2054c0ac818500360362167c5d50c190afe36880e302a6056400d810480cf080c19b81d705362e2416285a70256019a15bc5b5062e053c4ee868109ad0abe1b389f0853f091c15b823c83170d9c5bb85a5053d03865bb861b0e110146364818b070603840a9815900a2006c15742b98536215a15bc50918450ace06f8c0e855f01cc0824133825604cc00842a784a60362152c31504410a8e1ac8357067a2e32127c3e90ad614fc1278532854310e4226428d864e235a0f8c7090c362de2086cb0904a20dec1ae8ad5182a2f8c08682b903e21492144c36f0b1509d62b0872a84b709441bf853084ab0c3412a8b7e82730dd42da813884ab047432341ef8ae607ba122c36f0169084612b811483fb0c7447341e3921e01c449d41bb86c20d7c48441ab86c6210a0b8c353055d05be1c080c3894a030a0b3c00908e903d619087b4816f32444c8408984ea1a32028c0e104b61b22017cc1500a1002600287fb005e0022025c36106be241200ac3710a29)) (q (ReplayFast.packedGroup 6 0x10940b780ed0bca12e434485fb187e22da076c0b7066203b437685a705362fbc1bf816304de13820b7c1df113e0a9445b41658bba22aa0a5cae1102d04ae30f812315c202dc5df88aa8247048c42e812b0246013c2ee884a8247048c0a5401d85360dfc376801d04120bea0a5c12b093217742558bf909721a242fd87bd08621e1a0a4c78b08562142098c04f10b9048e24c8122825702dc5df85de82470d8431b411383be0e3a05ec6890bf602f2076c29b151e084409940bf892a1a3c21c8b3c817b205c3ca8bed110102de0748166815b12645fb40a3895e0fac197409d86221a22046c36909320662040c4a502261df2032c25112310106002845108e9007e30e83f0800b000400281d5003710ac2384005809a0004461800500362f7c255885f073224a200dc3f502cd0016026806d011a0004461801b137e24a41bb84ab000a126423087cd003e12e200dc04d00da023400088c302ce24a4002849900360cb405b880280370da41bb84990956200c25c89ef19221a240a089910bf60de414d82fb044e06642878b3307f1001602f80b310bd000604685dd00da0274046800107ea001419d806500061aec567835706b20a8c0958041003609e2032c3f5000a2f7c0328863109a30fc496406587ea00145ef80a3092e0ddc255833b0eee309c34386890d1a032454c85fb0cd617bc0d68141085602043fb89271236019402d8193022e13640cb4081905e020442840a3892e11843e887a30fee1e2a04ec08d000201b4026809d07ea001419d81ff0d762b3c151887513aa227a04ec00107ea2f7c0024001811a177404680ed017e01b40b284271386109c19d80a3007a216400086bb025a262c1ec8cf111dd00060bc83770956309c25c89ef01a60354344868d0ce2248c3ab89bd085617ec2f789af000229ac28d85170296048c04e857f0b02165c2b58148803f1a242fd868715320da453581990122007a051c3dd02622f0405180ad017a0584034819282cb03b405f806d17be059401e84610f8d059605f80ed00da2f7c0bc81d102ca11843e5416582ca11843e8416588c21e2c230800306ee12ac61384b913de034c06a86890d1a19c436587a3084617ec2f783690f8629ac0cc80010a36027408c81230a2e16042cb854102931514262413986ee074461340ed801203a6211847681cb12ac30e8a8a817f013405f80e5084e22da072c8b700061af407440bf809a02fc2128008817f02fc072800301d322043ca8621102d039600483eb118e1e543ec84bd0d1a17e42f78423007622bc2a7851b012208642c0408d811a19e4036804d01ca059c4618bdf01d103964d4808d81ca023403686790bbe03b40a48139092e1184216815986ee12ac13540ed81ca023403686790bbe052421684ab000603b436a87c6811b19e407285df029206c44d1808d027310b40ea408d895612e434485fb01190396026806d0bbe19e40728149085a0f8c09c414997be002209cc0030271051e24c8495102104e63ca881715222202096c33d00e6075c62c81e1053d048e2d0843b0b620a642c940e989560ddc0aa885e80cf075c0398c2d17b6019a04fc09f0246065a072c04d115502fe2138008812b21e4310880e80db0064499401f822e01b200cc019009a007c44585dd012a1aec05f40c7966633d42ed409597be025425584b90d1617b43438a99067603a441d80c70d762b3c1ab836b039206b44ad893b11a6147418b85e105b61742063c4ab09721a242fd868715320cec4808369187e29ac0cc894d0122045c036837512760a6c0b180e480db0cec0d681af028203240c980e500d201b41ad86970b89007e2ef804d1116006400f8bdf0129007e4a083710956006425c86930cbe2f7c096801f0ab624ec06d80c6803f12ac25c86890bf6007c41d8901187e10c44a640c79076031c469412d843a20ea074c4ab000604b204ac499029100061b48a6b012a06640128000818f0c9c06340e3829e04e2035c4af00d5006600c893280ff053c6454019809a092403f8167084a059c4458019003e000c5b680be803f12ac096401995261f9425e8019092a254a00cc68d00321ea4480895b045e234a00cc6890c661a1c33e8a99111612ac19c801f0b7a051c61a80e91202254c1a8836b0692314c2d6801916a608040b98b1b19b22f0c0d0401f86721a1c54c84c10d1a17e4344863305b2038c1b583490f52240449d829b02b2007c39285a908460eec2a58944803f14f42a8801f13c105662dd82030031038e54c84c1094227bc6138141127603241bc829b03d2089c69183ed0b720bdc3eb8b190a720e9a027c361092a18da026c0e3009a013c4a08c5113d602fa0a4c495106903a64a980e9127504b641d87a917f22402071c0e3174604b2071c1490006056407181d513d6170452c85b512c50566071814904aa07543f5884302ce12f424c86890ce62b142cf8d0712e9052607181490f6224243108842829307ac096c5df01c601342ee896a823f2c5c2f48b2c8223014c5fe40e9887205242da845481c70304027804d01d2177c3de811f01c6075424c84e50d0e1a242fd815911ca04b40888982825b16d40964159832a0cf40eb84250ab60aec585412d8c860654116834b03361094536411f81c6188448b41118702300c198858281c7038c074c37d159d038e5ef884a809f) (q (ReplayFast.packedGroup 6 0x19cc2ef843317c6045c0c18965133234ac4cb41898056012c33c80070036228c4b3899f09560d942d2813f0d1200e45f18ad50c7a045c1308bc711c22f6c55a897e830f16b45eb41318262112a0bec5a5064614840be8bc682131694187810883072f8c56a8117012205cc4d34151895212ac4534055914a05cc4504045808a26a2025c04b030612ac24b814b02a1012e0c180550cf2012a0a8c05502a9012e00d804b120a247424a8150830701540b8c007110105be0b8826280bf0ac41a78c7a80ab05bc02a802b17c62b5402f8091022e05bc003846f117a05ee4578173892e0eac0b98689096a120423f818682e7194433986dc82df19e40b7801b06c225cc16e815082df19e400388b682c70714646415389521c6a0a8c37102a1017e0a980f701fa001c1b086790036017c39486c50cba19c40b1405f8bca0f8c02f889882a705bc003801b02a61e520b7c5df086611c20b2c8991a5622f20b1c68f137905661918cb282a703f43e5868f0d26197c1b88b470f6104c621b8439033e12bc07e409586ee2502040c14f010100ae0a984990262001c00d802b10f2240c25584bb0d1217ec27b89128057054c098802b012a12ac5fc801b0f561ac43dd40958262001c01580950f1d054e42581318262054c44d80070036056443b86b110f5017e02f84ba82b3226c24c85c9063e22620a9c02b02a612ac098849900361ec40a5c14b0975054e098802b02b104c60a9801b0262208c1af8637092a20a2098c13102a50566003801b0f1a1ac43c84155803624220a8c4ab0e35052e1b881b4809f001c0a8814a8057001c00d8427007a00ac0278159095612e434485fb02a9013e0158427007a001c027880e82ab055448984f71205055661f808d133e04944b3404f895612e434485fb00360b0a015c42d084e00f401584ab06e212e4349865f168e001c0aa804e8057109c00386e30036225c0278877005622420acc88d0d6222920a9c007102d054600388170d6222f2027c01b107e208c027880a8297006c44c413985d212ea09bc1f50f8d040e083890e81030c3c2da8136806f052c1c18be3094a040c0948c4704ae0d7426482f3090d001e01b8007027229cc6008ad5094a311c0458be30252305425981eb030602042c785de82970d340a581530a5606120a5c3830ace06ca09cc1dd006d01c63398d2a800f001c01b405f863e222202cc5a5027100de01b805f0932052c6288ae100b201c44d3414b80be00dc02c89c5124e12a45fc4071924e2a444a94059806e01643e5405f90ba00de02c807102a2006c0a586170bf617e4344868f006e017c628816d0f7a245c064809701f500de00d814b0bf61a24347815900be314401b415992d631444bb415180e20164570804d09ee17ec32b812506c60544334838b120105460bd8716829713dc3d88c41121101c64f5807102963144425414b896601c442f884b0d1e0df434381b70cfa05040918c5280e312cc5518ae1009a20bc422828910750166685805915c201c45d1804d084e269c493898d137a0db4184822080e32b84026805909ee17ec32b8689084e052c347804d092a0544038895f15450546603804d0a86078a038c543126e01c4485405997462b846888d0b00b2217a0a5cba3029634444d4414b8036268c48b81f112d5048e2da884480b3048c3688141105e2114425883b061201640fc865482730c3c6544135852a0c3c15c412395c2013200ec01d027d031e15b8820817b12ac42c8089096a20843438c650cfa277442240898a8e022425a401d976e160200dc2a9003a013400d80bd016e2f7c40b401b803a031c154800508a2006a063c2a9003a02dc5ef8019018e206c0688138818f0aa400e8019017a02dc5ef84610f1502f6154801d000a01340638c390d26197c00c813500e222ac154801d000a114402680c718721a242fd8499017a04d459b811714d6024461f83690032092c31986870cfa12a405b833b0246050445e88b7155e16d444f829b06f21adc6328ccf15820fb456c4135855200740268880818f0aa405b80c7093200740028c390d1217ec59b811708a202f400c837713de050409186930cbe01c40ca84270f0d048e19d818a818f02f421682a9016e00740028451024600641bb849913de050461380c90952031c09a41478cfa12a421c84530932027c127855d0b2e199c28c8517098a0e6c2d083ab017d04d61bb8155122d031e198829b044e348c632850b0a1e144416780c682470aa400e800500320ddc24c89ef029e243a05ec499032a0aa400e8005009a02f40ca82a9003a0064091813502b21ef209ac49908c1048e09a81230552007400c8377016e0cc424c800508a213944f78689028217ec6918227166e143c08b8b33173504d6154801d00321264095c4610f45048e24c819505520074002804d0032048c05ec0bd1871048e24c81950952048c00f810682470ddc23089ef029e1e7a083c7b517f22112076c33d0536157c1088a8f026a0042042c7a50325011603f8982804b2f7c05b401d816e2f7c57080ed110203b441780ed02460d8c255849909721a4c32f8c21060e1a242fd8a8d0456009413680850d0e2a6425f8107022e050402280b702f20a140958451003a243a095c1510c061c742ae412381da02dc5df891681db048c0a5812b15c2048c0a3816515c2) (ReplayFast.packedGroup 6 0x740344007803a001c45e4081800e007445e804f09560202027c04f003a1f2a040cbf910b901e61f988f280eb0ab41558cb4803b007421480750036001c015804f003a01e40408be3022e00fc044c46f0b7902064bd8495113212ac230806d17a22364044842312e501e603a80070036020403c86b110c501e600d8007009e007403a8081092a0234255846117f212ec34386890d1619c454c863d0bda16942f1883b00560dec255836510420cfc03c809d02060dd41878295176a2f2412f8354813b306c0c3813a811b01d4003809c810302042558bf91085020624a80bb101501d602787d1003600ac027801d011a001c3ca87b1007202a403a8ad517c604a419f807906ca02443d482130f8e02e423785bd01021ed41bc820102be090c18081a905f60f04169850b16a901d600d804f011a2f8c08b80750f6102a600d802b009e02343d88bd117c6045c03ac5a50a0a1e7200ec007003a03840158075003600e42ee8ad501222f8c08b8495115e12ac230813f0d1218f405485a5178e11844758bd1128902a60368bd101fe14b446a805b031e276a01fc495095201c200ec0e1005601d4027801b0072042c2ee8495095612d434685f90d1219cc2308be3022e2b540488129182a04c42d28ab10b7a125425584b50d1219cc34284370b4a1a2c2f68461012205cc00e8bd112b6253428d80a9020e02e200ec495095612d434486730d0a10ec08d85a501221a342fc8bf30d1617b42f7852d11fa02f4389851b017200745fa857f0b9a28fc01f8541019613f40e6413197e601b45e888d8821700ac2ee8075009e00ac5f1812915aa001c08b809102e6006c44c817d116e02e42d284a5118e21d428d833f0262055c085813f094e11fc1f58c55092219dc33984590bde1ab42bf85850ad20c3c147889f00a60c02085c49517c6045c56a809102e622dc2d286890d1619cc2f68685086e042a098c4950b7a1794038c0710d5d042e5f1812915aa305405480b9118e146c08340e1809e03843e141078b9a16b41e3814481c300ac03a804f000e006c2ee87950f6212ac5f18117092a12d4344868b0ce617b40be8d2b0f9a1f442d28be3022e2b5404881730a3616142e68307061e16b43e38be302522b5405c81570f3a2f943da4075809e038400d800700ea1ac442840e1805617740704055892a049402a40e1811a1254027802b000e006c04e84ab08c2038424a84b50d1617b434685ef0176218c41d85a50a36174c2bf85cd06460c3c2b485ad104208fc08340e18176210a04ec4950176205a046c04f000e006c24a82ff09721a242fd87b109ee1e2a03ac83d0f5a34e44474069803625d202ac4ab013a12e2027c02b0bba013c255802b00aa006c03a80b300722f8c56a8117012211bc0468069017b0b7405e80e1139205cc4db40e1896a1a24328854701120fec47a83ab11d502f64de89af02fa23ba034cad517c60984034833f047a091c102800e811b02cc4ba897302e625ba03ac075011a218c050c6b11391023603a804f095600ac04684970142151c044885d1042169419f8c65108a0c3c5e4408d80ea02143588427137901d6027801b00ea109c4b9404f80560154003801b009e02cc5f18ad51132045c048846f116e05ec45d820f0179015601585dd00a901d6050884280ab00ac02a8007003601d45f18ad50bca045c04880e1021602344e7802b17c6045c24b89c90b4a042469589950cf631943208bc711f902361b284970a8e022410984b504161a2432486510ce60ff4241808d0d0a23c45e8894e811b34ac0468c6511e9042e4bd8497011212d4343867d12ee23644ba8c6513ba258a070cad501222f8c08b85e51132231c05ec365092e151c0448213096a1a24328867307fa120c342810a80eb00ac02a80750142217c05088630142125c1fa80bd10b90286255839880eb00ac02a8007003601d407088131182088c0508547110e082c5e886a504e221c2070c4970056001c25480e1102222ec1118089021722145e8886e81c300ac003810b10fe038440a410b8952125c04484b50d121a2c2fd85ed16f201644048c65101901d624b880b112e224c11184a900da02245e8886680ab00ac02a8be3022e02cc0038075021626fc05989bd016612542d281091a5619ec3208bc713163194477410b816622da03ac01b016625ca02ac02b0036015403a80850d62042c19a8c65137a23d4250832303962ecc51e410b893212ac25c86870c861ac44e2808d8de22632042c42710b101d602a802b000e205c03a8c65117a230c2d281250e1219ec3208bc710e901d600388bd000e230c09a889e80ab00ac003801b113212ac421849909721a242fd808d022e01d419a805480eb2c24036837700ea021202ac01b12ee012e00f89628057012c48b810b0036001c015804b00aa19e40d885df17d610a425c86890262269c04d896b0b4a2c041d5899c826319cc3d587bb0f6e16941d586c1077a2c0208dc5a5087a046c62a410b8cf2012c02a8007114612ac4cf813f0d1219cc01584a50cf2012c4cf801b12ce16940d88be315aa311c08b8129011604c202ac189009619e40d8802b000e006c01c8be315aa045c048826102a211bc02a84ab09721a2431e89a702e625941b285a5178e237c5ed897d02162aca0a8c02b0cf2062402581b1000e006c0a884b90d12)))) (q (q (ReplayFast.packedGroup 6 0x12cc22180e680831f2c150878a807f00040268019007e002601e807300121f543fd877b018204e201fc073000e075401e8009000200fc4f5800100e6001c0ea8009009a17042728a590d12048c2fd83670f0602aa01fc9eb01e900ae25481d100e600242e084b914b21a2409185fb06ce1e0c0214029895201cc42589a714da049405640198002013400c835f04e5006600c801d86fa030a00cc0e10fe9000603380010032222a000c01d003200043ca8817005212642ee8881152222aa014c1d50952007400c8001102e12642ee88ab0302313200ec019003a1f640278041000217744558a93030206ec03d401d803222f400381d50d1e1a4c32f8007003200042ee88ab197a00fc43a802911310066000842500560064034807100da007402a895280e300f4230406980320004034806d0f4e01543c04069807a0ddc003855b03aa1f2c3c5868f00aa1a4c4f787b10cbe053c3da80db0f3a32f42ee87bc80330064015c04f0ff61f941f7877a8033129400080070bba06e42cf80090b7a12ac16e801908c201c200cc4ab05ba002425c86930cbe16f404a89ef029a309c0ca804f0f961f1c3de86cb0f5202fc658803f01a60ebc0fb8601024d000600088c7018e0754003806900320fd40158001111622f444c88810fb212f434585ed0c161a342f786890ce618f409083650b4a17fc2668063064a145c67182b508760ec42e740c7803211442118470803300640658166813b189c40b4019800200ac1f180090bca12ec34386890bf619cc06a8019117a22dc383868d0bde17e401280c701322ce407d80cf019a17ec04e85190a2e040a06ac89907c622dc313881714ee0592015c7950003041c00c8069000200ac3378a990d0e1a3c4e4402b8fa20006083801901ca00641bb82a9000201a43e5849513de05040a787b50056006c56285df0b4e348c0ba822680571f1c034849500320ddc4f7814f0f6a05340a08c2701a60354347868d0bde1a242fd86870d9602dc5ef878b11361ef40158226820f0464083810b12a601b4255849509761a2c305811b03aa001c3f28121064a338c2118944823701b4255849509761a242fd84f710762a4c0368007011e1f9208cc0e5020f1ea408587b1020e1f340ea84af07d6001c3bd84a10f9612ac09f86890ce6124421b85fe820f0ddc083877b0da612543e54107800e2a4c083410b82160464004806d095625344ab87770d1217ec313883b094a01c603681a300e2254a08cc2dd08c1042e00487cd09561ec408281078f1601543e54105894a068c3e58071822e01c2014cb7b0051040e12785fb023215bc0a385af0b0d03861f2800681bf2a4c00340dd945a1d541a14071892a01c206cc33701ba14940af8be480130024001800681970754003405d80ba033c33140c7892a20ec2308816818312a440140bd97da13dc49340b986be0c6c1c440b186be1f6a057c16117a60042054c5b513050286311884b044a205a047c4a9027e12542d28b3b19b502160598073800a059a028c37100a1019e00280b680a30d7c0a9404389ee26f2002c42b000900ae2d68146800b00ac002804305062efc0284043800a00ac02186bb130e2e8c457801f00d20146028896e808700140158499032a26744a2836306de0e3c38b865d0ce2139403482c0800b10b40158007000a09441418b09177e0dec5e8852d0be6001c1288043010a146c532819108220f2a002c02b085a0a0c35d80c100ce1264047851b097a1a1c3448a990bf600142558377184e06b4064814100e604140488197022e064c19f80a080e701cc050c52d14a1001644f80a11132001400083208143123445e408f8056231c4ca801f00d20216050897a80cf01b4032c6b112a5014635889b2807f06045a3402b885a001c5c3886300a212ac01f808f0eee1a2c2f6800700562e1c35d80f7108a0c3c0a4851b0b0a217201fc085000e00ac01f84ab00ca2f4435d8b8700cd023e0038427170e2162042c05100da001c0158b870d76210c4228069025a031c42e406790ba211441085a5027e1acc6394065800e2efc5c3884280a3001c5c380d9102d00fe5c38ba3102d00ae0158007016206840948d05085e014406f80108057212c015803f00ca109c01e406589560d7c03283a31075019600384ab06be09442f988590eee147c349403f902e109c6858d11007d00ae421802b095602143bb86930cbe01943438a99000e01a41f88845197a019c4104065805602144218007092e09b4064828700ca0144047833d0b7e075c09985c50589023e25587770d26197c1ce402b800e00ac40b403f800e00ac04780a9092e217c25484b50d26197c01f40a9800e023c42c40a58396056204fc49d1a0d027624d809e812b0dc404a4065815e0192000c451000102360368930810305e405b404185520102034c2a900090066154801880a30294153404f82f2059a019c495006500fe425835f191a2112015c0510099007642c83ef1075001e0038927003a001c496808d007e013c00385a509561254015806917a204fc0b588cc807f020456a809117c6045c04680b3000e248c0b9803f123611bc494408d800e0552040c00702aa1ac4003882e80ab0d9c02a406982562402027c00702e100762ee802a800f00ac00e8081009e006c01c8ad5000e01a404886fd12a62f4413488f480d3) (q (ReplayFast.packedGroup 6 0x10e000892a80830c7c0e5805e806f0014020807d006d01060008005000601044d588c50bbe24ac18f8cc3095a0bbc62189930caa196c54c862f18ce03242b98be711f6029421489b4808300040028251118a177c016855b13ee113c177816903b6029c0108992800b00145ef803f800225e201ec001004d00ce00087c8805700044d2402980520004013879307fe1eca014c00112c20ffc44a4005800225640148001000a0e1c2ef835f05521144019802b00361fe457f86590bda00045c289c680572f8c08b8ad506be0aa41c0815b18062cb40298a730ab21a0c1c9859f180a1a9c599835d06020a4c183802a806700045f18117094a0e1c2ef835f055211440dc859f180a058c599899300020e1c2ef84a50372167c60a8ad5014e06145f181290a4a045c1af82a90702044406c8305051a0a4c015c24d15fd00a600981f30009007e56a84a50995006e0008290800b001400cc00112b100160008005118a00041af84ad0daa1f3a009c5dd001300044d54005800a001e00089c6800b000c00286bb0002264c08488c4800b000456a8091115212b40008385127d000e3e7800180022b84003801b016e00045df8005002612a4001800909322aac2ef85c1089e296404884b9038e02a2004c007016e004c00d80190002205c555801f1089001e03380090bba001a004c01900120004421896b11362b8444c400780121ec400c81d1108625d400387eb009e12f405d8689121219cc0ea8ac50b3e027a003c01903a2002442189750002001c009800304a212a461c84390d1217ec339802b158a15942cf8447075200cc4b58029190a258c0718b21113100ce1158091090a0f9c56c402b80320024421801318721a342f786890bf61a1c54c84a90002001c12880030f6225ec4b9878319960d244b5837b15c222640228c6915e20cd4064802b161e23642b48ac28013019c004402b86fe04ec5a08c80801300640e8803306be002401e8013005601042fd86570a8602043f8402b80320004570802a807b0d7c00c81d10952011c1b6866c801300cc1af838700320744004801303aa03f4603802b008217ec34484b909560bfc3ec8881063a1722015c637102d0026019838700320024041802b10ba1f5409080a1063a0372015c6230055002600c81d1095212e434485fb00660024000800704a2159401e8a97098d00f6003801903a212a425c86930cbe000430f81cf034e205a019c84d001200cc01e801303aa0064020885d0faa211441784bd0d1218f4031403d80320744254804709721a1c344868b153217ec2f683f10586017401e8001000e0944562856502d2016459088bc80672134004803f00260064161804100662092020c1d5002600640e88575017a1dea019c01901061e2c42e87d50242010c23f803310420ccc15f403f80320004228805d005200f63ea802b85421ffa014c00704a22b142b28c0502d21cac59981ed0b55002600c803d009e002400984a9008212e4349865f005600a42a1803f008f006442282a1131900fe00c804f0012004c020803d095212e434485fb0052052c01f8c9f000100ae00c804f0012004c35d802a807f027445b402587d62c4a00cc081016e0064000800700fa009454988b6804b0064000800700fa004c24b84a909761a2c2f6803f11561a4c32f84a5004a27dc0dc844f09ea029c65e802110ea227c27885431131009600c8001000e01f40098497095212ec34585ed007e22ac349865f004a22641af8047022500fe003807d177e1aec44c88bd00b2227a00cc0df00320b74025803f0026014400f8001000e113c05389f7094a06e427a80210122258c079805b01fd0086128837f15e201dc010404b8c3e00fa022c07f12c500861bf80210ac500fe2528013000e000402285dd13ee06e427a803f003e260a022c0f7008a2f7c009800112d628340254045800e000c009800109ca1a1c3458a990bda0fc40228047131a16942f18994808f001c07584a504b604bc07881c30bbd01160038001008e01145e888dc808f03ac252825b007e04bc13a80f10386239201fc0eb094a09441bf825b15e20d740978101040e03c40234019810a006405b8001000e004c128807d00021ec43ca8115003e1ed200cc0670ef6038400982ff0209004e003800503a900060008013009a0064032883a8033013407087e5009e19940fe8940802700fc00c8013009e1284000804d055205e407b805509660fac2488437104a010e02181d10bf619cc2ba868510b90176311808f10b901561be84a315b6068c330811e802700640bc8001009a0aa400980831456010e090811d10b9004e0098019084a013a009c03f0032013c25180f70002013425983eb1526124421b801301fa108c00c8001009a12f4346868b0d2617e4305865f048a269c4ce812119c6018418680c902da260a009c013092a07f44d3401389ca1a24346868b0d2618cc33985ef0c16197c12289a7135a245c0908cb50892092c1b2859f0b4601743be853d012609942be80750ad615b40bf8143002500fe000803f00862e8c000804d0f161ac43e54043807e00640278665000100fe00c8001009a00fc0e880430032109c02740438f1608ec3de403f8032013c0598019000201343de836f16b202d200cc019007e010c3ea8001009a1ac43ff40438cf2000400280070006) (ReplayFast.packedGroup 6 0x1b5423c847f00ba01d200dc4a50ab22a1a00ac043015e00a2009c011023a004a000c0150032006c2ee8009009e00ec2bd80010006003c5f18c1506fe129401f8075044a15cc0f780fd05ae043c012401b8bbe005e00c8015007600fc01d8039002e010c1348ad70051005e2f5837b00761df42ca84a517c6007c666802f021e009400d80a1147100563be80150af6000456a80a7003227dc27a8020802b177c00c877d04b2094401d837b002a00b42cc872b0202313c00b40338152018a018c57b0001001600285bc805b17540b4402381ee0032007c0f7001d0056128837b06b9004e01e803e8017004c00586bb0019004e0058bdf004d0036008808d000600f401f848d000d00060098075009a177402b80f7009a0004011803d002a009c006802b805606ac03b402b86be0d9c031400d809a015c0008023002a00f407b8027001a027c034806700b2016c03280b10f050036000804d00ae008c01e809f01ee0054013855b001a09f4227802b0616079c1a08a8114fa0fdc02a400d813e156c0068c77005a27dc13b820d04a62d741a0821a805b027c1858035169e04f41a08a3114fa2a0c222800680570d045084015807a03dc01485dd001e027c00a802b018a0104016874f14e22d9c0f289d2805b01b40398071198e20ba015c07b005601f2011c425009900560dd806306ce01da000c04d084a015c07b804d00660cf419f800f000215cc393806f089e31dc025400180ae00cc19f80f7067a003c0378033067e015c07b833d001e01342ad8015005a09f40ec8237047203e4214841307720f34000401580ae03dc026825d002a00cc19f833d001e003458a819113be10a40188a5100461ae452683d1008d008e52889df042e28ec12080230d52293a025c55b0ae627dc128823103820a2a018c33f01ee0cf400782350b12023c14080308067015c02685dd0065010607b805e806703dc0528a4a806300f407b803300a1005602b80f7164200c407e8005002a0044590809501ee0294370804a802b2c84004401380ae010400a81790026020c0428313007a2afa009c013008901be0628a0500bf1c340378070802b0104005808d014a0024001803d007e0d7c1ba8015071a000c23c847f0cae00f4339803f00bb13a400340418bba013201bc01301f900ae03f80f7001e00ac03b803700bd00ae02080f7001e01fc015803700b9010607b800f00fe00ac01b805b06ca021c31a86330c7e195c020408781ee003c03f802b006e016c0e583650136098c1a880b90cae18f4574805d8b4a017201bc49f0b9100ae12e80f7001e01fc04d803700c6127c04381250055021e1b280ad033901fe07b80a480df097404b8136804713ec1e782330046074a030c00906de0062009c013003a177c214803108ed004e00880130076018403d8c07012612340444061806203a2009c0610026032402b80110c4e02642fb4013802612c452a85de80c300ec01f4013807600fc009803100ea015c5708c071512004418e86e080af002c001403b80160242019c0a5016d000601d807f01160004030835f024a1274059403198a2344460385df006200cc037800f014a1a0c04783910cae17ec05a40339a22000a018cc0101de301c6288d11014a11bc65c815d0962103c2098425103a01bc6028595042a11b424484410062021c27584f500ae09041a0803280df34440484057832201bc13d805681031094040849d011102de1b18019007e001c1b78c44816b0044665804a811f01dc031808f091a00aa040c3631996066403d8125011101560408055192e024a059cd270cd102c630980b0815f072c01f40ad8c2e185417c863f02dd025e0fa809710b102ae15e8457074102a6150802a814b0024048831f007d024601e800280af01fc01d8057192e0242000c001037d02860008774813f0004165409d8002330a04ac00115f1024e0008988812300044c2408f80022602046c0011325022e00089b0811300044dd408580022272041c0011151020600089a080ff00044cd407d8002241a03dc00112e101de000896880eb0004402407380022432038c001124101b6000891480d3000446b40678002236a032c00111c5018e000884880c30004427405f8002210202ec00110b5016e000881e80b300044764057800223a202ac001129501460008838809f0004462404d80022742025c001138100ee0008942805b155c664401180022182005c0010015003e008800f0efa16342ef400f8022012c6028591001d00465f1818f17c6063400285bd004e2f8c094804b0076305401c8ad5094a0134016804f076e107c045801100ae087c014404f8002276c474404d8072091a025c0050111011e00089b4806f000448a8cf712d100ce1238a6f13ea29fc1148028805b000414689690646238a013c0270bba2a4c00287f30b7900a600088fa804f009c00285bd04a203ac2ef802d0ab627dc2b981690b8613d439385ab0b3202ba013c0010012000c5f18ad50122045c54983e51932177c2148027128602344a5853b12a1009e00085df085232640138895116a22e429d88ac804f00044bc80d1063e17c2002c00515c2000401b8027006e00cc002802901da035a019c001006e0014128807d022a009c014c2a9005200ca01bc037007d007e00f8be2806f00dc2288045800205da01bc6bb006d))) (q (ReplayFast.packedGroup 3 0x1400b8a9f009d001601d85dd094a03dc004800500160694203800709a2311c00f807906f62c8a004c01d009e002450d80d1021a0062004c03b01ee01d40068009001e00ec2ee800714960e5400f400f864a00fa006c007008900261f5803b094a01aa003c03b094a0694171803b18ca005451d40038bba10b401880030eaa001a001c0910006003c00680910006003c003803f001200cc01b40098122000c007802b0012029403080110712195c2fd8ccb0101002664f80078122006c0158011014a002404e83890cae17ec01f84f7000d006e0048003001e2f8c0528cd10036000401f809d06be0e3432b8673009e) (q (ReplayFast.packedGroup 2 0x3dc00380010076009c0864001800a03dc2528c89182a0074003827f0002028c00640078076001c07b801d001200e451d8015000a2f8c56a8c65162a02ac0248053072a08f2003c0f7003a001c0024009803a03dc00284a50bb6001c07b8005094a2b542038c88800f2f8c01d80270769001607b85dd003a) (ReplayFast.packedGroup 1 0xae000c00085df000a1aec011400580ea05e40008013000200f43ef40018bbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20498 : (runProg 6 (evenMask 217) (s20498,get4 s20498 0) p20498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h94 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u108 := (R (R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have u112 := (R u128 (R u108 (R u104 Z2478 104) 108) 128)
  have good : Claims4 f s20498 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5042 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z6932 u16 16) u80 80),Z970,Z970⟩,(R u104 Z1954 104),Z3412⟩,⟨⟨Z192,(R (R Z5221 u63 63) u127 127),Z192,Z192⟩,⟨Z1167,(R (R Z7638 u24 24) u88 88),Z1167,Z1167⟩,(R u45 Z2303 45),Z3722⟩,⟨⟨Z380,(R (R Z5430 u63 63) u127 127),Z380,Z380⟩,Z1410,(R u49 Z2591 49),Z4218⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5658 u112 112),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u93 Z1591 93),(R (R (R Z2866 u24 24) u40 40) u64 64),Z4754⟩⟩,⟨⟨⟨Z35,(R (R Z5087 u63 63) u127 127),Z35,Z35⟩,⟨Z998,(R (R Z7083 u24 24) u88 88),Z998,Z998⟩,(R u103 Z2029 103),Z3464⟩,⟨⟨Z267,Z5258,Z267,Z267⟩,(R u93 Z1292 93),(R u126 (R u109 Z2363 109) 126),Z3829⟩,⟨⟨Z475,(R Z5476 u112 112),Z475,Z475⟩,Z1427,(R u60 Z2648 60),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z5720 u112 112),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z2949 60),Z4803⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5122 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),(R (R Z7409 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2122 109),Z3570⟩,⟨⟨Z295,Z5299,Z295,Z295⟩,Z1349,(R u49 Z2491 49),Z3988⟩,⟨⟨Z512,(R (R Z5541 u63 63) u127 127),Z512,Z512⟩,(R Z1461 u124 124),Z2738,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5810 u63 63) u112 112) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1788 u39 39),(R (R Z3048 u124 124) u127 127),(R Z4863 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5186 u63 63) u112 112) u127 127),Z159,Z159⟩,⟨Z1114,(R (R Z7442 u16 16) u80 80),Z1114,Z1114⟩,(R u108 Z2223 108),Z3620⟩,⟨⟨Z334,Z5364,Z334,Z334⟩,Z1384,(R u113 Z2521 113),Z4128⟩,⟨⟨Z547,(R Z5593 u112 112),Z547,Z547⟩,(R u29 Z1502 29),(R u126 Z2778 126),(R (R (R Z4671 u63 63) u106 106) u127 127)⟩,⟨⟨Z927,(R (R Z6782 u16 16) u80 80),Z927,Z927⟩,(R u108 (R u104 Z1862 104) 108),Z3317,(R (R Z4965 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5057,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,(R (R Z6937 u16 16) u80 80),Z980,Z980⟩,Z1969,Z3433⟩,⟨⟨(R u65 Z226 65),(R Z5230 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z7691,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2314 109),Z3759⟩,⟨⟨(R Z429 u13 13),(R (R Z5442 u63 63) u127 127),(R Z429 u13 13),(R Z429 u13 13)⟩,Z1414,(R u113 Z2605 113),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u108 Z600 108),(R Z5675 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R Z1627 u16 16) u24 24),(R u104 Z2872 104),(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5095 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R (R Z7115 u24 24) u88 88),Z1005,Z1005⟩,(R u104 (R u103 Z2062 103) 104),Z3491⟩,⟨⟨Z282,(R Z5263 u112 112),Z282,Z282⟩,Z1307,(R u45 Z2383 45),Z3854⟩,⟨⟨Z486,(R (R Z5498 u63 63) u127 127),Z486,Z486⟩,(R u60 Z1432 60),(R Z2676 u124 124),Z4400⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5742 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z1712,(R u126 Z2990 126),(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5143 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R (R Z7421 u16 16) u80 80),Z1042,Z1042⟩,(R Z2158 u44 44),Z3578⟩,⟨⟨Z300,Z5318,Z300,Z300⟩,(R Z1356 u94 94),(R u113 Z2507 113),(R Z4024 u106 106)⟩,⟨⟨Z522,Z5553,Z522,Z522⟩,(R u29 Z1468 29),(R Z2756 u62 62),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z883,(R (R (R Z5849 u63 63) u106 106) u127 127),Z883,Z883⟩,Z1818,(R u60 Z3056 60),(R (R Z4884 u106 106) u112 112)⟩⟩,⟨⟨⟨Z172,Z5196,Z172,Z172⟩,⟨(R Z1119 u24 24),(R (R Z7489 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2231,Z3651⟩,⟨⟨(R u103 Z341 103),(R Z5377 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1393,(R u113 Z2549 113),Z4146⟩,⟨⟨Z555,(R Z5603 u112 112),Z555,Z555⟩,(R u29 Z1508 29),Z2787,(R (R (R Z4705 u63 63) u112 112) u127 127)⟩,⟨⟨Z932,(R (R Z6791 u16 16) u80 80),Z932,Z932⟩,(R u45 Z1879 45),Z3325,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5066 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z985,(R (R Z6971 u24 24) u88 88),Z985,Z985⟩,(R u104 (R u103 Z2009 103) 104),Z3451⟩,⟨⟨Z247,Z5238,Z247,Z247⟩,Z1200,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3763⟩,⟨⟨(R u65 Z446 65),Z5455,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1418,(R u113 Z2617 113),Z4260⟩,⟨⟨(R u108 Z611 108),(R (R Z5697 u63 63) u127 127),(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u128 (R u104 Z2883 104) 128),(R Z4777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5104,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z7227 u24 24) u88 88),Z1017,Z1017⟩,(R u104 Z2072 104),Z3527⟩,⟨⟨Z287,(R Z5278 u106 106),Z287,Z287⟩,Z1329,(R u109 Z2421 109),Z3861⟩,⟨⟨Z497,(R Z5516 u112 112),Z497,Z497⟩,Z1442,(R u49 Z2682 49),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z767,(R (R Z5769 u106 106) u112 112),Z767,Z767⟩,Z1735,(R u60 Z3003 60),(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5156 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2189,Z3595⟩,⟨⟨Z308,(R Z5335 u112 112),Z308,Z308⟩,Z1368,(R u113 Z2511 113),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z536,(R (R Z5567 u106 106) u112 112),Z536,Z536⟩,(R u29 Z1474 29),(R u126 Z2768 126),(R Z4596 u106 106)⟩,⟨⟨Z905,(R (R (R Z5865 u63 63) u112 112) u127 127),Z905,Z905⟩,Z1834,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z4900 u63 63) u127 127)⟩⟩,⟨⟨⟨Z183,Z5202,Z183,Z183⟩,⟨Z1128,(R (R Z7506 u24 24) u88 88),Z1128,Z1128⟩,(R (R (R u108 (R Z2289 u106 106) 108) u112 112) u124 124),Z3677⟩,⟨⟨(R u103 Z345 103),(R Z5397 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1400,(R u113 Z2555 113),(R Z4164 u106 106)⟩,⟨⟨Z559,(R Z5620 u112 112),Z559,Z559⟩,(R u29 Z1556 29),Z2820,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z941,Z6807,Z941,Z941⟩,(R u109 (R u103 Z1911 103) 109),Z3337,(R (R Z5001 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5073,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,(R (R Z7068 u16 16) u80 80),Z991,Z991⟩,(R u104 (R u103 Z2013 103) 104),Z3456⟩,⟨⟨Z262,(R (R Z5246 u63 63) u127 127),Z262,Z262⟩,(R u29 Z1267 29),(R u45 Z2333 45),Z3794⟩,⟨⟨Z466,Z5464,Z466,Z466⟩,(R u60 Z1423 60),(R u60 Z2639 60),Z4314⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5711,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2928 113),Z4789⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5110 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R (R Z7341 u24 24) u88 88),Z1030,Z1030⟩,(R u45 Z2084 45),Z3533⟩,⟨⟨Z291,(R (R Z5293 u106 106) u112 112),Z291,Z291⟩,Z1336,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3868⟩,⟨⟨(R Z508 u106 106),(R Z5527 u112 112),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1450,(R u113 Z2720 113),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5796 u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1761,Z3041,Z4850⟩⟩,⟨⟨⟨Z139,(R (R Z5164 u63 63) u127 127),Z139,Z139⟩,⟨(R u93 Z1083 93),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u108 Z2218 108),Z3616⟩,⟨⟨(R u103 Z330 103),(R (R Z5351 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1376,(R u113 Z2515 113),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z543,(R (R (R Z5580 u63 63) u112 112) u127 127),Z543,Z543⟩,(R u93 Z1490 93),(R u126 Z2774 126),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨Z921,(R (R Z6764 u16 16) u80 80),Z921,Z921⟩,(R u104 Z1851 104),(R u128 (R u126 Z3198 126) 128),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨Z187,Z5211,Z187,Z187⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z7576 u24 24) u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u45 Z2297 45),Z3713⟩,⟨⟨Z354,(R (R Z5407 u63 63) u127 127),Z354,Z354⟩,Z1406,Z2575,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z565,(R (R (R Z5646 u63 63) u112 112) u127 127),Z565,Z565⟩,(R u93 Z1580 93),(R Z2835 u127 127),(R Z4744 u106 106)⟩,⟨⟨Z962,Z6830,Z962,Z962⟩,(R Z1946 u40 40),Z3395,(R Z5024 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5046 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R (R Z6933 u16 16) u80 80),Z971,Z971⟩,(R u104 Z1963 104),Z3424⟩,⟨⟨Z193,Z5223,Z193,Z193⟩,⟨Z1186,(R (R Z7640 u24 24) u88 88),Z1186,Z1186⟩,(R u45 Z2306 45),Z3735⟩,⟨⟨(R u104 Z392 104),Z5432,(R u104 Z392 104),(R u104 Z392 104)⟩,Z1411,(R u113 Z2602 113),(R Z4226 u106 106)⟩,⟨⟨Z593,(R (R Z5662 u63 63) u127 127),Z593,Z593⟩,(R u93 Z1593 93),Z2867,Z4755⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5089,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R (R Z7095 u24 24) u88 88),Z999,Z999⟩,(R u104 (R u103 Z2057 103) 104),Z3467⟩,⟨⟨Z275,Z5259,Z275,Z275⟩,(R u93 Z1293 93),(R u109 Z2364 109),Z3830⟩,⟨⟨Z477,(R (R Z5480 u63 63) u127 127),Z477,Z477⟩,(R u60 Z1428 60),Z2651,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R (R Z5724 u63 63) u127 127),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,(R u113 (R u65 Z1701 65) 113),Z2956,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5126 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1039,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1039,Z1039⟩,(R Z2133 u106 106),Z3572⟩,⟨⟨Z296,(R (R Z5302 u63 63) u127 127),Z296,Z296⟩,Z1353,(R u49 Z2495 49),Z3990⟩,⟨⟨Z516,(R Z5546 u112 112),Z516,Z516⟩,(R Z1462 u124 124),Z2746,(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5813 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u103 Z1796 103),(R (R Z3050 u124 124) u127 127),(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨Z160,(R (R Z5189 u63 63) u127 127),Z160,Z160⟩,⟨(R Z1116 u24 24),(R (R Z7444 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u108 Z2224 108),Z3637⟩,⟨⟨(R u103 Z335 103),(R Z5368 u112 112),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1385,(R u49 Z2526 49),Z4130⟩,⟨⟨Z548,(R (R Z5597 u63 63) u127 127),Z548,Z548⟩,(R u29 Z1503 29),Z2779,(R (R (R Z4672 u63 63) u106 106) u127 127)⟩,⟨⟨Z928,(R (R Z6783 u16 16) u80 80),Z928,Z928⟩,(R u104 Z1863 104),Z3319,(R Z4974 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5060,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z6941 u16 16) u80 80),Z982,Z982⟩,Z1975,Z3434⟩,⟨⟨(R u65 Z227 65),(R (R Z5234 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z7699,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2315 109),Z3760⟩,⟨⟨(R u65 Z434 65),Z5448,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1415,(R u113 Z2612 113),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u108 Z601 108),(R (R Z5679 u63 63) u127 127),(R u108 Z601 108),(R u108 Z601 108)⟩,(R (R Z1628 u24 24) u64 64),(R u128 (R u104 Z2874 104) 128),(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5096,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1009,Z1009⟩,(R u104 (R u103 Z2063 103) 104),Z3498⟩,⟨⟨Z283,(R (R Z5267 u63 63) u127 127),Z283,Z283⟩,Z1321,(R u45 Z2386 45),Z3855⟩,⟨⟨Z488,(R (R (R Z5502 u63 63) u112 112) u127 127),Z488,Z488⟩,(R u60 Z1433 60),(R Z2678 u124 124),Z4408⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z5746 u63 63) u112 112) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1723,(R (R Z2996 u106 106) u124 124),Z4827⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5147 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2159 u44 44),Z3579⟩,⟨⟨Z302,(R Z5322 u112 112),Z302,Z302⟩,(R Z1358 u94 94),(R u113 Z2508 113),(R (R Z4045 u63 63) u127 127)⟩,⟨⟨Z524,(R Z5554 u112 112),Z524,Z524⟩,(R u29 Z1469 29),(R Z2758 u62 62),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z894,(R Z5853 u112 112),Z894,Z894⟩,Z1821,(R u60 Z3061 60),(R (R (R Z4888 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z175,Z5197,Z175,Z175⟩,⟨Z1120,Z7490,Z1120,Z1120⟩,Z2232,Z3656⟩,⟨⟨(R u103 Z342 103),(R (R Z5381 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1394,(R u113 Z2550 113),Z4154⟩,⟨⟨Z556,(R (R Z5607 u63 63) u127 127),Z556,Z556⟩,Z1553,Z2791,(R (R (R Z4706 u63 63) u112 112) u127 127)⟩,⟨⟨Z933,Z6793,Z933,Z933⟩,(R u109 (R u103 Z1899 103) 109),Z3327,(R (R Z4990 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5067,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R (R Z6976 u24 24) u88 88),Z986,Z986⟩,(R u104 (R u103 Z2010 103) 104),Z3452⟩,⟨⟨Z250,Z5241,Z250,Z250⟩,Z1254,Z2329,Z3764⟩,⟨⟨(R u65 Z447 65),(R Z5457 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1419,Z2626,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5701 u63 63) u112 112) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z2916 u61 61),(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5106,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1018,Z1018⟩,(R u104 Z2075 104),Z3528⟩,⟨⟨Z288,Z5279,Z288,Z288⟩,Z1330,(R u109 (R u103 Z2423 103) 109),Z3863⟩,⟨⟨Z499,(R (R Z5520 u63 63) u127 127),Z499,Z499⟩,Z1444,(R Z2705 u61 61),Z4426⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1757,(R u60 Z3008 60),(R Z4844 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5158 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2210 u44 44),Z3613⟩,⟨⟨Z314,(R (R Z5339 u63 63) u127 127),Z314,Z314⟩,Z1369,(R u113 Z2512 113),Z4052⟩,⟨⟨Z539,(R (R (R Z5571 u63 63) u106 106) u127 127),Z539,Z539⟩,(R u29 Z1477 29),(R u126 Z2769 126),(R Z4602 u112 112)⟩,⟨⟨Z906,(R (R Z6719 u24 24) u88 88),Z906,Z906⟩,(R (R Z1843 u40 40) u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4916 u112 112)⟩⟩,⟨⟨⟨Z184,(R Z5203 u112 112),Z184,Z184⟩,⟨Z1140,Z7516,Z1140,Z1140⟩,(R (R u108 (R Z2290 u106 106) 108) u112 112),Z3708⟩,⟨⟨(R u103 Z346 103),(R (R Z5398 u106 106) u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1401,(R u113 Z2556 113),(R Z4170 u112 112)⟩,⟨⟨Z560,(R (R Z5624 u63 63) u127 127),Z560,Z560⟩,(R u29 Z1564 29),(R u103 Z2823 103),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z954,Z6812,Z954,Z954⟩,(R u109 (R u103 Z1912 103) 109),Z3339,(R Z5007 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5078,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z992,Z992⟩,(R u103 Z2016 103),Z3458⟩,⟨⟨Z263,Z5247,Z263,Z263⟩,(R u93 Z1281 93),(R u45 Z2334 45),Z3801⟩,⟨⟨Z469,(R (R Z5472 u63 63) u127 127),Z469,Z469⟩,Z1424,(R u60 Z2645 60),Z4334⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5712 u112 112),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2934 113),Z4790⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5114 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1035,Z1035⟩,(R u45 Z2089 45),Z3563⟩,⟨⟨Z292,(R Z5294 u106 106),Z292,Z292⟩,Z1342,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3875⟩,⟨⟨(R Z509 u106 106),(R (R Z5531 u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1451,(R Z2731 u125 125),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R Z776 u77 77),(R (R Z5797 u106 106) u112 112),(R Z776 u77 77),(R Z776 u77 77)⟩,(R Z1762 u106 106),Z3045,(R Z4852 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5173 u106 106) u112 112),Z141,Z141⟩,⟨Z1091,(R (R Z7434 u16 16) u80 80),Z1091,Z1091⟩,(R u108 Z2219 108),Z3617⟩,⟨⟨Z331,(R Z5358 u112 112),Z331,Z331⟩,Z1380,(R u113 Z2516 113),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z544,(R (R Z5583 u63 63) u127 127),Z544,Z544⟩,(R u93 Z1493 93),(R u126 Z2775 126),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z922,(R (R Z6779 u16 16) u80 80),Z922,Z922⟩,(R u108 (R u104 Z1855 104) 108),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z4947 u112 112)⟩⟩,⟨⟨⟨Z188,(R Z5215 u106 106),Z188,Z188⟩,⟨(R Z1146 u94 94),Z7582,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 Z2298 45),Z3715⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z5411 u63 63) u112 112) u127 127),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1407,(R u49 Z2578 49),Z4194⟩,⟨⟨Z568,(R (R Z5649 u63 63) u127 127),Z568,Z568⟩,(R u93 Z1581 93),Z2840,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z967,Z6833,Z967,Z967⟩,(R Z1947 u40 40),Z3397,(R (R Z5028 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5050 u63 63) u112 112) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z972,Z972⟩,(R u104 Z1965 104),Z3427⟩,⟨⟨(R u1 Z195 1),(R Z5228 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,(R (R Z7641 u24 24) u88 88),Z1191,Z1191⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3756⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5434,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1412,(R u113 Z2603 113),Z4232⟩,⟨⟨(R u108 Z595 108),(R Z5667 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,(R Z1604 u127 127),(R u128 Z2868 128),Z4757⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R (R Z7107 u24 24) u88 88),Z1003,Z1003⟩,(R u104 (R u103 Z2059 103) 104),Z3488⟩,⟨⟨Z276,(R Z5261 u106 106),Z276,Z276⟩,(R u93 Z1299 93),(R u126 (R u109 Z2365 109) 126),Z3831⟩,⟨⟨Z478,(R (R Z5489 u106 106) u112 112),Z478,Z478⟩,(R u60 Z1429 60),Z2673,Z4370⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z5733 u106 106) u112 112),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,(R u113 (R u65 Z1704 65) 113),(R u60 Z2962 60),Z4815⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5137 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),(R (R Z7412 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2156,Z3574⟩,⟨⟨Z297,(R (R (R Z5306 u63 63) u112 112) u127 127),Z297,Z297⟩,(R Z1354 u94 94),(R u49 Z2505 49),Z3992⟩,⟨⟨Z518,(R (R Z5550 u63 63) u127 127),Z518,Z518⟩,(R Z1463 u124 124),Z2747,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1800,(R Z3051 u127 127),(R Z4869 u106 106)⟩⟩,⟨⟨⟨Z164,Z5194,Z164,Z164⟩,⟨(R Z1117 u24 24),(R (R Z7447 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u108 Z2225 108),Z3642⟩,⟨⟨(R u103 Z336 103),(R (R Z5372 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1388,(R u49 Z2529 49),Z4138⟩,⟨⟨Z551,Z5598,Z551,Z551⟩,(R u29 Z1505 29),(R u126 Z2780 126),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z930,(R (R Z6784 u16 16) u80 80),Z930,Z930⟩,(R u108 Z1864 108),Z3320,(R (R Z4978 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5061,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z983,(R (R Z6947 u24 24) u88 88),Z983,Z983⟩,(R u104 (R u103 Z2006 103) 104),Z3437⟩,⟨⟨(R u65 Z232 65),Z5236,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1198 u88 88),(R u109 Z2319 109),Z3761⟩,⟨⟨(R u65 Z440 65),(R Z5449 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1416,(R u113 Z2614 113),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u108 Z606 108),(R u108 Z606 108)⟩,(R (R Z1629 u16 16) u64 64),(R u128 Z2877 128),Z4771⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5097 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1014 u24 24),(R (R Z7191 u16 16) u80 80),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u104 (R u103 Z2066 103) 104),Z3506⟩,⟨⟨Z284,(R Z5272 u112 112),Z284,Z284⟩,Z1322,(R u45 Z2395 45),Z3859⟩,⟨⟨Z491,(R (R Z5505 u63 63) u127 127),Z491,Z491⟩,Z1440,(R Z2679 u124 124),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5749 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1729,Z2999,Z4828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5148,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1050 29),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R Z2160 u44 44),Z3589⟩,⟨⟨Z303,(R (R Z5326 u63 63) u127 127),Z303,Z303⟩,(R Z1359 u94 94),(R u113 Z2509 113),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z525,(R (R Z5558 u63 63) u127 127),Z525,Z525⟩,(R u29 Z1470 29),(R Z2760 u62 62),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z900,(R (R (R Z5856 u63 63) u112 112) u127 127),Z900,Z900⟩,Z1822,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,Z5198,Z178,Z178⟩,⟨(R Z1121 u24 24),Z7495,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2241,Z3672⟩,⟨⟨Z343,(R Z5385 u112 112),Z343,Z343⟩,Z1395,(R u113 Z2552 113),Z4156⟩,⟨⟨Z557,(R Z5612 u112 112),Z557,Z557⟩,(R u29 Z1554 29),Z2794,(R (R (R Z4707 u63 63) u112 112) u127 127)⟩,⟨⟨Z934,Z6795,Z934,Z934⟩,(R u109 Z1905 109),Z3333,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5069,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z988,(R (R Z7041 u24 24) u88 88),Z988,Z988⟩,(R u104 (R u103 Z2011 103) 104),Z3454⟩,⟨⟨Z255,(R Z5242 u112 112),Z255,Z255⟩,(R u29 Z1255 29),(R u45 Z2330 45),Z3773⟩,⟨⟨(R Z455 u77 77),(R Z5459 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u60 Z1420 60),Z2628,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z671,(R (R Z5704 u63 63) u127 127),Z671,Z671⟩,(R u128 Z1639 128),(R u113 Z2921 113),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5108 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1024,(R (R Z7320 u24 24) u88 88),Z1024,Z1024⟩,(R (R u104 Z2082 104) u112 112),Z3530⟩,⟨⟨Z289,(R Z5280 u112 112),Z289,Z289⟩,Z1333,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3864⟩,⟨⟨Z502,Z5521,Z502,Z502⟩,Z1445,(R u113 Z2708 113),(R Z4450 u112 112)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R Z5782 u63 63) u112 112) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1759 u106 106),(R u60 Z3009 60),(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5159,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2212 u44 44),Z3614⟩,⟨⟨Z317,Z5342,Z317,Z317⟩,Z1370,(R u113 Z2513 113),Z4064⟩,⟨⟨Z541,(R Z5572 u112 112),Z541,Z541⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2770,(R Z4604 u112 112)⟩,⟨⟨Z908,(R (R Z6736 u24 24) u88 88),Z908,Z908⟩,(R (R Z1844 u40 40) u44 44),(R u128 (R u126 Z3195 126) 128),(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,(R (R Z5207 u63 63) u127 127),Z185,Z185⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z7567 u24 24) u88 88),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R (R (R u108 (R Z2291 u106 106) 108) u112 112) u124 124),Z3710⟩,⟨⟨Z347,(R (R (R Z5402 u63 63) u106 106) u127 127),Z347,Z347⟩,Z1402,(R u113 Z2557 113),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨Z562,(R (R (R Z5637 u63 63) u106 106) u127 127),Z562,Z562⟩,(R u29 Z1565 29),(R u103 Z2829 103),Z4733⟩,⟨⟨Z959,(R (R Z6818 u24 24) u88 88),Z959,Z959⟩,Z1924,Z3351,(R (R Z5011 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5079,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z993,(R (R Z7071 u16 16) u80 80),Z993,Z993⟩,(R u103 Z2019 103),Z3460⟩,⟨⟨Z264,(R Z5253 u112 112),Z264,Z264⟩,(R u93 Z1286 93),(R u45 Z2336 45),Z3813⟩,⟨⟨Z471,(R Z5474 u106 106),Z471,Z471⟩,Z1425,(R u60 Z2646 60),(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R Z696 u13 13),(R (R Z5716 u63 63) u127 127),(R Z696 u13 13),(R Z696 u13 13)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2939 113),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5117,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),(R (R Z7400 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u45 Z2090 45),Z3564⟩,⟨⟨Z293,(R (R (R Z5297 u63 63) u106 106) u127 127),Z293,Z293⟩,Z1343,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3881⟩,⟨⟨(R Z510 u106 106),Z5533,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1453,Z2734,Z4470⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1763 u106 106),(R (R Z3046 u124 124) u127 127),(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5177 u63 63) u106 106) u127 127),Z146,Z146⟩,⟨Z1095,(R (R Z7435 u16 16) u80 80),Z1095,Z1095⟩,(R u108 Z2220 108),Z3618⟩,⟨⟨Z332,(R (R Z5362 u63 63) u127 127),Z332,Z332⟩,Z1382,(R u113 Z2518 113),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z545,Z5587,Z545,Z545⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z2776,(R (R Z4654 u106 106) u112 112)⟩,⟨⟨Z923,(R (R Z6780 u16 16) u80 80),Z923,Z923⟩,(R u108 Z1859 108),(R u128 (R u126 Z3305 126) 128),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨Z189,(R Z5217 u112 112),Z189,Z189⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z7633 u24 24) u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u45 Z2299 45),Z3716⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5414 u63 63) u127 127),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1408,(R u49 Z2586 49),Z4202⟩,⟨⟨(R Z586 u16 16),Z5653,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u93 Z1582 93),(R (R (R Z2864 u24 24) u40 40) u64 64),Z4752⟩,⟨⟨Z968,(R (R Z6886 u16 16) u80 80),Z968,Z968⟩,(R Z1948 u40 40),Z3399,(R (R Z5037 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5053 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z6935 u16 16) u80 80),Z979,Z979⟩,(R u104 Z1966 104),Z3432⟩,⟨⟨(R u65 Z221 65),Z5229,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),Z7688,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2313 109),Z3758⟩,⟨⟨(R u1 Z408 1),(R Z5438 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1413,(R u113 Z2604 113),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨Z599,(R (R Z5671 u63 63) u127 127),Z599,Z599⟩,Z1606,(R u128 Z2871 128),Z4758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5093,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R (R Z7112 u24 24) u88 88),Z1004,Z1004⟩,(R u104 (R u103 Z2060 103) 104),Z3489⟩,⟨⟨Z281,Z5262,Z281,Z281⟩,Z1304,Z2382,Z3840⟩,⟨⟨Z480,(R (R (R Z5493 u63 63) u106 106) u127 127),Z480,Z480⟩,(R u60 Z1431 60),(R Z2675 u124 124),(R Z4394 u106 106)⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R (R (R Z5737 u63 63) u106 106) u127 127),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,(R u113 (R u65 Z1705 65) 113),(R u126 Z2979 126),(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5139,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),(R (R Z7417 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z2157 u44 44),Z3575⟩,⟨⟨Z299,(R (R Z5309 u63 63) u127 127),Z299,Z299⟩,(R Z1355 u94 94),(R u113 Z2506 113),Z4006⟩,⟨⟨Z519,(R Z5552 u106 106),Z519,Z519⟩,(R Z1464 u124 124),Z2750,(R Z4526 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5846 u63 63) u106 106) u112 112) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z1809 103),(R u60 Z3054 60),(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨Z166,Z5195,Z166,Z166⟩,⟨(R Z1118 u24 24),(R (R Z7455 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2229,Z3644⟩,⟨⟨Z340,Z5373,Z340,Z340⟩,Z1391,(R u49 Z2532 49),Z4142⟩,⟨⟨Z554,Z5599,Z554,Z554⟩,(R u29 Z1506 29),Z2783,(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z931,(R (R Z6787 u16 16) u80 80),Z931,Z931⟩,Z1871,Z3323,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5062,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R (R Z6959 u24 24) u88 88),Z984,Z984⟩,(R u104 (R u103 Z2007 103) 104),Z3439⟩,⟨⟨(R Z244 u77 77),Z5237,(R Z244 u77 77),(R Z244 u77 77)⟩,(R Z1199 u88 88),(R u109 Z2322 109),Z3762⟩,⟨⟨(R u65 Z441 65),(R (R Z5453 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u60 Z1417 60),(R u113 Z2616 113),Z4256⟩,⟨⟨(R u108 Z607 108),(R Z5693 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u128 (R u104 Z2880 104) 128),Z4773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5101 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u24 24),(R (R Z7193 u16 16) u80 80),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u104 Z2069 104),Z3512⟩,⟨⟨Z285,(R (R Z5276 u63 63) u127 127),Z285,Z285⟩,Z1328,(R u109 (R u103 Z2419 103) 109),Z3860⟩,⟨⟨Z496,(R Z5514 u106 106),Z496,Z496⟩,Z1441,(R Z2680 u124 124),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5760 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1730,(R u60 Z3002 60),(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5152 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1057 29),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R Z2162 u44 44),Z3591⟩,⟨⟨Z306,Z5330,Z306,Z306⟩,Z1360,(R u113 Z2510 113),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z531,(R Z5566 u106 106),Z531,Z531⟩,(R u29 Z1473 29),Z2764,(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z901,(R (R Z5859 u63 63) u127 127),Z901,Z901⟩,Z1828,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4897 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨Z181,(R Z5201 u106 106),Z181,Z181⟩,⟨Z1127,(R (R Z7501 u24 24) u88 88),Z1127,Z1127⟩,(R u108 Z2277 108),Z3674⟩,⟨⟨(R u103 Z344 103),(R (R Z5389 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1396,(R u113 Z2554 113),(R Z4162 u106 106)⟩,⟨⟨Z558,(R (R Z5616 u63 63) u127 127),Z558,Z558⟩,(R u29 Z1555 29),Z2817,(R (R (R Z4708 u63 63) u112 112) u127 127)⟩,⟨⟨Z936,Z6800,Z936,Z936⟩,(R u109 Z1906 109),Z3335,(R Z4997 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5072 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,(R (R Z7056 u24 24) u88 88),Z989,Z989⟩,(R u104 (R u103 Z2012 103) 104),Z3455⟩,⟨⟨Z261,Z5243,Z261,Z261⟩,(R u29 Z1266 29),(R u45 Z2331 45),Z3774⟩,⟨⟨Z459,(R (R Z5463 u63 63) u127 127),Z459,Z459⟩,(R u60 Z1422 60),(R u60 Z2633 60),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5710 u106 106),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),(R u113 Z2927 113),Z4784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5109,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1029,(R (R Z7332 u24 24) u88 88),Z1029,Z1029⟩,Z2083,Z3531⟩,⟨⟨Z290,(R (R Z5284 u63 63) u127 127),Z290,Z290⟩,Z1335,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3866⟩,⟨⟨(R Z507 u106 106),Z5526,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1447,(R u113 Z2714 113),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5785 u63 63) u127 127),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z1760 u106 106),(R Z3025 u63 63),Z4849⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5160 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u108 Z2217 108),Z3615⟩,⟨⟨Z328,(R Z5347 u112 112),Z328,Z328⟩,Z1375,(R u113 Z2514 113),Z4066⟩,⟨⟨Z542,(R (R Z5576 u63 63) u127 127),Z542,Z542⟩,(R u93 Z1489 93),Z2773,(R (R Z4617 u63 63) u127 127)⟩,⟨⟨Z920,(R (R Z6749 u16 16) u80 80),Z920,Z920⟩,(R u108 (R u104 Z1849 104) 108),(R u128 (R u126 Z3196 126) 128),(R Z4932 u112 112)⟩⟩,⟨⟨⟨Z186,Z5209,Z186,Z186⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z7572 u24 24) u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R (R (R u108 (R Z2294 u106 106) 108) u112 112) u124 124),Z3712⟩,⟨⟨Z353,(R Z5403 u112 112),Z353,Z353⟩,Z1404,(R u113 Z2558 113),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z564,(R (R Z5642 u63 63) u127 127),Z564,Z564⟩,(R u29 Z1567 29),(R u103 Z2832 103),Z4738⟩,⟨⟨Z960,Z6829,Z960,Z960⟩,Z1943,Z3393,(R Z5016 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5083 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R (R Z7080 u16 16) u80 80),Z997,Z997⟩,(R u103 Z2021 103),Z3463⟩,⟨⟨Z265,(R (R Z5257 u63 63) u127 127),Z265,Z265⟩,(R u93 Z1287 93),(R u45 Z2338 45),Z3823⟩,⟨⟨Z472,Z5475,Z472,Z472⟩,(R u60 Z1426 60),Z2647,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z715,(R Z5718 u106 106),Z715,Z715⟩,(R u49 (R u1 Z1679 1) 49),Z2946,Z4801⟩⟩,⟨⟨⟨Z88,(R Z5120 u106 106),Z88,Z88⟩,⟨(R Z1037 u88 88),(R (R Z7405 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2121 109),Z3566⟩,⟨⟨Z294,(R Z5298 u112 112),Z294,Z294⟩,Z1348,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3976⟩,⟨⟨(R Z511 u106 106),(R Z5537 u112 112),(R Z511 u106 106),(R Z511 u106 106)⟩,Z1456,Z2737,(R Z4494 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5806 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1765,(R (R Z3047 u124 124) u127 127),Z4859⟩⟩,⟨⟨⟨Z158,(R (R Z5182 u63 63) u127 127),Z158,Z158⟩,⟨Z1102,(R (R Z7438 u16 16) u80 80),Z1102,Z1102⟩,(R u108 Z2222 108),Z3619⟩,⟨⟨(R u103 Z333 103),Z5363,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1383,(R u113 Z2519 113),Z4122⟩,⟨⟨Z546,Z5588,Z546,Z546⟩,(R u29 Z1501 29),(R u126 Z2777 126),(R (R (R Z4670 u63 63) u106 106) u127 127)⟩,⟨⟨Z926,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z926,Z926⟩,(R u108 (R u104 Z1861 104) 108),(R u128 (R (R (R Z3315 u112 112) u124 124) u127 127) 128),(R Z4961 u112 112)⟩⟩,⟨⟨⟨Z190,Z5218,Z190,Z190⟩,⟨Z1148,(R (R Z7637 u24 24) u88 88),Z1148,Z1148⟩,(R u45 Z2302 45),Z3719⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z5425,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1409,(R u49 Z2589 49),Z4206⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5654,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u93 Z1590 93),(R (R (R Z2865 u24 24) u40 40) u64 64),Z4753⟩,⟨⟨Z969,(R (R Z6902 u16 16) u80 80),Z969,Z969⟩,(R Z1950 u40 40),Z3403,(R (R (R Z5041 u63 63) u106 106) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20498 ok20498)
