import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s24340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107462768) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 11677581358) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 6124958618387998687240) (lf 48933972254741) (lf 48933972254741)) (lf 68727329169461)) (node (node (lf 3020136461) (lf 116558702215196) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025317) (lf 116560447045686) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 1153003977508569102) (lf 2056403) (lf 2056403)) (lf 3178773)) (node (node (lf 5838921751) (lf 8855401012569777553438) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 138552827412566) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 11006509092) (lf 1990891) (lf 1990891)) (lf 3391835)) (node (node (lf 1351717) (lf 138546921832488) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1071941933532561430) (lf 1630279) (lf 1630279)) (node (lf 68726792429613) (lf 1153049059096592422) (lf 68726792429613) (lf 68726792429613)) (lf 1335336))) (node (node (node (lf 1335443) (lf 810733698323644444) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 11677974574) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 101164197019656) (lf 1761367) (lf 1761367)) (lf 69826975260727)) (node (node (lf 96217938911367) (lf 819741997224230942) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091735) (lf 105561572622400) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810645) (lf 7305658328797149446158) (lf 1810645) (lf 1810645)) (lf 3309861)) (node (node (lf 3825393673) (lf 1080958476085461032) (lf 3825393673) (lf 3825393673)) (node (lf 12684992669) (lf 738675560167014408) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 118759604551736) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 88859811120685952352403462) (lf 819749695416352812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637979273) (lf 16846094424) (lf 15637979273) (lf 15637979273)) (node (lf 15906676909) (lf 1071984262045827152) (lf 15906676909) (lf 15906676909)) (lf 98961281540148))) (node (node (node (lf 13221601413) (lf 8855220867485170778140) (lf 13221601413) (lf 13221601413)) (node (lf 368681) (lf 963869282075787316) (lf 368681) (lf 368681)) (node (lf 8191327264458147414166) (lf 747672310303211528) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 663561) (lf 774706005782396958) (lf 663561) (lf 663561)) (node (lf 4362543159) (lf 12885934144) (lf 4362543159) (lf 4362543159)) (node (lf 15101321431) (lf 127553281785876) (lf 15101321431) (lf 15101321431)) (lf 3440955)) (node (node (lf 1269899) (lf 1080963973643681832) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 698140415144149006) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 15972810832) (lf 7449927719) (lf 7449927719)) (lf 3375485)) (node (node (lf 31338833174537) (lf 1135001672419491884) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906414733) (lf 882796796832153638) (lf 15906414733) (lf 15906414733)) (lf 1080995317913796782) (lf 963875879145463872))) (node (node (node (lf 10134610055) (lf 819740902544556060) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 9298239976024551850036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761939) (lf 78074720927756) (lf 761939) (lf 761939)) (lf 141304224555201)) (node (node (lf 117108525670547) (lf 8264961087021922041886) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558540946620442) (lf 16912449614) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 140752589668572) (lf 135249997512726) (lf 140752589668572) (lf 140752589668572)) (lf 3293511)) (node (node (lf 105014031999119) (lf 1080980466318344232) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 698140415546802196) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 135256305746036) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 864776894858919964)) (node (node (lf 11745452171) (lf 1135001672554086444) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465358) (lf 1130531063107223622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419347177) (lf 138546787237955)))) (node (node (node (node (lf 1106053) (lf 16912769148) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 9298113871936450363438) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632852) (lf 9076437670186895654920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706483601589)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 117659958689846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 107761669537806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773)) (node (node (lf 118209782145171) (lf 131951999451166) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 138553498501216) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 134151425392676) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 88255274414894044026257412) (lf 8264925065921484406828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 11141341222) (lf 14430036103) (lf 14430036103)) (node (lf 132507057873069) (lf 972878680488017976) (lf 132507057873069) (lf 132507057873069)) (lf 864785697394393132))) (node (node (node (lf 4630585349) (lf 963856087935942684) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 8264961099116549947444) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 118756383326216) (lf 65426780905495) (lf 65426780905495)) (lf 135805995245751)) (node (node (lf 95668115988618) (lf 1080950779504033822) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015642742935) (lf 954868682575216704) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810589) (lf 828740402130911246) (lf 1810589) (lf 1810589)) (lf 3227943)) (node (node (lf 5972860937) (lf 954858784151683112) (lf 5972860937) (lf 5972860937)) (node (lf 4362592311) (lf 1130512367248523272) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 108864805060676) (lf 16443613413) (lf 16443613413)) (lf 3285391)) (node (node (lf 819750800901554310) (lf 819749698637578284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127556637982856) (lf 16846258284) (lf 127556637982856) (lf 127556637982856)) (node (lf 69826572574799) (lf 8781713156148537688168) (lf 69826572574799) (lf 69826572574799)) (lf 12080930868))) (node (node (node (lf 1105927) (lf 6715425576528734748700) (lf 1105927) (lf 1105927)) (node (lf 532521) (lf 98964502855732) (lf 532521) (lf 532521)) (node (lf 9076798001593970114710) (lf 9076545756577952743432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050138345532)) (node (node (lf 14161191059) (lf 8855220868584682405918) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 116556688949326) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 17181081620) (lf 1843297) (lf 1843297)) (lf 3408193)) (node (node (lf 10478164998020038606860) (lf 1008911876090232872) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 127557845188696) (lf 16040927463) (lf 16040927463)) (lf 3506557)) (node (node (lf 2751766537) (lf 954857687458938924) (lf 2751766537) (lf 2751766537)) (node (lf 129755929673868) (lf 1130522264866586662) (lf 129755929673868) (lf 129755929673868)) (lf 1974385) (lf 12885450816))) (node (node (node (lf 13355901063) (lf 8855301932278463594524) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 1135006070600597556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 680011) (lf 118756651761676) (lf 680011) (lf 680011)) (lf 141304157438144)) (node (node (lf 117110136348821) (lf 8265006123018195828766) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 117661971955796) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 7969822184643240591382) (lf 843843) (lf 843843)) (lf 3457359)) (node (node (lf 999903581552459926) (lf 1080981565829988392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 1130512368053829652) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 7969741127546529169444) (lf 16175145189) (lf 16175145189)) (lf 10940022812)) (node (node (lf 3020251173) (lf 100067235512366) (lf 3020251173) (lf 3020251173)) (node (lf 7584096337) (lf 1130538759688732742) (lf 7584096337) (lf 7584096337)) (lf 140753663525096) (lf 14227767331)))) (node (node (node (node (lf 1597573) (lf 1032259) (lf 1597573) (lf 1597573)) (node (lf 3154436111) (lf 9298122879135705120814) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771093) (lf 82472499068936) (lf 134704738771093) (lf 134704738771093)) (lf 134705544077493)) (node (node (lf 774704907278172292) (lf 9298167905236374257692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 1080963974583681078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321693) (lf 127552879132686) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 819742003734659206) (lf 1134993975972691998) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107741) (lf 1135039055949430896) (lf 8389107741) (lf 8389107741)) (node (lf 7852597349) (lf 11140726822) (lf 7852597349) (lf 7852597349)) (lf 3539297)) (node (node (lf 1026919682631049378) (lf 7084360466799689891884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564253893) (lf 13154607172) (lf 14564253893) (lf 14564253893)) (node (lf 139104396091621) (lf 9076770962947600744504) (lf 139104396091621) (lf 139104396091621)) (lf 954857684640227372))) (node (node (node (lf 4630683653) (lf 85770363011100) (lf 4630683653) (lf 4630683653)) (node (lf 3154485289) (lf 864790089736650804) (lf 3154485289) (lf 3154485289)) (node (lf 119311441748167) (lf 135249057988616) (lf 119311441748167) (lf 119311441748167)) (lf 135805928128694)) (node (node (lf 122893) (lf 6420241643651337650206) (lf 122893) (lf 122893)) (node (lf 9076653869361651925142) (lf 8855446067257749012544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338127) (lf 972855590743834638) (lf 6510338127) (lf 6510338127)) (lf 3244337)) (node (node (lf 1261056277933637652) (lf 954862082686615592) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4228309039) (lf 1130534357481406472) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 17181474884) (lf 16443547813) (lf 16443547813)) (lf 3309941)) (node (node (lf 8486322024707295297670) (lf 8855301941074556616748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 2097307) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 69826438324271) (lf 864791188308672547))) (node (node (node (lf 2617368583) (lf 98966515908636) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161132335144) (lf 116560312827956) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 6510288983) (lf 8707691939896383438856) (lf 6510288983) (lf 6510288983)) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 7896017198347805163550) (lf 1220629) (lf 1220629)) (node (lf 12416630964) (lf 1135024762163740750) (lf 12416630964) (lf 12416630964)) (node (lf 1585320401457348688) (lf 1098959680724140052) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567)) (node (node (lf 990895282651873428) (lf 116553870327848) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304824) (lf 1130512367651176462) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 135254426697816) (lf 16577847527) (lf 16577847527)) (lf 3408255)) (node (node (lf 57727112224777) (lf 963864886713696300) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806795) (lf 1071947981182058534) (lf 61028331806795) (lf 61028331806795)) (lf 7584211025) (lf 116553870327875))) (node (node (node (lf 9195012228) (lf 954848888547295260) (lf 9195012228) (lf 9195012228)) (node (lf 101716973740181) (lf 9298023804341949300790) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 828739302619283468) (lf 1810635) (lf 1810635)) (lf 3318163)) (node (node (lf 954862087519248530) (lf 1080950779504345118) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564827) (lf 138552693194836) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 8560181045397803286550) (lf 1925349) (lf 1925349)) (lf 3391829)) (node (node (lf 303139) (lf 15033172008) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 10403102742) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 8560118002699601379364) (lf 15906726091) (lf 15906726091)) (lf 864777994370547742)) (node (node (lf 7315234829) (lf 8265006131814288850990) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 1130534363923857512) (lf 14430150867) (lf 14430150867)) (lf 16443662515) (lf 1135023665269669972)))) (node (node (node (node (lf 1597575) (lf 6641539521041959993372) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 1008901982499110958) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406036) (lf 8707538817509052563464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1103514964915290292)) (node (node (lf 5301854223) (lf 10470015004) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855638) (lf 963875879145553984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 17181032462) (lf 15101305045) (lf 15101305045)) (lf 3473695)) (node (node (lf 963870386419851398) (lf 94563234840616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 698139315229851656) (lf 16980123837) (lf 16980123837)) (node (lf 7315693637) (lf 135251071254566) (lf 7315693637) (lf 7315693637)) (lf 3309923)) (node (node (lf 88858040197222780681601030) (lf 8855247897879028072492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253833) (lf 16845946950) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091565) (lf 8560262136579375169606) (lf 139104396091565) (lf 139104396091565)) (lf 13087637548))) (node (node (node (lf 11074084997) (lf 774704906270769180) (lf 11074084997) (lf 11074084997)) (node (lf 385065) (lf 8855301945472603127860) (lf 385065) (lf 385065)) (node (lf 119311441649815) (lf 8781388844198808289288) (lf 119311441649815) (lf 119311441649815)) (lf 1040507)) (node (node (lf 663567) (lf 7822194193255813709854) (lf 663567) (lf 663567)) (node (lf 1515577) (lf 131954281152576) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 101165002326036) (lf 6376054815) (lf 6376054815)) (lf 3424565)) (node (node (lf 253979) (lf 12080021544) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 10403020812) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 135253218738246) (lf 7047274567) (lf 7047274567)) (lf 3277175)) (node (node (lf 57727112241189) (lf 954857684640317484) (lf 57727112241189) (lf 57727112241189)) (node (lf 13624713357) (lf 1044925283906158628) (lf 13624713357) (lf 13624713357)) (lf 132507192090799) (lf 100064014393398))) (node (node (node (lf 9597689991) (lf 7822239228152575868956) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 963869284760207412) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 1071931485487497224) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902398014)) (node (node (lf 5704687637) (lf 810734802801426462) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 123153758814286) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 108861718052886) (lf 141302345474265) (lf 141302345474265)) (lf 3342661)) (node (node (lf 10551960965571011592206) (lf 639016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922744) (lf 1130531059349127182) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 135255768875116) (lf 16577781927) (lf 16577781927)) (lf 3539327)) (node (node (lf 57728185999369) (lf 131952938975276) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 1130512370469748792) (lf 61028197556295) (lf 61028197556295)) (lf 7584161873) (lf 131954482479182))) (node (node (node (lf 11476787339) (lf 1134992876326469660) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 1008906378532208694) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 7305586271203111387150) (lf 1827019) (lf 1827019)) (lf 3482023)) (node (node (lf 2080563219) (lf 8855392005370522796062) (lf 2080563219) (lf 2080563219)) (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 9076843001849941131286) (lf 1925351) (lf 1925351)) (lf 3424599)) (node (node (lf 1351843) (lf 1135039055815114792) (lf 1351843) (lf 1351843)) (node (lf 1613957) (lf 882790749182656534) (lf 1613957) (lf 1613957)) (node (lf 9224444023324234301610) (lf 828753596270444582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10603749406)) (node (node (lf 130303739125925) (lf 954858784151945262) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 76974940848136) (lf 14430134419) (lf 14430134419)) (lf 2007157) (lf 15033172035))))) (node (node (node (node (node (lf 286725) (lf 16107044931) (lf 286725) (lf 286725)) (node (lf 846771849111306380) (lf 1135002771931119662) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610133) (lf 6789041405042750504968) (lf 64327403610133) (lf 64327403610133)) (lf 13724904574675183108148)) (node (node (lf 95118293049483) (lf 9298113862040845713436) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702591025301) (lf 9298113876334496874550) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 90169483231246) (lf 1728667) (lf 1728667)) (lf 3424537)) (node (node (lf 47832447049751) (lf 117658348077086) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 14362329174) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 118758262374436) (lf 1925315) (lf 1925315)) (lf 3539291)) (node (node (lf 29140078370853) (lf 7084333445201925619756) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 1098963531296833558) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 882806687403638840) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 548904))) (node (node (node (lf 1597587) (lf 864776894657396764) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 1135002772065714222) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426915254343) (lf 107761266884616) (lf 65426915254343) (lf 65426915254343)) (lf 69826975162455)) (node (node (lf 783713206178758790) (lf 864777994169024542) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107859607) (lf 7896161332227578953792) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353237) (lf 747675608838094862) (lf 16980353237) (lf 16980353237)) (lf 3326245)) (node (node (lf 5972877321) (lf 11543085096) (lf 5972877321) (lf 5972877321)) (node (lf 16980091053) (lf 1130493675550572552) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645)) (lf 3244397)) (node (node (lf 100617059360903) (lf 8264961094718503436332) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143113) (lf 15570526312) (lf 15638143113) (lf 15638143113)) (node (lf 16980484269) (lf 1071986461069115472) (lf 16980484269) (lf 16980484269)) (lf 954862087988478004))) (node (node (node (lf 11074183301) (lf 95667980976156) (lf 11074183301) (lf 11074183301)) (node (lf 532525) (lf 1080962874132250676) (lf 532525) (lf 532525)) (node (lf 9076798002144061571222) (lf 7969741112153366380552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347548)) (node (node (lf 1225023080049508360) (lf 7084333437505344225310) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825655849) (lf 1080980466318344270) (lf 3825655849) (lf 3825655849)) (node (lf 15101321375) (lf 130851816718356) (lf 15101321375) (lf 15101321375)) (lf 3506491)) (node (node (lf 1286173) (lf 12214255656) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 1130485979371716622) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 16375513168) (lf 7986798663) (lf 7986798663)) (lf 3391869)) (node (node (lf 57728185999399) (lf 7896161321232462676012) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611341) (lf 891803996086911014) (lf 15906611341) (lf 15906611341)) (lf 131957436268718) (lf 1008911880586788928))) (node (node (node (lf 11208351879) (lf 7822284264148849655836) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 1080962875072053300) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 82472767504396) (lf 761931) (lf 761931)) (lf 141303419248833)) (node (node (lf 117110136283283) (lf 8855256897381701435422) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 1032270) (lf 1564861) (lf 1564861)) (node (lf 140752589668568) (lf 17181098006) (lf 140752589668568) (lf 140752589668568)) (lf 3342663)) (node (node (lf 122606218043535) (lf 14227767336) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 10403086356) (lf 680003) (lf 680003)) (node (lf 1621357445551800360) (lf 17181868148) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 954852741669879836)) (node (node (lf 15772016811) (lf 8264952088618760306734) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192783) (lf 1130533262130511942) (lf 62128917192783) (lf 62128917192783)) (lf 132507124990184) (lf 10939777102)))) (node (node (node (node (lf 1138821) (lf 16912449603) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 954858786970566702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 81372987424776) (lf 119311307530389) (lf 119311307530389)) (lf 139104664461525)) (node (node (lf 10537246853) (lf 9298122869240100470812) (lf 10537246853) (lf 10537246853)) (node (lf 9002857885867424759956) (lf 963870384271835190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 108861181181966) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 100615985488007) (lf 1080950780444147742) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 15033417824) (lf 8389107765) (lf 8389107765)) (node (lf 8929278100447367282850) (lf 135250937036836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993)) (node (node (lf 99517413499013) (lf 8855220876281263800364) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 16845684774) (lf 15503777927) (lf 15503777927)) (node (lf 16980484331) (lf 1044936275599687736) (lf 16980484331) (lf 16980484331)) (lf 864785690951942188))) (node (node (node (lf 2483134469) (lf 1008892084880736284) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260750) (lf 100067638165556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 127552476479496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 135805189939383)) (node (node (lf 95668115988614) (lf 10603528222) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968320663) (lf 8855401031261475225664) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353181) (lf 9076626824669780443150) (lf 16980353181) (lf 16980353181)) (lf 3309863)) (node (node (lf 5973155861) (lf 1008901980485435432) (lf 5973155861) (lf 5973155861)) (node (lf 4362592303) (lf 1044920334828765192) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 13153992772) (lf 15906676933) (lf 15906676933)) (lf 3309935)) (node (node (lf 1035927981531652258) (lf 7822284272944942678060) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044953874094915720) (lf 16846274670) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 69826572574767) (lf 12080144436))) (node (node (node (lf 1006706695) (lf 7084360458003596869660) (lf 1006706695) (lf 1006706695)) (node (lf 7583834153) (lf 7896161325630509187124) (lf 7583834153) (lf 7583834153)) (node (lf 1777753) (lf 1153012773199069192) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276)) (node (node (lf 12013723795) (lf 95668115193886) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 1008923970718318670) (lf 106115288719541) (lf 106115288719541)) (node (lf 12986944728738600517712) (lf 828743700665794580) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 103914386137229) (lf 1080969471201902632) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 1130494775464869902) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 129756868477016) (lf 16577798375) (lf 16577798375)) (lf 3539325)) (node (node (lf 7046766629) (lf 8855401020266358947884) (lf 7046766629) (lf 7046766629)) (node (lf 129757137682572) (lf 1044926383417786406) (lf 129757137682572) (lf 129757137682572)) (lf 62129856946257) (lf 13087801408))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 7822284278442500816950) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608356753915930) (lf 134149814779916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157563658807279808)) (node (node (lf 117110136283269) (lf 8855301933377975222302) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 123159530176596) (lf 2056381) (lf 2056381)) (node (lf 942147) (lf 9076626829067826954262) (lf 942147) (lf 942147)) (lf 3277139)) (node (node (lf 999903581552459918) (lf 14362001448) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 1044920335634071572) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 8560036937906308562980) (lf 131957033582820) (lf 131957033582820)) (lf 10469531676)) (node (node (lf 59926403964941) (lf 864786791201767470) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 130852286480464) (lf 1728595) (lf 1728595)) (lf 7986913395) (lf 14228414548)))) (node (node (node (node (lf 1138823) (lf 1597566) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 963865986225324078) (lf 7449468967) (lf 7449468967)) (node (lf 134704470204565) (lf 6789077433839769534472) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980628)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 129751902421006) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 963857191810515078) (lf 783720896249823272) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559221) (lf 16912466044) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 118758396592166) (lf 7047258181) (lf 7047258181)) (lf 3195235)) (node (node (lf 1026915284114751620) (lf 810742496161595436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995717) (lf 16845930564) (lf 15637995717) (lf 15637995717)) (node (lf 16175177957) (lf 8781695115361749106744) (lf 16175177957) (lf 16175177957)) (lf 1008900885470511148))) (node (node (node (lf 4630814725) (lf 7084324429206577840156) (lf 4630814725) (lf 4630814725)) (node (lf 4362461229) (lf 7822284277342989189172) (lf 4362461229) (lf 4362461229)) (node (lf 119311441748119) (lf 17180983304) (lf 119311441748119) (lf 119311441748119)) (lf 135805122822326)) (node (node (lf 5435940877) (lf 6641602572536254922782) (lf 5435940877) (lf 5435940877)) (node (lf 9076626847213796245654) (lf 123158187999296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 9076770939857856561166) (lf 8523620447) (lf 8523620447)) (lf 3277107)) (node (node (lf 1261056277933637640) (lf 963869282075574312) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4228309023) (lf 1130538755527983112) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 13288210502) (lf 15369543845) (lf 15369543845)) (lf 3162487)) (node (node (lf 2751782949) (lf 105564659515436) (lf 2751782949) (lf 2751782949)) (node (lf 1925323) (lf 2097403) (lf 1925323) (lf 1925323)) (lf 69826438291503) (lf 12215148598))) (node (node (node (lf 4764852231) (lf 9297969746852769595420) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 9298113875234985246772) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 8781478916191355863048) (lf 6510288981) (lf 6510288981)) (lf 9445872513899808129212)) (node (node (lf 1946329107) (lf 8264952079822667284510) (lf 1946329107) (lf 1946329107)) (node (lf 12886417590) (lf 117656200593486) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401457315920) (lf 9002983966861419020308) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178821)) (node (node (lf 990895282651873420) (lf 117653516173352) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 85221681266702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 17181638744) (lf 16040911047) (lf 16040911047)) (lf 3441023)) (node (node (lf 3825541129) (lf 8855446056262632734764) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806791) (lf 1130534359494672422) (lf 61028331806791) (lf 61028331806791)) (lf 62129722695761) (lf 117653516173379))) (node (node (node (lf 9597722763) (lf 963856087936253980) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025331) (lf 864791192469504054) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056413) (lf 9076626823570268815372) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 954862087049461892) (lf 10603839518) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 14228111444) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 972859988790345750) (lf 1990885) (lf 1990885)) (lf 3424597)) (node (node (lf 319523) (lf 1135030259721961512) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 16845553686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 8707691955289546227748) (lf 15906726059) (lf 15906726059)) (lf 1080950779504255006)) (node (node (lf 59926403915789) (lf 8855301942174068244526) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 1130537662727225452) (lf 16309199059) (lf 16309199059)) (lf 16577880275) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 7822131141761518780444) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 131953073193006) (lf 131403384971407) (lf 131403384971407)) (node (lf 9002984002601856041108) (lf 9076473698983914684424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041811574325428)) (node (node (lf 5301985295) (lf 1134992876461064220) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 1080969471202017344) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 6125057700878335901710) (lf 1843421) (lf 1843421)) (lf 3490079)) (node (node (lf 1543675913) (lf 954857684640038952) (lf 1543675913) (lf 1543675913)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 17181229094) (lf 7315693605) (lf 7315693605)) (lf 3178857)) (node (node (lf 88859811120685952419553314) (lf 98967589650476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15637995657) (lf 1269840) (lf 15637995657) (lf 15637995657)) (node (lf 16175177901) (lf 9076843028238220197958) (lf 16175177901) (lf 16175177901)) (lf 94568939765804))) (node (node (node (lf 13221568645) (lf 783712102304301084) (lf 13221568645) (lf 13221568645)) (node (lf 532527) (lf 105565196386356) (lf 532527) (lf 532527)) (node (lf 135804250415255) (lf 9002749773083725561864) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 106505) (lf 7895981169550786134046) (lf 106505) (lf 106505)) (node (lf 35737953558581) (lf 9298239982621621616704) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604047) (lf 107762072190996) (lf 8523604047) (lf 8523604047)) (lf 3424567)) (node (node (lf 1286299) (lf 1135006070465789992) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 85221547048972) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 17181491270) (lf 7047274535) (lf 7047274535)) (lf 3449251)) (node (node (lf 3825541159) (lf 963864884029276204) (lf 3825541159) (lf 3825541159)) (node (lf 15906463885) (lf 1130531060825522212) (lf 15906463885) (lf 15906463885)) (lf 132507192058031) (lf 105564055650368))) (node (node (node (lf 10134560903) (lf 7896026204447548293148) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 15101272277) (lf 1107960283043332104) (lf 15101272277) (lf 15101272277)) (lf 14093884496544365527102)) (node (node (lf 46732801187861) (lf 7084369466302363254814) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 16107044942) (lf 516123) (lf 516123)) (node (lf 1153045214564942040) (lf 10066984982) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 138546787237928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441906360) (lf 1071941932995690510) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 17181802604) (lf 15503777959) (lf 15503777959)) (lf 1335363)) (node (node (lf 1400875) (lf 1080958477025542188) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 891820488761327684) (lf 43435743043599) (lf 43435743043599)) (lf 132507192107241) (lf 1335374))) (node (node (node (lf 13624270987) (lf 85770363322396) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 1080963973643878454) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 7969669057857863204878) (lf 2056415) (lf 2056415)) (lf 3514795)) (node (node (lf 3691241495) (lf 116558836432926) (lf 3691241495) (lf 3691241495)) (node (lf 2056363) (lf 131955757547606) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 1153052356557783062) (lf 1990887) (lf 1990887)) (lf 3490135)) (node (node (lf 1368227) (lf 131949851967528) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 891797948437413910) (lf 14295801989) (lf 14295801989)) (node (lf 1941613) (lf 8560118003799113007142) (lf 1941613) (lf 1941613)) (lf 94568939094056)) (node (node (lf 130303739125901) (lf 963865983540903982) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929188018558074372242) (lf 5534662808028219293704) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329415253) (lf 15033983072))))) (node (node (node (node (node (lf 548869) (lf 16107724912) (lf 548869) (lf 548869)) (node (lf 1062952877763674276) (lf 95665967972398) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 7969633025762309292040) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576213)) (node (node (lf 10537246859) (lf 954848891365916700) (lf 10537246859) (lf 10537246859)) (node (lf 134702322458773) (lf 954863185017077814) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 91268994875406) (lf 2056395) (lf 2056395)) (lf 3522841)) (node (node (lf 100615985488019) (lf 963857190132301854) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 1135024762298269782) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 127554355527716) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 783720898397323308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 11007123492) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429734148749317144620) (lf 7969885253729721565240) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 1597480))) (node (node (node (lf 7158066364012550996100) (lf 85767141785628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 7084369478396991160372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 108860778528776) (lf 48934106488855) (lf 48934106488855)) (lf 69826975031351)) (node (node (lf 86871016292486) (lf 86866653413406) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 116561118134336) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 8560036925811680657422) (lf 14832803997) (lf 14832803997)) (lf 3162407)) (node (node (lf 5973155863) (lf 1135001672419213352) (lf 5973155863) (lf 5973155863)) (node (lf 16980091037) (lf 747682759421771784) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 135252279214136) (lf 15638241477) (lf 15638241477)) (lf 3309933)) (node (node (lf 127005875364007) (lf 100067101294636) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557845958852) (lf 16846225512) (lf 127557845958852) (lf 127557845958852)) (node (lf 9298240007368016167084) (lf 9076843038133824847960) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1008905283517022260))) (node (node (node (lf 13221666949) (lf 9297942725255005323292) (lf 13221666949) (lf 13221666949)) (node (lf 7583834157) (lf 12080234548) (lf 7583834157) (lf 7583834157)) (node (lf 9076770979996205891734) (lf 8781397851398063046664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347516)) (node (node (lf 10134659219) (lf 783713201815928862) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 14227767374) (lf 4362543157) (lf 4362543157)) (node (lf 14967038111) (lf 134150351650836) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 105558351282216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292319) (lf 10403037198) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 16509747280) (lf 7986798631) (lf 7986798631)) (lf 3416479)) (node (node (lf 57727112241161) (lf 8855392013067104190508) (lf 57727112241161) (lf 57727112241161)) (node (lf 129757137682628) (lf 1130512369261789222) (lf 129757137682628) (lf 129757137682628)) (lf 131957436235950) (lf 1080969474624847936))) (node (node (node (lf 13355835527) (lf 7896071240443822080028) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 101164465455116) (lf 1007709) (lf 1007709)) (lf 141304157569248)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 138546921832526) (lf 1548467) (lf 1548467)) (node (lf 140752589652184) (lf 7305739397988488773654) (lf 140752589652184) (lf 140752589652184)) (lf 3244363)) (node (node (lf 855771350710796430) (lf 1135023662652096552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 747682760227078164) (lf 1614019) (lf 1614019)) (node (lf 1621357445551783976) (lf 17181884534) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 954848888547205148)) (node (node (lf 8633859947400709554314) (lf 98967723868206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223439) (lf 1130534361642156102) (lf 6510223439) (lf 6510223439)) (lf 140753663541484) (lf 8456355907)))) (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 8855401021365870575662) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510599237781) (lf 7969660047360073564168) (lf 121510599237781) (lf 121510599237781)) (lf 139104664461493)) (node (node (lf 11610988677) (lf 963856090620674076) (lf 11610988677) (lf 11610988677)) (node (lf 9002839869819446395028) (lf 123157516910646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321749) (lf 9530114062) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 118208171532423) (lf 138549069316126) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094009373) (lf 138554572243056) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 17181212708) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 125906229502117) (lf 95669054717996) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 12349300792) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639725) (lf 1071957873766563896) (lf 139104127639725) (lf 139104127639725)) (lf 94568939372588))) (node (node (node (lf 4630618117) (lf 1080949679992406044) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 9297978767246163886132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 130851011411976) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 135805928259798)) (node (node (lf 783713206178758790) (lf 1134993975837786142) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 7969885230639977381902) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 5973155849) (lf 1080959575597105192) (lf 5973155849) (lf 5973155849)) (node (lf 4362592287) (lf 1130531058946473992) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 118760409858116) (lf 15906676901) (lf 15906676901)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 7896071249239915102252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557845958792) (lf 16510050422) (lf 127557845958792) (lf 127557845958792)) (lf 62129856700463) (lf 1135006073083625524))) (node (node (node (lf 2617319431) (lf 8264952078723155656732) (lf 2617319431) (lf 2617319431)) (node (lf 925737) (lf 8265096207105371308084) (lf 925737) (lf 925737)) (node (lf 53332287348821) (lf 7305739390291907379208) (lf 53332287348821) (lf 53332287348821)) (lf 141304224719085)) (node (node (lf 14161207443) (lf 783713205037154334) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 1080981565829988430) (lf 105565532897460) (lf 105565532897460)) (node (lf 12986944728738600517712) (lf 7969876226739257507860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)) (node (node (lf 846763051944411276) (lf 12885426216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744825) (lf 882790748645785614) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 130856380121176) (lf 15638257863) (lf 15638257863)) (lf 3359103)) (node (node (lf 31338833158153) (lf 117659287601196) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970471896088716) (lf 1130531060959739942) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7584211053) (lf 105561572532288))) (node (node (node (lf 1122313) (lf 9298023790048298139676) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 8265006136212335362102) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827037) (lf 135249326424076) (lf 1827037) (lf 1827037)) (lf 141303352131776)) (node (node (lf 810733704834072708) (lf 105563719991326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 131955623329876) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 891795194960723990) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293523)) (node (node (lf 8191210140077751713934) (lf 117656200593448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1459221260487139394) (lf 1130533258775068692) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449976939) (lf 9002758795676143108132) (lf 7449976939) (lf 7449976939)) (lf 13087506460)) (node (node (lf 3020201997) (lf 7822284274044454305838) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 1130533263338471512) (lf 5839167571) (lf 5839167571)) (lf 16577896691) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 138549404876924) (lf 1204359) (lf 1204359)) (node (lf 7449468943) (lf 8855446057362144362542) (lf 7449468943) (lf 7449468943)) (node (lf 9003002018649834406084) (lf 7305586267904576503816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513980596)) (node (node (lf 2080497675) (lf 1080949680932519964) (lf 2080497675) (lf 2080497675)) (node (lf 65424767508519) (lf 12214845494) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 130851414065166) (lf 6241820701) (lf 6241820701)) (lf 3408159)) (node (node (lf 963870386419851410) (lf 810742494416699432) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559213) (lf 1130480481410842632) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149)) (lf 3228003)) (node (node (lf 1026919682161262724) (lf 7822230229749414133804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13356277897) (lf 13288128539) (lf 13356277897) (lf 13356277897)) (node (lf 132507057823917) (lf 972886377069412422) (lf 132507057823917) (lf 132507057823917)) (lf 1080958479508570156))) (node (node (node (lf 9463472261) (lf 7895981168451274506268) (lf 9463472261) (lf 9463472261)) (node (lf 385069) (lf 7896071253637961613364) (lf 385069) (lf 385069)) (node (lf 122610110881991) (lf 7969732104954111623176) (lf 122610110881991) (lf 122610110881991)) (lf 1112522164304265398)) (node (node (lf 122889) (lf 6715389548831227346974) (lf 122889) (lf 122889)) (node (lf 9076653869361651826838) (lf 9298167925027583557696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 82473304375316) (lf 6510338079) (lf 6510338079)) (lf 3375413)) (node (node (lf 1261056277933621256) (lf 1008905279020367912) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8523341879) (lf 140747891343368) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 118760544075846) (lf 1892455) (lf 1892455)) (lf 3211639)) (node (node (lf 31338833174565) (lf 9298023798844391161900) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663115) (lf 747687708499165220) (lf 1663115) (lf 1663115)) (lf 69826438094895) (lf 12214362166))) (node (node (node (lf 4764917767) (lf 810733703289798684) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 954862085505450036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (lf 9335178535360133824700)) (node (node (lf 3557007381) (lf 98966650126366) (lf 3557007381) (lf 3557007381)) (node (lf 12886417588) (lf 15033172046) (lf 12886417588) (lf 12886417588)) (node (lf 1585320401323098192) (lf 91269531746326) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195205)) (node (node (lf 8117414155484147122316) (lf 123151745400872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 1130522263255973902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 135255500439656) (lf 16040911015) (lf 16040911015)) (lf 3473791)) (node (node (lf 7046897705) (lf 123156845821996) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1130537658029604902) (lf 44535523106831) (lf 44535523106831)) (lf 7584194665) (lf 117660831105102))) (node (node (node (lf 11476770955) (lf 1080949679992717340) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 954863182198456374) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 9002677718788222386190) (lf 1810587) (lf 1810587)) (lf 3416479)) (node (node (lf 954862087519248516) (lf 1134993975838097438) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466539) (lf 1135023662786642004) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 1107967979624726550) (lf 1876163) (lf 1876163)) (lf 3359063)) (node (node (lf 352291) (lf 123153758814248) (lf 352291) (lf 352291)) (node (lf 1745093) (lf 738675561106538518) (lf 1745093) (lf 1745093)) (node (lf 16040943819) (lf 8781541981979301953572) (lf 16040943819) (lf 16040943819)) (lf 10603487262)) (node (node (lf 90673421238057828838834188) (lf 105564793733166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916691) (lf 1130538762373087342) (lf 14295916691) (lf 14295916691)) (lf 16577880243) (lf 14362001475)))) (node (node (node (node (lf 1335435) (lf 7895918118056491204636) (lf 1335435) (lf 1335435)) (node (lf 105015105872015) (lf 1080959576537169966) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002017000365523092) (lf 90169080578056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 43433863667727) (lf 774706000279437342) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957911) (lf 12885540928) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 7305649321597894688782) (lf 16980386013) (lf 16980386013)) (lf 3522847)) (node (node (lf 3825393685) (lf 963864884028997672) (lf 3825393685) (lf 3825393685)) (node (lf 12685058205) (lf 10402988040) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 108863999754296) (lf 7852564549) (lf 7852564549)) (lf 3211625)) (node (node (lf 88859811084653856798556166) (lf 810742499382820908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143173) (lf 2056272) (lf 15638143173) (lf 15638143173)) (node (lf 16980484325) (lf 1108004263508508752) (lf 16980484325) (lf 16980484325)) (lf 864786796906020910))) (node (node (node (lf 10000375941) (lf 7822203199355556839452) (lf 10000375941) (lf 10000375941)) (node (lf 925743) (lf 9298023803242437673012) (lf 925743) (lf 925743)) (node (lf 135804116066455) (lf 9076536749378697986056) (lf 135804116066455) (lf 135804116066455)) (lf 2056435)) (node (node (lf 5435924489) (lf 8855211861385427648542) (lf 5435924489) (lf 5435924489)) (node (lf 3825655861) (lf 1080969472141819968) (lf 3825655861) (lf 3825655861)) (node (lf 6375989279) (lf 9932767252) (lf 6375989279) (lf 6375989279)) (lf 3359035)) (node (node (lf 1302683) (lf 100060793061416) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 1130538755796418572) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 14496235600) (lf 7986864231) (lf 7986864231)) (lf 3187075)) (node (node (lf 2751782921) (lf 1080958476085739564) (lf 2751782921) (lf 2751782921)) (node (lf 15906611397) (lf 140748495478820) (lf 15906611397) (lf 15906611397)) (lf 131957436268774) (lf 105558351306816))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 9298167918430513791028) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687700) (lf 8781695088973470040072) (lf 123159866687700) (lf 123159866687700)) (lf 141304224686305)) (node (node (lf 83418980840616371454885892) (lf 819741998834958366) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1007679) (lf 1135039055815114830) (lf 1007679) (lf 1007679)) (node (lf 123709958095064) (lf 118757322850326) (lf 123709958095064) (lf 123709958095064)) (lf 3211591)) (node (node (lf 10551960982613777399822) (lf 8456355880) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 1130534357884059662) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 135255903092846) (lf 1908841) (lf 1908841)) (lf 89620666974236)) (node (node (lf 11745468587) (lf 138550008840236) (lf 11745468587) (lf 11745468587)) (node (lf 61028197523471) (lf 107762542051396) (lf 61028197523471) (lf 61028197523471)) (lf 141303419363565) (lf 639043))) (node (node (node (lf 7453250302387237781643) (lf 8265096193911231774748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859493557) (lf 12214452278) (lf 134702859493557) (lf 134702859493557)) (node (lf 1826971) (lf 8559964868217642598414) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 5838725143) (lf 9298113863140357341214) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 9298239994716249522262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 91270471270436) (lf 1892547) (lf 1892547)) (lf 3539287)) (node (node (lf 1400995) (lf 16912449576) (lf 1400995) (lf 1400995)) (node (lf 15369674949) (lf 1130512368188047382) (lf 15369674949) (lf 15369674949)) (node (lf 68726792478765) (lf 8781541983078813581350) (lf 68726792478765) (lf 68726792478765)) (lf 107213926793256)) (node (node (lf 103915460010125) (lf 1008901980485697582) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 78074452492296) (lf 1744981) (lf 1744981)) (lf 68727329415221) (lf 1135030262339436640))))) (node (node (node (node (node (lf 548883) (lf 1135039058432458864) (lf 548883) (lf 548883)) (node (lf 1062944631225090188) (lf 116559910174766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 8559928836122088685576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181)) (node (node (lf 11610988683) (lf 8855401011470265925660) (lf 11610988683) (lf 11610988683)) (node (lf 6936804533563976614036) (lf 8855401025763917086774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 101164599672846) (lf 1663131) (lf 1663131)) (lf 3375389)) (node (node (lf 118208171532435) (lf 123155906297886) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 129753378816036) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 88255274414891845003001860) (lf 7822203208151649861676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 16845668388) (lf 15503909063) (lf 15503909063)) (node (lf 16175177963) (lf 9076689898154307928120) (lf 16175177963) (lf 16175177963)) (lf 783720904101576748))) (node (node (node (lf 1089541) (lf 954848888546983964) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 7896026217641687826484) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 9127460872) (lf 65426915254295) (lf 65426915254295)) (lf 13798700558169410289718)) (node (node (lf 95667109314694) (lf 1008893184392364062) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 9298113881832055013440) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 8781397854696597929998) (lf 2072797) (lf 2072797)) (lf 3211559)) (node (node (lf 3825377289) (lf 864786790262095912) (lf 3825377289) (lf 3825377289)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 17181376568) (lf 15638241445) (lf 15638241445)) (lf 3244399)) (node (node (lf 127005338427527) (lf 9297978762848117375020) (lf 127005338427527) (lf 127005338427527)) (node (lf 118760544960648) (lf 15838961772) (lf 118760544960648) (lf 118760544960648)) (node (lf 1957999) (lf 1153055659521900632) (lf 1957999) (lf 1957999)) (lf 1080962874132160564))) (node (node (node (lf 13221798021) (lf 783712105525526556) (lf 13221798021) (lf 13221798021)) (node (lf 925741) (lf 1135006070466002996) (lf 925741) (lf 925741)) (node (lf 9076798002144061472918) (lf 9002758780282980319240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675216444)) (node (node (lf 12013707411) (lf 8264925058224903012382) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 1135023662652096590) (lf 3825639465) (lf 3825639465)) (node (lf 123160269340830) (lf 135249863294996) (lf 123160269340830) (lf 123160269340830)) (lf 3375425)) (node (node (lf 10478164998020038606868) (lf 954868679756480552) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 738675560569667598) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 2097232) (lf 6912794663) (lf 6912794663)) (lf 3441021)) (node (node (lf 3825541157) (lf 116559775957036) (lf 3825541157) (lf 3825541157)) (node (lf 120959836651660) (lf 972868789379727398) (lf 120959836651660) (lf 120959836651660)) (lf 131407344877742) (lf 12886237248))) (node (node (node (lf 11208417415) (lf 8265006121918684200988) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 12080627764) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 9395896332) (lf 778323) (lf 778323)) (lf 141304157569216)) (node (node (lf 117108525670533) (lf 864777995108745246) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 8855401042256591503444) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 828744800177422358) (lf 843877) (lf 843877)) (lf 3359055)) (node (node (lf 999886538786652302) (lf 116556688949288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 1130494775867523092) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 6789149506826970382372) (lf 16175145191) (lf 16175145191)) (lf 1008895937198424092)) (node (node (lf 1417261) (lf 819750794927980590) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 1130537660177088582) (lf 7583965263) (lf 7583965263)) (lf 140753663541480) (lf 1080980466318344259)))) (node (node (node (node (lf 1335429) (lf 1335422) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 9002677715489687502856) (lf 119311307415701) (lf 119311307415701)) (lf 139104664330421)) (node (node (lf 11611119757) (lf 123155772080156) (lf 11611119757) (lf 11611119757)) (node (lf 9002857884217955877012) (lf 131953610063926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 118756785979406) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 118209782210711) (lf 10604232734) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 16107159664) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 101166210285606) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 810742502000967812) (lf 783720901618548780) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 13153894427) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 1107986671322398776) (lf 15906726061) (lf 15906726061)) (lf 954857689941966892))) (node (node (node (lf 2483200005) (lf 10469310492) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 819754096684089396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 134149546344456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 135805928259766)) (node (node (lf 1006739465) (lf 86869874638878) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925158) (lf 963875881829974080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 9076689875064563744782) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 1261056275651919880) (lf 11677319208) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523358271) (lf 1130533257969762312) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 135253084520516) (lf 16443547845) (lf 16443547845)) (lf 3277173)) (node (node (lf 1035927981061849222) (lf 8265006130714777223212) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127557845942408) (lf 16846340214) (lf 127557845942408) (lf 127557845942408)) (lf 69826438324303) (lf 98964502765620))) (node (node (node (lf 4764803079) (lf 8855247889082935050268) (lf 4764803079) (lf 4764803079)) (node (lf 925761) (lf 8855392017465150701620) (lf 925761) (lf 925761)) (node (lf 5973401685) (lf 828737103596027912) (lf 5973401685) (lf 5973401685)) (lf 9445872513900345131196)) (node (node (lf 7748434236364146507923) (lf 7084360459103108497438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 14362001486) (lf 105565532897460) (lf 105565532897460)) (node (lf 1585320401457348696) (lf 7969885233938512265236) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522881)) (node (node (lf 990878240020267148) (lf 105561572507688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197728441) (lf 891797947900542990) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 134154915053656) (lf 15638257831) (lf 15638257831)) (lf 3383707)) (node (node (lf 57728185999397) (lf 9298122878036193493036) (lf 57728185999397) (lf 57728185999397)) (node (lf 129757137633420) (lf 1130533259983028262) (lf 129757137633420) (lf 129757137633420)) (lf 7584211049) (lf 116553870327843))) (node (node (node (lf 335881) (lf 864776898818342940) (lf 335881) (lf 335881)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 17181016076) (lf 1810643) (lf 1810643)) (lf 1157563658807279808)) (node (node (lf 954848892909928580) (lf 963857187447881758) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564843) (lf 1080980467258097748) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 7969885235038023893014) (lf 1892581) (lf 1892581)) (lf 3375445)) (node (node (lf 1335331) (lf 1080987063388209192) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 1130538756333289492) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040960235) (lf 9076545771971115532324) (lf 16040960235) (lf 16040960235)) (lf 1134996726765027356)) (node (node (lf 7315234853) (lf 7896071250339426730030) (lf 7315234853) (lf 7315234853)) (node (lf 102158438002440724053245970) (lf 1130534362850115672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16443662547) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 711654505716105244) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 675614716265152520) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513849524)) (node (node (lf 3154370575) (lf 138548935098396) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 954868679756595264) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369885) (lf 135249460641806) (lf 8389369885) (lf 8389369885)) (lf 3440927)) (node (node (lf 963870385950048390) (lf 864785690750451752) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 1130481580922486792) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 134151559610406) (lf 7852630117) (lf 7852630117)) (lf 3260771)) (node (node (lf 8412526040113556504708) (lf 8264952087519248678956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638143175) (lf 13288824902) (lf 15638143175) (lf 15638143175)) (node (lf 16980517101) (lf 1107994367903793222) (lf 16980517101) (lf 16980517101)) (lf 11544059948))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 4362461225) (lf 8265006135112823734324) (lf 4362461225) (lf 4362461225)) (node (lf 122610110881943) (lf 8707601867903835865096) (lf 122610110881943) (lf 122610110881943)) (lf 1024123)) (node (node (lf 5435940873) (lf 7084324430306089467934) (lf 5435940873) (lf 5435940873)) (node (lf 9076653868811560468630) (lf 1008911878103760960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 90169885884436) (lf 8523604055) (lf 8523604055)) (lf 3391797)) (node (node (lf 237595) (lf 1080962874132037672) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 140754333794312) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 130855172161606) (lf 7449944167) (lf 7449944167)) (lf 3252619)) (node (node (lf 22542605918217) (lf 864785694911365164) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906463941) (lf 1130494776941264932) (lf 15906463941) (lf 15906463941)) (lf 110620845065368920025317422) (lf 13087719478))) (node (node (node (lf 4765048839) (lf 7084369465202851627036) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (node (lf 14564384981) (lf 972852292208951304) (lf 14564384981) (lf 14564384981)) (lf 14093884496544902529118)) (node (node (lf 5704491029) (lf 9297969747952281223198) (lf 5704491029) (lf 5704491029)) (node (lf 516157) (lf 1135030259721961550) (lf 516157) (lf 516157)) (node (lf 141302345490649) (lf 101165136543766) (lf 141302345490649) (lf 141302345490649)) (lf 3293509)) (node (node (lf 1302559) (lf 131948912164904) (lf 1302559) (lf 1302559)) (node (lf 140750441922748) (lf 1044920335231418382) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 17181769832) (lf 16577781959) (lf 16577781959)) (lf 3506559)) (node (node (lf 7046766601) (lf 9298167914032467279916) (lf 7046766601) (lf 7046766601)) (node (lf 61028331806735) (lf 1130538757541249062) (lf 61028331806735) (lf 61028331806735)) (lf 7584194641) (lf 131948912164931))) (node (node (node (lf 13624254603) (lf 10469621788) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 963870381587415094) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827027) (lf 82472901722126) (lf 1827027) (lf 1827027)) (lf 3449251)) (node (node (lf 1237015) (lf 86869874950174) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 8855446079352376918102) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 8560262110191096102934) (lf 1876131) (lf 1876131)) (lf 3408215)) (node (node (lf 417827) (lf 16107044904) (lf 417827) (lf 417827)) (node (lf 1876165) (lf 747682760361295894) (lf 1876165) (lf 1876165)) (node (lf 16040943787) (lf 1153049058962374692) (lf 16040943787) (lf 16040943787)) (lf 10940039198)) (node (node (lf 95119232770189) (lf 864786794422992942) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 1130538762775740532) (lf 16309215443) (lf 16309215443)) (lf 9224480056519836713138) (lf 14362894422)))) (node (node (node (node (lf 1597579) (lf 86871887822876) (lf 1597579) (lf 1597579)) (node (lf 131404458746023) (lf 138550143057966) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834291348) (lf 91268592222216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69826975260759)) (node (node (lf 96217938911371) (lf 783713199668396062) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091751) (lf 1135012667535769664) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 8781388847497343172622) (lf 15101304989) (lf 15101304989)) (lf 3195173)) (node (node (lf 5972877333) (lf 1008900880973791272) (lf 5972877333) (lf 5972877333)) (node (lf 16980091061) (lf 16845438984) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 12348686392) (lf 6778560549) (lf 6778560549)) (lf 3309929)) (node (node (lf 88859811120682653817520134) (lf 7084369473998944649260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564237449) (lf 14496235547) (lf 14564237449) (lf 14564237449)) (node (lf 139104127590573) (lf 1062977062656868432) (lf 139104127590573) (lf 139104127590573)) (lf 11678277678))) (node (node (node (lf 11074117765) (lf 8264925057125391384604) (lf 11074117765) (lf 11074117765)) (node (lf 4362444841) (lf 864790092957876276) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061571270) (lf 1153011673687425032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056427)) (node (node (lf 663565) (lf 94568603549726) (lf 663565) (lf 663565)) (node (lf 35737953558569) (lf 138551351017536) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523603999) (lf 118757188632596) (lf 8523603999) (lf 8523603999)) (lf 3391803)) (node (node (lf 1269907) (lf 1008906378532012072) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 698139315632504846) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 15570108496) (lf 7449927751) (lf 7449927751)) (lf 3219847)) (node (node (lf 7046766631) (lf 11543363628) (lf 7046766631) (lf 7046766631)) (node (lf 14832672909) (lf 1130504672680280102) (lf 14832672909) (lf 14832672909)) (lf 1080995317913796782) (lf 954868679756505152))) (node (node (node (lf 13355786375) (lf 9297978754052024352796) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 131953475846196) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 1153049057083326472) (lf 778333) (lf 778333)) (lf 141304224686273)) (node (node (lf 99516339626131) (lf 7896026205547059920926) (lf 99516339626131) (lf 99516339626131)) (node (lf 417835) (lf 131949851967566) (lf 417835) (lf 417835)) (node (lf 1153045214564942040) (lf 130851950936086) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227975)) (node (node (lf 86441664369572064459407374) (lf 1008922871206674472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 1130538755930636302) (lf 581699) (lf 581699)) (node (lf 1621357445551800420) (lf 17181818990) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 810737553593761820)) (node (node (lf 15772000427) (lf 11543756844) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 1130522267014070342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419363561) (lf 1597518))) (node (node (node (lf 1155085) (lf 8855392004271011168284) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 100064014483510) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 9076473702282449567758) (lf 1728715) (lf 1728715)) (lf 3522833)) (node (node (lf 5838659591) (lf 954849990877544478) (lf 5838659591) (lf 5838659591)) (node (lf 4362575925) (lf 1080981566769725526) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 101166076067876) (lf 1892515) (lf 1892515)) (lf 3359067)) (node (node (lf 1466531) (lf 1032232) (lf 1466531) (lf 1466531)) (node (lf 14295801989) (lf 1044920335768289302) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930605) (lf 1071947978161913894) (lf 68727060930605) (lf 68727060930605)) (lf 98966985670696)) (node (node (lf 130304812884133) (lf 1080959575597367342) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 6051171642093026263048) (lf 64327403610181) (lf 64327403610181)) (lf 68727329300533) (lf 123156242088032))))))
set_option maxRecDepth 524288 in
private def p24340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb2770c7090de31d143784edd86be3b72716c06b1c590dce1ae83729dbf0c7c17e4edd884a0e12755c1731d5501de03b84889db701947184ed98a2614dc2e785608817102c2444ed780ca3a1a72bc4a108311cfe2598e568e431cfc3904ed58a3a101430147278e6e1c9a769c1f10a321612768c1e104491af63a786bd05c13b3e04780ee9c9f17b4316411982f60462237c17b1c9d107e01b80708837106c237841e9d9b148c2ef87429d97152c2b54ec985ea0892763c2e704493b1614184110c3109c613d827105f916162b685849d8713f427f8024853b0a7417e4ec1841e029a15ac35f052e0ad40cf8eb19d621b821dfc3bf07721222389c73f0e2613b239ec5ad161d1b5e0bd81ae8ce319c436b47338e7a1cca395c6e10b6e1c143954ebf8bb615242e04ebd8bb638f275dc6890d293ae60f182fc833f05cc2a3819e9d6f153c7294eb586be150c21183849d67103c0774eb18e0a1aaa757c479078910de28085c6886710dc21984889d5b1b6c38d4eab84260672223c5a50a02184a222c44508ee111a754c3f108850ad62a1842907090ace15982ed05693a9e006800902210a460048112851b0a44172828c9d4b04e431c84b3067619646df815a9d47126470fc4c109b904660358e1e822b046400a8114839f073c7518d05039a348a751c1d103b233fa0e7cc2b1842073c60e4ea19ac634341338cc89d3f05e401f818e9d3b0b2451d4e9b9d3632fc690811d19b93a6e74d8cb9024a32d274dc12b023e335a74cc0c501d9374630088808c37126422d84dc8c2f186c27986168e5b006c0428dd08d5f1cb43574e978cce138a74ac533032d3a4e039809083630d141a381b09d230d0c1564e09818a044a295c52b1c113a3e06280f29d1b03a41454e3580e6029a319c63b0cd118c631884fb0c65379e09e8de709111aee0708e8c89cb0cfc71a44e389ca11b4271429985321d4c39d86ba9d1b12940a841538276054a745c4c309b93a261f985f69d0f01cc0524e85867e0d42741c54707070d7c1c14e8186be015c1c2472f8e521cba73fc25705f939f602280ee9cf705ec2aa850a819b033421983fa9cf3155402e81ac8d631cdc3584e778b8a1c6a635c0bf18d539d600a801b014939ce0ee82248de71cec37947438a9215aa0c4c1710d42062233ac7430cea1c24267437186ba0dc236dc73d0db539c67388d1503663412738c1cb037e33f2737c475090e0f1a0c2c1710309191631b86448c8718dc3214e6d82f615542858019035d17be31e85ee9cd70d7428983708bdf17bc2444e699cd202fc0588c8c9cd3318405c8c669ccf183c3284e65818a03ba731c4a106ea0f1a730c139066603ec0ad4e5f82720cdc04e815c9cbb182c302850a9cb71c3438786cc82d304f40b44e59885e194e33b869681eb129c32940f181e2003407a435b82f200e4298828103290d661ad82e306b10e3e034838e9caf134432d8e559b7a1c1a341c70b087b1cec341438f86ce10f42ab838e9ca705ec15181ae9ca314540c24e4f8a9e06ba726c079042e028a725c5230ad5392612f82fc9c8f12841e54e4584ae0aba721c04501e5390606281168e630d940bc8047004919c6338873096b72d745ad84889c7f1c1436b469f8e7e1a7a37dc0c705f91a8e021828501e519ce33986a280fb050403e46938df61a4a71dc5530ab6089a33ec69d09a219f438847559c761a4a34cc5a7045519e633c86988dd31d543744e3d8ade16f26d8c49f1b6138ee3a787069c73039c07080249c6f140430a4e3583ba08aa719c4a1082d38c61b3838e9c5f386c2684e2d86ce156c1c74e1982763862715c17b0ab606c2714c3f10839389e18c83569c2f04ec70b46e78e9e1b9a391c7370e4538962f686129c47126c1e34e218c76194a36ac73f0da9387e2ad81ae8deb1d3c37a4e1d8d121c2233cc6790dd1386e6e487088df71d3c3a046f98e1e1bea33bc6770df1383609d8e0c9c3312a470bc31702a51a8636b87050d41385618a8df09b6712a46d94e138d721cec3454e0d89563832708c6d50e7e1c72707c13d02820292706c32502a5382e7008e098ade1692703c5510b791d363a6874f0d6938160ee82269c0713ec28085bc9c0313bc27885bc9bff19ec3a44dfd80fe15ec6f84dfb8aa218ba6edc30d1bb537e618a83509bef0adc117c2f5045d37d604581529be705f40bf82fc9be307741044def876a12226f6c63b0646168c32a46a58c6e1a926f5cdd3069537a636486898e8a1a226f3c0cd02d1379636486b78e8a1ada6f1c36906d612226f0c08d0316082a6efc26f1bad377606885f90831376e24b857f0c91376612b8dd783ba0c6c17e4dd5826e125c0a34dd39b921b226e8c153029e0c7407946a5892e191a2e2c73d0d49170e2e184f90b89370604c8dc081573254054c0a9002602aa367c67d0d9d373e31c84bb0cb51d5639687549b9b0314012416b827a05aa6e5c3f1083137263a287429b8f01640524dc18c7237026e2c6c71b871d3c3494dc1897a04e42d4833b0cb605746dfc7570d371c3c34d4dbd8e9e1d326ddc07f041136e618983509b6f0c6c1024db58e9a1d3c3634db38276023c6d8c32102a51a3e25884b511e519ee33d868e9b5f0f8c6d6c4b109a1054609d81509b5704dc2488303028d135609c84b5065a056a269c3b30789117e26a845f09a5) (q (ReplayFast.packedGroup 6 0x19fc3884fc38ace0e1c1d24fc1811605527dfc15d1f7b1d542674fbb861a02040a44fb9864a19427dbc3ed089e10220afc33b02bd3ea62558fa89f6b12ac7da422d8a62065a114c22d05de08a27dac32502a1033e1fc80ce9c430c647104fa5863219841ab47479f4a1d1a7d9c33b097e196a7d8c52d03253e1e0688f869f5f0c4c7b7415f9b7e057a34cc0930d313eb6296819089bf126426f4fab8a6214b432a4fa9864a38827d3c4c109c13e9637984089f47068c74845898b2a16242854fa1865e19627c9c4bb1f251be618586010c8d10be37c842e9f030c8c7c04f9f893613727cec4bd06763e4a7cdc5ab0cb53e6612b828a9f2f11e41e54f81893a3e027cacdbd0cb53e0632e8f809f2716a432d4f9184063e3e29681949f1b0c4424b857b0c913e2e18a8f6e9f130fc42204f878bf20a2a7c2c56507953e0e03180249f03166471046798cf20f827bfc33b0cb23df66df815c9ef715ec1044f798b6a196a7bbc62515f53dd606a81468dd3196c37483e09ee70d4417782049ee303a40a84f6f867e0d5a7b6c33f04553dae24f8e769ed3189432c4f6788ee105226fc4c108aa137a0d5c54f03551be637c87569ecb14c40c84f63867a0b2c6dc4f618822185a0c7c043031d3d7e07b861d05613d7624f8e169eb7127c0a9402b8a3e00aa7acc5271eaf00e40c94f21818a00f47904dcd80c2373276fc6190c26095c76f46a388221a8a769c4051da535ae0318d6a9eab0c5c1a84f53807e064a7a4c0431e911b1628f86c49ea313140b545f18a4e1d0a130c5f104c13d3e29980471e51394e0338e529e9b010c298828503293d2e28a802a886b15dc0f24431886a10c42444eab8a823aaa7a4c5271e8f09fc0ca4f458a3e0dc27a1c3b30af13d0612b82b09e57019c7954f3f8ab606b20fec27903f93c6e2ec856084cb01640398f1a805700ac0f68184830f00c413281869e7b14c40ca4f3b84ae0d0c1584f39863637c279bc03900ba3caa79ac52703253cce34f871d0ac13cbe019851f1e5e0994798c6d90ce6061a797c40106e53cb60e58f2c83fb07f40c74f2d8a3e061435083729e57153c2938f298dae06b40ca821f03253c9e29981949e4b14cc0c94f2380b601c2790c41101e53c7e18e8f1d89520542778c0330a2a158464fc71d0daa0dc2362c03306e6061c1fe86c4879f14ec64f43c9879211c41e7419f8b8a3c6c0cf801b1de11ab62a3805704260f4c3564f1b8a8e015c2e28ec103393b762cd85e29ad70884387440d9ad63bb2205c40d0815015602a8edc83f707ec2b980749e330cf41a94f17899e1b0c3844f1584ae0a1a789c1e30a153c4618982889e1f38442b14f0d8aee01d603a81e49e170d041ab4f09990602e46804f0788a22bea782ce010e853af62a48ebc9e0712a473b4f018a4215aa77fc21f05a53bf647780fb14ed3bee288855e9df3143c2e9855e9def0a0c20a4ef58aa638c239cc0510e71327e3a785d9193d3bce24d83c49de30a4c08b4eef81c6033a776c02d1cd53b4e28e83729d6311e42704e77862e0542733c34102c935c61a281649acf096406747158e2a35c40df8d669ca312846fbc4171beb11fc1e3456588f213722b1c56509ce158a6edc4c302cd01f61da807c9aeb0d0c6fb4d6b9c221d1264fce770e89327629c83828e9f0144108853b03391d1628985608e773ac40cf46ad8d5a3a0a371c6e3193a0f5c6ba47399dda151c10886ac8e6f380c77347298cc60d6238cc3450e2f130c0b546e387aa0f4c64f46ad8dc61ab40ce471583aa06ec6b5470f8aaa06b2386c5cd1da50ad602b82b482e305c472847058c76399a0a3c137028d057609c815c8e0712a46fa464b8c6e192a0c3c171030d052609b8148828b04dc0a2436d86ba0db21b7c35d06dd057e09c815e82b704e40ad4159827205620d0c173034106660b98198870b0d7c1c2419d82e606720cdc1730335196631c86588caf18e432b46d18c6e376a323c6370c8d192631b86488cb718e432d469d8da21a72348c6d10d211a1636886848cff1b4433f47018e1e1c321f7c70507dd1b8638286e08d731cec35c46c38e8a1b0a359c7450d651b963a786e48d831ca436042558e52095237fc7290e710ec639b83b089db1c6427646ed8e2e13b2375c71509d911ae381846a8dcb1bfc23546c38e0211aa1f7c6ed07dd1b0637583ee87631b941d842e18d860b8235fc6c105c11ace35f82e084ab1acc12a44478c9a14a42234eed8a8e015c1ea83829d471154751419f80ae067a0d8c17b03613a560bc8e949d1318f474440cd86d60332741c0571d0503d631d80f49cbf12f472f4eb7867e37e2726c0631c9936c609d8db0819f04fc06745f78c7a17da0f2c17d03c906b60bd81ac835705ec0d5414d827605320a7c13b029d055609d8154832f05e40cb419582f206520c8c1790321064e0bc8192835305ec0d445798c7e15e2328c63b0ca1193e31d864e84c305fc13043fb86d60fea0c7c179031d059e09e816682db04f40b64165827a059232ac63b0ca91a9618886a49cf3019c75b4e2b80d638aa6f6c4a71bd9083617a82ef055d081e10382e70419376602f8e30843f0d0c6ec41af80ba05ec73c85550432087c0d746c584c603ca356c6c50d593bae1da83ca835f06bc774c29b05f93b9e2a8862c9dcb39dc2b04ee380e2002c053472d8952) (ReplayFast.packedGroup 6 0x3a40aa4fc78492093c4b74c7b894a31ea0efc1df1e853eee367834a9f730c8404782089f370d1417e4e6f863a39ba7c3c47f07893e0e18d80e9011e0552389c4971f751b4636884971bfe3eea2fdc5fb0e253dfe18e81509eeb0c6c0c68f7183ba08127b4c5b90b76142a39fc6390e7d3d1609d8fec9e5b0c147f74f2589623f1a78dc0331e593bde29c8f1a8e5b002c3964ee586723e6a76cc4b91fe53b5625f8f7e9da70c247ba43ef86c60fba360c3630d8109560bb825487630d841d84c01897e30025eec33517b92e0e1888b829d8700cc7a246f989261be275fc0311da53a5602d8e089cdf12947b84e598a4e06520fec03f03f91d3e0df874e8e070d0438b453f87ba173429f82150ada16da1dec13b0e0509de29683bc84c309dc1304e5586ce404a717c0471e49383e2558fb8994b011c74a4c9f9f3a39546d74c7b82a2054c0398e38980f039c0aa4c01867619625ffc311092e1a246e481471f0e1a925f5c49301ae0c440a34bdd896e3da25edc4951f752f2e25984ce978f01641144bc3895e12442674bc19cb2056a5dec4b901fa056a5dcc45108bd2ed632f8e26974f130c5cbc66309c12e462678e550cb12e26113822b00e63e0a5c1c49702912e062118c7a96ff168c07a43bd807e08040cb43b7876e0ef424441b1836205a2130c0c704c12dee29681ff03251b1636a869f0d892dde019851f06e52d4e02d8e40969b2d340eb81bd19492d3660081bf180d2d1e60081b317fd2ce607e810111c919ce497823b12990bc609f81410ce505c6772819c8097012c58e8b390e6204f47438b390e622ed45d38b4d0782050409d809103ce2d5c17886d902e12ce65da8ba700be017402c8b39169a0f047848141027602440f38b57168e1b6628f86d89683147c0198b40969f03ec5b84b4d827605041008090968f2f6c5ee8bc10e722d3236cc0330db12d0676982671e610bc65ee80b9169905c668080b9168d012e0258b3905e205c409e8b3f80c63a1a178c2f905e204f411380a902e303040b8404b80963af45d346d986e21a840c241878a3e061a339c179007e0092025cba30182012c339806502e119ce0608e0f02e302d45a9404b96722e9c5bd804b00520f045c8404b96ae2e9c09d814100960304048867303ce080436c81711a0119ce7358b7680972e9c004803d00961b5473580c116ed012e025813f027a1b7405a8b970a720e142108e0f02262cfc08d8b408097050409e804f009a012c5e18ffd169d05c6339817096f72ce40608beb174e2ddc5ab80291db22de62898c9e96ef0f045ee4b759c5e19225b0ce1b0c912d5e5d38b3516c22dd42028731168a018c5ab4b7583ae07245dc4b6182222c725abcb3503ae02d45ab4b35966a2ce4202c03f08092cd60888b210a9e2d8459d8b3496c3044459081c90a9e2ef459dc5211d7d1dee0228bca8ce319c476a44058a5a08040c94111880a2e2402e81110e6239bc59d4405822206ec5c6411185f20bc423a84830ef6044402c805d00be016c1128b7716822dec0df81b304222dfc5ba8ebd1e920d6c5c083a116c22e0c20e83dd16f210144fc41118ef604fc09e8731006a3b0c7378ef716e2044c08882a5178d3bde7fb8e5316ea072c5bf4e6f84023fea5e3c47d09060e6c1d1843e8ef71dec5dac009006a1cc23bdce6f0ef601c402c805d1fee0e8c77b8bc703663c223bdce6f202a1dec0bd8bb4a02b01745da4e6f8a5a064c100873100ba39bc1d08eb29cdf08047374bc7978e047c5b25013827e05040bd806b00490106243813b08ea0504048804107891f5621487d4a02312fc0ae500f892e0c44324500d9b8a0d2a79fc06b1e7d401e58e81d717453ace5d181bf17112f2e09f813b1d652d160de81d717952ce63988b39016202ec5a28059163900ae019851f00561a841b84f339e9614547994ffb80723fea398d0070e613afe2f0856a96772e140e38b8c8efb15bc75f477b827e05041b2803b00491cc617482f90e62080c59d848708ea2ce43be83c71fee00ec5c281ed0ef51df659d83a11cdd1dee09f81410ef61df401250079cde0d9409f814102f6401a805c54f0ad538de71b85a4845b010c1164b3b96762c72398c487027e11d40a08731078d2cee06080bb167540262ee85511c793d2e0e58f4aa00f0de401250058ade39ea77bc13f027611d424180ef1dee03b2801c18b0405400621487f69d8704fc0a08ec29fff17545d14ffd844202b27facff50e492f4625a8fbe96b7153c0d64b49969208541088bd09693121c23e847509062d241098b5a9ff704fc0a0819302f213d40124ff9865a0d2a5dacff707422c8659081b303922c92590cbb5037a2c827fbcff7039606fc5da4ff7977206cc5e54ff59c7e0dc27f9c0fd02b11c16251831f0e093fc62ad806b1e9d164e2c385930a153fbe2478deb0c913fb6252807b00e6122417581529fd712447ba4fe99c1a00f47da4fe7820e04340124fe58b2e129c1f8845706ea3f0c20a84d31cb93f8e2598639026e12443614fe187e2115c20b422d850a08b27efc36506d20f127eec6070c1a142a7edc345098a043c0b44fd9895e12cc5574fd789f613bc30c4fd5875e0e9c2a68e309fa712447dd4fd1868a042c0b24fcf89223eec70e84ce9f9b0f942588fcb89223eec7e4ce1d09a13f1e04c83e502ba3f163aa845e8cff))) (q (q (ReplayFast.packedGroup 6 0x169275cc63f1d71436e1f8845709420dd420a50d989f2169286bc10b020a009286ad0d100ce0892869c3331ff5408e31e902292df434c48f824712dd434e120824d13a543461158225183b155436b41b99856307c0dc8c1ca19f002c0384e6d9cda383a21ac0790869433685a803500260242072c4a9063a0392865c3c10839432634b90c5887a04c2818ce6f063a04ec25483bd0e5a40c47bf4f5f897e0cec6e18dbd1ebd43061438531051542fe1a282ae9f37095c7cd503f851214b481f50b7894e165c32a50af894e195284ec05900e142166e986a4a1030d040b5506b89420f12831c4c5021e05b2801c67b0ead3f1e83187128c971a4432541c3838641ac6104eff81ee04c2736c2831f692f066f4834a971b12e45e04b1f892a400a2c6ce6d171a163458f863b210215ec0258efe95633f1c55850819cda07745c6858d163e429c1a182d2956325241268ab0a0ef12ac7da82830ca941d62b385e28dd312ec3745053a0a642744a45015892a0c0c801c0d7028d2e362c68b1f0c7639b480a900320ea087c5c68b1d03a642044a450759cda4054801858d20ea414c61080c11a3d41d64a490af14d9400e0ee90032077016402e8224a02b39b41768347068641dc2c6894914da41d4474427585ea09d41024e6d8b1a167a6efd0811565167e80a8949047227c22c6c971163e4314842833f03ba429c2c6859f0af63e2c32f82cb0c762d5c6eb90b304b6377c3a18e6d1ce1377e58f90c5210a0cfc0ee90a70af62d5c31d8ddf1f16197c165822709ca40ec03190b52191429e31d831b1fee081423a82810ca942164b890a7210942ce18d826f217d429e8538bb5163d3ede06b8fb6a14f431458f831b069a2dfa845c31b0316422a81dc1dd0a9e40b418d87431d7a40ea1aac34106a942761618a8ca127197c07a50858472093450a4b1fa0ee2c7c859833f156541d603780fb0586335c8428c20a0d7075c0de8d7aa00f430434b4e538b6a32526eac3111ba9317e19d84bf20ea3eca14acd1b052a349a58fcb1f214d30fe62f81cb187d2c7e86290b303ba424c86290b72166077472981a70a9e400c4b8806f163a2c7a729c31b2166394c8628357059642dc0bd81dd16121b5c816801900ba41ac332909d0bbe401a729d0b3216e431409e82cb03ba25c472981a70a9e400c864c06f163f2c7c6158dd7039609bc60e5003863642d48014e539ca640940b250b786360d5c86282cb216e42cc0ee82251c0a2c2418d86650bba177c79c82051d0e05e400c909d02763acc835c8a7127e20ac4aa833306223fec8358694a12f0cec84b4c4b989606fc62f50c7862241aa801d00300e142de86290b303ba0894050813d1c0a0c6c1ab866503ba177479c8ff7216a42da862ceb72165430e12b82aca18310f409950a980fe42a2325c74b0c9542fe0fc82fca17b05a4030816aa17701c485a8037029942e61098d5ca16f2c7c0608b9c9c6b38d40b250b5806a01c2859ca17047225c2858c09717f93e0e2528f82a15f01bc1618c20a15b0164038800b0145320607e8c80820712e419d8bdd020641d20e6c337213106d60da81cd038233f20dacc1f036a30720e1d0ad0386070461550ad9a2a076460f50ab8b5a2b62771c0591dc5421618d805b210a01c2854c67b170542160c59084a14f41dc55950a580b6045a84bc1dd044a381404985a7212e4042851c1a5044d428611582250aaa427e02e86d6a13b3dd42dc85bb1ed218f481c509b806e0a3284cc5ab2042425e6df8fb2a12b12dc7725093863641a4047827f040542467538f22a11f0d1c6eb4f758b2a3dd2846c08f0405422e04482029fdb12947f65089897e3982843c32905820d2a819c0d12065421601b8286a1070c143235081859225c283fc6691a4d18ce3198bb2a0fb077418f85990caa0a04102507b8cda0c7c5bf46358aa218d283cc59b040d03d62cb80f4a0ef09244b84f7989763de27ddc32d1ff51d667dd8758a0eb36fc0ad4f5f98023d7c0ad507382fe40f2838c59b1e711a667d98699202141be2cd8204a0db37fc5c1506b9b921a2424b8b830c9201fc2bd8f389f2f11b47cb5021897e4082834c08f029919162bd8644a0cf0cdc0ae5065827e09646eb5045892e0c4483181469f83028482240e581ca3f02831cdff0d4941861ba8fe08ce317ac338505f82d601cc80e505d856206b603381aca0b72be42278aeaa0b3184c145505781be039401250558c260a32829c2c115193ff62508ffca0a30dd41e4504f8bf23a3618e8e8ca09b0ed480e504b820204c2767c03d1d9d412603f8b82a08f0bd417382f91e25411604f8024a087078c816504184b617da338c6711d7d40fe144828b0086064a81ec259004940ee0c68204a0730c6c6eb8df304b6142a7c3c4a106ea3e1c20a4bc780ba2f1a81bc30f092e1c4c6ff8648a06b101414750338bf20a3a818c0df004940be1248243123d40b61139025045540ae23a848700820f2a789cdf31e260bf2814c32d0652238279ac03f1e69409e01f8e92a04b018c36b502384b60bf2810c09702b93fde18d8ff6a03f4034730501d82d205ac80dc061014d406603883a8a02f006c08b5015849208ec4954dd9875e37641d2501380ba06a26efc1dd0636012c6ef82029ffb0dd41e24ffb813212f40ae4ff7840a3fce13782fc9fdf180c39786ec9fdb) (ReplayFast.packedGroup 6 0x33040e483a3181547fe07d83331f7947f633086509b97126422a8dcaa25701fc8954ebb9baa3aec0ad51fb9da63aec5de429984a60a62849c319212547e60c18d009e87162c7a1460b8b3a182c32a4679813a19e23a3c6f90c021d1a8fbc309028d47d60318b5aa3e70ce45c847358e6a189a1e7c1bf079d1cb609d872c86ab0c5c1aa4f7986723de27f5c3091fd547c617c804b0af60ba4104419f80c2067a5c4d0e317112dd62478b74a3df0dec1fa8024a3cf0c0c8f34f9589663e5426751c986ce05ec8e451ed861e191a8f5c01b01dd47a68018daa85630b8c15851e7978205228c7c097231d47961968bbca3c7019c70451e18d122e0c03f831b04120bd45ff4dbb97fe2e0c17a8dbaa0cf025c83340138026002404851ada35a13428efc55b0a1546de25a86870d12370c38491a582ba02e42684cb1a36e2ff40608c8c980b469465880c1180932c68d28cb0a3bb0c7c32a4f959f2a1c1a8edc235136d263e11d8243131d47665cd91d781822c72620c1b3039231028cac179232947562558654a1c30cbc39f4fed801a096407190e09ddf0c747f643f587ea3bba744c25b1d113e6e09e8f9aa3a7166488051d1a0ae05428e7c67d202147361818148a32b05f4102489da32a092444e51cb8af6012a5bccb790e8947262ad859283b334fc0ec8c26a38f148c2938288a0ef0c7c83b51c5891e123455351c38c4a2ab28e0c45308a22a8a8dfc491091a209a13ac31b04e935a6581844d15e5310e18f8fdd0ca92e462598b90986b35a462181b3186935a60e481bd1ad146f625483c4a377090c11d87869ddf096477751b98a5a3d5a8dbc0b50172309a744c6091d1146d60758070a3670a34145831b0325220e2478491091a220a8d8cd3d1a26352464783cf1a5946be17682e3051d46ae01b828e857f23b415f88aa97f30b8c14340b3990e347c0598c64815f46ac5fc8c67015e309a5fcc0b3016e2fe28d6c75502b546ae6468c61017a2ff27dec4b51f7a056a7f9c2791fe514be2978612916f466c45b51a9a352319c05d8c26a35302fc0608bf8a34f0bd4173828ea347018403190c2913b090c44e49139226468a81ecdf3207a0bf28d2c0b50172315a45bc8b7046a230a8d1d1a1047208d448b51a193060904493519f88a623ea8ced19d113f08ec124889ea33b230c11c88a2a337090c11d88b0a33312d4196919789a21d540ae51959146090445b42bf857e23928c9c45315494646806815ca31f0cdc5e84fbf896a0cb47df50c1851617b482cd0c120b14636228845315d1244e121823b0492244a8c5c4511559405e00990169f5b38bc7d68e9f0791462607e90c9177945c62fc9170a30f3a7c0c7814c8d4303f480341878d42061a8c2c4a502a5460e0308112a19f016486780a4a303002c00480a4a2ff44648525149807201c2834c32120d144b681d8070a1f70c5419f912c92df25bc5584c07894a0c840448c0692df45244b750218672408243ec0d510f93d962628ea8994b3d947d68e9f194a063c87d517d81ae33228bdcdc3177945e617f826a84d303440c08268a2ef0c14324516f8d2a03448b7504d88f241328a5c4ef229545d62cd8fb8a2e713ec21b517181a209aa8b7c6b704d545b6005801b01e545ae7da8fe901e53c2e1928f0aa2933e2c8a45169862e3c2a89fd13f14b5459e19182fca2cb14bc30c512380fe448a051c01d002e028a35fc01b002a029a232c0d5061204dc88e826908ca1afa88ec30901aa447476951638646168c88b8deca1e70cec8795161868638123acc32f0eb1457e63280bf1a3d45761a384ff0a0a16f4871510fa21e2a328adcc990172351a8accc9922af02d4619515589fe14142de46999b8636f434c515381aa05128a8c6651f15453e15e826896ff0c8c5bf487d81b221f26ffd1291bfe1be28a6c2c517823b4a8a5c4f10b8d452650b823d160d451e2d489fca28b03c406b8cb88533040414c51438682450618a8356a27f0b14559513d81323b62709ce13028943162a6850aa0c70d1483146bf8d721afa21ad0c50d150b8610d843485330cd4312829917b907a60f482e09c6f14a471b513b8a5a44c289cc1a3044944de0ee8df1226b0814899c03f1cb144c601c8194a25f2e0c75d9010a25b07746fe87510d2a1a62895c57b079140962a79024a2530c2424a80db028d449e194834a9bfb0c4424b86891b9237f234cc33b0d31449601b80ec9bfb2e0c6fe8648a247076c1045121866a3e4a88fc689028d3c9e0238f26a23b1a2c35c8268a2371ae434b4353867e0d4a88cc00d002a01c2325c4970622192c5c151178412081488ac03f1e79444e85b866ca22300fc01e8286a21f189457c510d867e2ed2885c32f1f254426743806500b20ea2883c00901dd441673290e0967f08ac59f8226a20712fc19d815aa2030c7c30784a30ca9404619d9010a1ff0d1c1ab50fd86fe03ac71950bb868e42ea87dc4a1079a11fc20e50f99e462ff287bd0cd00e243be01d83c89b730d1c6dc50bba176028402d81648b1b163487750f589f615aa879c34b1b8a4222878c3131d0901f60f0808500f9439e81790e7135d43be4b8824113a943b622b83f121d70dd471950e98a521692873c2411291439603382288eb31d6432d50e382fa05ec1134f7d9f660cec25f8f7ca1c30a1c8608192a1bf016474350dd8a5a)) (q (ReplayFast.packedGroup 6 0x11643b6849f091218b42618d650b7a044c6af8ce307a61f52287c3730a1e127c3b6450f96a20d9c69d850f06e62d2c27e802300320da4283836b09121304261862d022635948008ce296a30dcc5a5850f09b20d9c1b283a50bc21db41b4836523791d1624d8e8a8a1f0d9c1b2921917262ecc5cc8b87173a143c5d583d30fbd143e01985df0bba2e94287874517512d2e09d876c8d6705d40bb86b2967b02648084b3189fa13d41b2856b1bb1136626c84d71bc51bce34586f3080d0dce59e83728fdf0c4c1ab43738e122cc41b9844b092e1fec3f784ce86e72cc41b94b43865e0d2a1b9c3730ff52cc624d8b30967b0d9459e437386ca1fbc1b98709167b1a246e48b832256403a3f7c4b10fbd0dce24b84cf06e6114c3f74b338bf203448224b3186d20d947ef83c70af62cbe03f864ba0da403a1b9c36906ca0dac250841520d60f1c2fc857b00fe192a0c3c0310a3e071c0c38372853f0a7c77445738ade15cc1154b2981b2035441349319262035c4104b1b8a2a158258bcd03039230a258ac3171edd29ee187857f091e19224f3c519243924b64968cd9084e34e2496c42508463382395cd4903aa3482390c49909b9174e1ac8351063219922a9c1cb038e348a287c1cb1749120628a81cb1ded10fe24e91fc8807011c1088e551fe108465ce821106ea486210ac3111bd6403a108c50f0aba085490c8e2f242614cc1b2863f0c7a11ec2408395073e100c73d85590bb23b7421f821112ae25a42a983d32189084623d92190a6608541ca839f0902484c2018559087e143c31f83650c7a39ec2ec8e2f0aba3b74023821115f6154c1e98bdf17d2109c7918b7c8aa72f945fa842317dd084628792190a6608541ca839f2426100c2ac863f06ca18f473d847b090210fc2ec8e2f0aba3b745668adf04223c9c2a981a514f6189405f8b3c8aa7404c4ff82371ec62a6a201d2190a1e157471784030bb23b744bb92191c5e143c2ae84031dba17642998215072a0e7c0df8bbf178a2f245e9835b1e8e0f4c5ea922716cd100e90c8215073e143c1088e2f08062fb45e4859b0bb206fc4bb440388f648642998215072a0e7c24092130aa210fc28782111c5e0bcc17b85530806174c7a382af0bb22efc4bb896b128625fc2cd86251ab1154e23d92190a6608541ca839f0902484c2a8843f0a1e084429a8e2f0c7a18ec3098552880711ec90c8533042a0e541cf8481087e143c1088e2f0c7a18ec20186130e41174e5b48b6d16de174c5b3472197ce2fcc5fb8bd50ba7166c2ec8423037e25a22a9c5d317e6166c2a945d38a2217642a9855f0b361c6c5f18bcf1ab21b6c02b8eb48aa717644b08ae7037e2f5c5e2450f842a48641d08ba4883318944bf4215818208445978405017e2c52108d219242614cc0bc857b01823a0c20c8b2d0ba608541088b28842b2cb417d82f30e42154c59385e31662089c0df892c84234864717857b05f60bac10483650a66484c0608e8308322cb42e9850f042a01cc29a838113ce2c9c39581bf042215441078b33056a406c58d49e79d06030420c8b2d0ba648642bd853306ca18fc31e8e7b0bc62cc41e98ada842b2cb431f82fb0c7a0bcc58b8051164e156c73d8b290bc62cc41158b5d04291066741921924262f6420c85552452488c2e489e716a22f845e2850f00a1279e20c92192452488c2e492130aa21554741853513ce0f545a58b5f16b2487c02b850f0ac21c6c2e286db073e3ad45aa49e7a432484c20c85510aaa011c9148f2305e60bec11282f7056e279c05c8b4b16860a5c5af49e793ce08e449e44198af60bec74182f317e2178c20c922904562d744ff823912ad48a690c8047213910665ec841917c92f661ca921888333a0c2bd85e317e24864299847309020e541cf8be117be43144ab81d517b20d6c7a38be716d21064913c4031585431690c8395008e0f5c84e8b509d07486406092130a6a43142a4854f0bae0e843954b5d87aa0f4c5ae472b96522cc4593856d07a6084c3958e8297e3174c2e58bf09df3484436a871d1df107160e2804d02e148960df8b8aa44718fc17d82f30b7a170c2aa8224a44315542e3521f96b206fc5a54e1180a60f5464e47459cd6384429c85d30e8948760168370977f06fc0ea8bbe97af108c5eb43d987b21b9290dc63b0cc93d1e0218f46a433121423983c7080a0f1210ac21513fd477e2428473078d24b6109892ca18b05e429390c48e4318fc31e836723bd17ee39085fb0b05485e31e90dd8ab218b259ec63f0c76356459e820121b9417e82f91a882bf12fc0af473b8e763a02862c63f0c7a0d9c862521589de18b2909c63f0c7a05e41b285330a15484628b83ff06d92d565e4874f16a947f618c91fc842306fc02b8170830b07bc0c2405180a206fc108817083630a8c0d8414d862e05321c1c519070600041b84df5894237d420e41718a7605c267ec1b903a2071467e520f81ae10d458f520d8b561cfa905c59b0bc92dd6187857f16e9482618a8dfca40f02641f29198a40b035c6ea8e1d24094456261834102d1062628f81889c7f0a0488a47259c7e1c927fac3b307953a062a38e808e1b00b47fa870c9a1f33fc68781b7184148162268bc29e23095c7885185862e4612901c47f08e2105271fce3f06e548062508414831306241b95107802a441a660ccb7197e) (ReplayFast.packedGroup 6 0x2e1268bc34f0f0205e40bd81b4988f20243f5c7eb0f512dbe6238b6e9a0f012c6f983130f021ea427f84f702f205ec738856b02fa1e5c0c18d070bb608c4113879e9a1305ec0bc8d17036634223f5c6010fd542f60528e68a10f003c00b801d02760244398507382fa05fc18a919523960bf2836c5a3064646527c2c341063237ca623c1c90366311a68ac3150b3646523b1c0d50ec534160bd8017004205fc08990bf022d33f62618017003a376c0b48347014d06e624d8f84836f33f40dc8d15036e34123cac243049e1e52835c32f1ba71be46e9836a8ebf035c06c875ea0af0c248a6504783de1e5a81ec13b0c760c946f95039867a3d5256cc4b5097e12f456c50318fb616a4400501b81fa31da80cc76901021e5a806c54d1db526f61f483e5137940161158d0f0449400690487089fff168c3324ff187d20f944784fe78456438c6bd4435886a37527d2c3411f493f96806815a9fbf095c7d1441789320dd4711845b08fe105a7dcc5a31f713f7631b84930d853f162618dcc9f830c0c3a887570d121a6c0a480b120213d0e0f18f429ee703f42288fbc9ee30d1c75a4f69967a1d545944f5b88a2133a78cc317093e3d6c78c81509ea305ac85e8c7a9e8f12bc7214f2988a22f0a78cd1151cba1c0a33ac4b3091a19d437c4f13889a0fb42668ee19dc2102232bc1dd044a37c432b820296db0c0c5b683689dd30cbc772c2ff092e453275ac4c30e2e00440b44e83a192056a6eec6891b9237546ee86468cf319e472f4e7b865e2e420ffc1f903fe0bf2739c1bd1d55157e29c85130abd3976039803d0021396e0b582e302a5395624e84c3064a05447ad8fe90e2e05a403980109c8712342674dcd89361382008c0111b9938e600891ee9c1f00448e84c438022310a6f5c01120e537a6008903c9bc7004482b4dc58022435a6d6c011206135ee0088fc09ae7004481c4d6d80223c4a691c011208d31ee0088c7a971300445c44d0f802240122c4c0110b1133660088f68994f00447f34ca380223f922c9c0110b2531460088fdc9883004471c4c3b80223972285c0110a1500960088024986f19944b74c2b881e390a27ec48f096613f25fbc63f24411d1e249874697eb0aec8934bf3858243ca5f7c52117dd2fc62a7909e97df17842d24be98422072c0eb8b2297a7125c8f34bcd839606cc5e648b1930a02644584b27836607245934b5996b22f4c50685a914252f4e2da85ad15fd2d6656989fb0b562b325a1c54b0c592ca61f28dac92630cb41818491236e0522409c2c517a52016008834303ba095c10f9065028247c48888025234644e23fdc2f505ce0a1a3efc63b0ccd1f2e66b8c21023632e237ac939058a253232ccb291261195e008852d20090bc600882f10e610a4600682908997132c61581bd1a29132e0eb81bf183d10ae7bc8dbf1cbd0f662148d3485b712dc31c83ed091a132c3838dbd0dea196432b842b05b60f623c2cd4117d234ca008c0110f9609243c247d98b4644023b6c66d16fd0dae17f836a89ab370c6de84d516b23e821b5c2c506950da61818b4286cb11cc23d84e080471324336401986762ef42288fc48023004400c80230fb21fea008c813002236cc40280230ff612cc1b4836506d61db425385a309220f3426887df00fe1c242d486890e7e0b5c0a448058032201238ac33d0e292fb61658e44974b12cc7724b61867248325aac33f1c09203607d8372803300445aa80188f330b5c7c9471585963d0227ac4f51ae6074c61b44f5838e0724628436786762ef200fc715038e072c0d98d7a8033424c1b540118f320da41b28011078e12a4253836a802313d440280190896424c1b483650022007c04891bd0af6008c3fd880d174a123c1878b6108bd00661b3801906ca42d41d34be987ba323227ac5c909e91fde0e38d008e1b146438647b78cca0d5a283c3390b6a026c37444fd8cea1922011c4fd0cc2008a27ec49b09c2130401184fd067a3e9227ec4fd0a0e18b46b287b7102618943fb4be79882340207ac65d01e92f96108820297c7177c1ab4b7386262dca5afcb5f1fd51b660f786d897c3383c2088fb497bf3ffc02544f589fa13d41b3801900220d942b5901897b30c340f8814897af084417d82eb04092f566998d3d084a336a5e9d1e51b8a3fe25e7c0fd19c52f26181920e8fb30fa43ec4bc59cb60d2a5dfc453099a387458f4ba9894210725d2c3e50fbd2e661088f2897270c9407a464f864616643274b5586d20d942cd8b54971716647b84b878cbe1c125bec32502a92dce1658f1896d30c4c5b44b6f9ada06f461d45458a8a06825b6cde9028d2da612b82cb05152d9e1829086855b095c165833d05592d7e70e845e96bb0ce47ca4b5981ee187422241b5836a343a3ecc3e50fb12d56254808f0799008e011880c96a3026464a4b4b96960f741e98ca2969735fc1ea8ca686d70dac4064b31925a33723eac3411ea1146e18a8f728a1f0cfc73941858a36061226ccee1080d0626019818886e712d419991ac86d70dcc3b6402389360dcc3208b4b0a1e0dac27e84f500460064008850706ca1f5426c845b08b20bdc17592190c2618b43338baf0eda0544079828905961b5c72087b717160a5c5b947d58a1e13742608b308a0716a46a0436b9a8e138c1b38d3b17662d2c28184fd004600641b4850706d6)))) (q (q (ReplayFast.packedGroup 6 0x14c6858515039602d461883951a7235147088ead1ded0f766ae85370b9e2c6a029c533008e1e6c6aa8bad016a30c43a7805d08062e6469c855500a635741ee8c9d01621b7c6368727080a14fc6ac474f816a30c43cd8d551a321d3c35586e1072a34e47088d448f37331c1d0839d186204a46a847938252331a015c7931a5e157c618802b072a34e23c9cd450abe30c40158d3903660e6c6aa853b0bb23bc2015c02b0e7330c42afc0c11a8900ae0158d4484cb1714132874f192d00ae2a381b30e72325c0158d550a2a3bdc2af871b04ca31b2015c1b30e72325c0158c6d04ca1b4c7618792805706cc0158793874234ba2afc5d90f250e0e1e9855f0e3a1c6c36a86db07051e5e1d180c118611e5619291d4801b003400481168f27072c799478f9fd6387479441ff842207fa3c6c2ff10251e1e09e908e85330af414c477780ba42d23b4c2111e551d9e0268e728ebf00dc791475ba07a39521a9c31506a519ee19e8bec8c17129c305423185de08c2325c2111e6d1856293913083bf163c0ef45bf84222eda284c211164514161088bba89ff0c7470742fb842242ca144d2131e9d09ee1088ff284630bec691401782fa124427f8289002e13fc0be848d0462258c6d98e6f04f6252c4b48921126e0c04409427b9cde3ed419290b705aa1bd42088d2108a225aa00bc4ff02fa005c248848d04f608c40be8e6f09920b5437a8d27194619b2144c24f048e208c144891684f7209c4a3827b049e258227fc17d2126256427bc9771b8225fa1b4c5cf12810a266f685a3011e41a47a6820684f70c9484990b7128e259c121891b20d23d344a8820b085624a2118c491105d07ce1f283e912ad05f6247897c82f70f944ad416f83ba45d2051cbc5099d003e3cb800f062a46540b78599014505be18a817d02f2080c047880902fa05e418a820300fe46542bd864b0ed1003e00787c704761e7a010c63b22cd003e00787c70f2e05ec5aa8d1522a9003e3cb817d02f207cc00782b9069205f40bc816f046236dc144802084630b143d4416f82f205ba007c34902f2003c0b7c323171608c2010c59b04f5003e1b4817d02f213dc13d8497001e15ec80787490cf62e0c03f820306363b4c3d4400f82fa050c1a4816f001e00840bc82071b6e01fc07687a917061a443a586a50bf219bc75044f7828605bc181817d02f2166c1038db700fe1d9c24891e702920cbc34487e30e122ca21b4c17d02f207ce0f9876884f7093c40341f386424232051c0a30f0105860d981cb1b01028e0bc817b0f5a39c200bc0a3002e1f1a00ec2bb04a645e200bc017003a36cc3ca401d8486005c19287970b32465200bc0a304620584051801702f2082c13d800f003a024480c81f307ca319a13dc7c304861e4a105c3231715005e007801d04f6028c105801703e6026c8dd879c83e71eec121878c802f082c28284ff002e05e400e8597014e324c6418c6103e6171c3cd87871ca61e32105c17d02f20c8c2cc820a8147028c68a81ee8147028c31d81ef067e41ca051c4f70a1213dc05183190c76141427f817b1be616fc5a4879e82c3058419280f51002093c1b44509864e20043bb880f21321e7a1b4c161207a0c9407a87c7067e200411e879e846341b4118417f86860ada0b0c16106d2197424e8017003a138426190bc82c305848aa880f002e007405287db0eee40c45a8416186d218ec0be817f027a33f428482fd02c239a2284c4c3003a0b8c8ae901c89ef04f431d8f8486d3003c00e827ba0da024210ac3e9241905be0b7821504f63a8c27b800f004214240bc80ef20a909ee404816f0ed213dc00780210a1218540768dcb188e1d6a10ac2b902de1da427b800f004214243af876902de203c15c832f06d21f14364868910120ae410a8713063609ec13e8dcb0f1d1e962fc87a48ebf18540768dcb0f661d7c3f88815092a2db23f5c4c11f3d0a2618d82888f671fac3adc75f20890a260bf817905122ccc1434215865e0c0c0bf8179092e1ff48198b6c82df1da418184ff02de142431687b3101e0cbc3ad88090fe612dc68287c51dd20da410a87fd0d8e145c6de865b1f4215b4311861f1fdd34160bd82b91a0a0aca3d9c769101e1ecc1b486c71b7a341a3d9c2c10f65341e3f98bdd0f650a5614a8d64996f116427147218e4212647b34be38bc20f225e6c6891fd52f060f68f1a96fb12d473047ff891e420a3fed08506951f161818bc120291e960688dca8f4712cc32d47678f4a1d9c3fe8ee90ffd1e2604081448ec7114c72141e98cf607a23afc75f0ec61e8a3bfc4b109991dbe2558b7c84631e543e282470f1107be0f7833f0f3e1e5c11887808ebb123c8f6434f896a419a0f7c34f09fe13dc2b581ef0f021e5c175817b02fa08c43cf8be3044d0d3e0f7878102f605e49128bcd177507be0be817f03de0c6484382fc83df13dc2848d070efe32dc3cb81ef06260c5c1a786150ede34243ae476f9a2e15ec623876f0afe20042f483a10746106a0f7c7971a0e05f40bf82fd02f207bc5c24d17801e00840764cb78f2e345c1a847ad89fe13dc2b5476f82f21eb465b876e9a2f341c18983170ed21ea4007802101da05e465b477f9a0e345c823475d8042003c07681790eba1dfc65bc0d5196d411e0bc879703de343265bc1ef196d345e683817d02fe345c17e8179208e) (q (ReplayFast.packedGroup 6 0x3f7433b86c70eae106c182832d16ce3f941b5812b01ba185434087330c4e3e84408441b8ec21efc38f837521d6023c20d847f0f1617e47fe830f0c89192e068870d0c951be633886f88e3f105c3df471d860a3fe2386c6370ce204e41b18361092e0c4437286c30d0e1b1c3a086951baa2c7c76986471cc203442fc870d0e3603f408e8ff90f7e372c3e0471ba206056c19687cc8e1b034437c91030f5e2da43dc46f986ba0d7c08f811b0dbf34b469a839518511b6e6d98f9f08f239bc1ba8ffd1c6e1c8236cc13906c60d843f687c90fba198c25e880310223f743a88f9c8d5b127c01546a3897a12fc3f2469f8bf2436a05ec35d06be34d469683951a7a30a405e80b718d23b5c647467188b2112c3fa88110972185437e869d06cd192e7b5876a8c2b0d8c1af80fd0859164e2628f88826b01bc16381348b130c4c73f45718ae2026c04b88f08ae327fc04c88c88adf07dc13d4563851605b22b0d1010c1e40d22afc2571ea60a3a29fc1dd05ca09741028df1007e0092283c51f08c6141a29dc36106c61b0a29cc4a1208a1a940688749215237da233c4530df21d1c3a484670e021d8a29bc2bd058228ea299ca5b15d61804584453189860aa40b4419d8066067228fc33907ca16d439f45158b363852289c66f1a8d142e0de81c91add13fe213842319c908be176822e89cf0fa47e5448199ca33ac2118ce884cf099c33844558a5215c40d7400f801e3972221c00f1ee110360078eb487ff003c7a843dd801e3c621e7c00f1009004600780108787003c71c4383801e13fa1adc00f18850bee0078de28553003c6e2429f801e36b2145c00f1af509de0078c7a84cb003c2c44259801e3362116c00f194d08560078ca2841b003c2c94201801e31420ffc00f188107be0078c3a835f003c2854025801e00920cfc1ff032506765bb851f1e61062e236816882f32d1c0de81c91935003e0bc8781001e08fc3e3417982f207ba0c2c30306961b24344915282f3079c007416182c234320b8c3390429014e24c845b09b5011e2478b28808b0fa45ba402f87e21154221402d868e0082015c4591c3d00a60c58dea80070aa415382fc80031ce46a280011ab2000c68c802b1a1600e40bc80291aaa14ec029802f1a5e17642068045079e31b469c8c9700e609dc100805f1d260f0c27f4001805235540018d190a76014c0178d2f0a2617542b080510e3a325c36a805913ce31b40398e6b00023b040b8400380a600a46aa802f1a5e2eb402e80030a6a14e469c83991a8a35442ec8185005a356436c8d0b173214c46b08f0f242100b60148d551a8a1764029802f1a5e158c38e86d51dda31b42028ec31a15000e0148d55000617646a240038006014c0178d2f00522de46aa400380a600bc69780291aaa144c0168c6d0066342c2028d590baa158438d86db0e3a1b540188cc71e9a3584001835d06da0ffc2fd8d510ada0e646ae8d391a8a35ac0234053833a014c618419d8052075c6aa4053805235540ce80531ab2067c68c80291aaa2eb45d784050a5a00e48dc8c6d032a2dec0fc81d51a4a0bec14f80b12026087464b419f805206fc6aa4053805235540178d2f03ae06fc0e581d50baa30c468c8d0b1a4a014c63680b10e1a145464b405386b635840148d55005e34bc5d68baf03fa06bc6ae8537033e34e41cc80531a89067e6a280291aaa14dc01783831a5d06760e58d0a830b00a46aa802f1a5e00d401b803918da331c68584011781031612e80ce80a73be46a840458052355429d802f1a5e144c77b85d90e3610341328c6c8053011468c83dd005230c4116802918620e6c69c8039008a34640178d2f00a63d241ad8cc71ac23afc36986db1d023c8c4964053889600a4618839b1a4a014c222812b0ebe331a029cd2500a600a46188f590c2a0c6c062812519c20614145825904ae045a0c2cd251a8a00a4618839b1a72011468c81bb0d5a35747668d64818b3494022802918623d6430a831b175e04946708b531d2a08347cd4053805230c402d8ce1023e331c7a481251a4900a606280291a4a014c6858f490f2503166a887971a8900a60178d2f0052014c68581850d4e1b540968d51024e04846638ce1018a1a8c6b0851d06e106160228d190382061436986db025a3544090853319c20e5c69c8e810842067a0c2c0451a320704026802f1a5e00a424084e70a3206740c28d58890300bc1b88d2e830b083c0228d190efa42e2029c053008b06146188045198e049c08d8d251cf233820c2c18519c20114663811f045b0e8c6a84185975a192c6858045198e39e4692802f1a5e0e8c6a881c71e5d01162af8c3100ba107a017c02f1aaa157c1d08c30805f061469c8d45008a342c01786e10e3e1202017c55f18620e7c6a881851a7214e401780550ebe3382022c02f008a3584209822d050a36cc0784045830a34e429c855f18620e7c6a8804519c20154370871f1a8a176477d40458abe30c401780451e4514ce64b80b71a890f760158d0a80a700ac68c40479c22325a017c739005e342c0238053213a325a0c2c3950e7100be0298c970f363554663802f1ab2061438e869f1e960f0463641859aaa061469c84811a8906160158d191aaa072c1ee855b044215bc2e3402f805634646aa81cb005e17540c2869f0e3a2c6c29b85159ad63572029c79b1aaa) (ReplayFast.packedGroup 6 0x2c405f91988de72be437989030e1a1c6c38b471f9b7a300430e8dc3220603dc15981a31ebe09741ae471b862e0cfc3db4717a2a212d438b871b13a2011457f471b891e12d438d89cb193e26ea38dc045110e3f1c81b8fcf0bf215ec22584531f0e2b9a38bc88b15fa139c4e7470d8e1a05bc374470d8e1a2c0458190fb11111c3638684b5111227347e390371f9e17e42bd844b1f0e4632386c88b160a273c7e986871b862cf456846fd9bfa1c22379cb0312061bcc4818a1108562b4237cc08f1c291bde1f48acc8de71bbc3838dc32042283a377c047159d1ba64e6824112d51b961a2853100e61c5a36fcfb5001e383236cc2650a7d1ab622e8d528d47126c5d342a7854e1a1606586848d3b0b54159468580ce045a30ac3e30b5243822f9c3e316e913660ee8343043e425c8118bd7034a0992235c4970d0e1d045ec900e86c707747dc43618cc62c52002c81108d61a8c259800509220d8c1b08fe30e1218e409b8f17089613643ee8daf100614e4849880a88d71f2435184b3000a12441b183611fc618e409b8f1708d61a443648303065e0d2c0958daa8a770a046db452385de2ed2274c5690bd111ae00286a3092204dc1b183610c7212cc23543ff859643c2003c3f72081001600280070ff10d7e22085f30889052e1a084c50d0a1f52073c14b01ce01dc007827700ca164a179c4c5045a05b2003c76b000e0bcc26c435d810a022c01243558a4614843ca42f386aa202c00383ff064a112c1ae835f1f6a0bcc3bc87dd06ea34a41c48277013232221bdc4a5021a08b40ff837a89b3114c3f6441b896a123c19691a486ab2044003835507ff11443fa4355800e114c3f68641000a39bc1aa8779098a3f6c1ff87b50cd21f2416782c11a4d0d56259848f0c6e0d8c1b0813906761b9436187dd0e0e1d4434a835509a10bce26283f101c2039c03b8f45045a00941c4859280ef13141f884a50276059c0b58e5b045a0bcc03b43558c2a196a003c8110d46001c24784b30c720d8c1b08354880f1c246e4869f0c8d001e00387f510221dac203880b0d2e1de484984e8880f202c40886a309661dac36c80d10f92101c26c86ad042a14ea203c40707fa1a7422f87070e2236f436786db0f42442c10a841a8db70cbc1b5440788be034438486f10fda0d741b1848d080d1b667da876a8d5b0f943e844d986ba0d8c24684d91c8502de20880b68d3b0fc4252860f220203a48658eee8d2f13143ea83411c1a3ed4342c00f02d10fe61fc810701be359a097c34705160592003c76b000e03f435184af0d5a1a143f68779020203dc40587b5025e35c2342c36306c218dc24783558d2e3c5a097c3251f6a09dc032812e85bb17e46f6412f86ba0d7c694840f1a6902de2098d2c800f1a8c3b580b706be0d8c257842d0cee1c2c267845f091e001c097835f06c612bc21686770e16117c16e84af06be0d8c21686770e16117c37e86850f923ed4068813105720d5432f853b87d20f943eb42dd8ee2424c1f48772825f0f943f040078d4612bc1af8363085a19dc385845f0dfa1a1400380c1026502f624784ce816f0d7c1b184af085a19dc38586fd0d0a1a7409c80bd02b60b7429d848b0ed6056404c87bd1cee034409780b708bd0ffe18b834107fd1ab635188110d2e123425b863906c60d8478b469786ba0d7c34b8b9e83170d040c58e768d4700143fc46718cc22dfa329c4c1172d18561eb90108a770d8c1af853a888737243448dd50f4a1a920a8c65d0e0900be260802e81130c846d8808302a2022422144eb852613aa249c631000102f625c86150ca64792002c005017a1de21bdc37b1fc102f63a280bd0896116c24987ed06ba0d8c24a80d70de64052249c49310221164002880b0ef21fd43b5875b068a1ed4275c6310c4a0002249c67108b613ac40887ed017a0cbc22c844b0c6e0d741b1835f06c2124c3fa876b096e374c24f87ab1efe034420386ef0dca1a5e5ca8391171d13ae22d844b09d61fb2340c689209119c600287450ef114e61ba85390bf23e1c901857b165e398a29dc53b0dee10b2322c5f90c9215ec7c344eb892e0d741b180d70de62faa05ec6450f92202c33884eb09861a047cf84591022125c0a181370fea12dc05e468189d6130c30d87ec8ce300143bc83dd0ed5192e261849f09c119163e48fa509d71de4002c0051021037626981ae800b001406e865d09d30cec1b087dd0132200c2d483e70dd1001600280dd8ce2138a05ec63706c60d84372868717d61daa002c80b0d46001405e86710cc60d2436d86d8817b1c343b540058e1a00143b581390f9203741b083631fba02f46d982430f2102f60ab86710f9202f4196830501d213a407e81250e3a1b1c6e18ffb0d5a1f4a274c32d1fca0b143d5441b8fce03a43d340dd865a19c434a86c902b61c74092812106ba0d7c36f40058e1a18dc09c836306c200143e6833b01ba1b0c34a8b3d0f7903763b0849f0ce2124c3df841b20c21d048bd87c0800b1c34002867106ba13a424980dd0eca0dd465d44e9865a18dc09c836306c21b9436186c70d2a1c74274815a81bb124c3f6849f065a037434d8bbd20c23fec3e944e986ba0d7c0928121199e33341ca8c0c81bb1b3438e800785921e0a002c70d0ce204e42758007000a0d8c274836101a21be4325871b0d2a1a5c6e1869b1b92))) (q (q (ReplayFast.packedGroup 6 0x351a3d9cfdb0f6500b60ee802c8f7f44a444c47bd88a623e23ddc4b5232d1ece29b82cf1a3d14de3d9853714dd1ee62298a068f6f093c11d8a1a8f6b1ebc6d347b38a6e0b1451547af94762afc3008aa485770aec05145a184ae0ada2c7c5a10b1e06ba1d5ce591e4e0eaa3d6d05921820fdc2244563868e158a3a4c2c1058a28ba233c0d908cd0df61be920088371d043a48dc30e02106a3d5c2ff17e91ea62298af28f4f114c56247a58e3623ca3d0c3e51a8d041e262834702d605a4083828a8f3f1c6c522476d8e362b123b5c8fb0c0223523a2c33d22811c8e37b8b7f081919f625a867d069d1bde20685b70cc22be437485b7081a197c3918889139a1bdc3b58fca8e4710342db86610e462be2399c1dd22c51c8e39981dd0b6e3adc19f840d0cbe198437483190e46168c8534733881a16dc33086e915f2197c330888916061db4248865f0e891c8e2d18df100fe1db444484910e661c24344872314ad1e7600a800901e51a0e34181348f37463457c4797881a424c2db476d8dee1db457b4793a31a34f239fc2590bc916de20685b70e7e1e4c24e8f810b2e19745c984e309c211e47cb83c500260e7c7438cb08f2710342db849d0e7e197426184e082ff095c0d2817e8f230b547af473f8e7e2bea3c5c37508b60e9a39fc24f15591cbe0d18d748d0b1a1411245b78b6e2be22fdd18d0d5916de55685fb0b6d1a061f2845e8bf710343978aad1b661a043c085fb092222222fdc73f0bf51e066f6820b0646165c6f8803f0f063cf22fdc5fb0e651db61f38aca8e5f1cbc3b6840c8ef319b46a3474f9d3232e2397c74f0e5d1dce3b9891d048e25a23b9c24d0482272a058c4b5091e0cec8db8b83017e02c48e745fb8bf61c1a3b8c48f240d161628b85848ec3386c594474f8486091c555472f935a093c4e54723861205222e3c72314ad16162e385848e4f0d7470c47238c022ba2376c6891b751bae1a08f548d03283c581871b159d10362068b008bf7370c481832d12063fec567440d881a01e42dbc243139912ee2db87270aed103603c85fb1b66103437586810e5e169c376849720ae12ec3438741239a403c03f857b1e72295a25dcdc31b7a1c8c32d8fb3097623ba376c6ed1b7e1de2397c681068636cc0ee8761092e415c1248773167e41c44994723920a3fec56946eb9b661d843b98783049224cc774896c881b01e42fd8db3060a10342d387230dd6125c3a78b6711be2a2c7e08fb28e4710342d380790bf61c8c6d98305049e1dc43c18781092e415c5208a590e5e289a3c0c88d10e61cbc42d4779911a373c4394771959a2a1c57f872f858212ec3ac440d80f217ec3918db3060a1cbc375874f081a0d2a3a7c4970e46415c36386c91b861e2c86388d08dd72234375881c8e5f01e42fd81dd068e093c1248e050456018c4b4846f1db91c8e197832915151bfe28b86038c061cbc21a46f38c7a3922376c81d1ff621ca375cbf310b5189e31386ff08691a0619689028113127c04445fb8ee201e22e3c7230aed001600285fa8aef001437544ed800a13b221ac0050dd910361608a8880f3147c3798aad111201e433186a3081a10d418a859b03ba14542f4820500fe02345c18e5912061a1c5b98dc30f1510d648184350d0e370c5678b3d160510d638989cc881b147c03c88890f021a8c33183150b3617942f485491206171c3a785770f220824340869480f3147c4448079081a2bec4818acf1b822c0a206c4c31f3e186c5678afb0896445407b8703013e028409e833f0da20f9c5ce8779208a32f421a85f9081a3904078804305723c423bcc0d501ae292c38b89c2853b0cfc18a81dd053a3ada03cc8890a3e01e40548b590b861de44814079827a130c1a08703222a40740058079202e170c5ac8bab0b123a6466180d514ad1e468088a131cbe2b4a3c5c78b21122cf453b478b9516434c5694783868e04f42cd831b03ba3dd479c902317ae023412c90651fcd1df606b8eba8de7147c3798aad0efa0d846d98781941e08d44e6477d8f022bec6d9877d048e27423c0cdb31202091c45d477d9b822b3a3bccc950e9f025c04c89fa8de7147c1ee8aac8ddf125c769451f95f22c0428f86f30dde1de439f82430ee209244e6848f0e9e1ccc38886cf0efa0cbc4b6473396521cca3bec36b12651de63778773849e2bea3b5c4b1159d1bbe3778aac8e9f07741908347027a3dd4811908b04b208ac7f380a1013e1d3c8324765811e41e23a7c47307051c5e832821f022d147e58086ef0e9e1d9428f87170ed62b4c02387090d1237f47f5831b14b11dae774824912a6011c3848dfd063624ca38bc3111fb22a643b580471fd61c5c384451f8a3e1dc611d8a0e8a3f123c55789ef0a3e2a623b5c48f0d121a44384874b099e112c32291c08ecb21943b0c24910511d3e3a787611f9a090c54c4761935a092448e474f90ca090c41a46ef8dde2be239cc6171a9d09de05082768ddf1ce458086ef0dd336cc37447479c320ef435d8085055204ba377c8890e8e0c546fe87090ddd1d1e5678fcd13991ce639c8b008def0f9437b474595f62d8450747398e722c0a39fc3e5159d1ce62478a0f0a3e2b3a399c4d109662b4a38dc3e50a0d1bce57c8b0112061c6c37947218582407a38dc48f240e2b3a379c6f315591c5e8638a348c8b1914323470d9262) (ReplayFast.packedGroup 6 0x239e8ff8a7e830b0b140c24561863e15820cfc52d033d201625788e68edf1dbc40247f58bae1fd248bc44d1e8d17ce25885f280f3190403c4589867a1622298c3450a6113ae21084ea8e47008c39148f980b242d23d6ceb703ba0cfc8f883150f5923be40491b0800b145c00248e7891a3c4a46fc32d1fc90b6e22682da89ab12cc26a48d197ae3fda1e7c31b079d230e19185990ca922ee24783050145227e24883030145223606a8eba911712c4479487388a62202432c31b00a113b62588ae287df0fbc276485b81ae28ca402c80513e6091c4c14805847a08d44d84777a3b627da3b7c24f0476090c4c5419785f61dba021c0bb184100fe0cb8043007e1dba3a2c60f0839097e0ee825e8e57115c75440519b920142376c72b09950e6e68981bd185101467c686ec8047008c0288f8b073517960eb81bd1b0110de0eb81c91aed0e6e02880230eee450c856802300a21ddc8a188050b3617a42f283a307361d148488437088920160118051228620123bbc777015201448ac480786f20ea23bbc051100d18be56d8a1b0b6a2c3a2c9c62f088915462c98a010132232a21bcdfb0aa210da14dc45315e1097e0d1825f05e20bf2028c02300a2077418a84c90db2385410287771fb63d8c89b8f2722120a6a3bbc02300a2132436c8e15011a077418a8205067e3adc083829b1d0e40ec42d91d904f50a6e287877719610086272850f0536008242dc2d11d6d008619f81dd0042216c2dd866490b70cfc0ee83151d720bf42de85dd17ad1b662cd8ffe84bf097c0d286d89053068c2874827982206f466a47ad84f6080a395d1491ce119f6126823914350fde2298a8086bf114c4b140518046014405484c506823b8c82f40b1824233ca028c023016219f418a8e6919621f541f283e9104e0fdc1a8833d064e0bb42cd865f006a209488c90b52122017c02885df074615a41d0856703be20d41af81ae80a336cc2cd8cb11cd23b742d3872b08ae0e7c7678051106a1eb2395c72b074a0dd43d343f78b3600d4412834d1e4620a42ef83a30ad20e842b381df035e0fdc41a839b088120d62368eae905339c47598edd0ade452c0ca4827847227fa33ece69196200d44128d110376347c1a6867c904b0174038467d973606cc0df8d011a7e149c2b781948163008c3ea867d07ca07cc452865f1b6625744ad80b1104919f601187d50cfa36cc408481d875a0e9c2928742902b309c0de8d1090270d047ed82d106a120462488017102d1f8665480b5189d19f6497867d1155014630b888300a20f943d38f950fc119fe0548cb08187117c33f80c28c5f0fdc317480f891e124444b41098c5206ba062c10901891f8652487e110f514461f283e915b501466a18d3f1a22323428880508d07203c04b8682901f23dc04d88cc901744d410448099a9206fc6894807a286008a402cc99100a351a133cd2b197a34041338d42900b0fa42b841c19a3e309c0e08d1090031fd46cf85cf1b451fd62e685d51b411bee09f86fa8ee32fa45964683813228122dcce6f2325164e04d809711e5133606c84530d061332289c491177d008e28980230b261dc42cd8bb3100216e43fa4803a4020a1471948018a26164c3b887830a0f1ff42838ac08a27008c2c984c916fe1f9c28947f581521f1c64c40238fea1dc426480231eea19a46f6860704b2077c0d785671db91fd62c987f50ffb0f9454e47f58b261fd47ed8507129e0b4c53982c31a3d1fe63b18e1d17d51fd605487c719191f9e1f283e915351f1e3f387c711cd1f9e04c809b11851c361d2803b0759185618d8de08c2301648a445938ee2132430a870d23a6166c31985930cd216e65d88f750bca351c2dc85bb017235cc1118c988b27185438685930ee2132405491d30cd2456a1bec61106f9164e26487710c66166c25083f1027a131424483b5098a1f0c11683f502ce009403284570b251de626486688e1b18543b887d907e20ff43b8826303ce132433790db06ea34c40c4845721d60a1468646158ee21854248870d0ef21f9c3fa859b1e7201fc8e686890e122ca412488a48feb1de430a84910e1a093c48447e78ef21854248870d113d1de63b887f30f061f9c1f284c90ef100a601482028fe708ec124892e8fcf1dc43e887830fe51f5e5e58ae28fa3093c56d46159b661f5c3f387711b6618543c187d08c2b1f9c6d984c90cda2dfc44188930c2a22623e8c8990e36210a3d9c4a706b51dc63e887b30ee21fd42488b290e121a2440091f68ee31dc454e47d18f661dc454e87f509222ca438486890fa11fd66d9877110d51ece51d87719b661dc41f2887709221fe46d9877107ca21dc3d987f507d20f9456d82150fe11fd61f483e50fda2b6c3c087f3847628023d9c77107ca29123b8cdb30f661dc424887f30fea1ff459487090d1236ac400c0d121d91ff624887f98e1a23ca3fac4910e1a23cc59487090d1244a447d47f389221c3446a47718fae207c3b8824f042a224a3ebc7d7103d1fc63f28ae08fdb2b146ff8ae08fcf36cc43b47e5a1b62ccc87647e38652415a3f0cae51bfe2b223eecbcd0e111dc644b877110ed1f6e248870c8faf21dc90387d3891a22023e8d12915491dae3b5890c8f9b123c248886c8f93124424688628f8f025c4f547c386fe02341e44507953a141c4fa47bf94ce1efc57947c18cd2)) (q (ReplayFast.packedGroup 6 0x90c4c2418987ca27aa001c4c9026618cc3b787230636008c0f3825f0cde17ec5d883fd06ea34c40c48d0d233a03f4671811504ae07e400182fd1a360c9c1508f731a4e06ec0be41f983f207dc1e4425f89921c8c228802304bd04ce09989e50fe6147c0998a91141a18946d98723141a0c4c42087090de228844218a35092227a412b82cb17fe287c6f687d90bf23edc5034a0d88a2283a312ca910c4a210438486890d831b04421484188be0fa44208f29141918963128b328d833f4c4c6451f82661fcc4f290930a3e287a312c6c1053d147e24784c921262a4428f8abd13f61c2456e859b10864784165862495bb114425788431f9e263255ec29f0d8218963188001144218944f44a918626052c01189c5908626347e68a008fe704cc3f989f4938318c40008625145526f67e68a448f3f3f3451841338266299c099879e9303424c51d48759d1e1e7471a487187d22c123d1c709122d1a5e4cf8bdb14d511fe23f84a106ea1072340c9bd1f9e21d22c2c8711f9e26e22bbc62510b904ce09987f30f4615dc34088992126132473786970f5211742e185848d032b9c2bb87a3212639bc34b9169053e1bdc360871b0d011e8e4b38ac08aef15dc3d189678e362a72418c48f091a39bc55347a38aee2b02340ca3514ea2a3c24681708aef0c4c2bb8681053e052c360871b081a28d453e46c186820b2c8d18fd08d031a0401186c08d031a0420646c1846a20da340c45110ee3de43ab85b38e021a022d8cba5112515de19c8db3047220c219cc23513bd054e11a8838829712a473b814b02a504ce3f9833902661c6c2bb9093158115de38d82350aee114439189de8aef170c38d84c90aee2334011845d0b0b1cf46a645778e36183c6f688cc826704cc2488b290e121a2438d823513be166c3918577047226022bbc4511706259c21ac07f20a104ce2488b290e1610f43848dc90d121c6c466872308a208f409943398fe61e8c19c909315390ce657184c906721144391851f046a270422987e513710ce619c85c909223e548f985b10b6627143918584876310d42bb86c107623c5a2c2c4b30922133c3848dc90d12050c7e78af90622191c2f58584938b124419c8f950b6616c48f9861f096617247e78ae10b0b12cc24884cf0e1237247ca8639026e0c4427e86470d6616123d1c49115c627143d1845308a22b74307870521b61bda4e2c49115c613244e28a9108a6114428f8abd15bb05c45614abd892205c43f28adc952312cc7e749c589222b8c26487a308a61144391851f138a1f944e047a3867212443d18f9482672af458883111baa191c06885f916d22a44099897a938b05c44e24967862212445e187091b92191c2fc86891baa0344385843d240a2aa44b38b6902662a125a4c44b0a712d1e2268a509667288450784eb13d12cbe2bd84fc9637129c58d4b23896612c443d4b1b8c1e44041f883b71c512b4608283f4910f2e945478bdd110d1cf639e8ae28f4716d42d58ada825712442598f950eb21e8c09591e8900b2ee46f687090bf2183c3448a07202a2014568884293ff0fa41f289fe960b0f945214aff891e1244429487587d20f9443a4afd863e183c88987048fa712443e94afb937e1c4c43b4af993823f4c43c4af795e622645ed89de95d737243224ae9946a2a4a573c71b10ed2b4e44d8fd313c126161f2898480a301443844ad181a241a2566c3e517711dfe1f2877e829f03440a741d197462c740e88b84959732fc65a812318152aae034811294b311e40b4452389462962104c65f06b2148c10441ef83de42da54cc2cb04ae471c2b5900b0a9619ea50cca9921562862550cb1f2006448253bca7716152a662d591469517183c86d41e383c6381a544c59d0f6529fe76482b6807f0c942558fab007d0bb6176825b85ea096c8024a778c62443c00041779fae392a0bac17502ee1af226cc31b09b129ce1888ddc94b30c8c32a9101222d09d613a911694af0b544ae82d28e3b0ae438e4a4b81ee00ba520c48f22ed28d622884b3066a18942178461172128be08a8e9a885f2f74080842e944f197c7854a1383c2009204dc09b18ed284629b82cf19ad236e08080fd11b5020e1a28321027a077404149fb895e3d6a4f7c32b06d5279e12389b2939f0b2c78a45fb899217ea4e1c7491386449c12189a89397090c4ef49c386020bfc4ce4787863607745f2878684ab095421a453f8c76087c1e7847520f9097e33687050d59020e04186f30b2a099412c90a2810707741a28321027637c41028bd70106097c17e8225014214fa099c101026510be312842e9377470c53749b19fd23a3c7da49ad86763dca4d0c9f515823de454e498b97ba23924c1c3371ee525b646585b511e51cd62f580050e691c861968720826701bc1618132855b162410b82ac92d312c42598aa092bb0d0c73f49218b7624822c8c1a70451157e108825e832f18ec09d83250686095c17e81e11d7212ac0d281a306b608040cb82fb0b22157a15fc2d3057e349a4adc2d51a4e254e37a82c71d39228689088a0911b22344d4495188a62942446cc9f1341193e07d83331119082632f83190c9e16641048e3f0409251e3b18e1d17b525068c38e7092672f846a9493188a6271a494c0e301d60092490c5670bcd24764218fcd1319233611a823d13b5231646285a91199) (ReplayFast.packedGroup 6 0x30a45d087171d2602ec634422d8036108426483851cde08b41658e670cca003480b917f0fb210e604880ae870b006c210826300060d1c09e84c908ba46341c282cb1cce34f45d0917f08721c5c14f81fa8873019c034881d04510e1613190f1000508b61318db90005013e006910505ea1a1200dc2630006006c1898f6f0dee013c13180030b26027c050822c86e32054695819d1a01013e00d826300060c4c7b7801b0046013c189814b06e20f941f19093110615cc3eb437184c6000c00d804f0046164c189814b07c6424c21c8fdb1a7a02841b885e10ace0e741d183c90dae409c5f3437181420c4c1a3813d1d0a1bb469f81cb042e09ec680404f900a1c8c00d82630006013c2c9809f014208b4189814b0a220dc4126824113b108b622b90ed091608b21b8c3e308be1c243448371070a20bc7e98beb124910e622f87090d12220c195438592ca25842f9891a86e32bec57c404f8036098c001804f04cf0c4c87f404f827a1314131800300361c8c3ea809f0142099c189814b07c607ec0278d3c84cf18ec4948b1a845b038c012404f84c6000c262834702d21c8c00d83130296098c00187d508962a2c0fd80a1013e08b421c843b004e0de4000826707461c8c22f8d2b184e34cc384804f0a861a241c283f90dba1b541b88ec30a1a1474680900b1a860a040e04267875243343af914903f60f2432682668b271f5400d45838b2611022b9c7090d122b1443b8bdb137d0fe68df832b905e0cac06b8962865720bc0a3830d1245080618f8597216e183430382591e8608a42f1854f0401041e2b990e88037098c00185b70036041c011832b07f2112c229848b158a22047e689c687f31324131800300360fe43348d5308ae19ea28cc5190ada1c942c1467b899219a46a385b1096619bc1f288770ff22b12337c3e515c116c61f28ae287f30c7c85b82630006183430382591e8608042cb9074865716dc264832b0cde0fe2245c3f121f9118658987790f510fe62888d468657098c00184c90036008c57e832b07c721cc4988fcd0f4d0cae264866d00460bce6a381fb83ca12cc34041e587d222544ed8fcd15bd006e1a383f901ca0a2c03e82f280070f8c001815d0266006a028c8e314f622d200dc45106261084264832b066e03f45de89830d36118424784910eae2e3430e81fb067a095c165885f0e2a19ec7cc82870522019c1088113003604fc6f480510c1e2dcc33288971f060792028c2cb04ae1234248848b062601448498e770b622212028c48b110641a402841fb8656260c24781fb212614065748b1283f707ec7378337177a1a6c3ab898309221084443889883f70cdc5de869b0eae260c2468aed212a2bca0f2c2cb04ae0c4c09d8eef01d2039474680851e2a08442c48f0d03f6079427c8e4f0e2a19ec3b485e286573d8c11bc8e5146a243a03ac98b121d01460aa90590a0201d2001c00307c6057409987d3106201444c1823702f901463e988310656114425787c71cde08dc3b788ad00a2207a3e3c7d310620cac22884af0f8e27ec3848689046e1dbc6d9881711fa014440d4817a02a205a3b7c7d30ede20c6476898310621f323e9c31f216e183c45b8db311e21f4c4c148f188a220f4478890e916f0c7c85b860f116e23dc4c1848d0466271a47bc31f216e183c8cd88b791da260c44fc48d15491fce21084c90cda1fca42fc0d1066e12bc210898301fa11847418b8d057218747a091e31c890f8e1f188048f371324225879b0a722c02402c40d0dee1fce38285fa87c70f8c45b47798fca22622d6c42b15c1118e25a8883099e1c2434491ff1506269c5ed885e87c720140ae813307c605742319093004612d483386950d1216b42478779085619e4569477995f219e607490ec8b5b12d48338dc30e0e1a5434484a107e2424c011918f1652112c87680e915f229cc43b446382ba424c3bc889e87c70f8c26480a90cca025c64c43e3951612d444f8463091a1fcc47b85ad07c619e247bc1cd1591227e8c787a71ed21ea22dac89f0b6a16b4485489f913e23da06ec44b01ba467a478c96d16b922de0ae81330f4a243a44fc5ab11e1014644f82b900a122c64588ac68ef3123c2468779116310ac57a4805900a08ec0ae4805900a057454e842b1581201609988051205210602388f2900b2014476483d8922123440d48058046466a3f9cac308562bba3e3c48f091a23f23dcc9b5154e251c436477f8922123443f4779891e1234563476f846622fa3aac5b700461dba301c6210c05014618d805101791cd6248848d107905760ae89e48c4b1144312913c83cf15f439a415d8266079c0ae46258eaa1dfa0f3c1e70ef227120f3c1e72126232c50f848f0c4a424c50f848f096a0c3c3dc89e904ae0b2c3e387070e821d8c8f6904f140d1f1e19e8f5f14411ee62478b7d23fe1a542258aeb0f711de60118f63166518964c68723135a288228fc48f091a28220f3ca1b119628840c4cdc114010576099800302ba36cc0f38d47233a06241bec7db1085079e00181330ef2079c0ae84c90e46114401191d308ba02a405c8c8e83cf13240ae872308a2008c8e9845d0152323c40287c682bb057422584510b6e1ee406ec4a106ea0fc486d8fc306fa182410680dc82bb079c22f8707116e370c25a89f5065a057412188b084bf0f9450041e78312))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc0f08025034e39c41d18371104e03f47f841d184c6000c26480cf01763d8c0e9863106ea3a2433291010626182c307833f1cde07447d891a7200a3a4c6fa41d18c1e440400d82630006460412d856102c602ba08bc1f308be1c1c6e18dbd03a2005c07e811683a7033c2648a8b0cc905667828e0103260584412816a822f12d41b9893d01320562067c0cf0036099c1318003022e0d0c44e827901261324336801b1762460484e8c3303a6349c6a381f3037a072468d8d0d1c9a09ea0e9c1d3043109e6264866d22b509ce13981d303aa30cc1d18d5684e707cc6a34267a32608b61218930822f1324067866d00360afc1698d27022e024c10c81d3038e30cc3088d0c8433005c5e88fbf0676253a08bc4c9019e19b416985fb0842098c0018c99022e039478f872d05f60e2469d8219104a455a10ccd271a3608a40dd873b1c0637ec14a40cf9ec6033c8c684c908ba354c06786f7003604548c684c908ba07ee59c8cdc822f0f8c17940cf84c6000c19f831306ae033c08b82630006132490d813b01ca006c73a81fb067e0c4c16591a3142625720fdc26300060cfc00d81fb1c9a088459f8e1883a3074445241fb803639d4072909d02761324332921b04c6000c19f90f11c323ed436f90770782101413882e103f6209c5f38ff101f60fa454741fb83e634446138d011a8234ac3b386c50d4d074645788a11151045e067826300060cfc00d81171c9a0f8c0fd845f0e121a241fc845f0e121a2438381d10d322bda0e8c241049a22f208bc01b019e0f8c0fd9181022e427440a40cf84c6000c19f8313019e0d5a0cdd19f0f52114c62f80fb1501033e2648665094e486c1318003067e0c4c06790af0af6167412d903f00960b2c17e81e1033603941c18e1903260f041dd81d10452402c03581a7213e0ea20e8c57b0096132490d8743043239c41af88ef086610c480481f31a66000466d82b51a21066e131800303c2132433290af0b3a066c0c98091051e03bc88c80ae8337132433290af0b3a098c001800902c6066c114900b0232201a0cdc3e309921994857859d0036098c001827d03f6045e22f8e1d04f1033e7b184c90cca181c306864d2436098c001833f0626006c1169077050609cc14083e304ce033c14b811703361d0c0fd845f0e121a2413c8e710432069c84f81d105f90a5e00490f7196109f63a182190dd909e6408832a84cf3a9c86a909103c210e2116c4c904c6000c19f85d283373db411481a7046104ae197812a830f447c384417d91f243ba0bdc231205905ae21b8c3e82c700e48d540578bca312a013c0712292426a00dc057003610841318003004e17ec0b18ad106ea12841a3811d0c120fcc744841d01d604bc14582a905563b420b1c4210c623a2408e41279992049c619411d92420834274873e822f284c868410799e610a46ca404f8b761642013c04f0992009c7b180ba804f013c264802701772bf43344027809e39bc02b826300061e0c00d8421020e028401383751faa43348da8e50804f098c001804f00ae0d1c73787830036108401390cd22fe2964731402780ae098c001804f020e39bc3c180271d2646a2013c04f003610841ba80570896098c001865f068e18c474484a10b92009c00680eb02d211dc41a841d0af6178410685f9075214d471684cb017634fc5bc8d2a820f006c131800300ae1e0c1a3816b02ca11e42109017001a39bc0488e62817712bc0be84cf0e123724321817a809f013c13180030992015c334831f0b2e42dc253860d0c0e09642f18f430ace0d6a027c01b0842098c001804f01420a7c8c680570f0612bc32f8883099e15cc1f2822c809f013c131800300fa12a400d8421231a132422e834702ca0e0c02d8c04809f098c00180570f06006c21083470992059405d8669063e42dc306860704b208ac1148231034a013a05dc4c9231a11747b1917f1809015e02b81630036108473785fa80af099c0b1801b0842098c0018347027a041c04f80a10bf60ff402b816919c60f0c1fa847708da34c414580eb1992107405d811d1a4d02ee5d9826304fa295c14082171a1a346c0d9819c80af058c00d842104ce098c00181070bf60ff45d980a1013e0d1c09e871706ea34c402b8117055203ac66480bb1a4e09f413c82a31ac6343468d81b3168102ee0c38d0d204e00e463780bb1865045e169917f001a349c6198011024e332202bc13d176602841a3871707fa027c107811705263e6c154821b042e009c6af8d1b06de150436985c50342066c02b86ed201a34ea08bc2d31fda045a083c29702c6006c210826300060d1c64c85fb02ca0ab41b482e7020d0da6112822b0546380c7008f051a4e40146ab8d5b03aa17544bb410786ea04f45d9821f068e05ac236847702ca25740f082a901d610740838834855b45fc8ab429784ce1fcc00d404f85a6013a133c16304c6099c001422d899211743c94163899219b41318003027a132490d8163045a0ab41a3829709420fd414580eb06fe05a423b87450cc90a5e00d8421231a132422e8263000608b405081630c62337400084291a6a38b477a900d1012344c6a68d49052e0da20b1c263000608b4050829f02c6006c210834709923d8c720917f022e0e1433284a10c76183c23f8de6870b006c2108f63001a098c00180a1068e04f4264845d231a) (q (ReplayFast.packedGroup 6 0x22640f8c2c503e10a6e30b845d0f690a5e334895a83e716d40f988c8852b1664291428586262a6213ac2f504e90a0e25b842e84fb10844dd4279931e1dda139d18d20b507ae19681ea82970c5c0a5402d827a00b2138c15d13c5099e1a1871e84b7123426642559b8221da11fc9df1ed226fa06dc30901b508de5298045149d08666e08ac484033f3457041fb9ed2291a0f9c5b51189061e2738a5e81b7123406d84b5030e133a0f8c4b3065e028a0f5c33b066e27da0ccc0030331079e3848daf1539074e0018a3a83a31bdc713840c828f3f240a341a799ea36742128d96802f005c22f419d8e121a2411d86c0833727247e68ac883331e7c4c8419797ba36d43d5417b846215e2074d12111e5039611d87c881bb0d740aa40d387b610b2067c45f099e0fa43bf40bd8492090c49140bb87ca02643dd403180c2439200dc9231fa620ba00bc3e50b09001e12082491365000e003831b04c6000c0ee801b0992005c2cd8723004618546f88db717ae00c405d8669176225740d382be81773dd40ee833f21e20ffc832827b050209bc3188b89090617dc12c403183ba166c6db831b216e1f6429f8281050a11745174017800e0c6c131800303ba006c26480170cca3e2c0188723004618cc0d38bb112b900c626482630006006c00380170cca3e2c18d81dd0e4618cc5d8895d046d005e0ee907b1bda168c29d90f0800f001c0188e6f04ce005a018c0bd002e001c01884c90036114c22880d30fb62224440882f0176033c1648d2681a7037448140bd802e001c2dc8007002e114422984c910d62a945568afd0fca2afa00bc2630006034c09c84b501ca1f6c19680170c6e123c18280bd117647fc7df8f731f7a1c2415c82c9012603dc6e486b314821ffc074882f1e3e01f417d8fdf152903a628b8e7b1f2a14f42f5856d0c4d005e06980e50fb600c41318003002e22647378f1f01d2123457940e98fb6226418e91ff1f7e024c03e82fb096a0cb47de80f71f7e024c0bd82571f460ae414180a3216e0c044ee401781ca034c0748e6f032e12344e3823f002d065e13180030062034c07280e91e3e0cb48ff8e7b1f7e3ef430e809301ee01f417d817f02f7080454940e98fb620bc11f883681cb03940038ac081cb034c25a80e5091e133c3848dc90e0e370c8ff8139000e00c42e4826300060cec4d68f951722440c808861d0a7a03dc07c809301d239bc78f807d05f605fc4cf87b114d60c3c3ae81e709f903a66e4868904c621ac0bd89b281cb001c56080d3000e00c40748e6f113e47fc07240e9800e03a4248886a81d3034c8ff89ad01d105ee0e98b8303d6403a074c0d3000e00c4131800301d204ec18e8e6f1e3e039424691c514d62a8c31d90b701d6065c1a182570c0e0a0c0cc8d6c81cb3c7c06f80e50676098c0018fbd17a22e4407b80930c3a01f4012817b02ff0d0c0d185a082f7080453840e981a60cec00384c901d22bf405d87cd17a23e5454f83d71a8d03a6069833b096a001c018826300061ee43e48597099e3ef47ca8b910e1203dc2d3861d0d123d0c0ce817f0f65034e003801b1139001e01880e9091e034c00384510dd205ec33c87a882f7006c06e86791ed21e9a003cf6301d2001c0bd848f23fe2a520bdc48f23fe3da453e40079ec6006c48780e9091e00c41318003003612cc26787091b9208dc45f890311ca0c3c8f6833509fa17e47ca8b910af6169c30e8007067e178c2b4856702f5034e7b181f108960744074848f0062424c069819b106e21741878b7d0d2619120cdc4510fca1e6a069c45308a212d409c848f0c6e424c00d8873231a0fdc3f4833301f62df41b9846103363aec75286950a7a2b1406986211b9216bc1e8900f0d4a1b0c28b83ee83e33d8c1318003067e03a40e881f3096a123c26787091b921a248ff886113522e0c0f8900e83e712d424784cf0e0e36f46e1870923fe04e419d869922063ecc60081db01f221740e9c53d1b921a942f58dc90c6e0c4480786a50d661af428b856d04a90746074801b03a211448cf881f0fca240a0e8cf6301d207441fe848f04c6006c44584cf0e123724472890f117e1dd440f83350eba403c7ca8b910b0215f429e860283a3006c40f88fb11161fe2074c03103a2074c7b1909303e62bc4074850121da1ba20f9c48d08a6424c0fd41d39ec60744018909303a6225c0f9821908a21e6a10cd093112e12440fdd1ff152507ce1318003019e43c20e9c29b08c507460189093003624320cec69710ad06663158e4482b3344c404839b03663d6468140eb89de13c454440e389a616f2067d0db050643b2018c0cf07fa098c07587050062112c228840d07e2436c1ba90ed1a62200c1418d0d1a4e071c0ce403181d600c46a9404d9cea460a018c01b019e03ac22b8705081a0dd4698826300063ebc44e81d1034e0a4c5d88bb307fa083c26484c70062332407184110816358c1da851d004a0db402481a30da6346c2e281a1033215040ac8d5e806300c41b786d30b8a0a4c07e8ce304e6349c1528f23054600046198d1b009a15120e8c291179d069e08a8bce81d7033c07584c90cca2a2c22886f6822f25644bf8dc1115503ae06781d30992006c05d8f630c621bdc08a81fb06ea1994880858b0626182c74481af07ea15ec025826300060cfc1a8921b07fa045c0e880eb04e2) (ReplayFast.packedGroup 6 0xa640638e6702d211ec37d8217066e2a3c15b8e9f2176187422e8c29162e03044ab82db12c10cde6d98247049a248a199c0e911c9096e12d89091b660c0612388be84b701d4259833b1e4a096c56180d90ec61c2c21e813512ad096e03a833b1e4a0fa456284b304b62562155c4b31372096c48c4269a1da45c486d40b7816e190426486690f422a7205bcabf04d202ec0b8816f0b92000c1928597216e00fc305860504b2063c019cfb508220ff405b8d031a9600cc6a6426984d2000c29b82cf153a0f9468f4269957e05c43fe8aa500ea12cc2cb8325216e000c13486e906020aac8318093098a043c38486f10e0e1b9c8c985f9091a0364204846907d62a741f083df0b4e0e0422486290c320d542f14301a3261d8c22f83e5152d0aae001916b00ea09743838dc311da01e459e8a9684f31144264866d126509a62fc8189154905c6264866d0fce351a03cc0bb068612cc00187630f221c1a03ac171158201d403c846715e60c2c2478ae3080e011a03ac467091e12a422889fb0e0e1c2c6de843d04d209e403a8e770dd62a5406882b9209509e6228862511cd09a605d8af302a6243c3128ae284cb101c268417182e22b048498b1282e305c4589425fa1b643b418382bd04a62df42fc916e82e32c3c05d8363048e277a0a9c3170e8d04ce0ee83430de609640ee83430de638140d2855f04ca081205dc17102a6280405d8723123902ee05d813302a60aac0b8c15304be02ec099826302e20cdc18b86bb0952385c1ae814b02a62ccc7e880930dd2114403f80c300de24ba0b8c153017604cc0b885070db61b243448feb108605c41348507017604cc36d86cd0e0212cc0a9825f02a60c04268426982e212cc134833902a602ec09987230b6e09e436d86cd0e021d8c10a8a0684d336cc1348153017604cc13c86db0d9a0ccc500427982a646820f8c2ff03e109a619c8153017604cc4fb8a0505fe0b141f28bb90e121c4435b86cf06d60b6413c876504d241a219cc755067211440a980bb026627fc22f87110d9e1b6c4fa433982a6287412789f682e328840a9c1530e360ce40b8909306b60da4228840d0e460f8c3f8887686d30d6c05d81530e3604cc1afc4b310ee1e3c7e78723137d0d6e0b880bb0672054c09984a9029639dc37480d108a2424c38d835b13f6123c570435b8e1610f409a895882e3054c1ad871b02e10d6e05d833902961ba422881530e360d7c1ad875686bf2e9456d43398476259c0a9417190ee12440b88ada83d713ac31880010aee036c5404153817604cc19c864108ce07ac1af8723081a0da43f2815286d3066c44241eb817604cc19c830b091e098c0f5834102960cdc374904d13f61c246e486490af63ff21afc78f11310ce605d813303d60da419c909311361e3c391835e867302ec0f5836902660dbc391833886df1e3c11e889486d336cc1b49093046a27821b4cdb311990d7e4f08fcd15c90cde1a084a9062e386473b83bd10e907ae19b81ea869f0f945724337817604cc56089ef0d9a1c042d88bb886671c0456641eb8e4609e20c4c0d906bd036e1999128817702ec06d88ca82bb2364233878f11fe1f9448240e58f1e233a06dc0db01761e9206dc90f0177036c0728189017607ac247815d081a0cdc7b487e510750cde3f2884682bb123c4d6815d0f1e211a0f5c845144612447b48a028177039405d872303d6103205dc0db01ca062405d8337091e26b219bc34f1b861c1c79480e501b6062405d842b10f102ee1a78dc30e0e1a5434484a101761c8c2068ad307e2123c023918f10f6112c53940bb8176123c4c140bb866e226c24880bb15c90626072818906d20cec50f848f06dd0da60c48a208603123c50f418983121c8c37481eb869e1a546e480e501b607ac247823f0d3e47b20f5c34f1b861c1c2d6819d9626011c57141899b6603944c1848f046a2772072c189033a0394849830113e9067606d818901ca06740e6c2150dd10676849815d0f1a27d2019c0330a3103960c49093069e1a6c3ab823b1341036e06d819d01ca147c7b489f902ba119c50140e581b6067438d80e51162123c3d3918e81cb0d3c6e1870701c906760ce815d1446119c505419d869e370c38380e515ea011c56440e5896a1d8a06dc189039a036c84980e50e6a07aa072c71b0f4e03948c740dba126036c11984b50f52463c267819d13ed036e1198723004635a48c780da846712442468884839b06242cb90930f2a17e40e68369046607ac24689ed0486261a0f5c1eb06df02ec5004233a12612d41a7871b1b861e9c3838e43137e08cc54b43698312424c0f587a906de12341b4436f941608ec55441cd83d61c8c011906901a20d7c0e6876d140d07366b48f251591036e0ae884301b6281a0c4c189119607340c487a4839b243c0c4c1cd14360dbc0e6818886df28840e6c36f0e36073456d436f847a2c3a1b4c68317a1036e22680da86bf123448b83ed089a3b821adc7010a22117a199c6890f450cae24682ff0ec6028c38482d90d6e45e218ec66f17710c061be88ca85f7000c521884f1f9a2662100c20113b90bce10683ca831f08548c541559d3e063c0aa42e180b6044a15fc2d106b109b62fc830703060b1c13642b185ca0ac215ac2ad10b509f613e8ac0855b035406c886285571e3c42142a5903e0d9c44c429f90d6))) (q (q (ReplayFast.packedGroup 6 0x2ec19081dd06c6023c49d8f7b1481008e03a80190006008c22884530dd2052c51940238006006403a80bb068e12a401183171b6639dc4388e19077a01fc74781650126030c0378915048e24da011c003003201e425984c914720fa404a866b147a2dd44c88023053502560018019147202ec1b18247132101e65318db3048e267203ac0030032235403c80bb00ea00640018095016e0284247841b210626b42fc90db0dd1028603c80750032000c05084510dd2085453240a1812a0cb405d807502de00640018f25014102de0b782431339025600c80030066025403a8019000628ec8498a6480f302ec03a816f0032000c03c80b7048622ca05bc079065a006400180b712a23c9205bc079017601d40b7801900060286121899280f3006400188d50032000c0198079012b123c7b48a4480f301d40198019000601e48498a53091a07ea03cc0330032000c51e8a331f6a45ac2468453018e47fc03c8a2480eb00cc00c800311aa00640018a5f008f3704522403f8032000c3b1845f07d2293a019c0190006299a00cc0bb00320b1401f804700fa01d4259832f0db61b1c36486cd1b7a37243808fa10c3a00cc24788bb210627ec22585f90dd23d941f8810d03fe395a019c01900ea1b6c25986c71b7a3e8430e80bb008e01f401f8033012a03e437440958db61b34380831c80eb02ec03a816f13960062023c0b70032011c36d86cd0e02210400c84c9069200cc05b88f507ca1f02023c0b7121d00fe01980bb00ea05bc2e4801905fe0b14107803f09660cbc36d87590d8e1b243668dbd1b921c047d087630a7a02542478f2d2106011c2b685170bfa1f3c25d409580ea02ec00c816f006600fc25986db0d9a1c043b18af0807f00fc2338094807f090c4f0403380ea03140e680750176006405084b3058a0bfc3ac85a7018a000c0b7803f064a42dc2cb86410b92114401940c5803201d405d816f045a006405084b30db61b34380876308be0f9456240a180ea055410a8075064a42dc2fc80b700321ea40c480a10b62117a050c07502aa0c9485b85f9017605bc00c82ff058a12a438487110d6e1b3c1a580dd05b2418c8bc80a101a203120c4c2c511fe1a3c06c832a82ab0c9403a90b70bf2000c05d816f007e165c32085c90dd211440aa860b0c0a0964019415583122bca07cc4c506f61caa03ec09f00f903a6127897a81bb000c4e140b7816e01d405d84b500320bfc162832d2322024c03e8ff90d8e1e341a486e901d21d642d380dd0006132414b40dd864a42dc7da8f43082207fc06e838d09a903a603a80190f1a1ba405b82c505fe3fe43668701042a067206ec32503dd02de00c832d096a0b1417f8ff90d9a1c043b180bb00ea05bc8c88721012a037400c82c505fe3fe43638349000602ec264895b016e383433440dd813229d205bc2d504cd025612189c880eb00641a4800300a31324336895a803302ec00c80b700a21ba40a5809502de03e445f405181d2037404a807500a2123c05b80bb08a20a644fd870b087a2394097c317095239dc37583bd0d76034415c8eff025d03a606e809500ea014423380b7150228d4374814b11f5037604a805108ce02dc05d801902de03a406e815301f3090445540dd862e12a400180bb099223ec0a590bb231a11740aa8b1712c5025605d801900a2123c03a816f047e3da4120895880a3006405b80bb212605bc4be824113b9006605b80750966006424784670616014422886e90e46052c04a80dd1fe2099206ec7bd008a22e204ac05108a21c8c3748019061601d425980dd012a03e454782bd04a6097a07cc48f07d20114406888c812b01d400c848f1ed2014422887230129037605b805108a21c8c374844b00320c2c247831700ea02ec07c80dd0e82191207cc48f1ed202562338ac3091e3da425983e9008a0aaa028c0190616119c24780b700ea12cc05d84cf09fa1c1c384857b1b7a372437c86470bfe17f410c825b0dd2052c04a805106660b6a04ac4b3099e1c1c6de8dc30c7204e419d8f252022440c7d98c0102ea025407c853d0ada0ec212dc219017602dc00c830b00ea13f42bd86f909660a6454780451349086600c830b00ea02ec05b84fd0af61be423384b3091e133c38383170176086419d8f25135a1ba406e8ac4843302ec074804515da054c48440e984b6271a00cc01908a21c8c074821884bf0c045be421993b209044bb40e9843202dc00c84510dd2052c391807504da097c47288bf057a094c07483070e9a09a212fcdc114fa097c4df4301a23609a2136c219003202dc22886e902961c8c03a80bb06020c5c6e080dd137e256435a90ed21b603441364019816e01d400c8337151e28d4374814b05b7242419a82da866f02ec10c80b702a6006403a890906760b6e7928ada803300641f4845f0e0e36f405b807505b6052c19983e908be1c1c6e18dc116fa29f216dc0750dd20a6454980750dd20a6405d8363048e269200cc219003202ec03a80b7062e0fa422f870701ba008c123825b82a622fa06ecdbd1b8612a480891031f66300404980f70b4e187403e872f03fe031606280dc8033086405d8075016e0fa40a986e91b660064180421984b6114c57680b708a21ba40a5845300ea08648cf425b816e0c5c05d833f00ea12a400184c904b6052c6d98e771c320ef437480f31d1e) (ReplayFast.packedGroup 6 0x5c03a8045007e01d403cc017033101d601f80510032005c05d872300ea1f6c46a878114c901d62488a3d135a1e040724051800a006400b8855147e12441818a4909620f947e68b290a2626743848a550b361a2421a81488047005c51d4019802e00640118075096601f4028807913322d247e7407980a201f401180170da2266a028c07d004600cc028407580a2008c00b800510aa298c368899d00671c8c22880948047005c0118a61049a24ea011c023096600fc00b8033030e266a00cc0170176008c25980790c82123c03e80a108a6293c03a823707d200644ca40a180fa01e401184b3002e028404a8fcf0ff22652050c07d00f2008c25980170ff201d203ec017000a213c126882080f3008c2598017007e01e42298a4f09ce26545a3872280eb01d45194079807e124401184b3002e02ec26787070e1236f4344807d0e66124401184b3099e1c2434487071b7a005c0028fcf05f6265403c899280fb294c5308a4700f31e6458f4075849e293a01fc017000a2142011c01714cd006680084d0802f006400b802308a21c8c206807d0fca0802011c44b000a21cc2288723106e0c1c407889710ee1d843224019804602ec19f801700322ed403a849101420c243d484510e4600fa03ac00510e622642288723111220dc183885d04a60af403c86b504d1006601180bb221a006403a8491014312cc7f586890e121444268407d800a0f8a03ac07500460c6431d80170896001443984a30c1622241f8807d027a043c26284891d520ecc315810880fb001400c889304aa207a00cc01700321ea4019830908a200fe2768491000a00fc87680d103ca051a01fc9d109ce3c1a011c0a10046124403e803e8143008c00b919309223fac0c7868903ce2ae203ec32f20ad008e01f801700ea01f4002886b065e1b6c44486c7042a36f4011407d800a21ca03ac451002d00fe00b801909220c242288feb01aa1a2c35c8ac1058a415c16c826b0bf21ea486d8b02804721dc7c988928037117465f4017804612cc0508023002e01d400d84b300fa123c26787090616372432385f921b6103200dc0750036008c03e848f0966133c3838dbd000a00fa03ec005112d008e00b8075003201f4011403f97ba217200dc075002e00fc00d409581761c8c18a86fd178500fe01f807d8f1e1f94206403f8922008c259809480470d3c5af401b807e123c00b8023003212cc2678709000a0c2c27e857b0e0e370c03e883706be0f943448ca523f2006a03ec00501761c8c5eb8025054900fe0028075112d008e01f84b30142008c01fc07500321e3c391840d007e3f6c3ed815d122101e619a84b31b7a196c44985a910ed01d603a84b3014201e405d910d006602da03cc0750966028403a802380460cbc002836b0d9a16cc43b4075800a006403c807500f901e600c8079092201d401f82430fc626a203cc019000a01e4019807d96be424c0f2407980ea00fc3c785b71fb61f6c03c40758f1e1c8a00cc0051131005e00280171106006425984cf0e121a247f580051102005c00280190cea225a012c13d0686077418a8e1505fa0234043825d051620a40124019802e00643c78723014212c4572846703350066002888508ce226a00bc005003212cc03a807d0e46005c00c84b300ea01f40508723000a028c24687c910b2424c19a877f019e1c1c6de8f930b09028e00c807500fa12cc05087230146424c00c84b300ea01f40508723016f001441b82471125028e0028833060e0a7a03ec421000a07aa03ac0190966001403a8723014201f41a4832f03e216dc2468fdb107a3c942c240a1892202563ee84ce80fb00642598005012a1f24849807d019d025600c84b3099e01f6385843d000a220400280d9026a20ba00bc1f1091a1b6c3668701002d01d63c7800501e2108400284c908ba220406c8cbe80671ccc05d4023800a21aa00cc0050466008c17f803300321c8c3a480751fd61a2436480dc80eb001443083291646028a00cc2ff000a08cc257801906520aea019c0230692001411980330e4616dc7ed80751fd61a2438484cf096a01e612188c080eb090c41c4023800a00cc391803f2126008c344870903ca117a01fc00510de26dc4b48fce8067001411984af099e1c243448023800a1efa00cc00510c2036c5424005800a02ec011816f0032000c022400580ea0064001803f000a00cc03a8019000602ec210807d02a62702002c0190006254403a8019000600fc03c80330176008c0b785c900ea0d1c00c84a90006083c264842100fa0c5c73b83bd0c2e117474780f31a9e2e8466e81650df603fc10d82171a9a344c0ac81730a823aac35386a90d62094449d830f09fa15f40028a5080fb00640e94079804600640018980804700640018023049e297a022c2431335008e03a80190006008c228803f8dd2052c51d402380ea008c374814b02e1008e01180750032000c05d803f10e2117c385843d025d00fe01f8a35004612cc00c80031472289403c8991008a09e451e4079804600fc001801914720fa422f87071b7a02ec03a807d06c6023c8348c07147a03841548a310ac63e4c23c82d7165e391a01fc019000601e2011c0190006008c01f845108a61c8c5278245132900fe01984b3004600fc3838dbd048609243848dc90032000c04a89992216264a04ac0190006)) (q (ReplayFast.packedGroup 6 0x81410381db00fe051434386bd0c7200a203bc253057a0c2423291230295007603c822b003a094c067821903a60c1c09b808101aa07a40144017802e036a00ec231048608da00bc4ab118617e400e807701ce005c7da40e780f209c203bc2630956230c7da8e0d021201dc00b86bf22d61044073401d848a09541348fb500f20344128801d1bca0daa03bc1091fd2131403b89b102cd08ae12d8243045508b6011909302e1063e0b8818f2126008a0ccc0fb0175063e0c780bb033203ec0ab817100f209b450882cf1d4e01d41168b9301fd08b60a180d50e9d063e0ab8335045a096c134807904be0dac3638dc31f76063a116c03300f201d417f8ad90e41066611f8079045a0bfc39084bd03310cd60b8865f004507a619a814b0c7207a40a2434b961e3ddc547431d863a25f219cc0d91335040607e810111b9071619f81c4866f374444b433398021d5c34d8366865713cc90a41e3844a078c11443258aa633fa163c075058e0282190c5bf037a142218ec9630c0224e20afc15f1f390c3e2a98f08856b0d0c53f42ad856a0ab442540d981aa0364440428794be0354143430b861633bc6c2812118a90c2e1858ce502463132185c125025a3052138c271047608c2119c0d704650c0e1648ab88603339c62781231b110bf62ba83ca85f73534616812319bd0be616a82f8825304a44a642f992a61f2a17bc5a10d390a3e147825705a50bc627f8d8685d3108c2128cf882ab03c40aa42c185920b0c537412985920b044a1411f825a337208dcacb023e046c0948cdc823f30a408f8c1085b728042d48a2085af25fc4b584eb12850afe2388eb0851711c42b2428794be036443f42778cc22dca133c5ab0e7908064dd827d155d07163f782be837f130c30d4195867647ea0adc4bf0676401c0ad418b8982198c6e64183812a060c03a417580fa004407f414b81aa384c16b413f9972308488c9124821f13bc86c40e39c7a038a082c0fd0202238a076cb63163a046c5b8408d85d20cfc1a8804b0af60be409f82e901260cfc0ba91f1040a023447c8e3f05e22e24030806300ca03b41ff818d1c7e01fc025857b020a062c08785e90cc6132c0a5410f809615ec23a82e90caa04ec09e8bdf0996043a0c5c47d09061d0c1ce8259088218c48204105809615ec2438475078903b68f8808d009615ec17c82e9040a04fc09d8483041e44dc793819501da04145d4850d0cb2012c5b28b6b163217540e24175809615ec815414b827a07bc5a781ea820b2c84082800905e1042e39882f100830be4174804b0af608140204105964239645a28b2b037e2c9206fc2f704220a1a008c14b0021032e01b80350299004617d834107ba0c5c0828e67031605a42368e17007a0044513810b04ee0a2c06f80ca821704141a0816908da385c04783dd012a08d401f401187ba36cc008810b02ea08d4100410b87ba36cc0088247047a099a008cdb3020a399c1a0816908da385c039818b007a0f7418b8277051642ec00880df042e3a7c22e827305b50416082810b0e4d0bee1ee810885b730d405040cb88ba09cc14d873880230d0418b813b05b642040b480cb00220bf42398e7685b70d0418b846d08f61bec73b42d9862a41ba16bc25301aa453a070c66901c10aee3fa88010ba217646d442ab82864512154c4b901fa1df2001c00310f90a960018a18853f000c61b429b800614ca14cc00320a509e6001859e84db000c6ef4269800640a2133c0031311099600188c684c3000c448425f800628a212dc00314d9095600188e084a3000c4694245800623a211fc003156908de00189968467000c5264231800628da116c00314b908ae00189a28437000c4eb4219800626ba100c00313a507fe001893483f7000c49541f18006247a0f7c003114d07ae001893e83cf000c4a441e5800625ca0e9c00310cd0736001884c8393000c4ba419d8006257a0cdc003105506660018ad6831f000c53c4189800625520c3c003107d05d60018a1482e7000c4f8417180062c1a0b2c00315a90576186878882b30cec25f84430ea21a54600815b0c3a292a0aac2d50dea196465c415380d2016c1d44149839607245964127824e349a0a3c32f17a504ce2bd8595009604ca09ac4590fd504be118822a825718f431f81ae821f20b44548979225e25ea086c5270ad5010e0218c648213000c53b40ff8006223a07cc92d07b20002072c3751ffa193420a40b7816e279c55c40e1800614cc30b8d6281bb000c4b740db8006439a067c003205d031e001913e818b1f8405c80c11805030e2ed880a8177000c54640b7849e028e12189d88143000c4b840958006275203ec003120d01e6001858c80eb000c52d405180062ac2022c0030132025c4fe403f8006285a019c003156500a60018ab68047000c584401980062c2a00bc4ab1186020c130802c800b077418d80290f0d000e0018017007e26f400280171335001601180450066014400280170046006405d910d15fe1c8c4d68a350b36235c0128a2c80a3011401180190176443400b803314d1011600280170046006405d910d15fe1c8c42a89ad146a166c40c8849004b2f5c0124023802e00fc011804500f1008e01f80750622124409b80510c72005c3918023065e48142288f29025639ec27e87070e1215b4311861f02ea372437f86a480eb) (ReplayFast.packedGroup 6 0x1c22d812903ba09241a2813900a614e4059405388b60774261834500a605443e1912d0f1505462f085dd075a1c344128e04813f0d14175863d013d001e0038128827f04a4120824900120d140be80b7135626d40a8806f0eb626444a982d5027e20da0bec12904922afc11a808903ba04a41268249001204f431d8f810646087c0598a57029e297c037813f81aa04fa094c94d0486248c094817d04163e044be417d825208d406d819d03ce07940ee824f052a05c2094c94d0c8204a403c82968253090c11a800904160d1409e897f12460774044882f1dd224e410f831b2046027e04f8bd6816702dc044804f904609344344009809e0a640048129029500260278129001223e41344009809e0a6406d827900124274094804280130a64005800923020014166915e809f099c02780b3216a097a059c2d30165041e0b680b9034e041c213842319d905b612d816d084e10a4656416d970231e2059c26700b2013c2db80f504a9013e11a816d05a6130422c826701ea013c03890b52292107c059803b03ba3f0c84f824b1b0634046c48d79199631c40d9840103da105c48d404f80b2016c027805f0b0502ce0b6845904ce01c401d8fc3213e02cc1148227068e4602059c267216a0b4c07a817d044602ca0bec26702da01c4850817d0bba32da0b6c4c108b2099c05b818503ba081c0b68071216a4524386820317e23c14171822682db02dc0c281dd00b205b41028270840f077408c8389070e42d48a48203040e0b8c71e8e0484cf04d4128c2d304a216dc07a826684e30b4c07a824b195109a607a82511a3d09563188255195602e46c742678c6209546c7425f81ea0b4c2db863104aa03da125c0f505a6092c128425b995e32cc2128c7e84ab086c124827c84a3030407a8c20849702e48af88f9190d0916552824912c505b61a390d502d9082e105897704922ae2105c24f0415063e0c78c16847f01b465842358ce6092411c89f484672a7404c88ec840b081412782490465081611a8099040a23aa11ac945049a2a6a119c957013222a2118c07b00e6388a0cbc29b032d07860f081dd012108b62fa862c845731ac6a141858f6e061210dc4191285086660884291849082e126894c840b093445140a78152029c030911483e312040f88d85085236420f8c42505e107ae34a8dc310ca1b1c38e4123984234840918cd683d3185c66241978c2e30ba0cacf3f0356404c1d44185832a061411e8926832b06144a54167832e0652096c167025904e671d813883b70b9413a410d8a9e0432073c0e700f105460a8807881bf0bac06f4145828a47720e9c3430abd02c60588300839b1bdc2db8e210819065e1748cf70852369207cc0f9166106566788d99084e366a0bac357067e02a20a1c14302e901ae2ad806b098238c20c7c0b917f5061e59c8c12830b0924126823913e5060e02d90a50e32044a096cd930ba2362a092c62f04ce0b6a058c125025a02c20c0c55b0a9e0ea20b9c1f301fa2d620b3c5d90b9e36320afd0c301e9053e18189768297321c05c8d1e824b315c0928c16828b127403c41399c5a3b6c1124137848e09340f841338142090404a41318482086a012d093004a01f40118019014243ec11c803e804b424c00e8025007e008c37786871b7a05947bc8018813f07742ca8133013e4012012c59b004904a603c82ce80eb02ec15e807481ef31cc05f8d8e81eb0b0409440e7863e03d2069c0691de9033e0c180a0815b0f5469b409d8b3617a2017c32f06d61b1c6de82c5069212fc3c68c0111be03dc30e802f0b6d000e00182330399022e18989ce80ef022c03b876a8117011c14d80cf01161804056889706122c7c3438dc3013902b63318157093e3dac7ae8b150152154401e8e8f18ee03f40158b008117033c14d8af1011602b444080d30b8d033e3d7832d008e039c1b586c71b86033a073c0470c021ebc11d8a1f065a039c34a86892252090c44b816f13b9039e7fd8ae081a7127c32940ad95e2011c14d84971da61a1c6e180ad0f5e2bcc351876b0676033e7fd8ac4815b3ba4579408b808e2bc4579808b110202b477487ae815b2bc40458881092e2bcc023829b0d4606543b5408b8536022c3d78663162a36cc5038235138d022e0238af30536126c19782c50f1a065c1b5876b15021b2c2618e8b068a10f4396844b02d214c407b808b029e04c204ecae1167a2c4a023c04714ca0a6c067866301a61dac0738f6b1eba127c58a879d22da00f47d38a4513ca02b474785c7013a3202073c8510536011c067866301ce2942069c0cf008e01de351829a808f297c03b8a6701a6011c3b540d394be00444288a650622294458f86871b7a299c06985c71fb628ac8908a4481a7034c7e2829a81cf03c48be40d394ca299c52f8a51089e0fb41418a2b0536199c19e80d30ed6004488a885101ee0c44368920f13360ae46fc40d394ca297c528844f01fa291409c84b707da3e740af87510ea63f7433b80d2819f1ebc124831c80ef1ebc52f824b0639011652f8b0d0c022bb2014c04500f9007603c8074802f008c116818f02e2005c00e8029049208ec067807703d5033e03c81fe80ef0ca42cc8323019e060403b819a819f0ca42cc820b040e061c03f818480531664191807904b609140e98231026e0c2406a82530f0205cc19880770302)))) (q (q (ReplayFast.packedGroup 6 0x41602a807d02f903ee0828a8701f6240209fc287027e15fc19c41c986820452052c0a5062a0cfc04681dd167e072475e91368393077419f90f11d7a2342052c315015207748c082030f5a3962031c063014906ae16a81aa837f185c0228c0e837305c40cb413f81b204fa0d5c9531841069e1a181e283430b542d082d2825301e42f08128833f01f403c419d813e01e202bc05107920f1c2f0847900ad066e0b2819682f706bc12c817a82f315440bc414180a205046f740038462000a039c0730005029e0538002833319c4001406b80d6000a0c5c18b0005060e0c18002805f00bc00141979de6000a0c4cfa5000505f67d38002826b04d40014173996e000a0b8c2bf00050596145800282c306fc001415984ee000a0abc1590005050e351800282731b94001413786c2000a099c64b000504c62988002805700ac00141298372000a091c417000504867e28002823f3734001410986ca000a07fd115000503ce21f800281c71c0c00140e19f02000a06ec4df0005036e74b8002819f376c00140cb8e52000a05dce8b000502d630d80028167388c00140ab8982000a050c4d70005027e22d8002812f116400140958932000a042c65d0005020e261800280fb198c001407b8cc2000a03cc4e3000501d6270800280cb1374001405789b6000a02ac49f0005014624d800280973e7c00140398af6012c0b0805700723e3c12b819e8093000c2aa849b1a1e0bf40d740438006126c2a480e2807f0cdc02340378b6e18c408a803719d6236c1278104806f0804127834a806716dc08a863103e100a60ee8f911be100963c5800280430174387401d803e44ec0e1401b8bd2132c8dc8e70803330f40d98c48802f06ac71590130759000e0198079002e000c09983151026042200bc051004203fc0198133004a008400e80ff00a2172400b801900fa006c05d4021804200fc0198011004200a405480490196209401b8c850472084c02140498066004401080a900da42c404f4021806600441078079004239d48c080b31d0e012402c806500c6018403a807b052600cc0368023032e309460f8c11185e0ff425285471cee068435386ab0daa1b8402a8c29081e308c28e836c80f700cc036801100fa06646084075806601e40118617094a39dc7b080330046185c2528e7708260e9a010c033162a01e418b8e85027601d401082d080eb01440198b1500f20c5c01b8cb10196209411485a70bbe2504021c1c90106062201bc1430067036c6d9807905aa01ec1368cb9006600f401b8042806701e4019826d00f632e474c8cd720fe01d404285b680eb014410a80e080a3025403e805101ba000c008801d04c601d43324095812a04a406e866500f205c4126873303f502560ab8171041e025c2e182a5015501d607f80750039022616188e4810b03f403e406d80da01bc050406d826a01b40378023081a18c410d800080db40e4165806d1ed63d740088085196202943ce80650f15020603681230242047a011c317004619041ab833d010203742e48016810338340118fa90776004418b8357067e0cf419383591cda12ac3288fb50a5202242cb80808113008c27140818b860ae4068813b08963c8476285ef095a1304374808102e63a0c0f94081967233ea011c0230cc2168c09840238cc2197c094401b897e193a001c02302e204dc011808100460a7c00d80030a46077401f4081847a05c2011c007002203fc0128132803701e4003801101fe15ec00d802321260b1c0678089016a125c18486ef223a1a3416f80950d5e02040fa40238252006e003801101fe009436c80dc8007000c0118050800701e400880f100063f6c139801a8047059409c80230c823f6c079416580463d8c7ed86410cd209cc356402381c20d14011415d86760aa2070c07901c209b400180f105aa32e2070c0e10b2e04c2079c29b08ba09cc07941398022001a03dc13901fd01ce24d80a700f601cc1e6415187ae0f4c645414f851e0b52034d10700d2046a0a6c38f1c5a0aba0a3c631000206dc10d896a827f294c06b88528273035400e41319f5236cc098865f005904c66d98129826e05c203ac07501aa02ec129813102520062098c3090d0e1ad40ae826b05ba0252094c1711b7a44840b240f38c2e000c0788cd281d32c9c19040c7867e077418a84e5167e02348c08df1040609ec7c740bd85c63b1a05ac5c9002e09840f280250261008e5da8022816705348c280f2813f099411c81ee811307fc1208236810702647be4053816a02e462d404f8686077481d402d817a253412089b2800f014c12482411366014c1248033000e0ff411a8009027a0224016804f1f02027c436821f01e2212c15686011f020ff40f4402d80a609341248033046a02cc06380e9157612740168323010503a67c08abe818f166c0598053049a09242d18aba816708d4003813d00122fac348874b0166087c7c68bd68167001c02982491bfe28ea041c1db0ca9014e4a682431246093c0198235027a0024044805304ae087c3c3802d013e01fc4bc882d029e051c0744053806608d4044824f000e0ff432c8053105a297c24a82c516da03a2029c9391f0225f4835897e806701e406d800707fa08d400480c70066079c12781710106066c16a82aa80670924019400782520924019824500123f6c0048235027e) (q (ReplayFast.packedGroup 6 0x146c1ce8003001a06d40c08f01032e0ed427a809f02ee03cc2ae803b0022018c658403b813e112c078813f198100e604b8b42806b045404f840d030e0b0c0448a81152a21740ae8a92801b00d401c8527003e1d0c086839d006a101400680b3076a2d5c001801b16aa029c057400d8a4e007c2b58097000606440c9810f016e0934142818900de003407d40358af6000c00f803b0069007e1ce801e806b149c001839d0ad604343a183c9012e152c01a91331e6a0a145aa834b00e601bc0298c088077149c2e485cd0bae04343a18c59037a35fa01cc52704222d5c1ce801f0792043476591331e6a35640fb824d012e0d2c2c4803580ae000c1d480210037006c0c24021890e2cd40cb401b80120b541698343000603a412b8dd7016d00260378003004200d42e18003001200844a98035003635ac91183cf016d00d618180350ba207040ec810d0fed00d60e381d5037630e462e810d188900860018057189e31340108c5307a6174456d4021803635ac062401b838617c40da400380a2006c88c80031dc600ac0c180ce803700d4001813500723b8c00d879722320b842a8901b2339006e0ed807d004204ec00d40398742007a01bc44f15d900d6001867c803f159c2b4819a803b1b8c0d98b4b19420f5c6be4003803a000c01d8057104a01c484e839f06ee08a402d8259026a08a42db8107034e18d200ec0030076015c021833f104a01c484e839f06ee0014287805b0326078c2228f090396059c3b9400b8a56169408790428007015c02183a5013e025c0018005001623e4046805f079202cc8ef80ff031245fc0b8829d1ec6111c12680d48017000c002805700860e9404b801d0016072c78491491eae38045e3401d867e07742728315207642d432b400ba232038c170824d0482002c3b988bd01fa31f2005c0b91a7d001603e811c8007015c02183a5012e000c1e4803511f242d4412822902a6002477382b48007010c005801d006e23e402c800300be0d1c002801f05ce0c7c1138e0b0bba047200fc05700860e94005803700b2452400f88f90006007402f8005083e027c0a785290c26039c05b403780ae010c1d2800b003a027c05e803705a60d0c12b804f00e2058c29486130c9a00e2027c05700860e9404b800b006e0b4c114801d02a63b9c0bf4037801608a405e805700860e9404b801f237210148a4804f0b36195c07a8347006d007616a801c8017044402e90b50166121400580690086017416a9149061d01a602e841f229201a414687fb0a5240141768bf880d30b4c0d2821f041a02da005c05d216a02cc23c88250016107c8a4811100ae010c1d28097013e018c6b58217043a01a407b82d3034a06c207bc485051a14a422a8edf0c26156407a80e7025a0d2c07b406985aa254c1924043874201a4021814904522fc42a78343025d052647c80b308f207a2034c521106a07a2021c2590085017e0018dc680af05241bb839106ea0e5402f805702c200b470c804b015601a4718405780ae017c0c68149072a156c0e4414980be015c0c6814902da04d4716418d8a9a0e4c78083c880af017c0c68393072e015a0c6c05f031a0ddc0f5855b03bd07ae02881af07660bca0efc18d072a07260a481b6831b017c0a483c9239205b60db80b30732059202fc05f031a05240b6818d0292012c03581b6833701440cd418d87261534028818d033706bc26985870ad506361cb83930a42066a02fc05f216905b604b8e2d036d058602881af0b1e3fd20a4c14902c20e5420184ca829305840a4838b02da45241d7416d8ab60e64265415785420724169414982ae05840a4821100a206bc29683c9106a065c0fe848700ca025c7188edb02da38b40c681f90a1e295a0c6c52d079207f40c6416d80a205840a48157035e14b41e4883500ca025c76d8e31073207f479f816d031b3eb413f8f1d002505b62968157031a0b5409d80e3169a170415d857082af01440ab416180a215341c98527035e055e1d984d3080a02ca0a4c1490732025c71681c28293012c03581c300be45220a3c1af03be064a09dc07d013904ce05485511699048e0a4877103ae1412082c0f316de093402240fb81f618c41a58c1a8203256427b88aa81bb15440b640d5808a08aa068cf27028d032e27990f4812b061410f80b680ff040477e402f812a00bc54e807f10ee3c0c082813306b20c5c03c835701a22b3c47982b908960c9c8c4407f805e2a7406580dd02761a5406880d50d1229145c38ae1170601fc091413b805e2a7406e86950d1237548498ae081bb025406580dd159e04ec479836715c5032e0ab80cb1589055e0178a9d06220c345708209137d032e0178a9d01960ae404a8079089604ec479920f01fa05cc567413b805e050c54e402f95c600bc57080e103d900be04a830502ae21dc09988f302762914835802f158904ee182809502ae21dc09988f317e629f411d8a0102760d240f84157869202540f9819d15890256571807d153a0cbc0428ae103de21dc7728a4503e62b1404a89bf02c223cc0f58156812b01f40428ae115c62a740f7887703e62b1404a832f08d6370c0ab88f3013e02ea0abcbbd02ae2b3a0f9ca9d065e1f14164895883e3136401641ef80fa2a746d981ed848626fa0f4c3a30095079e11f818e82f708340bd41e582e202ca0edc07d0bcd) (ReplayFast.packedGroup 6 0x1f419f80510286003c18a813b0a2a07741a9920b014a021c11282d9018604740be81d3050209bc00986310009003e004807d001e071400d400f801201f45b9801d003e0024007801b026e196200fc00900fa2dcc00e800f003604dc1208338803b002403e8b73001e424c30b801b026e03c403b80090286334405c80c118ea433c607400f801201f40ce4009801e002408f400f801e0b54169825700360d0c23d847d1bae00b2007c009024200244ad801f001201e404f8173001e0a44732812700334464170400f801201e40b9802f001e433c1cc802701ea347c68e83d5190d003e007800902e6007400d80190f960d0c0108f3b1fbe00941d485591c9e00ea007c01f001201e404f810902e6007400d9107083e006401083a90ef639f410f8e75001e02ba004c135006200ac0038085003a006c004803300420eb41d4809f006a068c0d280391e760cac90b8e2500761dec10f802c807703b4144828c807300cc00d8035034600c400e8007005600841d6809f0686002400f82911cca044c06f9065005900d6018801d000e00ac0198021075a027c004825700360d0c042801f1d220abc1488e65065638948d9403380620942004c0310056001c00e8009075a0ebc010811901a10026018801f013e0022018c02b000e4464867813505c200c40138953029500c60039119026a0b842db802b01ea2ce466b402780360d0c79d8fdf218643742f680268057006c169834305aa00b40ee859b11a2042c5cd903b23ad007600e8393072e01e40b285e1032d0076017801d073a00c401585db0bbe06e2018c007003a0e8c00f809700320e7404f85690ace04ac00d91811cea013407782f901da087c7498be303c9007600f8007005e006c03c85df025200ac8c08e75026a07845c48343003900ae3c28151015a3252012c2b902be254a010c01b068638b4010804d01a608bc0a640219c5a006c1a182f71d22155c116401f803605bc01640198b6e006416b401d85a603d4019401b8036050c11a401b803a424c00e801f003601f41ac80a9005e1034010831706ae0cf40ab8b331672026a010c07d196239a41d1809d2199007e0c5801d9226038400d80a90aa2323400e80c117f900761d180970039006e03c801b0bc2012c41a83a10cfd00768ce80a9081a19cc07e8551192231dc0eb829121f1006e03c807d0036166c489401b80f2178c03e9173000619ca004c00902a9006616980f5022a01bc0c3401787a6337c2128d4c802b00bc56d4013a26615bc79a400f807a47ac048400d8d423b62005c0fd11e5002603781aa800b120c2fb400380ae000c002800b001a0e9c1d68525103a402c00482d3030a458405b400d800a014405d8003000a015c1d68567074e14940f583b902f606bc1068379004a00bc0058051005601e431685df010a15e40a3852f05ea0bbc173800d029e004c0d08be7001e0072009c3ad16b639e48fa910701ba1ba2006c1b520ba005a005c00500a202ec0cf81350006001402b83a706f2002c0128079074e01ec40e852f001a0e9c292856b09f2402c76582fb023600040098f49069a2f9c092822705ea0adc2e8834a8027000417d807b05660c2c0588081069604942e583d316aa01fc5f78c18801b0e9c292900b022a0a141d581048017000c00280570759001602b8003001a0ea400a8377001a000c0058143000a076c03e813b015217a47178d0f02f1002e001800d0246025c00a8057100e027c00c801b003e002c00980210dd21cb40318b3903cd008673e91071cea30740d48f6d03c202ba009c33d1ec61dec02880f118560c5c70c80c906ae0ee405084888017000c00c800b1ad632c2005c015013e0084005808b22ca03cc001800d1e0601bc00982bb050e06fa009c003078246a2005c003001a008400a800b00f605aa005c003002a3c0c04f800d0032048c00d8021039e0b441bb80510c2619fc8d791a70026031c7b68b3f00163bac03140139a1e012460e8db70025008600a8f030006027c00680970032048c00d801f06ee38bc79381990c262da4010826f0cfe0cfc0768dd68043025c0cc800300de00d200fc11500ce0a9c1518e09039e38bc7938159062a416200dc09f027a020c07f80cd077e46a200cc003001a132a00ac00d0006132c001800d002a048c00482d505a6025408581a3030900560068003003206dc00c800d0006005476e85e3039e083416981a51225005600c8377012e003404f82591a1e01243878bf7002a0fec2f4804101420efa00cc01906ee025c006809f00060844717801b003e0964024870f011e00540339107013a0fec05080ed077d007e2cd800d0bc5006e2cd800d0bc600340018259026500660418003001a015c403809f00a201d400c80090fbe0b4c1a2813102d203340a04019810604f41bb8003001a015c403809f0032166c71781cf02460b4c1db8345019a05a200cc00d000601442f182590032070c16981391dd604c200ccd6b0aaa06b4067400d803e01bc006800905aa0e7401082d300060064075900b003500663338b370129003604b839d001a000c0288039050a18c478280190302065423790251e0200c407181cd167201bc0c74019803209341a540198a16006201cc09f02ee03cc01d8097081a00e4006800300ae041473c806f0432000201dc39d001a000c0da81811e02))) (q (q (ReplayFast.packedGroup 4 0x20c00c400f801e336c6088083017e02e463190df18ed003e037801a8017002c0028b0e801709344bf4009800a0024007800b015616dc0818a7d1b822a3a004c00f001602ac2db8333001202ac041861d002601ac1598aab04ba0abc1a181848027004c005808301321f441194013802e004c6458017015616dc2118c8e8027004c00bc0090156020c0548e752302013400b801f043a088410b8b89000a00741588f3b005202da00fc017001202ac041804d0566001400ec0ab0126003c00585b720221a6c3ab80ab17ba3b547be8a7d0b520d2a00bc61d0126003c76a800a8027028464c400f800a2b041278b0e8017020c476824f000a2422004c08305720024007800b11f6004c40f88ed092a035c5b640138106243c005c00b0896003c00482b9015616dc00980fd158222645e48af28027002c050844b057202ac2db8d4701fa03040ad400b800a036c005807905aa004c00b86070039005e00b84fb003b000c00dc0830201005e06d81450156376476d8395078202ba009c54d1676392c0a2400b8026020c055800b009a32c2005c0050015004e002808301560064005c009015616dc07c8bd50e6e02ac2db8083002634d466e80170015004e01b844f07ce2b12007cdb300590026002846d08ee027c23c807901ca036a002c01b0012) (ReplayFast.packedGroup 3 0x2405a86170016291452f804707ce350a005c0050c2e03646628cbd007e01141f387ec8013000405a80f08007000c00080b48007062407180ff00c20044005800309f6002436b86ec801720bc005897d12b225fc4a1896306222a82009c24d022d003e1278249001700144bb4009800a032a000c00900160cf4055800103a1002e00580ab0002103400484930696091c0cc89cc801702ac3cb8001800a020c00780fd00020284005890907ce351a005c08311e5000600780fd010623cc055801300021cdc00780fd0016020c48483e70a05004e00780fd0106109c69e88f307ce2422007c0ab0106003c0268cb10156)) (q (ReplayFast.packedGroup 2 0x2c345878005167a10ac34a8a1b0d1243ec38989d8801300140018909002a02640078ab900f60c640ba8c98800300041278005000236cc0514001800a000402a8003000e005455c89090132008c0368317161e10ac50d833f00ca025c1a8844b081a0ae400640078026000e0038001000a00440c480031ec6) (ReplayFast.packedGroup 0 0x7000a003c0008003002a2ae444989090012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24340 : (runProg 6 (evenMask 217) (s24340,get4 s24340 0) p24340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h60 h64 h76 h80 h84 h88 h100 h102 h103 h104 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4710 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1140,Z1140⟩,⟨Z2151,Z6735,Z2151,Z2151⟩,Z2965⟩,⟨⟨(R u8 Z261 8),(R (R Z5175 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1348,(R (R Z5690 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2323 109),(R Z7067 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3412⟩,⟨⟨(R u12 Z522 12),Z5299,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩,⟨⟨Z883,(R (R Z5417 u84 84) u127 127),Z883,Z883⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨Z2752,(R Z7622 u64 64),Z2752,Z2752⟩,(R (R (R Z4302 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5075 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1193,Z1193⟩,⟨Z2189,(R (R Z6782 u16 16) u80 80),Z2189,Z2189⟩,Z3012⟩,⟨⟨Z343,(R Z5196 u84 84),Z343,Z343⟩,⟨Z1392,(R (R Z5731 u103 103) u127 127),Z1392,Z1392⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7098,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3495⟩,⟨⟨(R u12 Z573 12),(R Z5323 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1534 93),Z5974,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨Z962,(R Z5446 u103 103),Z962,Z962⟩,⟨(R u100 Z1860 100),(R (R Z6324 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u102 Z2779 102),(R Z7804 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩,(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5111,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5626 u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2237,(R Z6810 u104 104),Z2237,Z2237⟩,Z3158⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5221 u127 127),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u12 Z1419 12),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2409 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3593⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5359 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z6106,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3873⟩,⟨⟨Z997,(R Z5486 u103 103),Z997,Z997⟩,⟨(R u102 Z1969 102),Z6410,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2836 u103 103),Z4531⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5137 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5648,Z1304,Z1304⟩,⟨(R u45 Z2298 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3306⟩,⟨⟨Z492,Z5253,Z492,Z492⟩,⟨(R u29 Z1483 29),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7305 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3649⟩,⟨⟨Z767,(R Z5399 u84 84),Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6170,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2651 u36 36),(R (R Z7486 u16 16) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z4147⟩,⟨⟨(R u93 Z1082 93),(R Z5508 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2001,Z6580,Z2001,Z2001⟩,Z2877,(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4722 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),Z5570,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2159,Z6746,Z2159,Z2159⟩,Z2982⟩,⟨⟨Z290,(R (R Z5180 u60 60) u124 124),Z290,Z290⟩,⟨Z1355,(R (R Z5695 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u109 Z2328 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩,⟨⟨Z554,(R (R Z5307 u60 60) u124 124),Z554,Z554⟩,⟨(R u29 Z1506 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨Z908,Z5426,Z908,Z908⟩,⟨(R u100 Z1800 100),(R (R Z6298 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2764,(R Z7705 u104 104),Z2764,Z2764⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5082 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),Z5593,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,(R (R Z6786 u16 16) u80 80),Z2209,Z2209⟩,Z3041⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5204 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1403,(R Z5737 u127 127),Z1403,Z1403⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7120 u104 104),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3501⟩,⟨⟨(R u12 Z580 12),(R Z5333 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1554 29),Z5996,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3823⟩,⟨⟨(R Z983 u84 84),(R Z5453 u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6332 u16 16) u80 80),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2795,Z7833,Z2795,Z2795⟩,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z5115,Z88,Z88⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5631 u103 103) u127 127),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2241,Z6816,Z2241,Z2241⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z441 65),Z5231,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1430 12),(R (R Z5822 u103 103) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2435,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3615⟩,⟨⟨(R Z695 u16 16),(R Z5368 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3878⟩,⟨⟨(R u24 Z1001 24),(R Z5493 u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6424,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,Z2840,(R (R Z4543 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5144,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,(R Z5652 u127 127),Z1328,Z1328⟩,⟨(R u45 Z2306 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z504,Z5263,Z504,Z504⟩,⟨(R u93 Z1487 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),Z7346,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3684⟩,⟨⟨(R Z773 u80 80),(R Z5404 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6200,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2666 100),Z7494,(R u100 Z2666 100),(R u100 Z2666 100)⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u24 Z1096 24),(R (R Z5529 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u8 Z2050 8),Z6596,(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R (R Z2892 u88 88) u104 104),(R (R Z4661 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1154 24),Z5575,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2178,(R (R Z6764 u16 16) u80 80),Z2178,Z2178⟩,Z2992⟩,⟨⟨(R Z294 u72 72),Z5185,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1359,(R Z5704 u127 127),Z1359,Z1359⟩,⟨(R u45 Z2333 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3458⟩,⟨⟨(R Z559 u76 76),(R Z5312 u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5871 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3764⟩,⟨⟨(R Z931 u84 84),Z5432,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1846 100),(R (R Z6310 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2771,Z7716,Z2771,Z2771⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5087 u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1202 24),(R Z5600 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2217,(R (R Z6791 u16 16) u80 80),Z2217,Z2217⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5208,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1409,Z5743,Z1409,Z1409⟩,⟨(R u45 Z2384 45),(R Z7145 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3547⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5345 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1564 29),Z6016,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3848⟩,⟨⟨Z988,Z5460,Z988,Z988⟩,⟨(R Z1894 u38 38),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2802,Z4469⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5124 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1223 24),(R (R Z5635 u60 60) u124 124),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u12 Z2249 12),Z6834,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3207⟩,⟨⟨Z459,Z5241,Z459,Z459⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5826 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7269 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3620⟩,⟨⟨(R Z720 u80 80),(R (R Z5390 u84 84) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6136,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3882⟩,⟨⟨Z1005,(R Z5498 u127 127),Z1005,Z1005⟩,⟨Z1980,Z6434,Z1980,Z1980⟩,(R u24 Z2850 24),(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5165 u103 103),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1336,Z5661,Z1336,Z1336⟩,⟨(R u109 Z2315 109),(R Z6984 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3326⟩,⟨⟨(R Z508 u76 76),(R Z5288 u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z7364,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6234 u16 16) u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2713 113),Z7516,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4211⟩,⟨⟨(R u24 Z1111 24),Z5537,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2110 109),Z6660,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2928 113),Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5060,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,(R Z5580 u127 127),Z1187,Z1187⟩,⟨Z2185,Z6774,Z2185,Z2185⟩,(R Z2996 u124 124)⟩,⟨⟨(R u8 Z309 8),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1383,(R Z5726 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2356 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩,⟨⟨(R Z563 u76 76),(R (R Z5319 u84 84) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),Z5962,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2528 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3773⟩,⟨⟨Z957,Z5439,Z957,Z957⟩,⟨(R u100 Z1853 100),(R (R Z6316 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2775,Z7776,Z2775,Z2775⟩,(R (R Z4360 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5101 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5604,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2224,Z6802,Z2224,Z2224⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5215,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1413,(R (R Z5747 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2395 45),(R (R Z7191 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3566⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3855⟩,⟨⟨Z993,(R Z5481 u103 103),Z993,Z993⟩,⟨(R u102 Z1957 102),Z6378,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2817,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5131,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),(R Z5642 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u100 Z2273 100),(R Z6859 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u12 Z475 12),(R Z5246 u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1473 29),(R (R Z5831 u103 103) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,(R (R Z7298 u16 16) u80 80),Z2473,Z2473⟩,Z3641⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6148,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3886⟩,⟨⟨Z1009,(R (R Z5503 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1989,Z6500,Z1989,Z1989⟩,(R u24 Z2859 24),(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5170 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R Z5682 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2319 109),Z7059,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3335⟩,⟨⟨(R u12 Z513 12),Z5294,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1496 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z7386,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5413 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z6254,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2731,(R Z7580 u104 104),Z2731,Z2731⟩,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z1128,(R Z5559 u103 103),Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946,(R (R Z4699 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4711 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1142 u88 88),(R Z5564 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2152,Z6737,Z2152,Z2152⟩,(R Z2970 u60 60)⟩,⟨⟨Z281,Z5176,Z281,Z281⟩,⟨Z1349,Z5691,Z1349,Z1349⟩,⟨(R u109 Z2324 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3434⟩,⟨⟨Z531,(R (R Z5300 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1503 29),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩,⟨⟨Z894,Z5420,Z894,Z894⟩,⟨(R Z1788 u36 36),Z6282,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2755 u38 38),(R Z7689 u104 104),(R Z2755 u38 38),(R Z2755 u38 38)⟩,(R (R (R Z4303 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5077 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,(R Z5586 u127 127),Z1194,Z1194⟩,⟨Z2197,(R (R Z6783 u16 16) u80 80),Z2197,Z2197⟩,Z3016⟩,⟨⟨(R Z347 u72 72),(R Z5197 u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1394,Z5732,Z1394,Z1394⟩,⟨(R u109 Z2361 109),(R Z7099 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩,⟨⟨(R u12 Z574 12),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1535 93),Z5976,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩,⟨⟨Z979,Z5449,Z979,Z979⟩,⟨(R u100 Z1864 100),(R (R Z6326 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u102 Z2780 102),(R Z7808 u104 104),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5112 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5628 u103 103),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2238,Z6811,Z2238,Z2238⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5224,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1421 12),(R Z5819 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2412 109),(R (R Z7198 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3595⟩,⟨⟨Z671,(R (R (R Z5360 u60 60) u84 84) u124 124),Z671,Z671⟩,⟨(R u93 Z1590 93),Z6108,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3874⟩,⟨⟨Z998,Z5488,Z998,Z998⟩,⟨(R u102 Z1970 102),Z6414,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R (R Z2837 u103 103) u127 127),Z4534⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5141,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R Z5649 u127 127),Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3310⟩,⟨⟨Z495,Z5254,Z495,Z495⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3651⟩,⟨⟨Z768,(R (R (R Z5400 u60 60) u84 84) u124 124),Z768,Z768⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2653 u36 36) u60 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩,Z4162⟩,⟨⟨(R u93 Z1083 93),Z5516,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2038,Z6584,Z2038,Z2038⟩,(R (R Z2889 u88 88) u104 104),(R (R Z4646 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4723 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,(R Z5571 u127 127),Z1146,Z1146⟩,⟨Z2166,(R (R Z6749 u16 16) u80 80),Z2166,Z2166⟩,Z2989⟩,⟨⟨(R u102 Z291 102),Z5181,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1356,(R Z5697 u127 127),Z1356,Z1356⟩,⟨Z2329,(R (R Z7073 u16 16) u80 80),Z2329,Z2329⟩,Z3454⟩,⟨⟨Z555,(R Z5309 u127 127),Z555,Z555⟩,⟨(R u29 Z1507 29),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2521 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩,⟨⟨Z926,Z5427,Z926,Z926⟩,⟨(R u100 Z1801 100),(R (R Z6300 u16 16) u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u102 Z2768 102),(R Z7706 u104 104),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z4327⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5083 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),(R (R Z5595 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,(R (R Z6787 u16 16) u80 80),Z2210,Z2210⟩,Z3045⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z5205 u60 60) u84 84) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1406,Z5739,Z1406,Z1406⟩,⟨(R u109 Z2365 109),Z7126,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3505⟩,⟨⟨(R u12 Z581 12),(R Z5335 u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1555 29),Z6006,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3824⟩,⟨⟨(R Z984 u84 84),Z5457,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1868 100),(R (R Z6336 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2796,(R (R Z4459 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5116,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1219 24),Z5632,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2242,(R Z6817 u64 64),Z2242,Z2242⟩,Z3183⟩,⟨⟨(R u65 Z446 65),(R (R Z5232 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,(R Z5823 u103 103),Z1440,Z1440⟩,⟨(R Z2456 u64 64),(R Z7240 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3616⟩,⟨⟨Z714,(R Z5369 u84 84),Z714,Z714⟩,⟨(R (R Z1629 u16 16) u64 64),Z6120,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3879⟩,⟨⟨(R u24 Z1002 24),Z5495,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6426,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,Z2843,(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5145 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,Z5656,Z1330,Z1330⟩,⟨(R u45 Z2312 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3314 u127 127)⟩,⟨⟨Z505,Z5264,Z505,Z505⟩,⟨(R u93 Z1488 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2502 49),Z7351,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3703⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5405 u60 60) u84 84) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6210,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7495,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z1105,(R Z5534 u103 103),Z1105,Z1105⟩,⟨Z2083,(R Z6614 u104 104),Z2083,Z2083⟩,(R u49 Z2895 49),(R (R Z4662 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1155 24),(R Z5576 u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2182,Z6768,Z2182,Z2182⟩,(R Z2993 u124 124)⟩,⟨⟨Z300,(R (R Z5187 u60 60) u124 124),Z300,Z300⟩,⟨Z1360,(R (R Z5705 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3460⟩,⟨⟨(R Z560 u76 76),(R Z5313 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1527 93),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3767⟩,⟨⟨(R Z932 u84 84),(R Z5435 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1847 100),(R (R Z6312 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u102 Z2772 102),Z7719,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5091,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1203 24),Z5601,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2219,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2219,Z2219⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u8 Z357 8),Z5209,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1410,(R (R Z5744 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2385 45),Z7156,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3559⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5346 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1565 29),Z6024,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3850⟩,⟨⟨(R u24 Z990 24),(R (R Z5461 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,Z2805,(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5125,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z5636,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2255 12),Z6835,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3208⟩,⟨⟨(R u12 Z460 12),Z5242,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5827 u103 103) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7275,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3632⟩,⟨⟨(R Z721 u80 80),(R (R Z5391 u84 84) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1654 u88 88),(R Z6138 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3883⟩,⟨⟨(R u24 Z1006 24),Z5499,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1983,Z6436,Z1983,Z1983⟩,Z2852,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5166 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1337,(R Z5662 u127 127),Z1337,Z1337⟩,⟨(R u109 Z2316 109),Z6990,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3328⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5289 u60 60) u103 103) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R Z7370 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5410 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z6236 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2714 113),Z7517,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4239⟩,⟨⟨Z1114,Z5538,Z1114,Z1114⟩,⟨(R u109 Z2115 109),Z6680,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113),(R (R Z4682 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5066,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1190,(R (R Z5581 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2186,Z6777,Z2186,Z2186⟩,(R Z2998 u124 124)⟩,⟨⟨(R u8 Z310 8),(R Z5192 u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1388,(R Z5728 u103 103),Z1388,Z1388⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7082,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3465⟩,⟨⟨(R u12 Z567 12),(R Z5320 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1531 93),Z5968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3793⟩,⟨⟨Z958,(R (R Z5440 u60 60) u124 124),Z958,Z958⟩,⟨(R u100 Z1854 100),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2776 102),Z7785,(R u102 Z2776 102),(R u102 Z2776 102)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5107 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5605 u60 60) u124 124),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2225,Z6803,Z2225,Z2225⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5216,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1414,Z5748,Z1414,Z1414⟩,⟨(R u45 Z2396 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5350 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),(R Z6070 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3861⟩,⟨⟨(R u24 Z994 24),(R Z5482 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u102 Z1960 102),Z6380,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2820,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u100 Z2279 100),(R Z6861 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z3235 u64 64)⟩,⟨⟨Z478,Z5247,Z478,Z478⟩,⟨(R u29 Z1475 29),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2482 u104 104),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),(R (R Z5395 u84 84) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6154,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z3963 u60 60) u124 124)⟩,⟨⟨Z1042,(R Z5505 u127 127),Z1042,Z1042⟩,⟨Z1990,Z6534,Z1990,Z1990⟩,Z2867,(R (R (R Z4638 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5171 u103 103) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R Z5683 u103 103),Z1345,Z1345⟩,⟨(R u109 Z2320 109),Z7061,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337⟩,⟨⟨(R u12 Z518 12),(R (R Z5295 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z7394 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5414 u84 84) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1753 100),Z6258,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2734,Z7582,Z2734,Z2734⟩,(R Z4254 u84 84)⟩,⟨⟨Z1131,(R Z5560 u103 103),Z1131,Z1131⟩,⟨Z2133,Z6732,Z2133,Z2133⟩,Z2952,(R (R Z4700 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4712 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1143 u88 88),(R (R Z5565 u103 103) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,Z6741,Z2156,Z2156⟩,Z2978⟩,⟨⟨(R u102 Z282 102),(R Z5177 u127 127),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1353,(R Z5692 u127 127),Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3439⟩,⟨⟨Z550,(R Z5302 u127 127),Z550,Z550⟩,⟨(R u29 Z1504 29),(R Z5862 u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨Z906,(R Z5423 u103 103),Z906,Z906⟩,⟨(R Z1789 u36 36),(R (R Z6294 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2757 u38 38),Z7698,(R Z2757 u38 38),(R Z2757 u38 38)⟩,(R (R (R Z4304 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5080 u84 84) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1195 u88 88),Z5587,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,(R (R Z6784 u16 16) u80 80),Z2198,Z2198⟩,Z3018⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5200 u84 84) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,(R (R Z5735 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2362 109),Z7101,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3498⟩,⟨⟨(R u12 Z575 12),(R Z5325 u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1536 93),Z5978,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2551 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3816⟩,⟨⟨Z980,(R (R Z5451 u60 60) u124 124),Z980,Z980⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z6328 u16 16) u80 80),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2782,Z7821,Z2782,Z2782⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5113,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1216 24),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2239,Z6814,Z2239,Z2239⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z5227 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1425 12),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2421 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3613⟩,⟨⟨(R Z692 u16 16),(R (R Z5365 u84 84) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3875⟩,⟨⟨Z999,Z5490,Z999,Z999⟩,⟨(R (R u102 Z1971 102) u104 104),Z6416,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R (R Z2838 u103 103) u127 127),Z4538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5142,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,(R (R Z5650 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u45 Z2300 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z502,(R (R Z5255 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z5837 u103 103) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7344,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3665⟩,⟨⟨(R Z771 u80 80),(R Z5401 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2654 u36 36) u60 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩,Z4163⟩,⟨⟨Z1091,(R (R Z5518 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u8 Z2039 8),Z6588,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R (R Z2890 u88 88) u104 104),(R (R Z4647 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4724 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z5573,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,Z2990⟩,⟨⟨(R u102 Z292 102),(R Z5182 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1357,(R (R Z5699 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u45 Z2330 45),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩,⟨⟨Z556,(R (R Z5310 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1508 29),(R (R Z5869 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2522,Z2522⟩,Z3762⟩,⟨⟨Z927,(R (R Z5428 u60 60) u124 124),Z927,Z927⟩,⟨Z1811,(R (R Z6306 u16 16) u80 80),Z1811,Z1811⟩,⟨Z2769,(R Z7708 u104 104),Z2769,Z2769⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5084 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),Z5596,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,(R (R Z6789 u16 16) u80 80),Z2211,Z2211⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z352 u103 103),(R Z5206 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1407,(R (R Z5740 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2382,Z7138,Z2382,Z2382⟩,Z3506⟩,⟨⟨(R u12 Z585 12),(R Z5336 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1556 29),Z6008,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩,⟨⟨(R Z985 u84 84),Z5458,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z6342 u16 16) u80 80),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,Z2797,Z4462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5633,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2243,Z6830,Z2243,Z2243⟩,Z3195⟩,⟨⟨(R u65 Z447 65),(R Z5234 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5824 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R Z2457 u16 16),Z7250,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3618⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5370 u60 60) u84 84) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1639,Z6130,Z1639,Z1639⟩,⟨(R u113 Z2604 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3880⟩,⟨⟨Z1003,(R (R Z5496 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u102 Z1975 102),Z6428,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u24 Z2844 24),(R Z4551 u127 127)⟩⟩,⟨⟨⟨Z141,Z5146,Z141,Z141⟩,⟨Z1333,Z5658,Z1333,Z1333⟩,⟨(R u109 Z2313 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z506 u76 76),(R (R Z5265 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R Z7362 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3704⟩,⟨⟨Z776,(R (R Z5407 u84 84) u127 127),Z776,Z776⟩,⟨(R (R Z1733 u36 36) u38 38),Z6216,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2682 49),Z7498,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R u24 Z1107 24),Z5535,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2084 45),Z6636,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2921 113),(R (R Z4663 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4730 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1158 24),Z5577,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2183,Z6770,Z2183,Z2183⟩,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z302 8),(R Z5189 u127 127),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1369,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1369,Z1369⟩,⟨(R u45 Z2336 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3462⟩,⟨⟨(R Z561 u76 76),(R Z5314 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1528 93),Z5956,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3769⟩,⟨⟨(R Z933 u84 84),Z5436,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1848 100),(R (R Z6313 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2773,(R Z7769 u104 104),Z2773,Z2773⟩,Z4354⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5096,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5602,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2220,Z6799,Z2220,Z2220⟩,(R Z3051 u127 127)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5210,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1411,Z5745,Z1411,Z1411⟩,⟨(R u45 Z2386 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3563⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5347 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1566 29),(R Z6026 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R (R Z7454 u16 16) u80 80),Z2575,Z2575⟩,Z3852⟩,⟨⟨Z991,Z5462,Z991,Z991⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6350,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,Z2807,(R (R Z4503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5126 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1278,(R Z5637 u127 127),Z1278,Z1278⟩,⟨Z2269,Z6849,Z2269,Z2269⟩,Z3209⟩,⟨⟨(R u12 Z471 12),(R (R Z5244 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z5829 u60 60) u103 103) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3633⟩,⟨⟨Z722,(R (R Z5392 u84 84) u103 103),Z722,Z722⟩,⟨(R Z1655 u80 80),Z6144,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3884⟩,⟨⟨(R u24 Z1007 24),(R (R Z5500 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1984,Z6440,Z1984,Z1984⟩,(R u24 Z2853 24),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5168 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R Z5680 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z7050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3331⟩,⟨⟨(R Z511 u76 76),(R Z5290 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5852 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z7375 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5411 u84 84) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z6238,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2719 113),Z7535,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4241 u60 60) u124 124)⟩,⟨⟨Z1120,(R (R Z5539 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u109 Z2116 109),Z6696,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113),(R (R Z4683 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5067,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,(R Z5583 u127 127),Z1191,Z1191⟩,⟨Z2187,(R (R Z6779 u16 16) u80 80),Z2187,Z2187⟩,Z2999⟩,⟨⟨Z320,(R Z5193 u84 84),Z320,Z320⟩,⟨Z1389,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2358 109),Z7086,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3467⟩,⟨⟨(R u12 Z568 12),(R Z5321 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1532 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩,⟨⟨Z959,(R Z5442 u127 127),Z959,Z959⟩,⟨(R u100 Z1858 100),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u102 Z2777 102),(R Z7801 u104 104),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5606,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2235,Z6804,Z2235,Z2235⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u8 Z366 8),Z5218,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u12 Z1416 12),(R Z5749 u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2397 45),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5355 u84 84) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),Z6096,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3866⟩,⟨⟨(R u24 Z995 24),(R Z5484 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u102 Z1967 102),(R Z6398 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z2834 u103 103) u127 127),(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5135 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z5645,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6870,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3304⟩,⟨⟨Z484,(R Z5250 u103 103),Z484,Z484⟩,⟨(R u29 Z1476 29),(R Z5833 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7300 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3644⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5396 u84 84) u103 103) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R (R Z7484 u16 16) u80 80),Z2628,Z2628⟩,(R Z4126 u84 84)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1996,(R Z6538 u104 104),Z1996,Z1996⟩,Z2868,(R (R (R Z4639 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨Z244,Z5173,Z244,Z244⟩,⟨Z1346,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1346,Z1346⟩,⟨(R u109 Z2321 109),Z7062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3339⟩,⟨⟨(R u12 Z519 12),Z5296,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),Z5858,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1755 102),Z6260,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2743,Z7601,Z2743,Z2743⟩,(R Z4256 u84 84)⟩,⟨⟨Z1138,(R Z5561 u103 103),Z1138,Z1138⟩,⟨Z2136,(R (R Z6733 u16 16) u80 80),Z2136,Z2136⟩,Z2953,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4714,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1144 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2158,Z6742,Z2158,Z2158⟩,Z2979⟩,⟨⟨(R u102 Z283 102),Z5179,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1354,Z5694,Z1354,Z1354⟩,⟨(R u109 Z2326 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩,⟨⟨Z551,(R (R Z5304 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨Z907,Z5424,Z907,Z907⟩,⟨(R u100 Z1799 100),(R (R Z6296 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2763 102),Z7703,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z4314⟩⟩,⟨⟨⟨Z35,(R Z5081 u84 84),Z35,Z35⟩,⟨(R Z1196 u88 88),Z5592,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2199,Z2199⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5203 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,Z5736,Z1400,Z1400⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7103,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3500⟩,⟨⟨(R u12 Z579 12),(R Z5329 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3821⟩,⟨⟨Z981,Z5452,Z981,Z981⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z6330 u16 16) u80 80),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2787,(R Z7831 u64 64),Z2787,Z2787⟩,Z4455⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5114 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5630 u103 103),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2240,Z6815,Z2240,Z2240⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z440 65),Z5230,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1427 12),(R Z5821 u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3614⟩,⟨⟨(R Z694 u16 16),(R Z5366 u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),Z6114,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3876⟩,⟨⟨(R u24 Z1000 24),(R (R Z5491 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6422,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5143,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1327,Z1327⟩,⟨(R u45 Z2302 45),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z503,(R Z5260 u103 103),Z503,Z503⟩,⟨(R u93 Z1486 93),Z5839,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R Z7345 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3680⟩,⟨⟨(R Z772 u80 80),(R (R Z5402 u84 84) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2660 100),Z7490,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z4170⟩,⟨⟨Z1095,(R Z5524 u103 103),Z1095,Z1095⟩,⟨(R u8 Z2040 8),Z6592,(R u8 Z2040 8),(R u8 Z2040 8)⟩,(R (R Z2891 u88 88) u104 104),Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R Z5574 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2177,Z6761,Z2177,Z2177⟩,Z2991⟩,⟨⟨(R u102 Z293 102),(R (R Z5184 u60 60) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1358,(R (R Z5702 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2332 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3456⟩,⟨⟨Z557,(R (R (R Z5311 u60 60) u124 124) u127 127),Z557,Z557⟩,⟨(R u29 Z1509 29),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3763⟩,⟨⟨(R Z930 u84 84),(R Z5430 u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z6309 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2770 102),(R Z7710 u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5085 u60 60) u84 84) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1200,(R Z5597 u127 127),Z1200,Z1200⟩,⟨Z2212,(R (R Z6790 u16 16) u80 80),Z2212,Z2212⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u8 Z354 8),(R (R Z5207 u84 84) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1408,(R Z5742 u127 127),Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z7143,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R Z5337 u60 60) u84 84) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1557 29),Z6012,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3847⟩,⟨⟨(R Z986 u84 84),Z5459,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z6344 u16 16) u80 80),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,Z2801,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5123,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5634,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u12 Z2246 12),(R Z6831 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3206⟩,⟨⟨Z455,Z5236,Z455,Z455⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5825 u60 60) u103 103) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7258,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3619⟩,⟨⟨(R Z719 u80 80),(R (R Z5372 u84 84) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1645,Z6134,Z1645,Z1645⟩,⟨(R u113 Z2605 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3881⟩,⟨⟨Z1004,Z5497,Z1004,Z1004⟩,⟨(R (R u102 Z1976 102) u104 104),Z6432,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u24 Z2847 24),(R Z4621 u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z5147 u127 127),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1335,(R (R Z5660 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2314 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z507 u76 76),(R Z5286 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5849 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z7363,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩,⟨⟨Z830,(R Z5408 u84 84),Z830,Z830⟩,⟨(R (R Z1734 u36 36) u38 38),Z6228,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2708 113),Z7499,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4182⟩,⟨⟨(R u24 Z1108 24),Z5536,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2107,Z6640,Z2107,Z2107⟩,(R u113 Z2927 113),(R (R Z4664 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5057 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,(R (R Z5578 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2184,(R Z6771 u104 104),Z2184,Z2184⟩,(R Z2995 u124 124)⟩,⟨⟨(R u8 Z308 8),(R (R Z5190 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1380,(R Z5725 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2339 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3463⟩,⟨⟨(R Z562 u76 76),(R Z5316 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1529 93),Z5960,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3771⟩,⟨⟨Z934,Z5438,Z934,Z934⟩,⟨(R u100 Z1852 100),(R (R Z6314 u16 16) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u102 Z2774 102),(R Z7774 u104 104),(R u102 Z2774 102),(R u102 Z2774 102)⟩,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5099 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1206 24),Z5603,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2222,Z6801,Z2222,Z2222⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z360 8),Z5211,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1412,(R Z5746 u127 127),Z1412,Z1412⟩,⟨(R u45 Z2394 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3564⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5348 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),(R Z6028 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3854⟩,⟨⟨Z992,(R Z5463 u127 127),Z992,Z992⟩,⟨(R u102 Z1956 102),Z6352,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2810,(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5127,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u100 Z2270 100),(R Z6856 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u12 Z472 12),Z5245,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1468 29),(R Z5830 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2467,(R (R Z7296 u16 16) u80 80),Z2467,Z2467⟩,Z3639⟩,⟨⟨Z724,(R (R Z5393 u84 84) u103 103),Z724,Z724⟩,⟨(R (R Z1656 u80 80) u88 88),Z6146,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3885⟩,⟨⟨(R u24 Z1008 24),Z5501,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1987,Z6444,Z1987,Z1987⟩,(R u24 Z2856 24),(R Z4635 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z5681 u103 103),Z1343,Z1343⟩,⟨(R u109 Z2318 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3333⟩,⟨⟨Z512,(R (R Z5291 u103 103) u127 127),Z512,Z512⟩,⟨(R u93 Z1495 93),Z5853,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z7377,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6242,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2720 113),(R Z7556 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z1127,(R Z5541 u127 127),Z1127,Z1127⟩,⟨(R u109 Z2121 109),Z6704,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2942,(R (R Z4684 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5070 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1192,(R (R Z5584 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2188,(R (R Z6780 u16 16) u80 80),Z2188,Z2188⟩,Z3011⟩,⟨⟨Z340,(R Z5194 u84 84),Z340,Z340⟩,⟨Z1391,(R Z5730 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2359 109),Z7091,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3489⟩,⟨⟨(R u12 Z569 12),(R Z5322 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1533 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩,⟨⟨Z960,Z5443,Z960,Z960⟩,⟨(R u100 Z1859 100),(R (R Z6321 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2778,(R Z7803 u104 104),Z2778,Z2778⟩,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5110,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1212 24),(R Z5607 u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2236,(R Z6805 u64 64),Z2236,Z2236⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5219 u60 60) u124 124),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1418,(R (R Z5750 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u45 Z2398 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5358 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z6102,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3868⟩,⟨⟨(R u24 Z996 24),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u102 Z1968 102),Z6408,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2835 u127 127),Z4527⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5136,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R Z6873 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3305⟩,⟨⟨Z491,Z5252,Z491,Z491⟩,⟨(R u29 Z1477 29),(R (R Z5834 u103 103) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2484 u80 80),(R (R Z7303 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3645⟩,⟨⟨Z750,(R Z5398 u84 84),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z4138⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1999,Z6576,Z1999,Z1999⟩,Z2871,(R (R (R Z4640 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨Z247,Z5174,Z247,Z247⟩,⟨Z1347,(R (R Z5686 u103 103) u127 127),Z1347,Z1347⟩,⟨(R u109 Z2322 109),Z7066,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3399⟩,⟨⟨(R u12 Z521 12),(R Z5297 u127 127),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1501 29),(R Z5859 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1756 102),Z6270,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2749,(R Z7608 u104 104),Z2749,Z2749⟩,(R Z4262 u84 84)⟩,⟨⟨Z1139,(R Z5562 u103 103),Z1139,Z1139⟩,⟨Z2150,Z6734,Z2150,Z2150⟩,Z2964,(R Z4706 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24340 ok24340)
