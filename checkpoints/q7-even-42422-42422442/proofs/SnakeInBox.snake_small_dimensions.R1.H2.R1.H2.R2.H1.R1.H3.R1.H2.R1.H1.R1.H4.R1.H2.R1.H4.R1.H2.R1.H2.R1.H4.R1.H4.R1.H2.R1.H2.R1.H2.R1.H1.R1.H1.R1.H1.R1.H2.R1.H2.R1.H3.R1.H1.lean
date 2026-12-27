import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277175) (lf 57349) (lf 57349)) (node (lf 103364630315148) (lf 92369177608216) (lf 103364630315148) (lf 103364630315148)) (node (lf 1614019) (lf 864786790262161454) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 118759604551736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740061028098951421958) (lf 1080949679992627228) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 6641584557038233780252) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096333) (lf 14362001462) (lf 7584096333) (lf 7584096333)) (node (lf 132507124990184) (lf 118760544075846) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731956871) (lf 116561319460940) (lf 9731956871) (lf 9731956871)) (node (lf 3691405331) (lf 774706002426953758) (lf 3691405331) (lf 3691405331)) (node (lf 9076798002144061571222) (lf 118756383326216) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 1237015) (lf 8855148803294062952464) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 864783492532666408) (lf 516157) (lf 516157)) (node (lf 12987084341976450695256) (lf 107762072190996) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3375425))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 8855220865286147522584) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 7896161322331974303790) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 129756868477016) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342585993) (lf 13087522846) (lf 11342585993) (lf 11342585993)) (node (lf 1044936279962468516) (lf 8264925057125391384604) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430134419) (lf 117660629778496) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 8707746009480191049784) (lf 7852679221) (lf 7852679221))) (node (node (lf 1224988445433233416) (lf 14362001475) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 7896017198347805163550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 130851011411976) (lf 14564384921) (lf 14564384921)) (lf 3244303)) (node (node (lf 118207768879239) (lf 8855220860888101011472) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 131952670539816) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 1228822) (lf 1925351) (lf 1925351)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 89619862372368) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 83571339870232) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143113) (lf 864790092957876276) (lf 15638143113) (lf 15638143113)) (node (lf 7315693613) (lf 134151425392676) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957921293) (lf 11678277678) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007239381) (lf 16107044940) (lf 134705007239381) (lf 134705007239381)) (lf 13798700558169410289718)) (node (node (lf 1220629) (lf 1032227) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 954849988058906654) (lf 31339772796967) (lf 31339772796967)) (node (lf 122060556353738) (lf 129751768203276) (lf 122060556353738) (lf 122060556353738)) (lf 3522845)) (node (node (lf 31337759285257) (lf 1008885487811264528) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 864785690750533676) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 135249997512726) (lf 7315693605) (lf 7315693605)) (lf 3359067))) (node (node (node (lf 79187223900077411688054791) (lf 13087473688) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 117657945423896) (lf 56628003266567) (lf 56628003266567)) (node (lf 5167947789) (lf 954868679756480566) (lf 5167947789) (lf 5167947789)) (node (lf 132507192090799) (lf 8560172046994641551398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 702640716170477700) (lf 10939777078) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026049810447) (lf 131951865233436) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254343) (lf 16107159664) (lf 65426915254343) (lf 65426915254343)) (lf 8658083953)) (node (node (lf 117110136283283) (lf 6346382602065745772560) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 774711499985092648) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 81373390077966) (lf 1826911) (lf 1826911)) (lf 3408175)) (node (node (lf 119307280490633) (lf 702645109854011416) (lf 119307280490633) (lf 119307280490633)) (node (lf 11806492703664705601592) (lf 11543347244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 127554489745446) (lf 7047274567) (lf 7047274567)) (lf 3309923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651824268) (lf 7084324427007554584600) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1613893) (lf 1008901980485500974) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 108864805060676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731907719) (lf 10469531676) (lf 9731907719) (lf 9731907719)) (node (lf 57728185999369) (lf 7822176177757792567324) (lf 57728185999369) (lf 57728185999369)) (node (lf 184725470445644) (lf 16107044918) (lf 184725470445644) (lf 184725470445644)) (node (lf 1990771) (lf 135254426697816) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911371) (lf 622659) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 94568603549726) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 135249057988616) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 30238650327059) (lf 7084306408210998558736) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 864783495888109608) (lf 417835) (lf 417835)) (node (lf 123709958095064) (lf 140747421515796) (lf 123709958095064) (lf 123709958095064)) (lf 3506497))) (node (node (node (lf 1089541) (lf 711647910458277904) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 7084360455804573614104) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 963865986225324078) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 140753058660456) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 11275624488) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1008911878103760960) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 8560262136579375169606) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724123619464) (lf 1080987066810892384) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447589) (lf 864777994169139230) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272217) (lf 9445561702846107680776) (lf 15101272217) (lf 15101272217)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 8264952072126085890064) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499765) (lf 7084333445201925619756) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 129752439291926) (lf 1990891) (lf 1990891)) (lf 3342675))) (node (node (node (lf 13221666949) (lf 783709901133471768) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 8855301930079440338968) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044953874094915720) (lf 1080962874132234292) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 132507057823917) (lf 9445795905419894161444) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42333143932933) (lf 864790095440904244) (lf 42333143932933) (lf 42333143932933)) (node (lf 90673421238057828838834188) (lf 1008892084881031196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134704738771093) (lf 117661971955796) (lf 134704738771093) (lf 134704738771093)) (lf 16577773782)) (node (node (lf 29139004497941) (lf 5756068777307456864272) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 10603823134) (lf 30239992635415) (lf 30239992635415)) (node (lf 794717) (lf 7231871351402665394188) (lf 794717) (lf 794717)) (lf 3473695)) (node (node (lf 10330428896601853558792) (lf 8265096187314162008080) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 1008900880973873196) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 9076897045045469675542) (lf 15906709733) (lf 15906709733)) (lf 3539291))) (node (node (node (lf 13355786375) (lf 810737553593761820) (lf 13355786375) (lf 13355786375)) (node (lf 127005338427527) (lf 1008889887871205400) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040681671) (lf 12885426230) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 107764488110136) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907479523460) (lf 1008911880586788928) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142328842320922066958) (lf 756691602441043998) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 65426780905495) (lf 78074452492296) (lf 65426780905495) (lf 65426780905495)) (lf 70927023743041)) (node (node (lf 99516071190661) (lf 7084252365015470014480) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 783718699239850024) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523604055) (lf 101164599672846) (lf 8523604055) (lf 8523604055)) (lf 3326259)) (node (node (lf 972861642219094152) (lf 702645113209454616) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197744825) (lf 954857687458938924) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 1507384) (lf 7449927719) (lf 7449927719)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 1288081174635470870) (lf 94568200896536) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 15369674949) (lf 7896071250339426730030) (lf 15369674949) (lf 15369674949)) (node (lf 16175145191) (lf 134153572876356) (lf 16175145191) (lf 16175145191))) (node (node (lf 84122371432581) (lf 756694358199435294) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 774704901438930972) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890715664) (lf 1080969471202000960) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 7986896947) (lf 140753058660456) (lf 7986896947) (lf 7986896947))) (node (node (lf 10671480967) (lf 1008922877850550356) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 783713201681711134) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332377) (lf 91268592222216) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 47832447049751) (lf 7084324422609508073488) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 92367433072680) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 127553281785876) (lf 140752589652184) (lf 140752589652184)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 107212048007184) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 15637995717) (lf 11677974574) (lf 15637995717) (lf 15637995717)) (node (lf 1941613) (lf 140753863966836) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 954848888547098652) (lf 7181033515) (lf 7181033515)) (node (lf 64327135043605) (lf 963886874261880908) (lf 64327135043605) (lf 64327135043605)) (lf 134706416484532)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1080950779504148510) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 82472767504396) (lf 680011) (lf 680011)) (lf 3408153)) (node (node (lf 963857191810515078) (lf 954842291477331984) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 91269531746326) (lf 1990819) (lf 1990819)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 864774695634100248) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 1080947480969445400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12175328511995280900106) (lf 8855401024664405458996) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307833233580) (lf 127554489745446) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321394720907) (lf 12080021539) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 14228111444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711438234393477180)) (node (node (lf 46731190509573) (lf 684626311821590544) (lf 46731190509573) (lf 46731190509573)) (node (lf 93694038668630720082395158) (lf 954849990877544478) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 129751768203276) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 10330573028832560988168) (lf 117657408552976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341855) (lf 7822284272944942678060) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 107763145932836) (lf 16443613413) (lf 16443613413)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 85767007526940) (lf 11208417415) (lf 11208417415)) (node (lf 1035920284480454790) (lf 6346391615862070296604) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16040648847) (lf 123151745384502) (lf 16040648847) (lf 16040648847)) (node (lf 7584211053) (lf 130854232637496) (lf 7584211053) (lf 7584211053))) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (node (lf 855780147877691534) (lf 7895963155152276619294) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 82472499068936) (lf 119311441748167) (lf 119311441748167)) (lf 8657838145)) (node (node (lf 117108525670533) (lf 8855139796094808195088) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288703129) (lf 783718702595293224) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843423) (lf 91268994875406) (lf 1843423) (lf 1843423)) (lf 3408183)) (node (node (lf 972878684850651272) (lf 711652309108768792) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 8855446056262632734764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1900648) (lf 16577798375) (lf 16577798375)) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 122056462221454) (lf 7084333434206809341976) (lf 122056462221454) (lf 122056462221454)) (node (lf 1630279) (lf 954858784151928878) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 129755660517446) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10268778629) (lf 954849988058832926) (lf 10268778629) (lf 10268778629)) (node (lf 128105521160357) (lf 94568469331996) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430150867) (lf 8855392024062220468288) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 140753461313646) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 8855220868584682405918) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384981) (lf 108860778528776) (lf 14564384981) (lf 14564384981)) (lf 3260681)) (node (node (lf 87421443301523) (lf 94567664025616) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466222563498) (lf 117659019165736) (lf 104466222563498) (lf 104466222563498)) (node (lf 1925349) (lf 7969885233938512265236) (lf 1925349) (lf 1925349)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 9663963152) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 954846689523843096) (lf 55528894341157) (lf 55528894341157)) (node (lf 15637995657) (lf 864790089602433076) (lf 15637995657) (lf 15637995657)) (node (lf 7584194637) (lf 101166076067876) (lf 7584194637) (lf 7584194637))) (node (node (lf 15944059559947) (lf 11543273516) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452171) (lf 7822284264148849655836) (lf 11745452171) (lf 11745452171)) (node (lf 134704738771155) (lf 117656200593484) (lf 134704738771155) (lf 134704738771155)) (lf 69826975260727)) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 7896071241543333707806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 107761535320076) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 48929945346069) (lf 864770298393133072) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 8264952087519248678956) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 127553416003606) (lf 7047258181) (lf 7047258181)) (lf 3539287))) (node (node (node (lf 4764852231) (lf 963859940656201752) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (node (lf 7315497035) (lf 1008905281033994292) (lf 7315497035) (lf 7315497035)) (node (lf 69826438324271) (lf 140748629475366) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95117487743109) (lf 105564055535670) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 963856090620674076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834291348) (lf 14362329174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14093889002893308837950)) (node (node (lf 99516071190675) (lf 8855121781696298680336) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 123155906297886) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 7231952416195958210572) (lf 15101305045) (lf 15101305045)) (lf 3375405)) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935485086) (lf 105564659515436) (lf 105565935485086) (lf 105565935485086)) (node (lf 16443547813) (lf 1359910) (lf 16443547813) (lf 16443547813)) (lf 3162467))) (node (node (node (lf 1122313) (lf 954848888547205148) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 7895918118056491204636) (lf 22542605918217) (lf 22542605918217)) (node (lf 130855441318030) (lf 1080980466318344246) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192107241) (lf 108864805060676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87420906365067) (lf 105561572532288) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 756691607272882206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 91268592222216) (lf 119311441649815) (lf 119311441649815)) (lf 17248944320)) (node (node (lf 7822230220957885309074) (lf 6346391609265000529936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105565532881048) (lf 963862685005824040) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826975) (lf 140747018862606) (lf 1826975) (lf 1826975)) (lf 3440955)) (node (node (lf 1279072875734867980) (lf 711652312464211992) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 565315) (lf 11543756844) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 2015350) (lf 16040911015) (lf 16040911015)) (lf 3228021))))) (node (node (node (node (node (lf 90119) (lf 3342711) (lf 90119) (lf 90119)) (node (lf 120956816359564) (lf 756688308737998872) (lf 120956816359564) (lf 120956816359564)) (node (lf 1630403) (lf 95662612332590) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 127555697705016) (lf 1908841) (lf 1908841))) (node (node (lf 9740061028098951421956) (lf 1080971123422527516) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31338833158153) (lf 756690502929416220) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510190609) (lf 117656200593462) (lf 6510190609) (lf 6510190609)) (node (lf 140753663541484) (lf 135253218738246) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96217938927759) (lf 117653516156995) (lf 96217938927759) (lf 96217938927759)) (node (lf 92487031301390908245950482) (lf 7895981169550786134046) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076770979996205891734) (lf 127552476479496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227907)) (node (node (lf 30238650343447) (lf 86871082516496) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 7822284270745919422504) (lf 499763) (lf 499763)) (node (lf 141302345490649) (lf 118757188632596) (lf 141302345490649) (lf 141302345490649)) (lf 3408193))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 1761479) (lf 116559910174766) (lf 1761479) (lf 1761479)) (node (lf 7315742795) (lf 134154915053656) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342651529) (lf 89620801896478) (lf 11342651529) (lf 11342651529)) (node (lf 1044928033423917192) (lf 95667980976156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309182611) (lf 963875881829974080) (lf 16309182611) (lf 16309182611)) (node (lf 7852564533) (lf 9002893914660080746552) (lf 7852564533) (lf 7852564533))) (node (node (lf 79724190736521) (lf 14362894422) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593222676) (lf 8855247890182446678046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272277) (lf 134149546344456) (lf 15101272277) (lf 15101272277)) (lf 3375377)) (node (node (lf 118208171532435) (lf 95667175669776) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 1080956278002286632) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 101165136543766) (lf 1990887) (lf 1990887)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 79173293465616) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 7822284261949826400280) (lf 95119098552453) (lf 95119098552453)) (node (lf 127557845958852) (lf 954862082686812212) (lf 127557845958852) (lf 127557845958852)) (node (lf 7315497005) (lf 140748495257636) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143965709) (lf 11677491246) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068316684945203691532) (lf 864776898818342940) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121510599237781) (lf 131949851967564) (lf 121510599237781) (lf 121510599237781)) (lf 135805928259798)) (node (node (lf 15944596496403) (lf 1335422) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 963857187447865374) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 134149814779916) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 48929945329673) (lf 1080943082922934288) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 94563100704812) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 140747555733526) (lf 7852564549) (lf 7852564549)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 89620399243288) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 963853891597418520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315496973) (lf 963875879145439286) (lf 7315496973) (lf 7315496973)) (node (lf 16175194343) (lf 9002893904764476096550) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 8456265782) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 1080949680932519964) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 76974940848136) (lf 48934106488855) (lf 48934106488855)) (lf 8658083937)) (node (node (lf 86321931657349) (lf 6420169578360718196752) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 8264916056523206393896) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 82472901722126) (lf 6510338135) (lf 6510338135)) (lf 3457327)) (node (node (lf 119309428007061) (lf 7895909108658213191704) (lf 119309428007061) (lf 119309428007061)) (node (lf 1441222253865320508) (lf 94566456328236) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7047274535) (lf 129753513033766) (lf 7047274535) (lf 7047274535)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 7895981166252251250712) (lf 1302559) (lf 1302559)) (node (lf 11953940565911115702338) (lf 11677384750) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1621353597059760168) (lf 118760409858116) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 92919001325703) (lf 13087506460) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920724715757726105608) (lf 8264898035527627112476) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 184724396539920) (lf 1032246) (lf 184724396539920) (lf 184724396539920)) (node (lf 7986913395) (lf 140751984918616) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 1597516) (lf 10671480971) (lf 10671480971)) (node (lf 1089970077883973778) (lf 774706005782396958) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53332287348821) (lf 140746616209416) (lf 53332287348821) (lf 53332287348821)) (lf 3416479)) (node (node (lf 47830836371475) (lf 8264898028930557345808) (lf 47830836371475) (lf 47830836371475)) (node (lf 1414164371881738282) (lf 963862685006004264) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1153045214564942040) (lf 7305658332095684329492) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 79168461365264) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 810731500911099928) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 123156980039726) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 134156257230956) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 13087604776) (lf 9597722763) (lf 9597722763)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610181) (lf 131954281152576) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 8707836089169320017990) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731948684) (lf 1080987068958376032) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447573) (lf 86866519310366) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905638552) (lf 9445777875628221857800) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277079)) (node (node (lf 963857191877664914) (lf 98965710602256) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 7822203208151649861676) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 134150485868566) (lf 1925315) (lf 1925315)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 783715955561054232) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557845958792) (lf 12080218164) (lf 127557845958792) (lf 127557845958792)) (node (lf 131957302051044) (lf 101166210285606) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42334217674757) (lf 107214463926324) (lf 42334217674757) (lf 42334217674757)) (node (lf 95119232770189) (lf 10469605404) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 963886876946251860) (lf 121510330671253) (lf 121510330671253)) (lf 8658002029)) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258023) (lf 86869874933790) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 7305658327697637818380) (lf 6510321693) (lf 6510321693)) (lf 3490079)) (node (node (lf 10330573011789929414664) (lf 8855391997673941401616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341879) (lf 11543167020) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 91270471270436) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 810733699330375708) (lf 10134610055) (lf 10134610055)) (node (lf 783718705347707014) (lf 131951596797976) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13624729743) (lf 105561572507702) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 118759604551736) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 1080969471201927232) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 7084306415907579953182) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 81372987424776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 70927023611969)) (node (node (lf 117108257235077) (lf 702640711807500304) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638497305) (lf 7895990182247599030312) (lf 31339638497305) (lf 31339638497305)) (node (lf 6376054815) (lf 118756785979406) (lf 6376054815) (lf 6376054815)) (lf 3375413)) (node (node (lf 972878684850667668) (lf 6346391613663047041048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197728441) (lf 8855401020266358947884) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 1605700) (lf 7986798631) (lf 7986798631)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 1288081174635470862) (lf 774702707247513624) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 14295801989) (lf 8265006131814288850990) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404841) (lf 140750642741316) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92918464454789) (lf 864780749256523806) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335497) (lf 7084324429206577840156) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 12885524544) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 134156257230956) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1080980466318344259) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 7822203200455068467230) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054346977304) (lf 9445480638052814864392) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3490055)) (node (node (lf 84023517546408279848181778) (lf 774698305845559312) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564851) (lf 8855392010868080934952) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 129752305074196) (lf 843877) (lf 843877)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 1008913528579162128) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 810731504266543128) (lf 29140078370853) (lf 29140078370853)) (node (lf 13356277897) (lf 1008905279020384308) (lf 13356277897) (lf 13356277897)) (node (lf 7315742797) (lf 91270471270436) (lf 7315742797) (lf 7315742797))) (node (node (lf 13624270987) (lf 954857689941966892) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 1008892084880850972) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632900) (lf 14227767372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134705476960436)) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 10603642910) (lf 134702322458773) (lf 134702322458773)) (node (lf 1558297154291384394) (lf 7305586270103599759372) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3424537)) (node (node (lf 1253401) (lf 1008885487811084304) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 810742496027377708) (lf 12953559213) (lf 12953559213)) (node (lf 1597603) (lf 101165136543766) (lf 1597603) (lf 1597603)) (lf 3408215))) (node (node (node (lf 4764803079) (lf 864780748853870616) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 10201169944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925323) (lf 117659824472116) (lf 1925323) (lf 1925323)) (node (lf 131957302001836) (lf 129753513033766) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 95117487743115) (lf 12080930868) (lf 95117487743115) (lf 95117487743115)) (node (lf 846771849111306380) (lf 954848891365916700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406036) (lf 123159664394326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711431637323710524)) (node (node (lf 46732801187861) (lf 7084234350616960499728) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 8855401012569777553438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761933) (lf 134149814779916) (lf 761933) (lf 761933)) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 123154966773776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575599) (lf 7896071249239915102252) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 108862657576996) (lf 15906676933) (lf 15906676933)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 85767007789084) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583015338118) (lf 6641539521041959993372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845455) (lf 622646) (lf 16040845455) (lf 16040845455)) (node (lf 7584211049) (lf 134152767569976) (lf 7584211049) (lf 7584211049))) (node (node (lf 25840603750411) (lf 12885450816) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664260774) (lf 8264898036627138740254) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 6789077433839769534472) (lf 119311441748119) (lf 119311441748119)) (lf 70926084087873)) (node (node (lf 117110136348821) (lf 85771570872336) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973658265) (lf 7822230227550390878248) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101321375) (lf 107761669537806) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 1286173) (lf 8264852997332330070040) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 123156845821996) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 1933420) (lf 15638257863) (lf 15638257863)) (lf 3244399)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 122058542669974) (lf 783709903146827800) (lf 122058542669974) (lf 122058542669974)) (node (lf 56630687883271) (lf 963865983540887598) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241449) (lf 134153707094086) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 10603487262) (lf 11342520453) (lf 11342520453)) (node (lf 128104447385737) (lf 774704906270769180) (lf 128104447385737) (lf 128104447385737)) (node (lf 16309199059) (lf 116561118134336) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 135256305746036) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973581) (lf 14228676692) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 95668115193886) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764505) (lf 118756383326216) (lf 119311441764505) (lf 119311441764505)) (lf 3293449)) (node (node (lf 118207768879251) (lf 774698309201002512) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 963862687690440744) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 9076897043945958047764) (lf 1990885) (lf 1990885)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 10939924496) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1008889885857595416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143173) (lf 8265006135112823734324) (lf 15638143173) (lf 15638143173)) (node (lf 7584194605) (lf 118758262374436) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957888523) (lf 107213927465004) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772016811) (lf 7896071240443822080028) (lf 15772016811) (lf 15772016811)) (node (lf 119311307530389) (lf 1080987063388209228) (lf 119311307530389) (lf 119311307530389)) (lf 69826975162455)) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 8265006123018195828766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 108861046964236) (lf 1827027) (lf 1827027)) (lf 3440925)) (node (node (lf 31337759301641) (lf 7822284257551779889168) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 8855247897879028072492) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 129752439291926) (lf 7047258149) (lf 7047258149)) (lf 3211609))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (node (lf 30239724216359) (lf 954846692342661144) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167996941) (lf 131953475846196) (lf 5167996941) (lf 5167996941)) (node (lf 69826438291503) (lf 9076626837863919976486) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293082253) (lf 1335350) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 8855446047466539712540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 131956428636256) (lf 1761367) (lf 1761367)) (lf 14093889002892771967038)) (node (node (lf 117108257235091) (lf 83572547584016) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 1008893186406088734) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 8707691942095406694412) (lf 15101304989) (lf 15101304989)) (lf 3391789)) (node (node (lf 119307280507017) (lf 6420169582758764707864) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 864785694911365164) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 101166210285606) (lf 15369543845) (lf 15369543845)) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 963856087935901724) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 86871887822876) (lf 57727112241189) (lf 57727112241189)) (node (lf 130856783528078) (lf 14227767350) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419363565) (lf 129755526299716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731956875) (lf 107215269642304) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 6641602572536254922782) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 1114120) (lf 135804250415255) (lf 135804250415255)) (lf 17248813248)) (node (node (lf 7822230218758660702340) (lf 6420178585559972954128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716906541208) (lf 1008898681950617640) (lf 101716906541208) (lf 101716906541208)) (node (lf 1843297) (lf 82473304375316) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 10478164998020038557708) (lf 6641584554839210524696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 581699) (lf 7896017207143898185774) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 2097280) (lf 16577781959) (lf 16577781959)) (lf 3277173))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 120958896808084) (lf 6420241640352802766872) (lf 120958896808084) (lf 120958896808084)) (node (lf 1663171) (lf 954858784151748654) (lf 1663171) (lf 1663171)) (node (lf 1621357445551800420) (lf 134152767569976) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 84122371432583) (lf 10469269532) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 7084306414808068325404) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583932433) (lf 15033172022) (lf 7583932433) (lf 7583932433)) (node (lf 140753663541480) (lf 140750776959046) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10671497359) (lf 131954482479180) (lf 10671497359) (lf 10671497359)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 129751499767816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 47830836387863) (lf 711647914417700880) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 8265006128515753967656) (lf 516147) (lf 516147)) (node (lf 141302345474265) (lf 129752305074196) (lf 141302345474265) (lf 141302345474265)) (lf 3440961))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 783709906502271000) (lf 352291) (lf 352291)) (node (lf 1892551) (lf 954858786970566702) (lf 1892551) (lf 1892551)) (node (lf 16040960235) (lf 140751984918616) (lf 16040960235) (lf 16040960235))) (node (node (lf 6198790635083801870468) (lf 92369915920424) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962468488) (lf 783712105525526556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929188018558074372242) (lf 8855446067257749012544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 9445777902016500924472) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 117656200593475) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 98966650126366) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493337) (lf 140746616209416) (lf 123709622493337) (lf 123709622493337)) (lf 3408145)) (node (node (lf 118208171532423) (lf 783705508455759888) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 11275321384) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 108861718052886) (lf 1892547) (lf 1892547)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 734172511369134104) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 7896071238244798824472) (lf 125905692598437) (lf 125905692598437)) (node (lf 118760544960648) (lf 963869282075770932) (lf 118760544960648) (lf 118760544960648)) (node (lf 110016382146554406048989228) (lf 9445561718239270469668) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217707533) (lf 13087653934) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532865973856059428) (lf 954848888547278876) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 134704738771141) (lf 1032268) (lf 134704738771141) (lf 134704738771141)) (lf 16577872102)) (node (node (lf 29139004465171) (lf 1032259) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 1008893184392658974) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 90169349013516) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 48932092846101) (lf 9664299024) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523358271) (lf 954857684640120876) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 9076626829067826954262) (lf 7852564517) (lf 7852564517)) (lf 3440987))) (node (node (node (lf 10134560903) (lf 878288799225069596) (lf 10134560903) (lf 10134560903)) (node (lf 96218610196615) (lf 8855446045267516456984) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551661581) (lf 1008911876090232886) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 8560181054193896308774) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907479523466) (lf 105564055633984) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11142112669538808283150) (lf 10470015004) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254295) (lf 76974940848136) (lf 65426915254295) (lf 65426915254295)) (lf 8658083905)) (node (node (lf 99516339658901) (lf 6641530507245635469328) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772715033) (lf 8855211866882985787432) (lf 31339772715033) (lf 31339772715033)) (node (lf 8523620447) (lf 9076473702282449567758) (lf 8523620447) (lf 8523620447)) (lf 3506479)) (node (node (lf 119309428007049) (lf 8855139800492854706200) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441222253865320504) (lf 7896161321232462676012) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7986864231) (lf 134151559610406) (lf 7986864231) (lf 7986864231)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1288063580368977934) (lf 8264916047727113371672) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11953940561512599404548) (lf 95665967775790) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621357445551800360) (lf 127556503011396) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 10268778631) (lf 85770363232284) (lf 10268778631) (lf 10268778631)) (node (lf 89464347826474012186542088) (lf 92369446043676) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 184725470281744) (lf 954868679756578880) (lf 184725470281744) (lf 184725470281744)) (node (lf 7852679251) (lf 130857453863016) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 8456339523) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 6641611579735509680158) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 90169080578056) (lf 48934106603545) (lf 48934106603545)) (lf 3449251)) (node (node (lf 30238650327047) (lf 92368640737296) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564861) (lf 1008898681950797864) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 107762072190996) (lf 140752589668572) (lf 140752589668572)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 89619861782544) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 1008901982499110958) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 135255768875116) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 92369916510248) (lf 11476770955) (lf 11476770955)) (node (lf 3020251147) (lf 810733703289798684) (lf 3020251147) (lf 3020251147)) (node (lf 48933972254741) (lf 1080969472141819968) (lf 48933972254741) (lf 48933972254741)) (lf 134706416615636)) (node (node (lf 9731948680) (lf 15033172003) (lf 9731948680) (lf 9731948680)) (node (lf 101716973625493) (lf 954849988058726430) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 78074720927756) (lf 761931) (lf 761931)) (lf 3326231)) (node (node (lf 963853893275631750) (lf 810727106220032016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499757) (lf 7895990184446622285868) (lf 499757) (lf 499757)) (node (lf 1925283) (lf 135249997512726) (lf 1925283) (lf 1925283)) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 810737553325326360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 864774699795087384) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557845942408) (lf 98964502839348) (lf 127557845942408) (lf 127557845942408)) (node (lf 1080994218402152620) (lf 107763280150566) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42334217805837) (lf 954862087988478004) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 7896161312436369653788) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470204565) (lf 123159530176596) (lf 134704470204565) (lf 134704470204565)) (lf 1711438234930479196)) (node (node (lf 46732801155093) (lf 6420151563962208682000) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 7896161313535881281566) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820749) (lf 8560036924712169029644) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 10330573028832560988180) (lf 116557896908816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228243487) (lf 94566456148012) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1343524) (lf 15638241477) (lf 15638241477)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 89620667088924) (lf 11208351879) (lf 11208351879)) (node (lf 1035923583082487970) (lf 1080947481909264408) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 16040681615) (lf 116553870311478) (lf 16040681615) (lf 16040681615)) (node (lf 1080995317913796782) (lf 127555697705016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 17043571204107) (lf 1080971125838446656) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384971407) (lf 756691603917439006) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 81372987424776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8657969249)) (node (node (lf 117110136316053) (lf 7822122127965194256400) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953443865) (lf 8264925063722461151272) (lf 35737953443865) (lf 35737953443865)) (node (lf 8523603999) (lf 127552879132686) (lf 8523603999) (lf 8523603999)) (lf 3424565)) (node (node (lf 7969822186296669536392) (lf 6420178589958019465240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 117659287601196) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 1622086) (lf 6912794663) (lf 6912794663)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777367054) (lf 6641611576436974796824) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15369543813) (lf 105564793733166) (lf 15369543813) (lf 15369543813)) (node (lf 15638257833) (lf 118760544075846) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731907717) (lf 878307491057238046) (lf 9731907717) (lf 9731907717)) (node (lf 128105521160359) (lf 7895981168451274506268) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839167571) (lf 105561572606016) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 140753327095916) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745353871) (lf 14227767331) (lf 11745353871) (lf 11745353871)) (node (lf 31339638464533) (lf 7895990176750040891422) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346960920) (lf 101164197019656) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 7822194185559232315408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 116559507521576) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 140747421515796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741))) (node (node (node (lf 4630683653) (lf 1080943082922860560) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 864774695634255896) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143175) (lf 12080037940) (lf 15638143175) (lf 15638143175)) (node (lf 7315742765) (lf 7305658340891777351716) (lf 7315742765) (lf 7315742765))) (node (node (lf 909820592747806859) (lf 11543085091) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11611234443) (lf 10469425180) (lf 11611234443) (lf 11611234443)) (node (lf 102762089264516544363790356) (lf 116556688949324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543)) (node (node (lf 10134659219) (lf 123156242088032) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 86869874753566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 1146892) (lf 1827037) (lf 1827037)) (lf 3490073)) (node (node (lf 13745439023113) (lf 9664118800) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 7822230229749414133804) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 108861718052886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 83567984533528) (lf 1543626759) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 83571340050456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663115) (lf 963869284760207412) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 134151559610406) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 12080144436) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 8855401011470265925660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9002984002601856041108) (lf 131955757547606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093889002893308969054)) (node (node (lf 83418980840614172431630340) (lf 684626313297985552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 117658348077086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241755165) (lf 135249326424076) (lf 6241755165) (lf 6241755165)) (lf 3424553)) (node (node (lf 84122774184073) (lf 131951059927056) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 107212853313564) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 711654506655629340) (lf 1384489) (lf 1384489)) (node (lf 130856783528134) (lf 8456339510) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584194665) (lf 135252279214136) (lf 7584194665) (lf 7584194665))) (node (node (lf 25840603750407) (lf 13087801408) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071952929991475342) (lf 8855193846986918133790) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 9002686722688942260232) (lf 122610110881991) (lf 122610110881991)) (lf 141303419248833)) (node (node (lf 6641530511650192507012) (lf 702640715162943504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288604825) (lf 7896017203845363302440) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827031) (lf 127552879132686) (lf 1827031) (lf 1827031)) (lf 3359035)) (node (node (lf 1279072873654419468) (lf 8855148807692109463576) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140750441922744) (lf 1008900882987483180) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 1949806) (lf 15638257831) (lf 15638257831)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 122058542669966) (lf 7895990173451506008088) (lf 122058542669966) (lf 122058542669966)) (node (lf 1468229558381068294) (lf 11677564974) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16175145129) (lf 135253218738246) (lf 16175145129) (lf 16175145129))) (node (node (lf 92919001391241) (lf 10940039198) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 783712100693688348) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916691) (lf 954868682575216704) (lf 14295916691) (lf 14295916691)) (node (lf 1108019665060905138) (lf 140753998184566) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1140973577) (lf 116556688949315) (lf 1140973577) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 7084360459103108497438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272279) (lf 127552476479496) (lf 15101272279) (lf 15101272279)) (lf 3326217)) (node (node (lf 87421443301511) (lf 7822203192758487072784) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575925) (lf 123156577386536) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 90170020102166) (lf 1876163) (lf 1876163)) (lf 3293515))) (node (node (node (lf 11074084997) (lf 9664225296) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 1080947480969265176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564237449) (lf 8855301945472603127860) (lf 14564237449) (lf 14564237449)) (node (lf 62129722466349) (lf 127554355527716) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42333143932939) (lf 95668450803758) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 15033172044) (lf 117112149942421) (lf 117112149942421)) (lf 69826975162423)) (node (node (lf 14161207443) (lf 131949851967555) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 105563719991326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 118756651761676) (lf 1827019) (lf 1827019)) (lf 3473693)) (node (node (lf 48929945346057) (lf 105562780467216) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 130851950936086) (lf 7852630117) (lf 7852630117)) (lf 3277145))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (node (lf 30239724199943) (lf 8265105198911463276568) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 12080627764) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143666995246) (lf 9445561719338782097446) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293049477) (lf 548918) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 123155772080156) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254355) (lf 1080987064327864416) (lf 65426915254355) (lf 65426915254355)) (lf 14093884494345342271550)) (node (node (lf 99516339626131) (lf 684626316653428752) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 131951999451166) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803997) (lf 7305793435686459179020) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 119309428007063) (lf 702645108377616408) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047702584) (lf 963864884029259820) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 107763280150566) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3228003))) (node (node (node (lf 9739988966106397196292) (lf 1008913529384468508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 711654511487467548) (lf 31338833174537) (lf 31338833174537)) (node (lf 130856783495310) (lf 116556688949302) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363561) (lf 130855037943876) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87420906365063) (lf 116559171977292) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 774706000950558750) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 101164197019656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303352131776)) (node (node (lf 7822230220957683957892) (lf 711647909585862672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565532782744) (lf 11274731560) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510338137) (lf 1212436) (lf 6510338137) (lf 6510338137)) (lf 3506491)) (node (node (lf 103914386137229) (lf 8264898033328603856920) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 8264952088618760306734) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 107764488110136) (lf 16577781927) (lf 16577781927)) (lf 3211639))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 120958896808076) (lf 774702702415675416) (lf 120958896808076) (lf 120958896808076)) (node (lf 1728707) (lf 963865983540707374) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 140749837434936) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 92918464454791) (lf 10940022812) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 756690504405811228) (lf 57727112224777) (lf 57727112224777)) (node (lf 7584096273) (lf 123153758814262) (lf 7584096273) (lf 7584096273)) (node (lf 140753663525096) (lf 129756868477016) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745239183) (lf 1335372) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 8855211861385427648542) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 134149546344456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443)) (node (node (lf 47832447000599) (lf 756683905859649552) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 105564391079976) (lf 516139) (lf 516139)) (node (lf 1153045214564942040) (lf 134150351650836) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 702640711203520528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 810731499434704920) (lf 417827) (lf 417827)) (node (lf 1630343) (lf 117659421818926) (lf 1630343) (lf 1630343)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 963862690173468712) (lf 1138699) (lf 1138699)) (node (lf 1044936279962452104) (lf 810733699934355484) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1744981) (lf 123158187999296) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 9002902928456405270596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724123619464) (lf 117660831432790) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740181) (lf 810734802801426462) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368537) (lf 9076626821371245559816) (lf 14564368537) (lf 14564368537)) (lf 3457297)) (node (node (lf 711652314142883974) (lf 7822230214356251344912) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094074909) (lf 783720896786710572) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 118757322850326) (lf 1892515) (lf 1892515)) (lf 3293521))) (node (node (node (lf 11074183301) (lf 702645109250031640) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 8265006119719660945432) (lf 99517145063557) (lf 99517145063557)) (node (lf 127556637982856) (lf 1008905279020564532) (lf 127556637982856) (lf 127556637982856)) (node (lf 132507057873069) (lf 7305793448880598712356) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 24740957888517) (lf 98966985687092) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 963856087936237596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311307415701) (lf 8855401042256591503444) (lf 119311307415701) (lf 119311307415701)) (lf 16577872086)) (node (node (lf 15944596496389) (lf 1597566) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508503) (lf 1080950779504328734) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 91268860657676) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 48932092846089) (lf 79173293539344) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309039) (lf 963864884029079596) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 9076680872263355498518) (lf 6778560549) (lf 6778560549)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 783712101566103580) (lf 11208302727) (lf 11208302727)) (node (lf 127005338443943) (lf 123155503644696) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939107644646129676) (lf 1080969471201902646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 9445777892120896274470) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907278172292) (lf 105558217089088) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11142328850567594852390) (lf 6420223629252828135454) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426781003799) (lf 78074452492296) (lf 65426781003799) (lf 65426781003799)) (lf 70927023743073)) (node (node (lf 117108525703317) (lf 702640710331105296) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953542185) (lf 94569274638376) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 1163278) (lf 6510338079) (lf 6510338079)) (lf 3277107)) (node (node (lf 828746454143238280) (lf 85772107743256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441222253865304120) (lf 116559775957036) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7449927751) (lf 140748629475366) (lf 7449927751) (lf 7449927751)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 1288081172555022350) (lf 8855211858086892765208) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11953940565910645915652) (lf 7822284274044454305838) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621357445551783976) (lf 129755526299716) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 11342520455) (lf 107212853723164) (lf 11342520455) (lf 11342520455)) (node (lf 101716168335525) (lf 756690507761254428) (lf 101716168335525) (lf 101716168335525)) (node (lf 184725470445584) (lf 963875879145537600) (lf 184725470445584) (lf 184725470445584)) (node (lf 7852679219) (lf 134155988795496) (lf 7852679219) (lf 7852679219))) (node (node (lf 96217938911367) (lf 13087260748) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 783713200205316126) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 9445471630853560107016) (lf 53332287348761) (lf 53332287348761)) (lf 3514795)) (node (node (lf 47830836371463) (lf 774698304369164304) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548467) (lf 11274911784) (lf 1548467) (lf 1548467)) (node (lf 140752589668568) (lf 108861583835156) (lf 140752589668568) (lf 140752589668568)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 864780748316999696) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 8855247886883911794712) (lf 1466531) (lf 1466531)) (node (lf 14564253893) (lf 131953073193006) (lf 14564253893) (lf 14564253893)) (node (lf 1071986469458493610) (lf 140753327095916) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13624254603) (lf 94568939175980) (lf 13624254603) (lf 13624254603)) (node (lf 7181017131) (lf 864776894657511452) (lf 7181017131) (lf 7181017131)) (node (lf 64327403610133) (lf 12885934144) (lf 64327403610133) (lf 64327403610133)) (lf 134706416615604)) (node (node (lf 9731932296) (lf 15033720928) (lf 9731932296) (lf 9731932296)) (node (lf 134702591025317) (lf 1008893184392478750) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 81373255860236) (lf 778323) (lf 778323)) (lf 3375385)) (node (node (lf 963857191877664902) (lf 864770297587744784) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499741) (lf 8264925065921484406828) (lf 499741) (lf 499741)) (node (lf 1990851) (lf 7969732112650693017622) (lf 1990851) (lf 1990851)) (lf 3539285))) (node (node (node (lf 1543577607) (lf 89620398653464) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 963853888912982040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 116560312827956) (lf 1663051) (lf 1663051)) (node (lf 131957302050988) (lf 118758396592166) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 81000834017446539126980612) (lf 1008913530995081268) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 8855392004271011168284) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 131955623329876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1711438234930348092)) (node (node (lf 29139004465157) (lf 6641512492847125954576) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 116558836432926) (lf 65424633159703) (lf 65424633159703)) (node (lf 761941) (lf 118756651761676) (lf 761941) (lf 761941)) (lf 3195173)) (node (node (lf 84628054252196339615170568) (lf 954842294296150032) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8523341871) (lf 864785691555921964) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 101166076067876) (lf 15638241445) (lf 15638241445)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 864776894858919964) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 10201579544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966907023) (lf 117653516156982) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 129754720993336) (lf 1974385) (lf 1974385))) (node (node (lf 17043571204103) (lf 12885426211) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384938639) (lf 7822176178857304195102) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038389123694614) (lf 82472499068936) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8657969217)) (node (node (lf 99516339626117) (lf 8264843985735028801552) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703145) (lf 95668786282536) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321431) (lf 140747018862606) (lf 15101321431) (lf 15101321431)) (lf 3359031)) (node (node (lf 972878684850667656) (lf 7084261376612771282968) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 963864886713696300) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 1769560) (lf 16040927463) (lf 16040927463)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 104464276177038) (lf 783709901670432792) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026937276495052932) (lf 864786794422992942) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145189) (lf 127556637229126) (lf 16175145189) (lf 16175145189))) (node (node (lf 92919001325701) (lf 86866519416862) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 8264916049926136627228) (lf 101716168319113) (lf 101716168319113)) (node (lf 102158438002440724053245970) (lf 7896161332227578953792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 135255903092846) (lf 16577880275) (lf 16577880275))) (node (node (lf 6420178585566483398790) (lf 14228414548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509781) (lf 107761266884616) (lf 123709622509781) (lf 123709622509781)) (lf 3211529)) (node (node (lf 84023517546408279848181766) (lf 8855211853688846254096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466539) (lf 954855488435683368) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 9002839851673342902292) (lf 1892581) (lf 1892581)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 1080971122617221136) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338053) (lf 83567984427032) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564253833) (lf 98964502659124) (lf 14564253833) (lf 14564253833)) (node (lf 7584194661) (lf 9445480653445977653284) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 85770363125788) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726248130400632852) (lf 14362001484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69826975260759)) (node (node (lf 12013707411) (lf 123158389571680) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 864777994974527518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 101164465455116) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 31337759301653) (lf 79173293359120) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 7896017206044386557996) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 118757322850326) (lf 7852597349) (lf 7852597349)) (lf 3490135))) (node (node (node (lf 2617368583) (lf 954852741401444376) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 8855392002071987912728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996997) (lf 123157382692916) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574767) (lf 135251071254566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321394720901) (lf 13087703092) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 117658213859356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 1080981566769725526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093889002893308969022)) (node (node (lf 86321931657363) (lf 7822104113566684741648) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 963857190132301854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761885) (lf 140746884644876) (lf 761885) (lf 761885)) (lf 3457321)) (node (node (lf 101715094462613) (lf 9664708624) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 8855301941074556616748) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 140748495257636) (lf 16443547845) (lf 16443547845)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 954852741669879836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 7084261378811794538524) (lf 31338833174565) (lf 31338833174565)) (node (lf 122059348295822) (lf 963886874261880886) (lf 122059348295822) (lf 122059348295822)) (node (lf 8657969261) (lf 140749837434936) (lf 8657969261) (lf 8657969261))) (node (node (lf 9961448974183116652550) (lf 105564056043584) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071961176664260750) (lf 92369580261406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122610110881943) (lf 90169080578056) (lf 122610110881943) (lf 122610110881943)) (lf 17248944352)) (node (node (lf 7822122132367603810436) (lf 6198817656675055681552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105565532881064) (lf 98967321215016) (lf 105565532881064) (lf 105565532881064)) (node (lf 14967038111) (lf 135249460641806) (lf 14967038111) (lf 14967038111)) (lf 3391803)) (node (node (lf 1279072875734867988) (lf 86871619387416) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 140750441906360) (lf 131952938975276) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577847527) (lf 1998964) (lf 16577847527) (lf 16577847527)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 999903581552427150) (lf 8264925054926368129048) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12027736550504384708614) (lf 95665967956014) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110461608) (lf 127557845188696) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10268844169) (lf 10603749406) (lf 10268844169) (lf 10268844169)) (node (lf 828755251310133384) (lf 7895990175650529263644) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16309215443) (lf 8855401031261475225664) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 7305793459875714990136) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 14362632278) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 810734799445983262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 129751499767816) (lf 123709622509721) (lf 123709622509721)) (lf 3195149)) (node (node (lf 118208171548823) (lf 8264925050528321617936) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575917) (lf 1008898683964227624) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 91269531746326) (lf 1876131) (lf 1876131)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 10200989720) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637979273) (lf 105565196386356) (lf 15637979273) (lf 15637979273)) (node (lf 7315693645) (lf 129753378816036) (lf 7315693645) (lf 7315693645))) (node (node (lf 15944059559941) (lf 864786796906020910) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 8855301932278463594524) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 123153758814284) (lf 121510599237829) (lf 121510599237829)) (lf 69826975031351)) (node (node (lf 945853788350218387) (lf 131954482593904) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424645268) (lf 864777998329970718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 127552744914956) (lf 1728715) (lf 1728715)) (lf 3490077)) (node (node (lf 48932092846103) (lf 954842291477512208) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592311) (lf 810742499382820908) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 134150485868566) (lf 7315693637) (lf 7315693637)) (lf 3293529))) (node (node (node (lf 4765048839) (lf 10201096216) (lf 4765048839) (lf 4765048839)) (node (lf 56628540203047) (lf 8855401009271242670104) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315497029) (lf 105558217064502) (lf 7315497029) (lf 7315497029)) (node (lf 16175194347) (lf 7305793449980110340134) (lf 16175194347) (lf 16175194347))) (node (node (lf 6346382602072256233604) (lf 1597494) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1008892086894460956) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 15033417824) (lf 48934106587159) (lf 48934106587159)) (lf 2105473)) (node (node (lf 117108525670547) (lf 5829873768000938803216) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 10604232734) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160135106716) (lf 9076689873965052117004) (lf 123160135106716) (lf 123160135106716)) (lf 3359023)) (node (node (lf 101715094446217) (lf 7084252369413516525592) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806492703664705601592) (lf 1008900880974053420) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 118758396592166) (lf 7986815079) (lf 7986815079)) (lf 3260771))) (node (node (node (lf 9740061023700435124228) (lf 1080949679992365084) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 6346436651858344083484) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770662473870) (lf 1080981565829988406) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419347177) (lf 140750642741316) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387271) (lf 116553870311491) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 7084324430306089467934) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 107761266884616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 7822230220957885309060) (lf 711647911062257680) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864792845361676440) (lf 92367432892456) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8657838169) (lf 101165002326036) (lf 8657838169) (lf 8657838169)) (lf 3350935)) (node (node (lf 121506572181645) (lf 8855193843688383250456) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 108863999754296) (lf 15503777959) (lf 15503777959)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p31463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f827fbcef707b9107e1fd841e900704e42a0440f87f2103a3fec07104e51fae2e88f268fb7178420e472d821a009a20fc4e3083d1c7605785408c13189432544bb8e3a1fac304447d897615020cac46f0a81001e2f286210d821ff440188090efe1f6c3968595000e065223cc4790a7a11f23f9c7ff0fe51dd60ee8ff68e57206c3ba838a8e331cac3fa8718a0070edc19e50018ae2161a7ffc59308393c8e1158f229eaf08ac7ab44d98076029226ac4d50a6e13627fec3b305a53fee2ae82028f2317c430f40838f22202402f80829ff314fc27e4ff789f606aa195c32b064e0e627fac6210c893fce2e684449fe320243ed85949fdf08ac13840838f323e12040c01d01cd0006040800101053d3e0eb8f4e9fdb02dc0974feb8b86192a7f4c10702593f9e39c87449fcb11c409647e58fca1e427f1c1fd02f91416016850489ef17dc78385a90cd913ce27b84f30a81170e2d486ac8a0b0fe42e184ab081d140e281853b0a093f86256840e9fbf108c295471b8f961c6a7eec03902461b227b4c2211ed11c863ff87209fb7003c00581a6867f002c0d4433b867e0e3c19d4fd98aca0f4436c8fd79d9208427eac575084613f27e9c5590ade1622791c0751e453f460b3855d09a53f3e2b8858c9f9b1bc43728b9e835f06bc6bf81c31c0106be0e081c71b0506ae0d78017035537561b386b29b9f3f346e78dd50506380a6e7c2870512373a7e6cd0319fa0a1467b4fcb9c62375c18d8d889f9308a4021824e9f8f0f0c2b38f608d6728c41b68c3e836f1acc6c18e01036e369a359c6b31afe06fc6bd46b3838a06e46d146b18d4a2b42329c5590a461622327c6b30b361ac22ccc6530b32193a7e2c553018a3d8c3218fc3858e3f06409875d8fee1d727dfc47d08ea02cc08b4fbd8bb6095a7ddc0ab01bd3ee634985d70d5d3ede08580269f6b195423a4fb3826a06a27d8c5990cd93ebe0628ac88fd71dfc3f54fad826a05ea7d5c6250ca13ea605581169f3315d42a046c98156038a363c6c70b461b227bac2ff07163dd44054eef9dde15020afc15f1f3109ce11585fd04e53e9e1e98f349f4714d47d14fa58ae216247d1c53908e93e862008559082d16462bc821a8b1f164429a858e9f3f0d4c7cec81f0ee720143b94f9b8802175c20b855d099a08127ccc55d04093e5e16a82dd056a0382798c3d71e613e562b985889f2702ac0704f9189361a727c7c22d056a009a7c6cec506ea05d27c5c3d307d93e26080812c9f0f00642da4f858bda10761fd841c8ff71fd43fd4f838ae211da7c0c06301d11f9640487168ea71d4c3f247a78f961e9a7bfc7970f413df615982f0896712cc40887ad900a1eb27bdc5b50d2e15027bcc57b0df93dde2f7861e9eeb206c3ba480d87820f7a366c5570d9a1c2e406870b0f9e1602366c5570d993dce1fc840c8f2f201c3cb4f719b9a37c413d8dd88477088411d4f6f87f216e42064f6d8ae216227b5c6950a813da618a85bb006608f2074c2b30162045a072c0e5001a03a27b0cf610b013d9e1e4818304213d961e08f529ec70eb432186d09ec30f8c7afc7d30faa1e2266eccdb0dc2337a652ccdd19521b846524cdd8dde1b9466e417f8b0212bc0fb417982f2003c0bf43f7845200f42ec832f052e09521fac3f7071a0fd27aec6db1eb720643e64733900a1cca7acc4c90a553d5e2fa82709eab172c30f4f5387460f8a7a8ceb51596031454c4f4f826a06b27a6c5d3082d1eee3dd874f90121d3a3dec13707311ede3fa87bc8e871edc3a14f4b8486009a79ccf390e853d2632a82f69e8f17f41384f45845609ca7a1c13b034d3d0609a81a69e7f156c75d4f3d822a0bda79dc3bb07cd3ce640d87cc9e6f05c40af802682d7056c0b580269e6b0acc17b43e78aba0f9a799c3751e013cc62bc811504393cbe11585ff04e53cb61da83f29e570ecc1f74f2994de0dd45d247298fea1ca23f7c7ff0fdd3c9e34986ac9e4b20243c84f238bfe09c23d8c81b0f613c8639c87ce8eb7203c3ad4f1f9d9e1f3a3dbc81b10151ed63ea87b68e1b1c343da4f1d876a081a78dc3b31df13c663c888090f753c5e3b688050e753c561598ef09e271e4440487e69e231db440288109e1f0acc1794f0d8b2e1b12785c70f10293c2605b86311df13c1e2fb86c49e0b01ec67d4ee787563b9a781c81910153c061d983ec9dff0dd41f64efd86e23b0a77dc22d045e0e6277cc2b305b13b661df8ed89def1e0c39cc80f0e713bd677083de9de70de46f44ef184820edc1694eef827a086a776c405080e1502775c49509d93ba60a0869f09a53b9e2ab863b0da13b9615983b707313b8e2ab81f69dc33b3c3c14edf877205941024edd840e080c1dc817a9db7096c6ec4ed985fe0d4a76bc5570d9d3b560b681f08ea7201c3a947d9904a1e2e1ef87118e221e2a380c7010fb21652410c8210ec71fdc3b1475f90361d7a769c135004d3b4624c84d29d9f203c4064ecd8f023b2e40d87429d93208c3a5c7d50e95206640d88189d8f02dc16c4ec586de3b0e1d883ec9d830edc16a4ebf87c63af640c881b0f013aee1dd82069d730f0475bc3a107c603043c481f90e1f1c3c39f47258e72203c3924eb59d6a2f8406189989d6b030406689c487cf059c10243e587ce0e041f24eb38a960e840fb4eb18ace0f0c1084eaf814607c2756c45308e9) (ReplayFast.packedGroup 6 0x423c3528741102e441a88fc5530da144762ad8f6ca2370ec41f85119876242627a4c0eb1e91445e3958759058944561c18350a22701c4135511184b60b92188c31103f5443e788831ea21b156c7e750858ab242123b5c3210e561daa885c2ab058d442617f8233063d441e32185530da53d8e2a98f62a20b1a9486e51038cce041c23d51018ade163287fc7ad096d43a622a90e8a1fb1c1c3e050fb8c92191c2da50f9878a1b6287bc3a90d4a1b3a276d07f09d943d61208305066943ce1dd80db0402055c0b18085013a3e3c86850eb81b243aa878c6df0b1d43be1208334a1db195c36d50eb81a6009a874c0fb0169439e37c858ea1cb3bd436750e387be438677086d0a1bf156c79f8205008203540ab8026a1bb0ea485386cea1b71dcc3a350d98bf209b286bc55b04093fc67f88798a1a70eec869449d893a04fa86ac2791ca11ebe3a087aea1a7156c83e50d181b6080416c82d302c64332867c2d3219b175412a50cb86ea022c0f750c9875e155c31886d0a18f090419b50c587664262861c49909fd430621585b4a17f1a7c19c50bd8a3e3db285dc141067142e62ac90b78a4a3db285ac06d004d41e62cd9078a167156c858c6f51f9d422e1eb908aa15f0f4436c8ec9042542b61ba8f22a1571afc66a50a9829207da853cf110641429619e90a3872e0b52850c3ed213f0e5416a509d82e6081284dd07f0db942661e983f2a12f12e42a050958ab63dba849c6bf0db1424617f872aa10b15bc842508f874a1534066908d82a607ea845c1030fc542262ac858aa10f0dd41fa50858a2e162a841c5f504d9420639881c8a0ff1ed4411507d81b6081a398c7390e6141ee16982b70c9541e62d4864aa0ef13243275075808e093a128c5cf04a141ce2ad8f1ca0e3156c103506f8e4e1d22836c5cf20d700f41294ed380d63b4a177c06d05dd182e021812e88fb01b423e45e38bc6182a834c04304a54176023905ca0cf15dc10e4fe380823f8a832c0711fdd418e2ed804b082d12ee2f0802b0b7612ea830c2bd073118b631682bc89eb04d4196817a897712ec03f44f189ea13c42a0505f85960e620cac46b0329417614c85cf20b70cb412a50598b8e3dca7abc0711ead415e2ff826ea0ab0ee4100479b8f5a1e6a829c5d904a941461db8ef8a09f066c09f504d8b9e094a7ccc4991f31412e2ac84d1209314ec2c450478bb60952822c3b307da410e1ca82d8a083176c1294f138b723c4a81fc06503b2029281ec03d049d40ee2ba84fc8ee31dc41a94fb393a2274c28589cc85df0bbc261c5f91e890b7609a82dd1f6511f617787d2883f130c23e405d80ba107a407c03108c2203a3b3c2c90eba1d9a81cc5810ef21f3a407c48d0f461e847928797101d40de28789d0899b133420b5035883211e2819c5a10c9502b631680ad057940c63818461204940be22b877c9e273f847898604a05b0f541f9502b94d6143c66a47c987aa1f22814c5591ed9409e2f785c90cf2187a812c60f0919408e2e4861ea04312044ea501fa01a4002805c5b70c0920060b0813e8e0700c440040f78e0603da7ffc66708f13f1629e858c9edf0ed410247dd87aa085a057c0af01c11e96182813e8e431f7471c47038e421c0a3c9c53d0b11183e3d287928c1b1d3429945938c1e164c3064ed98ae608626eacb3306ba2c9240dc5790431203e7ff8f72901301940d64807801e06b2402cf851efe123a400c4611edd1ffe29d853f08ed1fde06880268feb1bd41fa47e38ae608723f0c55b0772081a3efc55b04051f7671e827f1c651f567b6857120291f4e2fc826e8f9715647e747298e5200223e4c57904391f1e7b68571201505fe2a5817e8bfb17f4362440d87f210323e2c3ad1f8908fe1ed8dd48443088411f423d844208f2205c3f908151e361ad8ed888430fec210474d8f1a1d323a0c78d0e811dee3ea877a80c31f54030477f8faa1f4a39ac7d50e690c0e3bf83028e131dfc38447778f961dda383c7cb0e0d1efe3e587be8f3f1fdc3cf47578fee1d5a393c7f70e4d1db6402876c8eab20143aa4779901e1de2389c80f0e251df640d877c8edf206c3b747058fea1c123e1c7f510011e963ff87a48e3f202438f4451900e114237fc8070dfd16563f185948f831f842ca47a98fbe16523cec7dd0b2914ce3e485328f371f14299477d8f8214ca3bdc7c70a651de63e18532892f1ea424b44518f3611423bbc79d08a10e2e3be838a8ed31de41c547678ef60e2a389c77707150c0e3b483028e0b1d9c18140618e260182004c70500111c0e38180088dff1bfc00447078e0e0022384c709001140762ad8f94a037145c7e94fbd84523ef27c2c05f1f093da61428f689e030f4c7804f4d88023d3215ec22d057909be115826e84db08ac13642578452095a12ac22904a90946114825084a708a4129426b845609aa20bc401082d0c2e117830a894b101c252424f8452093a76bc3af1dad40660388f469e5f01d47975017893213f23a9c199004d0b7607c802684c7178c111875304c50b5e16b839105b9405629c847aa027199c3404fe1806a3f82808c1070255403e01f8442a01b14d4805c53908ed1cfe39f838b0faa1df2138c067045617e4138440d8062031420650098c4a3ab23a9c7530c15401e29f8506a00b08ac2fe826c9e8f08ac7a347ab901e1eaa7f0c3f90b72)) (q (ReplayFast.packedGroup 6 0xedc324824d05b54a2e2868ccca5131ab419c528782ba05bc01352858d5a0cea8f9c61d23e54a0e642836314cd4a0677b83e2a4ff3b341f1527d8676410426a527b9d9a084a93cc3c107862c5a93bd17d043549d631282d4a4e710dc23b527184b6392a937c0b7236549b61cb8391066d04260848026a4d705640134eef84363bbc0d65269860e1a72495c3370672011c12947358e6a1e22494c929125616d2933c63b17bd49962a98557159118be229862e86930c14013420d85ca0d2410652638a7e11d2930c2f324b20bda92fc045089949761029257040d496e021904ca48f0f049234f4780da3d1a92cc06d1fdd495e02080e2a4ab081c10280410d91494e77b83e4a4a3359c927cb8518263194926d1331db5492e69a811b1acd49260748fa91de1491e1df8c08a48b047c69a5243860e0e62920c0f1042548fe0c8820ca47b104435585dca47730ac0788b58a47347f419e523787323bec15b85b4891b10142465223876e488a91ac24d05ad48ce4078f66a4633b341ee522f808a105a916c01d035948ae033826aa453046c6ab522787120b9a26bc49b09ad489605882bca4470b54910c3250731487e0b98208a3c315748f051fb8c8647ea90ec3bf1de9486e76b81410d3e13528a5c527229548662b58212a42f0f0c109521581e2484e0c1820ca4230e8c7b187c5102e0e1c907c71107c548363ae910aa41706040f5509d87724272904c191240f15ac1085205876e09048db833ca23f18e488f52038aae4582900cee70aae3c2c8b051ff86da0f928fec39705b547ee06282c6a3f3190c6a051f78cbe198c2da51f5877208128f9c0a306ad47c62ba847aa38f0edc12691b985660b52332c4230a05198633086650b6943ce8e890f28a5b15c48e344578a5a115a8c1c3a3230543b61e790eca353158c8dc51658b8a46a28abc49922c903fe07f9156a31315ac8c450af8ada42ba854c3a72151431e1db90c689770a1c25d51ef827606b224bc3ff092d0c0e11383028e0b089c382477787fa1dda228c3fd08a1461e1d59186a3bb15b48ee50938796424a8d9c3af2365416601b9058a1ef153c87b5107875a441a83ec3bb20f942762ae909ca3db0f543f151eb876a0f9a8eac57923a9095e2ea8256899b175c266504180964102836c29b20d93ef60258fbca3cf0f44765881923cd47a61ea916ea3cf15b48ee82110d6a060428051878aaa461a8f2c5551fee461a2c5c5730a4a162a8f1c55507c23bdc8c351e1840a081c0558f3682e305c410451df902e1c447b251dd87a21b6285fc3af0aae1ce476781f7217e3b5a8edc54f02960ebc0fb50938ad2424a8ecc55122c1475e2b68ecb103208441a386d8a36315548d851d587ae045410f51d38dd615942c050df8776437a8e8c0db224d099e13386651e1d473e2b1854b0b01473640c86d706961caa8e5c395071a0b528e4c36107c9471e23d85390b0d47161dc83e682ab02a40178154a38715ac0c28210a383041409351bf8ae61bd42c651bd8af246ee082821c9eb716047ad86d8a373142c77551b7872e0e3c12082d4a16b0bcc17b80ab216946d61db90a3066d46ce2ab81f8a35f46bc23d51b1818607e28d7cfa900de11d27f1c6310d050d5e12082a686830efc15583dd07160d04172425780860b4412b435586ae0e141aa4081808207f40408fe2899b012426651ad80ca04d40ea81aca35706140c38b329fd717447f551a9863608f2131c34304c53e1e03581b092cb006c7c340318b9200c24a7d1a9129e052c4b251a982a605344a451a580864692067c5c9019d469e0ea80a4a34b17541688252a3473f6c81f519d8ada084a82bd19d0c093ad62ab83af0da1203e76683e080eb01d482b47298f060f7238fceb512e505563948154891b100c23a400388c2000a067c67f0c3d00c631286790c95000e018848d101e1e8c001871f019d46862fa82950c3d467e2d48650a33b1f9c79287028977014c25d44498802100c224519b84960b4a8ccc5a10ca1465e3728c5ca32b40947b947e59ee61f9403f51938ace459a8c8c5f504dd463e30e8446a31b0f0c1f0518b886610c41515189830a083a8c3c0cd03f146160b6837303d9460e378854921c5460621181151ffd18ae3158540a2ff152c854517d83460694013517b8aca152c3bc517989321464268517785720bda8bac5630aca328a8b9c54b22c145c62bb819f043145be2bb819f043545b62a5916122d73c842c051698a7e14f4280516784263ce679c8580a2cb146c8a5447f90323b2c1e8912d04261954075847ea00f15d4803847ea2c712642ba84230a323f667ea84ff0d6a06047ec5161875603040fc515f8aca159c59f515d820210b423c515b8ca21a028acc0b701d604aa8abc087025945560b2833aa2a714d429c9102a2170e7c88543239e220c8a298c09d025d115e298845709690be62ba842d08fd0bd617c839505e945460b38ffaa24f0ee4893514f820e199c17b514d81d608528a5c16709a1452636f8fcea28f173c12b51458ab63b7a8a1cebd0db1450607587d4a27f1bd42c7513d8ade162a89dc2ab0f8944e63528320a26f128409f513587a63bfa899c06d04d544c67918478a1ff43fc408512f8cae44b61e8856d0db544ae3b6831ea253115405a512782ca0802892c5d504a542fe0a090bea2470f4c77e51218756) (ReplayFast.packedGroup 6 0xaac3ae82c2a6234c5c67e8ddb0502380a97fc1810399494677b83e08e631cc40e942fb8aa20bea927cfa900163e4a86acd7700724bfa71ecc65170a304c92792511db603c41358b3b1c67067440d4287850e38f486a8d1c850f4ae414082871c6519ae2a883a105f7052c0fb4269a25219ac013826905f54c363358fef05e12ebe5d78ca6a61333ec99c807b143d4be66928e5904f2390a166c3b7064a0b3295ccd0d04f6344294ac41720c60114169519b876e092c98450b5a62232123ccc5f1262a1b1216dd2f90f320b6c1e98ca69faf14f406a80b49ae70ebc8d84d718cce0bd2674cfb7103531c61d78ee2965f109423c42dba5f2329c3cc82db06de0fa46fd8cdd165e09b486c85f50d092cbe16d837118560dbc5ce933905b60dc41b7879907aa2e741ca811900f2466c6b88c8485b73b943cc82db1e5e0f541ca83b702322cbc12082d507ea19fc33d82a71fae11e2597c79905b60f549158ce885b71e641ca83b71dca0b6c12082d50e4f0a8433f83f485b73b943cc83d5077a0e4c1db90b518122dec5978c8701e249043a287490e721c9c94a930d05b605941008de91bb202dc13e812085b72dec1ca83b7023228ec03d8121016e0b6c90f841718e2118468b8d7300c6466a94acab3075e4a52924d0fb0c5f18bc2da50b5973a3b6c6154fd780c64922772c6f707e9358e36f83f493e70f442b68fd722591e6698583b707e627cc6b1932504561e6415983b7266a4ae42d285f91dca42d4169832d04014ae66b192b90f3127ce99d8d6306de0dc4992879905660edc08c83f30dbe4cf42fc82691f4e466c0758b9d1e0a27cc9968a68a67b0edc3cc8d6307e64ae61b782b32572498299dcf310f31466e1db8d7723354cb61e8919d0e8a48ec56e5325876e0fcc3cc8f0f2573199c37b523b875e4ae28cdd19b0149358e7808799a5f24c943cc8ca706e20dbc135913300e24c046428a6724762d640c18d628f334be43cc8ca69ae330ac91d825b258e018c6b852e380f64b1c0328063042d4b1e12d8d1093fb205c36942cd859a0e623ccd32506de0dc43cc932d267627f46048a1f25c62c5a4fec9fd00c6359c96380f11db62cba99dc06500d64cf2996c3b706de0dc408c933f265a4cec16980e924954cee08c8fa91aee4cec5b68c09143e2c5c03d818319dd4cb61b8836f267e046412580a5265a27f699c89fd16f64b8c579533f82323f6c0d380a5003a045c99ed32d26774ce49638d668f331e642bc9336a6733b6c7828a3aa66f086c035821ca66b0edc0b780dd04014cc60528d7700760802802c32d20be08023ccc591200a4c941b783710f324cc2999c80b1032424a998cdd919f6373413c8b9c8f330afc1868119014a003c014803f035a108c110cdd91b9a37ac6f68f850b8e1e643a78220a00b4c9408c836f06e2092c052900526594cbe6ec8d6705c637d2996cb6d1e0a287a802c119264a0dbc1b8824b014a33ec5ce8edb00f628ea6bbc039014933a612c826d200a09ac89985f500e235dc91d8ce89aef2dec9638d631ad20d1c6bb4d758d5a0cda674cce91ad20a246ba532b80ca069a994c0e91f520b62993c4230aea11d2992d2f9076e0fb465352e18d5a0cf296ac57525a93e767ce92e0a64720748495321879a1b8497d531f80c602940068116a63b3f6c03280a4a63712942a053198ad60f4484981911fad33e667c828304fa372a67cccf904ee33da98bd31704fe09f468153179bc20a2467c53158b36187a840c3af21023b8a989c76f0e6d4c461b28a66a61f05040f64e379cba344c1418e36a5af15e410d92d704394c361db824b02de0cd2985d2f9194d4c2601c82d2a60f1ad436e5305849a46d2138c2f704e20bc2981c0671fdd4c06135913300e2085a97fc01501c14bf615382a100ce09ca261c06709854bee32b92411d9244b297cc3db25914bde35a86550dad4bd625786cea41f483c40b52f38ad243b2978c32d05a53cf61598f3ca38f19248e34f3d87ae3cf2775c50d1dd5487e2ae921ea5cf436497352ef8ada3d9a976c55308c61b42975d00521b23cbc135913300e2401a974c7ff09fd4b9e797913308f14b961df836307c14b8e0c18da0a5c3061c35f8354a5bf0e8c3674baf94ce0db45ce4b05960a49045d74f3d8cce3cf296ec6b523b94b6e7db821ca5b3090416b52d783323eda15dc2bb0c5d4b5693184fea5a7108c22252d1a50246c2967c0c11a69091e123833a841b03c410652cd874246c2965c6fb1bf54b2666f86fb0dca37ea963cb6d01e22bca962c1dd04354b0e37d8684a583108c23c52bf9e46140a95ec22f06914ace1e292b29e9344b47a4919ca3ab067c8ea52bb9e1646ca95ccecf0e72155c8d986d1016e18c482852b78a863b7a95ac2b707310836765875f041a1caa920c56d24814ace405881723ae1e2a3a9c19d0ea54ac69408ee2a55f1d0c369449d833212727dbc1111f6d4ab612086310d3e46d27e8c51b09323f42955c2a905a94aa62ab86d0a54f0f3410952a580861b22396c1130e593b961828ee4a547155c1d7929d03ed043e29081ee8213043c08452a184620cd294fc0f1079a48626b4cd692266376a94ecf0b1dad442e885929b8eba1cf294ccefb0b694a5e5ce836119094a5655991b118e14a4e1258f92a5233ea400586c8a51f3ab423c810b05794a3634f86ce85b7))) (q (q (ReplayFast.packedGroup 6 0x15741dd80dd02e14bee1e792fb16b14ece3528ccca7630f542c841978796065a920c3cf248136260a58d88a75f08cc6e646d785c639622f5c57523cd17a62f485eb0dad4eb62298540a75710b403b53a987461b42853c0450d913e6685393a29ef715747cc4e339f6e38cc01345fb8bf63dea9d3c3c907a2321a9d2c2ab074a1c4a9d1c3a90da54e862cb85d516b50c861af8320a4cf003400e817a99bb33746fd4cbb876a40b25f8cbf10c72499a5f8ccbb17e14e7e2938eae848b0914150539d803e006408b435386be0d4a9b6c63105ad42461e390909e2f3c5c8545139875e4db234dc3a726e23c5c89c430b8d361284185539b8dbe43129a9cca726a6321295cc3d125710c7e17f831ea02b14d480a46978d8e1a5c27f4935878a24d29ccc4a30d394e5e3c586daa6034c04642539586120e629c9c01d001e0382968c01d01c1437624d84d2960b1a942a7814d21b9065e2b48b0483270e849684005832e00140c953918846112a9c7d3711e1643da3c5c3af0f154e361b4925121514e2e1218097054d1e2e40e882505da1e2a9c4c22904560a829c3c03901c14e162cb866c9dff0f5477f5383830e3e7a9c0c3d526ff0ecc1f9535386b6315a895c3bf078a321a3b4d12b0ed13b8e34986c487134d4c39d42ed875e3b8a106c2ed04190c3e1c4830f05853e7e1e586bf1f3e424a9bec145029e1c2236ac6550d6a1b527a4c5d51e914dee02193798b9e09527a4c03d04a90bae1598f09103a1d147a442e985d60e1c17453778422139436c53758b96187c2d186ae9dc71ce47678ee306323b5a89cc15322714dce2fa9258a6e30e9c2a8815303ed44162ab815322094dbe1df83e09e130ebc2ab87391d9e3c227a4c3d11e914db66b98f0b223d48261e492089e1346cc78486d0a6d7012c82353698e761db418e53678eda1d1a9b2c5cb0d5d4d7e1e983eea69b205438790a8a61b003c00b80a493fb155c1d789fd23654c2e0218041066935ae680811d1ad54c266428cdf26031afc66952e99fce461a964c11d19f50b161cf82c4900f468c40380e2a3af187415342c7873e0b1a8d1c0150016038a8cec3cb23ae1cda898c56d07a208426b8c3d123ad304e1e8919c85b718442128446805300a479882da96f72cec01e8334956705945a2912685b74c2c6428b5922622acc16d8b7b19b618ec9ab4b7b85b60dbc1b88a0d23462d8a559c36f06e20ec401482db02322fcc9648b7b19f62acc998806700c635c2559cb7b19f604645598c13259d4b261b8836f16b22e7453391a38232060c03d8da1234633ea941d283194d44c6898930aa5730f8476692eea26300a486dc3b11f15344e13f8d129977190c65d503f877e0f727e0c5cf0b960cea7d7c4231c7b15d49744d478caa03ac17a4d03a2620bd249ac7d90db523a647486e5126932a615c912898cb08b411582f286a3436c1a84b3b866a4d641294b179f820b22582c6bf0db91c8e40c87230f8b1954896472387923b2c40c919d069a03ac39582a905ed18b6206807105e10d361e5856d23ba0d3410844898082010c19d440da61a0bda110d2b91a0500a601483b1261500a6014930a841b02c43164029841a0b6c3e2837106de1c8c1ea8b050a6a4cdc135802900f23192014c20d0e460b6c3e2837106de2c1429a8d35061a0f5499b826b043604641f98cfb0dee40fc337800f005200f401f81ad1b9a37ac21185c704421034230860f09112c161038d3518563ebc58b472385b61c8c9a68bf2841b02dc1068b05261614d49af87c502320dbc1ea8b3b266e09ac632d30917392c16582930a982735dc01c801501bd2c1605b820d160a47d40b7815d07aa3bec96d4b7b947601ec5bd4b0585b61f1405b820d26be0dbc5824b3b8b2201946bb4b1787aa2f245b193011db52c166a38bf2841b0b6c3918e3d25c62c5c93c820d16092c5e6098bd518ca32a459d932d05560eb458b4e3d8f8a4b241b98e3c8e470b6c3e2837106de30ac5f98a6705560eb43914faf81823eba9b1c61d0d094b8e66f86e5194d351e1ea811918562b745338c85173a4c04060807b04b64b8c6a38d771a214d863498f0d0d594d7e3e2837126154d3e9a78478a5b715e477692daa6bb0e7c1f1535b8e8e4d4e39981cca1830ce49ac8f6b0d5941a623d847908a64302604c5690d7e424c2868495030e13b25a2d35920d20cd258bc0f1248242bc3a287490e261d8c1a582e4841b49e41cf83e30f023b2c9088b17055608345a24b17962e30b450f92ef18111c8e3918b588f8b4d4c36f82db17e630ac15587c519794d6619a85d906714d5e2cc8df2a6ab1ad4283535387ea4b241fa8ca6a6a30ee40b7833b008608029a7c07303594d360628cbc960b2f545fa83a321fa3b34582534b9d9646229a4c3370baa24aa5adc2a1054e019c7a2472381e22d6c1068b9d0e4601ec090506fa0de048294dd29b058d091e0b48246a1fb0f1437283e284bf097c12e90fca68f01ac0d3534582c20ce29a1c2ab05854d0603180a4839301ec0e4533f9f52002c7dd533d9dc23b5a99dc45f20b14ce61ea821c9d870f54761532d878e0f3c643420d9d9608349208c86a62f2064979529da53a480a830c3d51df939461428e5093fb1d044fe4b5b879a0f3c5ad40b38166114c8304d69a62e380c6b4828119f94c9639b83cf1d96490298ac73d0182) (ReplayFast.packedGroup 6 0x515436683b70b52393c36f867f0c22185c2f39259072a3e4c16c52598af6516492c83b707da3bf47879449876e4ca400d80eb0af63e4c20b8f97248a1114192832f0a1214ac91b849f24d21ad42a4944913ad51662bc810b07aa086c2468efd28b2105c0d1852b0889419655a931915ad1a262b28f5b0b020f3c1e587cf217e2a722f3c6170c2219fca2a86cd0b52393c7d180eb0dbe15ec76f84170a921114284852b0aea4c9c2468ead0a7e11548fa815d28b2179c1de83d3268e141c35a9449232641944c245e7a4b20edc1f68c6506621a242f35459876e04441ea8f8f06912dc65b893f115f151262b28f5b215e0f3c1e58b0ea8470f34606506589062d2a7ddd19311411b362d48e4f0d9a111c7a686810d9b16a48328fbb1c9e03ac36f8617082e1114284924528aa0ec44b9944906e23bf41c983d51256508c34f86cca8930ec428480eb0af614ac4eb8575264e123422a9423022a04441ea92bd0165508e2b28549289147961d591e4a0cb0ee42d48e4f1f461b2410348ad99b2142c66845a99c9e15ec00585a9076e092c45684470896011420a804905a60e5c1ca80e9067a0cd42bc8475258a14fc29586810fd61ab428385a320ca49148adcf71131922b62d4824b1c9e22b436f867f05ae01142228509284615244b9915b13ad508e2a48483159633148adc5650b024aa43e745a98af6393ca11844708961054024804b28aa456c2d484530d5a4c9c19d83710a55508e2bd8e4f0022004c33f86110c2e516415d85b5060e1bec1d8945b08760124025833d066a1a5479383711faa508aa2dc57b1c9e19fc308861728b20aec37d83d3115a152400980110b6a045407586df088a142477e8fdb0a5615d424f850701ca1ad492289d70aca3d6c85783cb12f951262c087cd0f9e3b2c39c8c1328911b364c2899b138e159c36654598022004c006857908ea3ab42da83070df60ec41ea80b2915b3e8c0b791f4914f15947ad4891915a229c44893191149513e1dc816f008a0802727d44f08de11aca2a83711c9e19fc77e83d507a646bc9228f23282f4c444c64e4f87620dc46ba842300de100c340843506e207c4a0b94329c7738ec72782791a35515e9cc85b4a33f166c8cf54558af61beaa29c45f0b7e4652a28c3b9257a0ce419b8229250d513e2bd8fdf0846508a9a5c567232616041e883c90f9a320c9a58a408ffb1ff427e544d830248829cfc37302da4e7aa25c2b305a550ae114942aa89326644af918712fd511e0618a70a88b4c2c073544395fe461c53b4801860a2002a20cdf11bb209fc6f4543f8b3e16b4328504f860a413a8ccc597233150f635490fa9e7306ac09f420f8ace3ce4107543b87860f8aa1cd0371bdd50de3548f90a12f11342088650801b00340058116a06f40dc4ad44c18982425a129c33b06720edc12953458d524d1291bc3b7246d50d634f92de99f333e46f4543383e207bc0ac81b0a8631ce4a16542f8e7207e2a16cc9317b2461c56049fd8c8627f270fc0a10259377e70f8ddf04fe3802935c04124d550ae115829ea853187415382a520c60b6c7a25427899a0cda852c3b721493fe67fc8474a84b3b3c9d45423a82a37ba917c5d3245d50861c9838d0679507e182833ca83b04bc917844495db2cf45768af6a83737cc6f5845f169101360b4804c8d9b190c366541987824f62673cce719c7046c08e8ce299cf34b408f8ce6a5934b246b352218ace3ce41084329878649ea131c3292441016e02d8262a82f05a40ac8fb6a4730edc0228049247150569f18a610a162962922d24519f54fb69f68ca098cb16d4632939c9fe305640b4872c9f0b0c140ac813e8bcf37cc6ec8df71bea37b41fd85e71f0a088c31085bd1fe1504e13b8dcc86933bec1a48398a823108c7d9c57b1f65503e1e19400a81b168c2cb86ac9aeb08a41178d74a41f0e8c90792dea81727dc2888b4ea8132d542858b4ea7df0f0c1e093eea80f2d24a02c483130535d62d8859f1ae9500e765878128030e8c1f053ffa0c611329fec97909062c029fdcecb0f023d4a9fccecf1ec54fde6a782c11c7548961dc85a9244a490a9facf6316112bb61b08b3292ef2bb42418976a7e7292c2888c9aa7e30f348c953ef877e2c3a9f6c50b19354fae06d812ea7d314dc09f53e78ace0f0c8b3498786da0d8c4c3469386721a4c944d35925114f962418c92a7c7143c2888cc8a7c3143c650522d802a48b29efc55d20f94f7629b869ca7b704148b853d9a30e3bdc9ae536d813a04b2866c2d9008e4332913d2ef0e921d8c32b825b244e4db29ebc37b07e94f469758dd8a6cf054c9b49370863b0bfc1d3814925de4d9c18e536d87a2060c9e84fb19eee17bc7d852a9875e1ce476791b3255202dc9b653d5830a4d6c8e153d3a1da3c0c88f51bb8af20f548dd53d186a24bba3b0c6570ada0bfc1e593a5055620743a287610dba08441a782e6a79f3c0c36853cd85fe4e929e5cfc920ea08022ecc5d90d5d455e2ae9156a77f1574103539da73a4efc2da4f87a7823e1a6edcddb069e368a9a3d3c1268d4f2606e93c782c608029e2c3791c0d4f0e01e80a4a783007400b8116a77f25940108116a77b11c4221508d874e154484653bb9dc22032410c82105d14ee60c88f9ea4ef15dc93b53b787262d12175c3b307a60baa8b4d16923e14ed61408e5882e3)) (q (ReplayFast.packedGroup 6 0x401616686670cfa13cc106811106e2142436f92c9200a0d5c86c94169d8f0f0c8e14aeb8e7246cc05b83b705b20e5c85f45a9a17e46cc1cb8ec6859b15ec37d8aeb22b616a42798509041a044436f857b06de0fa423c86811a063f7c03a909d25920b32354c3070d521a72166d005131a0b347b8500592d6260c802856722d52b9e98882a515cd13062608338a2b715ec95a8aeb8af62bac37d4f5b8ace0f447ad5005933225cc8c389c495d716a457582a502220ec41f68e4f08f12bae2bd86fb0b52044486d847900ea4c44573d2c9131925e65738f6515d5259607892a68b5313cc08884351f2113ce08884f30b5219f49648def200a3b544b245a989e625e42d45005a822112a279c111200a15ec95a811109e540162258f918cfa11e2777c57509fd3196266926c92f307c40ac816903de3b54106811108f2100c0399455076235d4013845523e250ca355c5d320c6105c2e192588c5f08bc1cb83070c5d16a608885a88d2f406427e45a988f213ce6f792c9084640da26bc5b5056e492225fc3ab03ed11962328dea8893115423b432787260e3419b420d8af204442bd821d07aa1bea0ffc01d001e038a088c4490cce11c4331865f08e608340ff81110cf642741db932900d61aac00687ab1f2e0e5c126939d1f221a5c28c86c6822308341db945507aa0fb4224847328aa0f541b881ff022211c4236867d0896111c28c84bf1ddd07fe10683b70892198c333867d0cf651540ff8327208a02ac26b4409827205da193c1ff08e611c423686df06e20fa4193800d076e3e5c1269448864f0dc410d81110af6157c77784f3089507fe1db847103fe0fb41ca85a905a907fe2a483b708e611c423680eb0dbe0fa41b79005266a0bbc16b8c6512f242940a081ff0a82124c22584470a12102419350dda25a1b6c4bd83c712f90c9e7b88b710aca16043e683270f9d31967cd844695df08a4a334979a66a0edc80282d505ae4294116815d03fe4b6a3d5c3b705aa4a4c16c46ab8d561aa49ce44c78a4e112a262c44b088e131c262840108264af419c420d841a1124333867d28aa0ec41f682ef07aa0a949889291248a2632193c47f0f5612d4577420da8aa0fa41d88449064e083484e84710cfa490c0729245088e1004208883b23ed0c9e224820d08e219f4a2a83b107d20dbc177832701ca49148ad85a9a0c6111a193c399064e111c8538200889311242bd89790df63c044bc85a918ca112486e867f06ae42749279133248a505a86ec9790b523194224857b0df64274927904492f325e4224857b2147436c37d49798b52427463290a312f20034224945507620fb41c9921f16764d240b684c921b9487e152806d28b9428e34089798b524274632933f248a03ac36f89790b52427463284491daa50da761c575091931962248ec328a90586007830502c22cea300c3b9243d135e070824b21464c2a224c6010b524274a2a837106de0fa41d886df09ae1a042248c650a92142407585192696260c92280ab249e0384167841305b64982632c5a90c0251541d8837107d2135c2248509213a1b7c075854901ca4914a31899928c2033469a44498d0250e4323864908961124037842501d2490c6325439a13a437607292451bde25969c8903689af51541f48371076216a4300909d0dbe19fca1c90dd28da003492793291f2e0b64037824d065e0cb415b8fa30c2210ec26b8964a1bb4274a36800d26523e5c00d806f049a0c94197832d1f46184486e9236a87303ac0729437248a25e6284854912f150de07292450c2237bc81b85750932108c86184fd1f4601ac7a08ee309a525ae2a5854712d518062bd8601256b0dc437d528f99f637c41408dd88c0304542bc85a90af6123494786fb07d20dbc10d913328ae50e433f8600a3df0c1ca1b46018c920edc08885190d8e06b47a791ef0046180495a943c8c03109430054398af616a494786fb0af20fa410d848d213a50e2a2bc5790af616a494786fb07d2086c246909d28ae19fc32483b70222112c2128423256a06b47a791ef004650f6a1e833ca8af15e424694398d020edc3088617256a0b5c7cb82d500820e5c85286a9246d4ad61db810b0452092c192832f22fa3edc95a86c728ad4a3e2d4945507620fa41b7928f287215e410d81110a3206b4a2c8f4f23de003c235912509820cf2a1cd28f28aa0fa41d885a90d0210d428c9458a51f51542bc83e907621234088810b0b524a3c33f9097889a425c209862906914a3ea2a811507d20ec42d4909d0d02039492294390c2215e424c84231faa4a3c92186c4a3c70eac8f15473880e51c62d785a50d8a13f2802c3b7064a4012a37d287040951b61db810d0566414416a804301c151ae20385af0b4a1b142835469874207e2a33c22d05a943f61d190fc89131224364545d854a1a048cc8f44a09f12848274979a8c2518ca32897928ba266aa32d1870e82205c7b1546392fe51744e3546192ea51744af545f8a8e15144df545d87a2464a931d2630a0d170e2e885c30ca1516e2e585cf066d51662bc81150222086c23a91ef01654966024833aa4731afc65046cd878a483a2d4c5a90c3a1b34223945506de418c15346cd8b5218742bd86cd28a9393e1e98f2e8d9b0dbc15382a50762418c2268fdf226a3cba2f3c04b247116a672785a90bce111c7a686808bcf) (q (ReplayFast.packedGroup 6 0x8424fed0a91fce470a448c2ff270520061b88ee48ecb0e8c31d90e126b91aae87b86a521fd1a261d381f68cd301b48c8465f87a20852317c3cf114d02ce05994548b4315748a5449d879248fa123c373048d056e0ad849c8b17152493244c18ab2162a019c03322c911fe2e591a088e70e9c8bf4341821a32a2184c30927310aee33482ba85bb1d941a042bd87964732107c56d08fd08361dd90d0822301ac16e40b381660ee4107820d022246ec1b783e9025e04b49f5909d01a2035c0838101057a19f4056847104c6111c2008f9b082e167c23942bd825e4fac84e80d101ae04b408084c1020e48941dc857b0d02496c15e8617283a1ab42018efb08e50af62958fdf0aea0af47568617091a4a62260d1a5287e170c57c847387724a1c95e833c86933f7c223433387963002192c3a1209d02ce2bd86fb041e04441d891bb06de0fa4097812d020202cc1a484730a12083c10681110cfe2bbc3088617064a0b541cb8fbb0a1243ac91b84a30666108c7ea8eef1dc63d0485244738a12044409681072266040409786df251e22ac225939108e21094448868121d60b3c9ca90fa86930444107812f01661524096810701d60fa48dd83b10dbe0d24260832525521f3c2c0846f8aca2d7a192c32520bd02ce0598509041e0dbc088812f08de496c33f867d025a03ec07580b723760ec410686df01ce15240098041008a184430b92d30c5e2dc419e869f08e629ec4fe8b4888e73d648328c13075650bc3a240b38222083c0968107025e11bc33f867d01f6040407580b707d246ec1d8820d0dbe11cc2ba848d057a185c05993268983464c1e683c907a230321a4ca7b27e22a8a15ec575091a168476182bd1fb60d22239ce4d0a921f3c9a58739161225e453d446f841e0dbc088812d020e44cc07d810101d604bc1f491bb07621b7c237868108e211cc7b890c088e7010c073446fa34a3dc42a486ab0a1213044559097245d083e107945488230414096420f88de0444107867d076e19ec577865f0cc6199c106812f1f12034c06c91bb06ae0edc137931108e6142426088ab272243ac95e941508224d142da447386ae09bc98885490dbe04b407586aa841f044423793eb0af61bec6b48111041a4924237867f08e6040459f83b715de0fb41c98395041e0edc28486110d1220047ddc40108061112400c3b721d64d1426b46898a124a549699414841f11bc6b4867f076e04449248b3f07da0e5416a83bd07261524080810715de11cc07591bb041a1b7c7dd90eb0c22083c26b433383562004a0a420f89460edc19992690d6a1a245378b5f041e464c0c194228667128c199813f0302083c53d8b5f0aca160457587ce9ad30444924810701d646ec23783b70dbe1a041ab8549167e0b441f6832722660e4c9888335099a1aac260c509089911ce2e5930488df11bc33e8473054a0bbc924447388de199c33e81110dbe35a409680eb020a11b4238847308fa4c442a48ff909813d762b28f5d0b0135a623786670cfa044436f91bb025a03ac238847d1ad243062a486ab1ff314242254b458aea3fe2262c4c501cd2cee1e283c1077e3032237c46f28a92be62ce85ab0ca111be08883b12492040407d8af90cfe11bc201812f07da0e4c727930b054a2ceca1f9287288911be57c867f08de112a57cc1110d022d142f98403249203ec08083b10c3a185c317812f15f251140b98d75250d3d66537850f19b12dc6508850f17d92d1634083b108de18743088617088a1004820862f21b924ae1d686ce898b00740bb446f8af60444924892b08de1bec33f82a501f6040408383b11e5e1312237d455125619fc088924901f60404106857b07621314235846f1fbe107c57cc3b1025e4edc1f646ab95f22dc457b83d122cd131626286ab088d24ae2bd86fb0d021874340843507620444340924901f60404082820d0af63e8c59f83ed0726516c4958b4526163d642648f410aea35d4a35946f01cd25e61d581f8841b15ec95a820c89832be45b885810f9a1f5c23f871112f10836088820d09824924238847301f60404082857b167e3b540f886fb076235d4a19947324d52cfe097811095f315942b38af88983083433e924909820dcc17782a4898315ec95a9249041a11cc236811101f6040433d857b167e1bec1db8aef23a23bf482283930982157c776926b218113061c9816d09812cfe924811101f615ec37d83b11dfa04bc1c98ab328892ca65949093167d49260968110809b092c026521f802a002c073420d8af6083437d51f19612461c53d504fa4a207e2802c159209d02ce31780b29d8715d42f985f124c5083608883b106e246ec097812d015604041068ed503e250cc6ba8ec324d539361668ae78a921602106c3b1022204bc1b883ed07264c2c0968101224608340b2909d23a250a459d420d8a120ec4088812f06e20fb41c9930b025a04041de80ab23761b7c2a480e70a4e0832279cd171c9a09f4734420d9aea4c2c07580ab1f7649ac9ac8335082e0b4410642cd8aca159c2b18b56841b464ca0d411195ce0b3433384f3041a044432a85090dbe15249649004a1bb509c19a45d78bae105a802d15b130616043e68ecb103243744ae8f67136d2b9e2bd86fb200a0b34333867d02220dc476f900d1e5e2b9a8b5c0f127e140162bd90050df5456e2b285671309) (ReplayFast.packedGroup 6 0x21f437a8403003610040108013218a4dfc1ea8e81022e009409184471116004c43e88331266427c2ac84cf0dea0fd443a859d080219e47858299008e14a446591cd1235009600d8021099e20cc49986f5218a4dfc1ea85a51d02045c08c8f45072a0fd41d98875004a0b4c16c812f07ee19e40f281a71066133c33784030802123c3d387e90b7211842f088051cf1178620184011cc2398c72f85e1201516e641984cf0cde123c3d387e908061bcc6998d4d1a9616e42f086049a6716942d786c51066133c3378403100a34cc6af834f11bd1bce41984cf0cde100c2008d5d100a3522009c87d0b561674009802101ce194485884cf106624cc37a88750d0e110437950b1899e20cc49986f510ea04bc2208686a13f133c4198933216221f643e88f49d03100c2028f8290fb21f47408dfa9cdb392c13d8e6c907f12540a584570ef920ce41f8833114220fc49d89470aca19542018405225a0f44411874b042603ac23b8575119e15247ae48cf8a12233c77c483f907e120c4854f7d8a6a141a785c3b3213e4dfa6a2c2331a89360608191a0927f4f3c896493b8dc6251a482c46108be3502465cd8108be361244ac3c326b9223e07580b7025121f636f9264906f0f041f144cf899e24ec7be8f0a8de7491441f44cf9266152446585a50b5619b448288370a12195420184051062041c23b85610dee1bcc1e98f2d099e223c1e88f5c90cb027c09646f39266152437985810f9a206443e8f5d225a2252267c4cf10c922561e28894921f1bdc84c488f899e223a482c403080a15e408a847690fb24fc240890e906f21d4499887d106320c441b848312094aee1da83eca56b0f0c1d083e290631204418529987463d828c6cec71d9a4632949c3a107111ebe1dd87ae8e630bec0a58730a4ef1bc496f526d9ebe0f82932c4cf111527f61e689fc9df3218428789228f5f036c77c41cf8302073a25bd3710f5e12da931d1431b0549862ce85af0d5d497e1b783f4a4b30dc41fa50e587464392924c3a91dea43da8dbc09f03e1431e8db90c6a47f3bdc0fb521b87464b928e6c14b10c120c62438830a34f0f3c7ae517f8f9e3b3c87b506783023ac2827c565209d233e2018401119d3a06372894690eb21d4740917f0b1d0a6e14d825490eb3db42ad858f0dbe21d245dc90f1ec622ea7bec6e1128d3a062018401088513a62748e80926f15bc27f492987aa419a47dc39507d923b61e98f7c910714d410246f38de623b4375893e8de71bcc44148cb8b5616942ce85af119624a4370893691971b8c376893e91071b9c47d487d8b3a16942018401119521d62678f0b10fa21d444151a187ae087243ac48110e93c2e2678405080e222c2ad8f0aa2ff19f4246c57109193c2e2b88540924f3c2c6384911844a089c38948cf813e1112465c4452342110a254c4a90ef916ce0a08c70899f16cc26788cb119e2442419c403080a15e441949119266148c48d48cf899e232c4678509075e155c49989230a52125443082fb0296240639d87ad0969233e28e89329197133c28485571216459c3e785810aca251a419c10508ed1b561d883f28b673c4c48544cf8daa163c2018401088a110c26786d51066027c30e866f22fe1e0c1d786f50b6522ae1e283e08b6716cc2d5859d0b5e251c455886111ea0f141b683e0906720fc00981f300420384485840101863c4c69c46d58daa24ca267c6d50802100c221844503e616942ce8025002616bc30f80a3053a028414d84cf106600a446786af02ea4e3c26a8910899f07cc2d5859d004a004c2d78021099e05dc356833b0c9603844938901271e232a493cf13124d233e4198029119d249e20089271c1f118c7074927880234e236ac9270daa1f3c8bfd1671215249e2b0917f124d4686050861ea2ff101c2019470924f15942b189268dab1b542ab858108061004222890b1246120c287883f013e218236ac6d5128d459e1d791658e723b3c8a5d2ed23651b56200914b12361b5439c8ecf243631c28a5c6d5075e1ce4767817e8dab207420284071faa1b549934f1388c2117c70e4f0b9e163ad2267c401080e156426784d10d3e050495144cf8802101c2674e1da5763ad25b9c03924bd13a674484e91b6d2a262ef8f128c53189431482f6950305340a48a8893f72dcc540814b13f536b61da90989b4b0eb431d85490da113862708da509ca3872270c4e309c236b28a1d1431b0212ac6c35143895e12b470850ff8ab21622041c083267543763bf8580881f18949c2864a806f00dc20750d1875e3bd475a50c18af61bda84bc4831981416e28c9062a0af01948d34fcd8c7218ec5f047db8bc216e482b405980b21f6a455c8ab17412e265cc8ba50d7e2df2455c611115616d25c2cfcd17121b8c5c24047808e416a27ac04709e9419612b812e8bf7100c2fd4ec38dca3b0a82fc6e51915181e2db8606881716f4255845f0815413e37590f8938718ec32189c29ff30ed41004fbb8bde17e4151438982960e2417d4f898f061e247acc7391d9e1dfc0bfc17f1dad3b962b983d5043538de0c18f6706be4d6a687ce3704fa09dc6874ee384ee3962768d2811d653b0e1e28569228643f24ffc36106c627fa267c559099d161e1da93be8a7714ec2c34ead80ce09ba726c3d524ed35a60c183c9244132a62ac85171da12cfe6388af99fce))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc34f859f0b621ab40b984c91c821b7c2c78e55a84624ba720d2a3110d229611582291c863b8c73b43458b3e16c4114913d068a1abc72a88af118e22941198e409cab19341a2913d07a623042cf85b10d5e22a4115825b1ca90d1646d913d0c9a0f542d3859f0b621b143578e9b0456395400c8023069e0d146df8e7306ea069aa15c6e121d9509e2a486e312551cfe39f908ea27b193445b943f07a60ef4a13913ca8531afc48f54279f1a15642ae892f120e508c7b188150e1e461c443513d9f1a16c42d386c5075a241c2a986431c5a234c4a188db11820bfc35f82ab0e56247c40585190da220c436f913d125d508e371894289d31604790897889c31384274464d916e193432189069f1b3e344694d239c82395413c8d229df7040c178464d8c9a3beaa0bc2291c8519361d894170c99507668a82791c95506e1b5885ca82f234c11493af116d3e3635289168c9b22a41da864d1f1a221a326c5ad27120fd43268df29f1b0ed41d8801100460dd47c6885d11a6504e0a48d7c909b08b411783b3073121164268153108921de0a48876a8230eec0714f9f8466392218bc1811f3d0c5618a8316a7f316b42cf83bb0c97192c57753eb813a50aa9e7c3bf078222f29dfc6bf06a54ede1e183c511454e762b486e521f24aa440e539985fe1a6a9c6c3c50dca3b8687b8ee10dad0c5e18b92a290d3052c0a688688e531c4c39448c9874e4e32429c8c906be0d6c42948c9909a0d8c464535ba6b637a2194c32907c94e166f993838582373225ec4bd03294d6e1158229282637629acc887018222da9a5c6f111e10d4e17f83529387270c4c98639132d4d262069345802a002c070480f901e0842793c01500163c9a985c55501860c92982c54f0ef14b5e1e1927f12c91f8e1eb87e2a57b0f0c1d08ebea57306142879220a533041440d528787ae040c10b526b8a8e0f0c37892658c864382930c3d7201548de71e847923ef060432a89f29e4f15cc3a980fd0431172e2e58f26a3c30f4c76251cd8a1e16028d0c3b50ab641c487982049a9b087499b8d4ca2fb158c77651498942068c28050fb8a1e473a879cee51ebe47b2877c56712c943861d190e107c543ae2b285450dc61c2c87b50df8dd61b5a7f7c6eb1fdd42c62118eeea13f0e8491f85aaa1371e0c0a0873918e11cd60e9873507c122ee37288baa0d33b2c7585047878a0e742ab86e52719402e2b987e30026086a774c7391d9e31c477486ce9fe3108c23b4fef878a229a25bc55102a612da1a1c3470686395a7dbcdc1068a36c27c7c099011a009a3f2c7ff1fa9014601680510fc93d7e055804100253d2e10e8f37871a081a787d25322c100de2e384ad006d34261e28569213613ba392c11d1a110486090872503f13be61d1943a9ddb15142c0415598e205548d94ed3892a158c275401380263b4a726c0131c993b36009946e9d33004ca284e81802648da26bc01309ad39e600992bc9cdb004c7f84e63802649aa730c013250d38ce0098e328ea7004c3a94ce9802633a2134c01304d1394600990689c13004c8fb4d5f80264b5a396c0130e5935760098fb68213004c0844d4d802647826a5c01321bd352600990fa8cc3004c3304d33802645f20b5c01302d531260098f369777004c8754bb3802643ca088c01302212a060098f8e8b6b004c2da40278026009a303c6f719b9177e2ef8606853700f414d448d8a92159424646ab8a9e1aaa4fdcf0323b9251e1ad936e927724ec5d98639177524ee321863b189124ce1b192b8924700ec0328135035a406c0bd464d8b9219fc326491ba74a1e0a485d3f90f0523d62ab832491bf0a4c17848d78b2e1b0a467c3c30742152c465d28103f123161b4918c83eb052c0fa48bb9eca3b3492048ab80260b6416a80ab1e952286025904120a2411a3fbc01301ae1fda430cda319fa06d46bf446594022ddc1b48b86880b2a044fd440388ca34d219fc00f067d0fde66286eb192500961b383e48037059487740138036251c1fb89330dd6004c2018405264e11e40758861004a42ba445c3c50aca152494c486190c22282419c54b23a63d7c2d5401b803623d236bc39d06d20f822f0c3a31f8d16e62ad91488b5f1be47e745ab874222aa2d2c4611c1116762b290ec880f35e436b8e9888030f4c787401b88020fdc49985a50b5e101c362801b07aa47a477e802524c23a6c2dc8f3b0bc1006e41985a50b56222c2d7859d273a006c7a28013265e2312445c4010026169400d83d31e1e3fbc200840710fb0ecc89a487581b60b4a430c0130806101443a440787ee16942d786c510c224cc20385091faa3be2430c3f71266152449d80130806101443088df1ad2228443ac57908e920ce2008013080620cc06d8fa31e3920ce1fb85e1126520c63718f62900b0eac17d472187a2470a379c7210c0b39b413b8e508bc324ec93245b991ae1a9448d448d8e161b42200c0130806101423a85791142100c009847901d6101423a8561080214241fb89330a921232267c09f025d123649d91930b020f443e78ecf1175100620183f71266004c2d5859d0ca23e8c23c840110621a0c36f9265076a4952200c013080a4c9c1fb8933119e37ba1fbc0130919009646f89470d7e248a009c8331266004c2ad8eed106615c449940218a9e12540a686aa8027242c26788331266) (ReplayFast.packedGroup 6 0x1c9c2ad822903b608ac1038205039e0a7c1a7892302463b620e7c8a902ea19341a187270ab6216408c8315045a08a43258869040e02dc43183a306b20f7c3c28733040a050480e850903b620ec03c81231db2073c42e483b88220d0a0edc55b03b60e34102882f03c64072417c22b0452187415041db8ae608ac114821b1f2a4b140ed829e8e4f22a40ba83430c9a15cc2ad86f90b191ab680e88c727d51a5e1148b04869f42743564343915205d432683431aea227442c88f110ba236c34b8942868705d4454864d11b6169c2d886c51bf2167c35788590456006401183430e4e38c41a786fb10ea06c2393c59f0b621abc7c6889d1fa2250c98c891e869f37941a78daa868708ac00c80230686069c1bc8dda8c9b169c00880230b6205cc9fc872706ea0dbc362864d0dbe236c6fc8e55212a05ec8429429128519360b9864d27f11c9e0b983b315de08ac11487268c9b05cc1d98aef1bf647e44264175915208ac114817502e60ecc577864d1bf621341f482a10cfe16b2326c1730766343c05b86df210e0fcc1ea888723661cdc42e88db113a3b2c977894282eb221c32688f1115205d41d0822907c61e0c954886c8c9b23c441d864c905b05dc425417582ea20bc1df88bd105920be0b988d9079623da18ac315078a4edc9e7886910810c5641788f707a20f3c4498869117d05d618a817511e10c561de884c82eb0ef40ba864d110e169c2cf85b1045e08a49548dcd0f063a041f2831511a5343e11682291ffa05ca482c9051a712396066910b230d231e00880230ca614a40bd48b78c724342458c9051c1d228e6878e5d1c8a09e46944863917e22c447282ab075a190c7e18f6290b3228c47846ad8b3e004400c85b1003e1ab474c88b6909f159c96b484b8d5a3bea406c8590746213c4318f310dca424c4258825118e20329f5c55b0022007c10294110fbd4d560c09354a77314a47b64d75877235d29a5c5490de24382474d34b11d14e861158229283a38e29cec1bf0376340234bc3a3126516de791869680b716dc02d40f78262015437f40a980aa02a407b48839106086a9cbc5991c59409622f933b0ce240923fcc7ef0ff14e262e486509e6f086410b85351e6d414e1979052a70b003c00581aca70711cc79090faa67b0f142b29396a50b0e847b048fd8f020f8a106d1d1041914f629e88fc9da7142c76948c5873a23120fac55103e922461af88908b3b1b9c2ce50578076415a8a4c577229149ee1d9935e89eb075c27a465f8ada197a14dc5cf053536963768da484bf088c12f42dd8f120b72913c3c7244d09a62d38268900f48b44034e518aea3942766c3b91d99135e70484d68d9b1b94366431d86be0c721c1c5c927410c3e1c1830ea3f70eb48fd51df8dca477a936c4990a3242c248bd26d0b01230648b88c0a4ef0e348de51f98cfe0fa49c4513d818638726bac3731ae9426ea12878290eb156c85e464b877621d22d6c5ad0b3e192a801c5291f29171e17f93b880a3171c0284fd38aaa0c927dbc5290b1d09ee11594171cb209ec748484d909a05ca768c3a10786159c1f1811b24f5245e1e9884c920f0e8476848fd8a7e11a427e48e1816600a23f2c4230fc922ce28e8f6c865303c4194483b82ea23c234dc3a10aaa07da28bc6e321250d161d786f106c20f820bac011004620ec34d81750a2e05dc45983450a2e3e342cf85b10d5a361a459c59f107605d42d885170d5a1a6c011801102ee3bec8fc41758d3620ec4598175203622da463d13d10b922de2cf8011004616c41148177250905d6459869b10760f6c1a1859f0022008c2d886af02ea32a47c68fb69167221c41d869b21e222cc1df83c511c122ce1ac83a107c2392c3c1869f0e7231c40a08ca920063bec45991db10b921de34f8876916723f4a3288b291471b944a1469b9076245c2cf85b10d5a221c41d88c70d360d641d088a3120e479445b8efb21360f7248bc51f1fa5231e93b883b110e1a6e45188c70dbe234c46d82ff06b61a6c842891691470ef41e183c522de228a463c5570b3e16c435783a107c6483c3c18f8d0e72231a93bcd75076e47e68fc8886a4a302dc84651f9916e004400f8907287e039c06691f8a27b0d8c46d50039f1a0d149514fb7868a365a77dc22f0452400a3b2c6ef0ec93b8e08287d4901b1c444064d75845e08a46ba483b910e250c372883b0b561e0440c8ee290771b94114891f11b6424c1b186bf103a20ec9ce8739240622da41dc35910ba236c41d836127d622a2771c91f2126236a6bac33502da35d2436c86d06b20f943c187391d9e221c1148dcd116e3ad416091b2915f14742c7486da71205cc30e86f91bf520b6008801f01be21b441692cf115d2c169c28d41270634d245ec3bf07824edc43488bc870b3b841c28b049d370bfc5824e758a9249da725d33d07c139061d092510cd5351e6098d47225923362b3854b07c20c943c080b71d96084c0758128918f31c443bc141195121a6115822d07ae3bea42bc5650db5214e2888eec908b1524907464d8de224ba1a2c345108a215a1a2c86910ee23321a1c853118e23641b4884e82e7193446d834507a60f5400c802302e60dbc1b881a7045622a444e88c110ba096c0c18db0866f0cdc1a18fb71b650d0e1a783431c950cde73a83431b8105ce114864d071a0d1411783350282)) (q (ReplayFast.packedGroup 6 0x217a18cc83d128a40a42b088c110f21aac27b831910cd21ae2118eef25aa38f424f84a10cfa4ef413d84150451219e2b0889f124222ac42f4319878a1b9475b83a307fe0ff42b4877d0e6e1e044058c7123660f847b286cf275202dc18c88c30c6222e482888d48d571aac27b8561118215a41ff83fd0aae1df439b92cd12111aae49084f70dca0f1443386ab10d6246243cc5610aae153c43c901d1131219e2b088670aae2302433c4f70ac2219c460c89f203a2222433c86711631b941e283a3213e21dc72548ab9f2a067c446c537216113de27b883d116246ec47948358aae0fe41ff814b1202476a27bc8f3023222ac1d788b1118e22342c78f950dbe1bd429b8539118220d42b48939090a240c7ea93271e6213da446c51d0a5225142ab81f31242217c2b4888c918f22c42b98653123122c62b0889e9157158444f85fb1111224e2b9855b0b1913be1ff83fb0d7e13ba446c3ff07fa1df439b91db11111d361ff83fd0a661d34108488181d6084c857874b0d6a208c3e2886f88462d122b0c5610ada25122b0c5611162224c1ff83fd0aae1df43bc87370e8a31c47b3886e90e744c410883c311f121be437913111c521be1fc83fb037206d47058e1508663402435ce4110cf0d8c46e48478ab61622413c5530c1b18e48704561912618342b0858f0dea23ca2b0c60d0ae222ac413856111260ffc1fe85890ca6150c2ad877d0ef221cc405881d10de231c1d483af10d62204423888d224643b443348c79182447c489486f91d622944374561912615842c485390a6e15ac2b6892508463f5499387c71087041c27b48279156224c2b88f6d0ca6150c2ad88270ada20d6486893d090a210a413c3ff07fa1df439b880b10e620d44138485110120d61d78d73223e20d2439c8ff10e60ebc460460d912618342c748c187fe0ff42a7877d1016230245ec09f03d1183630688bd11263db429c853707b61be44908423264e3f543e3867d0cc64ef4225803f1f42166c36248bf816e133a45ec8931eda156c2a185710ca61b7c1ff83fd0ad61df439b880b25be22f445f48c19272447c48448bf923a22342578c70917b0ff44498f6d0a860ffc2b587790e8a20741e193768c1b1834458c8930d573db42ad88888c1b1aac49084230ae2155c44983ff07fa22cc3e3853701d613fc0c089450ada183432f48ab912643c2454c09f03d9229631c8eb4913b02841ab47b3884648da355c8dd0ad60ffc1fd819109d61ecc35585531211224e294889310bd1ee63dc874d0e41224e28e8523112624842b5891907fe0ff498248938a3a224c2b5892091271ecc284892107fe0fec0c284ea90db4b8c378886d25c5221e165826290db1b8c6574729878a0aac1cf872890d33a94695827d1ccd08fe11f846490c71bbc7b2485d878e444242cc24125f90d4e854931306a51aae1fe83ff0ef114be28890f70d562054297877f10a5213e1d1921d25bd2136426835f06c630fa426ca3106b6292a425c8b1120921060ab85b090774ecc62b482f80824b440bb482d8de2213a406d15918251fde15c80b48f1f0cec83681f08ea707741bd4735824635da008c0111ebd1cb60088f268e4f00447c746ad8022498234bc0112015198600890f28c9b00446a645fb802246822dac011115516c600887f68027004400945ad802239322d3c0111d99135e00884d68b3f004473644218022398a201c0111cc10f7e00885fa869f0044719434380221d4a18ac01119d10a7e0088e5084f70044704422f8022357a116c01125b508ae008872c845300446ae4109802204220d6c0111a9105d6008866082e70044699416b802205aa088c0111891037e0088bba806f00446a5402780220442011c0110b69007e0088026803319c433a8e8c8023004414f801f02ea09d41be40118b4e167c115817504521bcc13a80230c3e19f433f801f0022006401b93a11c7239bc73880a5087e04648128e68806f007c42e8175045a08a41b6941b11e2234c7608172803f05d49ad802302ea09d40d685a7019e08bc01b8229045a3b04008801f062a037c13d843f1be634d434b840326b2264a18ac09f04f508be01b859f0b6208bc11483b902ca47149704037806e0a7e01183e9109909ee0ba822b045237346ec827919f5076e1008203071a017629a821a806f05d413a8376804705d42cf822b0b6208a402e803700460fd41b88e550d5e076c6918f8d0a4a163a011c0371caa01740b983b30b5a42cc02e817302ea09ec13a837b0f96167c00880230b6220b213dc3f500b9076e0f2858e839f163c7e7805f886e403201bc05d02e60ecc5778d0f02ea09d41158011003208a413d88a525f200dc0ef80a50b5a048c4608679080d01760ba805f02ea09d402e837c80bf2164452405d80be05d4115822903c6077c02e92f8835b05d4114822b1ee1017e42c803680bb163c47440379b2a05d4115822925f2229413d8e591c860064011843f088210e473f8e8b1d0a00dc02f85ed0f1e1e5c02e84211b86136c0ec81ac82eb22a40ba81cf0c9a15ec47492ca839f0d0c45481750c9a08ac0118229125e156c2b9872703b6073c14f8205028216344178359062a0a8c03c88b31012086c1de901d0a12216447883a30e6a203218ac175003e19fc577925c853f05d41a183b9039e15cc35641cf868649dc45481750686) (ReplayFast.packedGroup 6 0x32844728319006e2b5a5a6c52521fd00de4e8855b228a00dc85b88931226343c907854f19962d3445d8c20806f244c4e89145221a407436f85251a1e353487280371a920d6c64040378ab634cc1dd8037040a00542774d4d8a9e154c6584d4b96e63e4a6a4cbfb188a44ec5db4d398c9e343c6fb4d3387764f223f7c7ef1fe934ae78190f69a27035429b834f068604fa687cc530d4a33223bbc7770f81342638387c099d33c7c7b145a98e7216a2624c3d525752eee4b28b459fce45ca58ac2891a252bbe41d864f1bed264e29a9254928b3d8c5f64943a64a35ca498c16503d5209e0b180dd1ff10a5633382950d090c6618c8a608fe715b41e188270aa60e8c870920f07c618fc3198781103243e489685e50f3b1a2c32ec65d0fe61e72497c36918a523e61e283bf19051fee2de86a78d4e1fec3d4462984823b0218cc629112618a418c8b5511f2336248fc13f003d24161e283c316ad239e0c98cb686333cc418c46ad8ab61ab23f7c7ef0f39224e3728cd8863318a44e888e5123e224c482873d0e721d743c18319183632e43728f6486330c644738bac863324bc87e8bee81ef0c6407b40a9863202a20aac31902a9243618c937c84bf0c6412f400986320022384c3190e111bfe18c86fe800f0c64003479d86321e723e0c3190f81165618c85948f530c643d4470186321c02383c3190e0d239e90886e51851224e472862913a2239c48f89d111261b7c65b89d124222fb2449c93111261b94486491f923e274449eccb7259a1ce43c190fd19b1247e49e89d111cf247c1d18b55127248c4473493d984e24f436f86e5126124f656b8f650f0a1ccc1ed855b0776407479f82050a1203740a08939039a060418a815d1de524e61b18c809263224c56c49218dca484248fc3c307822c52314ca611242328465b891f11ca2b5c49889d11ae61cdc7658f3107a61bd433386850d0617245aa82950ca218a40758c1319b10a5693d8fa708020a549b94931996e27446b987371d9624c44738b549263274406186f507aa3b940c0937f01ca1bd41d78fcf227e15642848cc902960e246978359223605e2473c8e7190630a41e49214923f247c56b8cb713a244e466a492f855647ea492c3c90306248e0a58b3e9243239465090b31239247e66a86e119b124764e88cd5090a32da48cc5572151244e1e08c26921b2a549088ac69213193c7114905a40635cc5ee49038dc6336247fc36324651fe67fa87f90d4d23e61d18933190120b61d1882c919f3b4446748e591ca334a47bc3b5121d23cea0a852b1bdd23c65f688eba8ca32da474cf090f9d239647289d091cf49049778c0691cb120c65b48e38306320246ec43708f1236e899826b00e21f7246ac81925b9231e1eb87e30436066408448b98c862392458c52b1c4922a63c1921a869b0f447658819069a1caa44fc3592559225e37a8dac89ab15541e88fd3233a51a224dc4d509364d92444c5b1278d21ce39b880b22951dee04e812886330c644a243ff8a4e22a21fec50922d10c6644b856511120c642a583ff07fa1dec40a88730e820ebc8d992ed1211222644b86e3128921ce18c88970a960ffc1fe85650a6517ae24c85ea90cf0f0c192439b8782064a18cc319073624c242ac6fd19b9087e2bb8173043d1e6e84d86d687370e6c444474d885a3bba280c55d034a05cc088879a87370e6c4a243f9808a3e6a1cdc8b107362484287850b07f2215428088e687f31524490874d10ce3cec8f59151016e0fe445c48679242142c48c485fa4ee0f9a3a6c50f10bd14062b2854907fe0ff43be878121f90e6e46386e30aca15241ff83fd0a020f9c7e8839b0d3e1b3c3be880a8a03231c4588509123214040cf916f077a108c3a6482986b6213a3a6c6e30aca0ffc1fe85030d6a1b64982881c8a0306cc2b285490a12236c46a81650a020dc40f5818110520f443a648299052120c43345019dbe14d429b889f0dc615942a483ff07fa0f443bc881d0e8a1b6435a8501030221ca46dc50911b2235637185650a920ffc1fe877d11a923660b29005224e16c40d0808503d1235640590f711a9231e458885f118e144448c48d3903a21be36c86db0d6a195443748c78dc60c6484e88c7113e15dc32688dd0df623cc1bc83631c0d231e37191628e3b15dc24c855d04323d2c38e81729163251444b85490dc6159445848318aba126428c84d28f4b4eec7b1479f8942068c0ae87a488cf230c79b43f987f20ff432184670f3e204c7b188310de223e2461c0fd01f2007a460c3d5045d085e1eb8109042d22c61ff83fd207122ae2a486f10b0119361da83d50c99226637583e0912f0c64498487984b60d5243bd04326fd215647f91eb10a9219e44b91e910a920f6767873918e221dc76b44e589ca477241ac55711611ab61dd8f3f01aa081406e86ac89671a9425947b583024a622b0c6c71bf113de31c86ef0aa64382277c157069d0c662b08319113d0fee21187c68633251418c9299030213dc1fd851d11ba24842b484ef0f6a1b94411909287f70c6494c8181020a13dc77187c70caa108c1ff83fb11ba248435f8d088f37104c8bc46ab8d8e1afc6fc43198632148c3558945123213dc37283c50a52147428483f907fe0ff42a7892110be22242b48ee10ab623548fa8141096b1e6c25a46ab8a52148c2848919106a))) (q (q (ReplayFast.packedGroup 6 0x2d0423c87ff1252195492592c912ae3dbc82b8faf21e6141c28485490d6a120c588cf0d1eba18bc1e88b109e1b29545a58d6918e93bfe2418b8e98cb15d41d991e916a219ec99445b58aea47a45a8429fa0c63192122c3d523d20dec1f641c58b363c32088c15f0471038687883b301c20fb41ea83950dbe15d421190c10c3a04449e081c50b6a19ec7df41118c3a43c4211857507660fb41ea924b25922d0423b89570146023c1228455040a044411c859b0b4e3d043278859053d3a0624f86c48d5f1abc2d18b5a9cb32c6c6b48c0c89a300fc01d84d09a53019403490c290b3216477f424588f2130c122827a9683108c80645dd888a112c022861b082d038607085190bb927b61518fbb1e89177687883750af60384860861d07d20ecc2ee89ed1cba2d0404782971a5139167d482d29683187492283491f5201b483182a293db026c922804506911776878837501c2108c2ba836f2182193c30e83b30a121b7c494924b259211e4806808f01360a5c21e89570a9219ec10282390bba120c7d6829f0d6a2d047228e590c5e27b2722cc4d1d0229525a0ccb51cb22d02694cfa91f020b4a4abc57508ee11549c34171852e3e5c16b40e192ae1264878817107d20dd47228d292592023c07090b092af43c4860817107d215d4878861d1c8a108c22584430136255a72ec5750436068c1144e45876615dc494821b034639144949245015616b402292d29c8b026c14b8a8102e602ac1694171a1e20dd41d98e45093215740af8171040e08e4694808f25913916878836f06ea391478f861d06de0dd421190b10896026c8038fad1a5240347b74d29a68e42c258acf1b203a0b52434d38121e10a064348b151a520a0472e510f94ae28bc9c789e4838b01b403182a4835f06bc6758cfd038a3402819c597206505fe3a28ecb0e723b3c3e6817e837f346c0df8cf0a0f7498c71184b11c152c4e83d82d6844301ec11049ed93da2c4a315c62b0cd92c369e0800d02f50b6616c85d505a50c2e185839893db2c3474089eca2171bc44de42458c320912879c521216143c681090ed8af621b2875d10f27450c8617f814906411b9e37886e6a1cb437c81086e7995e1b9c65550df8de24082865c73325fd3d661d78f58a16f327456191db14993d6640e8f591045426e221803f0895425e3338d02849b093430b923c9f2f00e47cb500f884602cc80790068d530d8449a40e19fb6069c00e80e1249510ae2ba849909fa10ac35484d6a0df120c529506d878a0efc59a505189063072821c50910dd40a62418acaa04b067c4d34d4d98ba353466850218af64b2a746d3e5137938f62ba85091d36260c4eb8e8d23ee38f280ec0431f25402e2848423281639842b383c3110248da6a6d37115c92d462908d4c964f2d445938e8113f1255e83184170c92404c16b924f12ad401e211857510d605cc7fec10b08913f661c690429faf00fc02481e89ef33de46fd49a7a162127c21185031e0e4b524abc0af08ed253e4a7896d12ae05244d34fc386e647ca7dcc44b088a3e6e2e684169d1b14246a6426d909a3bca03bc0771d1a09b42cb84169f2b27344d58e8112b53e3e0358f409f1b0eec1024f03a78a2136781884d18d135362118d4c9ebf37945a74f378a42187405193909e4f193c1bc8e049e3f121c84b4f03909a28fc1b48c349dff120c77dcc4b14a63a046594ee398160d8c5114ee1987e1a9464d4ed992ba14444e74ed19d36275c2b285810fae1c444de895b243626d2766c9cd0d4a26aa418d1791f7220c274dce9b139914be4ae89cf135a05342974ea5935643ac4e6452f92ba273c29789ac9d3714444ad4e99878a437a58acb1510d13a3603b9083088d3a2e1e28333879e0cca73fc0d51cfd11a67428a4106b628ca14fc4a1061239b42a0850708d20a7a742c36306d230da740c14d0a5d39fe06e8172816b14e405a4e718ffe39c234ec49f0d3939c677785070a121ad47f74e6d832a141a733c0dd04860b5a731c509122d251e1ce89469bb706846ed423981aa08e2730ca6f0a22334272cc57507a2159c2bd8e451cb2160445392210f9a1ad40c091e71fbe141a72cc5090846394272ac8a71eba48848c986b50caa06040758423200d39462ba8fd89c9b1ad432a80eb200d38f628186b5215e03ac71e4e45877614dc2508ebb040a03740bd4e4393ee1b5c592471d890633120b8c3bb02be05c4114871c95030e5499b8a809c7315142a38b409c67120c5a44e0f8d4a2d02704c1a1219537963528b249bb7066c00f4dc38dc6275a6cac6e316bd35d621484449abf40844e24d5da1ee26b26a6cfbf03424b526a4c35f1d351c760b8871c9a7345bc1c99171033e042c1a784ef226d006e1dd801a94f345bc1c9819f02b60c52410c25b0cae20842ce493da1de03c4837491d8a22332a489d41519a524164978a6091970e84465423981ba007a11bc23704723422473c07b06d60742441ccd7215631fa10bc6e5257a4772084c3d705660eec6998883042e04241a18fd70439220e0cc815711050ba612d82e891cb0e9c0fc431980ca06c201bc91d063200dc47286f50fea0dc43e58d3890f70ecc77f403793a2328449e8ca10632239401b889305be3cc4482887b0ab645147b685251a9a343c907487b90f629e456c87f3158d00de4e88ca1006e244c44988e6806f) (ReplayFast.packedGroup 6 0x1f5c767871127521b3c721889f07c11dae1e0876a90b33d8c5e047fd94ee42a458e433d867a18c48fe47a58c8638ba3cfc363179517f615585fc8f330e7c972476b8c864d2a39fc3c126b91cbe1d0936e8dbb1864781469d820a46f494c838d072a068c0d285b1225208040b9803b024d19e60b9821a8cdb0e8c3d2466581f6100a30cc5770f3e186406b80d1118605cc10c462b8d4a0d7c17f814d0ed518662bb879f0b52119c0b988c3016917f61d582ff0e7d16a61dc816f040108767c8909a816b08741ca80b51e95127e6be8deb1be22a246f7430b9e5e3d14331847881c343c407090c521e216a4070849f0af6199c1858fa6893f43c42d480e11e7a17f2133c0a30c3a17e2125cf2f04ce3bba070c49f049603846e185ee893f21a424f86188aff1f3c268cecf0afd127e24f824b0b52146424c80b3201e401c211867d09a1127e24f86198dbe092c07085ef93ae458c4c1449fa1e20ecc12290f10aee4ce41ea824b0a32397404d841325a5092e878824b093e496407090f1093e47a48ad945f139a370c30c449f81c243c474d824b26fe0f541de857b28be370c24f8f5d114e389432a86b50cd9092e878824b01c247a43158983084617ba315c0e113ad186630c85810f9e3b3c7528d5c8c33108c71e45ef87a243c412591e901c2517c36f8e3d24423d74453919303023932125c0e10b52517c36f857b1d3618ac30c824b22b616043e688191346127c2f7862f0166195435a931d0cda199224fc49f1309092e30c862b21e216a407083b30aee0f54494821b266e0fb489981a3131a19e433f92231502092c0598d7705ad19e6470928e8cdb15d47ef8fbf264e4b047d1806b0a7e39b2315d0f10b520ecc30c836f04823b141ca832705aa1896a06867f16b5186607086df1f2917be7ae912d079e25ea03bc79909f901c603a9133245609ac005807100ed174601f84168b6b05e46c344d19f4613422d4c0e11abd15fe86485a88a07195c8d3449f936e257476c8d6884cf3cbc3fe40e9884615d49608b410ffe18aa070d0f101c24314074426584ce0acc1478265289646e411c9395035908263718a6e81d3140c10490f101c20ecc1f983d525d603a42bf931f0906127c5c7457f81c215fc87840e981d24b022bfc0e907660fcc1ea857516a1140e07080e926c63c7a264ccc51ae62b92261c6e31861127e529807b0dc631d49638c1e84ab1b8c5d241d39d02140a0e5cddb21e505c630c802281d3072c07090f1076605c48f4800d210e074c0318f811f5203a416c925904a9074e87880e1039605c484391e9001a11c41d9852103a6112c96990270c2e105c99481a124d90a8631285ef0cf219b20b8c1cb01c243c41d981710542018c052902d00190fbe2e8833c8543038487883f521e203840e5846d02e211c42ba8655076615ec1bd8f1f0cc60fcc922839507aa02dc9a3926d0a920a84813861705aa09ec94a832f093e4b4c93485090d6a120c5c78b111b423654529818300f624f460142a1888e1a1c32481ad082e127c00685411976157a0b8c1cb08e215d4075865501c243c41d982a100c6026c0b886630c3a1a1c0d6849f059e4f040d380e924da141c14b86b510b20fbc6ca83bd0ace084c241874b10461b7466242cf87aa3972074c0e91c8905c61fa840f00c60ecc9948cbb02e10a8687880e107ea072c87883b305de11c416785ef05320a8430e866c859f112c223905b05450ade3768a6a83a714842da41cb8396038487892c907ea07640f28fae8107346468b8d1f1a22020c68641cb83964b240e9924a85430adc93a41d38aea4e1c22a8ff08397072c0e9924b259235dc22080651f5d074e92580b721e2038465d8f1f041236542b381cb0cc619541d98687035a0b3c324849f0906294c0e984230e960a844118079261a130c35a869907320ef436e893d183d0a86223844b0a324a520e9c5670d39072e78f90f101c2072c33c8f0b05320fd20e5c0e11e3e074c15090f101c232ec78f82091b2a159c0e983b30cc619545ad836f1e1606b416792c900f2132435a869907320ef4241857f14a62d040e58f6e8993127c26183090c9e14643f244c38aea08e4995842d0a0d0a861688686841303846fd41d3a1e2038478f8d7903a619e467382d725b20a6a0e9ccbb1b2a159c1d986630caa1a1c0d68ce700f2074c120829707de0e4c1de84c90d6a120c2bf8a53168208240e5c1410d3a1d1c3a587331046072c36e818318e9074e67384c300f2159c1d982a106b2120c2bf8b410412050452981d30e5e3b2c34ed0ef1ece300a29ec6e31cc1132634e864f0aba3dec10484c90a7935e69148d789dff03bc076870692af10b480645f986ea0a92070d0f101c2255c2bd85f906170ecc89a8f0122460acc1e9830b0aea1bdc33384011e463d1c28381dd09f917e61d991351f4e23b42fc930325912c5615983b3162931960358f4292af038479890f10af61bdc2fec4230aea0f4c15983b30cce3e8c9938fa7080214fc08983991e8617f434c8e6c8bfb3d0c2fe850684c7098c16948e1a7863dc22dac44b088a17347bb40e181c243c44ab91331e3e16d40318c650e6a4f0c16b867f1ee23bfa2dad0f11e3e03844ab913308460ecc2bd88e1248a091400693c11f5201ac936924f1dfe4a3c33e8fa30b6a05ec7b74957884615d407086df21e2)) (q (ReplayFast.packedGroup 6 0x50c05e8941049a14647678499094e159c10584db08c6116c369877924da10ac34f868d0d6a134c24b8b410e12319412e833906b20d5229ec6df18ba2fe41d987a90a7a1f0c5728f2d01b60e541fa86c105a60a5c09747c38ace052471b8c8a8f534f7c5728c5d079a159c85487371d963c0a360c3b501b6192c8668ff88c5f0d9443c45a9879e4f3229fc0c501862a62297c6e301f10b9613d853e81f303e460e854901f20b9452944fba4022b2a1a4c82310dd0b962fb80f9069213ec66285750a5e271417285111966458c3268b4885cb0eb415583cf0aca15d426d862f0b023d7424687cd0f9e196432d86411d961d7c7678965284e1a7c3458b4907aa4ce432680eb1cba0b9411187a90f861b0477d885d26a20dbc5c744fb869203e427d452f81c22f8227dc0e1138a33141e78be1159615948b69161069714247228736869303e466285f701f2294c8dd8b4922c6152465985111ad231ca07cc5f70a8e120424180f9057e392c1a48959138626842cc89970aea108ca3283ad0556202c40a89711d961dfc1da8b2713020f5499c864d1396495410d85111f4632241778e21078e378c27d872b069637e21a4ce4b01f2120c2a385f706922534a328f630aea258c40a8ecf134a1dfc5ed856512f6214c32689cc8693392c07c82bf0906151c2fb857b110215d474094651016205421189751d961dfc1da8b27130a0f5499c864d0a5e495472e92250a6e3e8c2d4944f1e0e09ec01c84fd0c2e0d22725ce4b1862392c2fb80f923760afc2a38b1b1d4a2f6a725c5f701f222048dd85471ec6202c40a8ecb0efe2d7c593c567079a084c108858111a703ac725488181f20f3c2d646659e1639522d6c565075a3d8c321880b091a15f640c904281f3120c76880f9186217dc07c91bb163646ec2a383d117b6459c55185ad0af903e607c85f68b5b41f49ef8539110103e62d680f917f116b607c8547079e234c2bed1bb076a15f42848ed9161212642c3815f1ca210b42d8457d9caa2c2207cc54701f246ec2be80db27be3fe4095812f1cc203ac03193f10cca2c9a2bec5ad0afa2b948b3874516be39841e68f039aba08422d6c54715ca459c3e785810ace2d7a07cc547079e234c83e80db27be14e47fc812b025e00ec44080f90b5922062b288811eba195499348d39e0646ec28483cf0aca3c2c53d916711a53c2e2b2916311013c0e2b285470b021f3c8b391bb0a8e15942c087cd0a0e29ea76cca110a222f9a768c0e11331265e7b189969d4b3b3c74dcf63176117be2f78e9a9d033d8c4cd4e71818a511a736cf6316153936a328972841f108c1074e4b830214247d74e438c9248d2684cab71ad227a258ecab7230e2f32440c5091cc2502c3d983d1110114fe3088684841f20647658575041e44c48ee853f26a91b76240848312b117de58e86f10bee294c2fb8b1d0746342436e83e10a921e243bf8781103233142b2904323a5357e37093d291333c7c6af4889878a2262277c00f11110e160b184ee80a309e4028436986d20e12544c6ef151104461dd8110849b19241264321874e0c8214ac6f5052924c61b88930994b0edc87a401b86e6006a355c50b22f908fe1ed823e84ff136c355405b84fe016a010c50d0041222e1e5888a90671bac41946e78dce32926bcc3c320d934662ad93b89633038401b473580c61cd24a5c36f0c9d098e78082b307a60ecc13142dd873e0b7249ec3a11c95203e1e1880e91530ebc7c4489d86ca489a134c22b04d10d161df83449117061c9df448d8dc61232434c6f1111510160d984048dbb0d8c63945f7963a1bc436e40e9a58203a42fb87e48dbb2c6436e894b0a8e120c58e88a910d2346461883a30ed635e45fc835906da0da45d2889d18b921a69f7854716be2c6c2b2876b161221a4284940b10de207441291670e2229ec49e8e4290d30e8c2b2891723a60db44344d118f02486a58ccb1d09021b7458c894b16ba0e8c2b388ff19112c661e083c316311b764a58483163a1b74454c0e113461dac4cc46dd8af61bec2a38d110dba322c4548ae49c7b0f041e289a492972c742a3894b1c7a29ba722c81910dd38f64fb8d19878a34626bcc3c30ace203c48b818124da39826aec18124d9346672a91632015252e2a38483163a29bc68880e112961dac4a64d1188460f142ba8105258211dc738865508aa05cc7ae80950a12111402281289153459c454489d8c3a2272686c3a3122d34261e083c5183d300e2a583a1122d1cbe1b1872e97b7159c1fec81d0e8a1f3c8ee912d2262304c2c086b50caa060407583fc963b15242bd8b1d10da2f6c59e9163195d2f6e8af857b10da4fcc2c087cd167a141c6574b1d963a15ec43686fb0dba3a325adc48313792c7664985490af62d6c43686fb17b614647128b1d195d2f6e8af857b10da4fcc2c087cd0f9e1ce485b8b3d0a0f0f442834b5b8af621b42bd86fb0906108c2ba8b5b0932146427e86b51c4a15f465783330db22b048b3881c96b715245ad81051da12d6e9f985492582195465791a718292d460a48b3e8fff0ebc8b287ce8a0f108c2ba8ecb1032084c10880eb03024b043ff8655260e141a58ed3f322c62cf2588d18717b52a2631c93a895033b5c34591b31d6a032405e86330c7e3422434c86915ed24f606d860091c304c4054489f8ed62c22434c3a30f9e) (q (ReplayFast.packedGroup 6 0x3fbc35f83c50aca206e76783a31cea1b4448b869f0c620d648638aeb15051e6e2a389d10f36486c64047fd878a50023cdc7830f121dfc8e9879b22ce2b5a3cdc0db0c024f8a376c4830dd9057e082881b02be4d3a376c1750a8e01c4376850f23a61f5c3888e99135605d42a380710dda143c8e987d70e223a643e78ecf12f605d403886ed0a1e0f6c2bd88b10a8e143c8e987d70e223a643e7916715551bb61e2854713a21bb43fe848118a21e6c9c68643198e4f7c5f547fd87b615ec37d890518a60f142b28547073a24d432a8fe30f351bb6629904715ad16764c8918712d105d60ba859d0906275a346c739099116760ba859c89db1afc276459d890601c401b850f006e151c2b285810f9a206484989b4870301c401b417582ea0e042ce868d090232b2346d1bb00e20ed42bd890f0a8e2c9a2cec38102ea01c42b2859d0902322464f90930d7e22440c3881f187a1c3484e8eeb193116760ba91bb00e212042a38c890796167428786bf114d16762a38b53205635a21c0c38116821a341c081752376143c2b185470b021f3440c909318ce16747988c008d1b05d4038887923760e060ba854700e20b343fe88f10a1e16041c087cf158632b476788a487030b345af85470a1e16043e7873925722c74684885d0dda0e0472c868d03f123c62408cd68ffb01c416681750ffa151c6a3850f0b021f3440c909309022cc243cc481193d1ff63fe848120551ff65aa85471ad2120463f47d19bc62b5a360c219235a0492316d23918d10996081862d250d05d63fe8f3100e205d43fe8265194232bc2a388f284cb09940818d81250e14d47b78f1d026a16c4032812c84cb0f4c95d835904ca151c16688790a1e16043e687cf0fa23b2c767873311e239b40c2918903a203ac36048f18a8e23c243cc2cd10f21f3c767826512891ff63fe8caf0af601c40ba87fd27c2151c65091750b021f3c76787cd1032424c42c88b1a7be1bec45848f39a8e2cf23fec17500e246ec2a3857b0ffa143c3ff8b270a8e0b3428785810f9e3b3c478cd4727e91ffe9ef852b035646ac6d347fd859a1ff43ff88798a8e15ec2c0891311021b7608086dc8fff1f3c76789448ffb15ec9ef88f282eb1ffc0388175158246ec57282cd0a8e134c56b850f1a8e16046748a7082eb1ffc03887fd10f2151c8ba93e10b021f3c39c90a902060f5ca1682b31e6a30fc8e383b7248605d243cd1bb0ffb1ffc2a38071059a23c49f085810f9e1ce43fe897110f11ff639c85471942351c3fe944291e301c416688f121f638843e78ecf09a621747364e21a1f61f3c39c91870f9a20642a38d472126134c57e48f180e223c26f1d18717d923c626988f09a8f0f4495c4b578d761a9a48ec91d16ad31968498b328fff151c03887ff16a22a8c56b8b1d14f51ffe0388c65168215943ff4d11a3763282632c547059a31945934b57990635a45ab4b27964e2d7a632cc6521f61f3476588190a2e1c845994c6599022d547b38c419d961ea25a8d1bb15812d068dd8cae8fff151c8dd93e10ffe1602593cc3119b22c761e692b891ff1e049ae4665878623fa038cb1d00e23cc4371854908022d241e88664963b10046624a1389261df2200c0711e62100229ec0a1025d100629e840113ed1b76044812c8803100429e82088a0f4ea45244401880214f436e8a6f0ace284c28387cc962328448c389e69427159c2a380710b02142408387b28b5b25749088a128803100429e85ad090625722d6c0e107a216b45084b0786de4d7a0a1c6e3028514f6241853c86ab1b8c1aa45ef8dc62fe229ec5ef0a7a370a53bc66726c5272e3218b069343206476591311a8e060495f45ef8a7a17bc4d087cf1d9e14f407093f493431f34765853d0ace3d9c24189b48bdf17bc241915a8bdf151c2c084830bdd214e1b68a8c8a7b214c29e90ec9303041c7ff485380e226043e18852932f0acc32549818a7a10042408c891956159c7b38ecb1a2125ee7b18bbc8ffb1ce453b923b0ff925c639c8ac321523c241db8c4092c747c43a0881727e914be095812d08aa14ba43ccb1115851ebe1e18e408d6711941b586b28a7b01c429e84010af623da360c079025910063e1807084cb0acc43c86c107a64aec79683b50f5e099433d840092832bdc1198b0891030ed42c3815f0b6121e606d826290e7041c84b485d8f9a1f3c76587391ece2c72429c48116b91f0e083866725811ea61d788728e13060c1e48b508ddb1f343e78ecb0e723d9c2fbd0a9186d14f603885f70dc6050c36f90c50a791a3605b82628bef01c42bd85f70dee43142cc8e2f0c72190c5fb45f780e2134c29ec3d3020e199c8bb812b025a14be01c80e689a70f4c159914e892f0ebc6af40f9879621ba038c0f9098615242978cc501f201c4215c4831b8501c6038852f19890e2e8c380cd253509760c08b3e80e303e4297807102871bb467040718bee03e403891bb1b2901c607c82090bee03e429781430dbe09741aa909d1916497c12a825b00e237621aac56719162b949748f6684bb0aac1e6856718ba322c1d28f6704170bfc3a5838a828703e410485f701f214bc36f853d07622fe40a1820b1e5a036c1ca83f525e23fe2105c56715ca322c7b387450e72476c6684143a7be2b941e68c8b0306159c7b387470ee61d1439c83b1075e2cfc8d98141005e) (ReplayFast.packedGroup 6 0x29ac1f7848512b50fbe86983ef14a229544f086e10b5a286c30691bb13e11836370912f103a208c39c874b101a46ca2d6d0d313c2295484582eb13e10fbe53583ef237627da1f7c5ad0dbe1834869811907de279c2b68639075e229470e8d5f1016205406488491d961c3c8988c1311c231c21f7c5ad0dbe183431c90d313d228944528e1d079a202c40a80b71d961c3c638812b028203ac109856b14c6406c52d815314660fbc520924d14051836869908b13ee29bc17589e68b5b431453583f51bf61b845128f29148209d412d92e71bb10fbe1db82411de24b64589839707dd0556098815489530f049324469878613da074c46901d212a45348a4d14aa29b41d1911f102e1c444318a2509ee0f0c4fc908b0d5a16b2254ca4b14d611a42548a528a0f0f147a9446988d229343778a6c88d31b843728a4881d3294c0748a4d13d2290453683bf0aaa1832074c0e908d21d0c254c6390aa61ff2234ca4912b2279451e83c507364844061930b1442283c70e89ff06b60acc3188629145d03a607484690aa618e43ff88a50952202c40b88190e22141c97988631489141e40d90930a0e28ea40dca5d211628723ffc9df0ffb0f1487044a9914a205c38884a9146a28ec4318507a116285a254ca4b114a205c38884a90c72387405b94650b56218c2838a0d175e3c5450f4507a1163b8a254c4a9148e28a49c7901b148512a64a38863145a422c50a40e988d229245328a3d01d2297c35f8ec281d3041494c80e909f240342d740e9820a422c074446994a6141c23484a9149a27a44ae87d19af2064a254c4a9147a254489c89dc895312a43fe874392a644e44ef44a9949225644f280c309a911a62838743095211a437c87d08e87141c2a98743147a290451a863907a243823a1c7ff14c627a453692090e8622923ffd319148a1ff452f450793ea27bc4fc89d90c720f1428344a9895228f452089dd146a18e41e885078aaa4382254c3c90aa612a4526860d14d912a608c856d095218e43fe885113be22941d78e1d1016357c0648ecb2262304c0c480a8895315b42a98a4914ca27941d1946509aa4acc3678a0f016e141c318845d25b227fc2d5909f106a1e042548a568fa31f444ee8a3b144e4e3c8428a388fa31ffc3e890850ffa290c514938f13bd1ffe5328a470ffb154c1d192b315111f4652489e5145e443c1ad88348f37154c5444469949a27a45368d7908d222da3ccc187030a2caa3b7c54927511cbe3bf88aa8daf1b5c553814d15891b5e0a4814b188513b6849818709d913162a484c48c031dbc44545f79032180226bc27f18e5131626b815f0bee1312360c2b9003d17de2fb87cd10323314300d09318e5135e0af86e319891316038815f196d12d602084c488b70e7c1e083dc849b118422d84b484171cdc126873a82bf082c0a1815e87170ebc32182ab0715134e36f8dac86ab061c35f8eea852308cc12d8dca849b1eb441f420b849a057c038829104150b963718ae4852315ec43684832376370a105c9030a1e15ec2f78d95030a0b9414885ef05ca1b8c62e83a51b2a240c2bd886d0dbe3cb46d683bd0986470c64582ab04150b961aa8d94849b09340af86df0af64e04436424d80e2057c1668d950af6240c371824d15ca143c24187ff1b8509362bd886d0dc6120c6e1824d09a630c2126c5470dc6240c1d781850dbe0f344fe91c3167e31743a2814b0e723b3c66886c703f20934231845b0da61de434f849324d20b9426b45f78ac64732288cecb241231a2233c96d230e26521b4c187030a25f2148d09d0a5606ac6d34175963a268a0afc4830bee057c0ba854700e20a4466c85630a1e16043e687d71d961c4476383691e622c2c3cc8b3486d3158c28785810fae1c4459d82f106c61b5a178cbcd0e7e3032148c54705e20a444eb83bb01b60da42b1850f257216043eb871108ce4cd483e82010a6a057446186c088cf486c59a436981b618041dd8c83199624741b18511266a080490d814102ba1e14865846685e30a44742836885230ef41df8b3b1af226dc159810301b609941788997052204921b4c54706d21b5e2b1850f1a190da64e88c5527be0da466545f78906057c572815f02ea01c42fb8cd90a8e158c28785810f9e1ce40af918717f117de2a385f719b2158c28785810f9a1f5c765876f0e223b1c36b872f12ea29f45528ab705660f5c0818363077e061c178936f04b24452397c3a10b021f3c1db872f1e122cea397c5810fae1c443e783e106da0d8c40d46d78ac6143c1d185810fae1c441e083e106c6322a2fbce850e5e158c28785810f9e1ce436b83bf0bee2ada36bc5810fae1c4436b891707422ab2397c8f918aa232456c415f890605d42a3815f0a1e474c3e78ecf0f363d8c2a3850f1fde1afc5e546ed872e0e4419c415f8f361bb40ba807113a21cbc1dc83c50aca151c2bd87d10f021e2476588190efe1b6c8e986551902244c7b3815f16a91f463fe8bec8e5f1cbc3c187390fa11cbe39787fd873e24e4444472f978e1cbc54a479b8dda05d41e285650a8e01c43cd850f23a61f3c76787fd074639d436889170d3e18c41ac90c7130d1ff628787fd0a8e474c3e78ecf078a159406d86010a8e0e8c73a86d1122e1a7c3188359236a418c42547fd8a8e143c8e987d70e2221741b687fc90bb151c28791d30f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e6c225415182a251a21fecefd07260dc41fa83b112e22aca0aac95902aa0dc41d88549123a2c6c2b38a0d12ba23348e88aa309a230c41fe897c919b25745d888cd141d257636f9258919b2ec41d68edf0a6e14d460e864324b21b7c74d8c31101612344be850923cd0ffe02a8212868b14848db415592ba24740aa8b1b182a256450a8bb1068a308c5058aa302da233c4d183a30786027c60e88cd0f520d64765906707fd0d165058aa30ace22a47e18b6f068a302a50ac9591416283e55194651839282e5058bb123a2283682889a29417282c8e28c2294171784284850b184e23644d192111839055661784811839015602a815503ed25763788c148bc315242f0491d92ba46ec48e4a038d8e27f46fc49ff9bf231744fec6bf186925764fe895d135527f64ae8944923b257448e8c3e93f31b8c62e49f58de640f498849e5898a256a4aec91d12ba27d48dd8caf27b627924fac95d123a418474649ef84fe26d24f4c50b15a12796363862d1bf1216642c8c5e93431afc4da495d92ba24744d049d9a12628d24d0c4c52376292a4cbc4c504112576262906f12b513be4ae848314a90d3e0828579237a4a641c68199033a16c427780b5069d21268de839525324704874884892fb309c605827f186125ee8c38a0a92e302740594969873e4d0a07bc54b01ee118c870480d901a51a2297c6550a5e11ea4acc4c5144525162418c4a927325ec625491f93321dac4e2491d87b6437a48dccd115ca47645fc49138d7e424c83f91a88dd7152c375890f878a3ada3fcc3c50de21524434850b09060e8c2b183e3241e4d2c3c088190b7a3b0c36d86b70ff124164e79093136123e62858cb4909f152c94247ef8c421fba32ec565077e0e8c378854923064dbc42789350b7a1e043108819209e1a2c35e865c91e723c42cc8e3e8623155c1d280cd11e63d8c40588150e561c3c188477185fe0f1c9d2877091e7190c0668b171ec523c61da93ca80fb0f0c03e48d58122077c48f4323a1ee1a940a9832286a306441a8849c91970bfc12d920903220d4245bc3c30aae1d92458c07504de01b423c4897801e002c0d848919b0635ec0de8cea911701cc0d4435586aa41fc0cb4889856a007a43cc1b32516244a431c5551191217604285211ae9216e04f81e690a30a2c5ac433183de0cc40f4475b85fe4d9a10cd0050432021406f421981a640146ed92eb0eb6037a07ec3430a6e14d410d8219072603f44618421027d21260488342901b02dc29843558ad20d523e0c1e7013a2dea3c3c09f0a4e07c23bdc5a910391d5e66f86c7260237e20a8c13102a202a2348c50d07110a2e34880910515043e04f810e8e2b05ac0f44707824a0ad4382c101003d1a6e08388648d2346f494c8395033206741a180df21d10b8e083877a85174a640828199033a08d606f812481ef155446540c991aa268203ec3a1109100261d0856d078a0f8c16287810f061e1c40d869b1d9620643ab80bd019244c4109912d23ba04c402a80f70cb6196417082e30e0e002438a8713069a1a443e08705046a0d9c03e828a85e70aa4179480986e63aba3adc101275505660ac8169003d1d0e0c0930e856b0ad487446978a36405a113c5211f5d089611282270e5519e635f8a3e8c53108c7d188b28b8b3b2424e42d38c860b4c7b144b78ab615cc8de9299020a0e347a5820501ae034409a817310121042229d3331ec50b4e9068812847b147422141cf8cae24fa074c5770cf1011e0748a67047a114c14a8a53008e42cc0e7427b9f9e4f7413d42978dea4e020e7c6f514de073c9c089f6839f15b44f38a2312b635cc7f38964808f1bd49c089f707661bd42c793810fea4dfc1c983951f9e14dc02380b7216629bc1de856d13ce46cc39b8ecb042603ac0e7404785a604bc09582d921d200f40318297008e007c28e8f3888a7294c508823d14ce03a425b8a6f08a63cc44fb4453896e225c37a89e7230e1cdc7658c1301d615c4333847b0d0a1a0c2299388896f294c8598a1113ce0e2c51141cf839e04b2163c685086a3e8a11ec0e9047a0b1c52584b714a5141e3188628896f3cf44fb82df14de1b9442d87f2858f294c1638a4a88b71a9425b42dd875e3ba2163ca67047a0b1c16e8a6f08b60f142a986e50e86438431889f71cce0eec2ad8ebb040a035434b83950c5209b222dca231176256a163ca67047a0b1c16eca0105ba0c061b08a3e85bb288c50092e706fa49c451f42c7a1a629bc1e282c70aa60e8c37289e713ee203405b881b1c3a3f4c3a0863106b2213440b928d218d0b1e1e290d30aa60e8c3728a2313ce477c16286cf0da246cc34d8631016e4b6451885070f160c4c3c0912d0e563b2c1708c12858b0f1494042b987220ae492e423d94a6292c50885530c8629bc1e286e521c103d61dc91f502ba16c410340cb907e190c15583a307821d14765874b0eb63b3c389878105ba0b1c16291070602116c07a80f30196171438383610ea208f2424d37106ce3fda254c553095120fe1e0835b05fe246c22d472986b60bfc39447d98fb243e241ac47b08f21154213840290371554a34480d820a04aa3ffc51d25a51ff67f681f88e87292c4f3819312b518360508fe8895b35f42568dee87df11342f98444847f08fc52540e994ce294c0748a6b07de166431c8df28b5b3cc44f843ef94a6) (ReplayFast.packedGroup 6 0x1bb41c9803d045609c2144c03724120a22469c79d0ace15242c087cd081a0a0445383d311a6246c1d6916d0e462b9248dc8d3056e0dc41d885670a9216043e7891b217e2a6248dc5490792464c07583d3072e09c2469c567179645b455a48a797b245b4560479d881a167679882b722462cf2206c40d213a3cc43ce859d13060f0c2b3850907460f8c3c08ecb1d62084c0c080eb1f5e3eca3cec40d213a1e742ce88a7006e159c1e183a307c61e047658eb111a6084a453c50b17ce4844659479d87b63cc430d459d8bc210341ed8f3115da42742ce440d881a266433cce4d1389103620688cf20511036798854907b62bb4206465d8d3e49f230dcb49167a2c24908898285030adc14083712041167e407878103023b2c10980eb1f5d167671c83e50f121dfca0291d31695103653d8983167a3c3c584428998c231ac2a2862d1eb50a0e0c8880e850315ec851859d056e0a0c0f8816903de342c7038281051210322cec2b7050607c42bd90a31a160adc4c6811d0b3e35ba1ebc8ad2812142c98c8c7a8507142479890db056e15ec37d8d0b1c0e2bb414181e703020f5c13e82891bce10367ab8e2887af152491083d107922dfa141c567056e05a42a485810fae1c441eb8289050638a48268dd687af2e1c44a8b66833b0f2442c4199a50e06740cc810307ae024404e840c88cf119c4df434d8b3a26e215bc4c50cf201c4505415f82be2c64262867882bf265c038815f098a0adc5b88a5328ca42744f342b780e20d34166815f0a9216043e78739213a131430d415f82be131418682e105be0d343378071282a0ada164d0fd0cba35c43c042b78a9227dc166858114de1f3c1e88ecf1eba229c2f28a11075a123436789110c6a16f43ce4227898a01c4113849282bf131415b8549069a057c16487cf1d9e1f34765891b241228dc7b18a06923727c47b189ea82bf1314038815f149d0b262b18071059123f633c8a60913f01c4249897b13c50e261d58388911309c409648019a4a4ed474846c193b2293233cc4db0d8e37e4320c67914dd186e5888a52881b1b0420642818502413445146158756152c0fb442b8c2a186c0114421a1364d020e9c1d309fd10061d88b0687fb246c4eb434d861a3cc4170434988060802170c4c504120b82164c2c90b010b8648e8219098a27dc51f931914dd0b26815848114a5032e0659208844f28dc98c8a548433086411383b1123a0b2458c82e106e2227c2a482cd12060fb41c983bd16aa2b5c85f87450f9e08441098581030203ac28481ef025607ac04280d308410b261648219044e0b8401b92590dbe2fb41fe88eb15ad0b8610c8a0a8593089c10c857b1002282a0afc15f0902297a10cc22706921004466891d111223f41649259043210041b892590dbe1dbc1708bf915321ea46f48d7117950b8615582e128ca3d8c1d6880b069a2ad2170d46515c90b2648e88cd11fa0384164864101c20f342b38483085625844cd83af0f523b2c40c821310ae0b841a6898e8857120c72642c9885603842418999119a247447e8401224e02dc0b283cd06e20ec41558f63075a190c16449178c3a112a47ecd9508020dc4a02925911fa086680280b30122021404e821891fb10043b78962869301c4113895d069119062b382e50bde2eec6e14349844e01c41b8864107620d243b78efd072615245658cc5217e2f6a1a4c8cd0c82152466289c5079a159c4b2916b0e9614241a44889844e01c42bd88008edf40140b2912701a2035c2d88ddb010a079a371c6e319151bc63718cd08aff14841a2809f099e04b4237c01103dd0ffe237916c85fb1bc41d0856707821cfc47f878311523b2c39c83ff1d610b2640588130e561d7417e92a10591089e1138037119a15fc3b788890de20f0447e80f715ad23f68e884a917d922260af8a608edf089c650457f844e32da249c4c5149d086610c8888844f089c378857f044e23341e6807121ca15ec47e89170df603dc2a3856715ca477c3b78bdb0c621a0c32a89f3030211643bc849321e5245e038889f00e240144ab8483123d23f62bf8227119a0f340388917074625c428d88fd0bd633124b8c567074623341e68acb142a32ca48bc07102ca0f342b390050746152496b89c511b2449c28485b1122e02140d0835903cd089e8768071044e146c2bf897119262b043d485eb195d28361d78567232648842c08f2100a925c68e28070844f23342bf83cd0ace01c44b88c9b158205fc109821101d60604113497180e2324c24189711379227e8e88b188aff2474510891d119a2834038889f0afe146c50784131631190648e8b488aff227c2a483c1141e15fc5a78a7b0c82483a2bfca7b08de300c1ac857e913f01c4802889f12af3b7c89385b10202255a44fc0e1113e2d220bfc3af02fd289e155911094431bc459e4a1fa4163ac23a1c80b102a3b2c38782110e8631c20e7c63b075a073a50bc09d0302461250ac8a907c5104e24c85750846027c22284130396115407d8476941f2c2453d94191691283648e8b3c9417131453049718a4223624acce71169123360aa8bfe84bb46dc04f814104ba07ba320c4af120d15fe1db857f115503b62a4856709060f442858495091a229c8c990390c8218d435b86bb01da1dda0a8c54b0786159c3e687cf1d961ce4758821302a23aca268c42325a6)) (q (ReplayFast.packedGroup 6 0x5460a8854b061a015410c856309b6055415b81b3079a092415d85090a16245417e93ed06e2097215dc249061a01540aa83cd02a2152c10c82b7239e48843e787d70302064439c8711097e1cfc0a081ed18d10926186805502aa0f342a5821909b611249108191179507b61b8885a82a30c3402a82190ac6136c48e8249281207b40a84249861a015410c891d04920552140cb45253d09261e6854b09b609247d99221032226d2124c54b09b60f5c8b54151861a03be48e8b0880ab015415b80ef1e62471453d815100aa3cc412441eda2da260a0a8c79d00ab054402a859d056e03bc8e2926b1595054615b80ef238a2a6402ac0550b3a0e842a583c305020c3415b80ef094e06cc0a888ff03da08942098509141905461d0854b0786129c18682b7036623fc1128ecb141a3ac42848a1680ab01545e58bed26322fe202ac59d07420a0418682b701de129c0d9851b00aa054415b851b07861aa41a0405580aa0a0415b80ef0a36167415d8eb1030221cc1a0c09d23090aee76587a917c1054620981ec80ab16741e183ff061a0adc07791c5094e06cc1d1805526ba1e043c18ecb0e723b3c0f683410a921d949048ad480ab167418682b701de47141d183c307fe05442b384a7036615249fd82bb1d62084c2848413153222d402a42bb8ace2b9c3e68ecb05762f2a2cec2b701de47148918bd908032b04a328c9287ff03bc20083fe83db15241e1856711fe07b48344413856e05b439c87410f06205ca078e7506b21972200c3c327f6357475843ff856e03bc8e29123094e2f641d6841310162054387830d056e448c2a485671d9606cc560859d042207b67658213044a01520a8c30d056e03bc14091c5224604642b3816d05be0dcc04e83ff08020f0c0a885e1115614240f686a983023ac430dcecb11fd17861e187d70e224d720a8c3c3036615249fd8eb1030207b42848151153110062a4856717b210042c0850903da0604209880b1d9608442cec3c918d1104e7b18da5192110063e687cf1d963b3c6d28c672412327a1ffc2b7050203bc28d8412872f26642418be085030adc140939f01dd0d066d28c8885132a4c376899081df03bc15b82891dbe14d429c910306820f6c7bc42899e620a241a083db0c350d06144859c859307c40f3850928990a2615b80ef05920a248a98ede85930a048f082890af60e5a144c0ef1e620adc144834105920f441ff891f27da3b7c2a183d70d8e37e43b2888287ff0a2428482b701de236444c42c98a120adc0778165059222b21a0c509056e03bc0b2844905932364404828085130adc07782c9123e0d0495b82888683159c2a485810f9e3b3c6d28caa8593247c2f08bd8857748245f642718e72461c5a4422b8ace16043e68ecb244244c41e48c7c81df3cc41158b0904562a641158be7061a0adc0d982df0a9203bc115827102a20f0c2b38f590a12159c5fc886f0891091e1d787391d9e4bd40fb415187860ebc2b3858127ce48843e787391222054402a422b848e08ac79882bb10d22d7a15dc2b72246091c7988b3c848f08ac2a482b7048e448c5608289875a3f1a123c22b056e448c2a483ab0ace16043e787391f8e461c649422b9e6208ac53d8f31049208ae11585670a920adc2bd91230df6091c56083ad15ca2ad495986d10c621a1c341861d0caa1aa4546424795c21204565422b8456159c15b857b28ca091c48f86fb051232341e188ff1d96206410980eb013e04a405b8e1d0c621a0c3e28cd0851303bc4e64247a8ca159c454891f112a324a115c0ef0456247c144824727d90a26a32891f020e0a2445b8cc0851314243d98cae848f22dc667850b19a908ae2b38509056e26d414080a307920dcc3a18ee713a903be08c822b048d001e077800684570aec08c82b70af608ac16482890146100405986f685930464115857b05920d041cbc6fb14ed0d0615b80a301661002164c11904560d0415d82df0af61bdc20082c886830464798834107ae00da1a0c54922c21cdc15d88cf056e046411583730af60e5c1d883410dee4d7a1a0c2b7023208ac15d88cf0a92458439b839707620dcc9af9005068202ca1cbc20f195d0b262438abf15c621fc1648c8885773cc4584826994f60926a328b48848f152445383d307fe159c2c087cd0f9e1ce4123916d07fa0eb43918ab4848f2a642a483ff0ace16043e78ecf0e721f3476588a707a60ec415b828106e6234c01b9005075e42fc8d98c711dae1b441cb8307016e050434f8631048e0cec15d82690492008a469d2091795229e2a483ff0ace16043eb87110512225445343ff9e62234c2b28b0b07fe29f2469c91b161102a689880a9182519e64f48ad6889324ac5f642899532233c5ec428185024274115428185020a2433c440da8ca2712144c40d123e4f92140c40d04e3247c5ec422b84e2103414082b70af6234c1dc8289056e4fb480280990e4e108c2ba822b0891234e48f88d29257142c5f348d384e2103414082b727da40141a0c72701ca0d02138c40d04e2247c4de427184e24274469491fa2460ada48dd16d14f51e767988b088ddb35cc5e743f1a8ca2cda138c8d304e20adc1dc857b05130dc41e990a307e109c63ce85670a9216043e78ecf0f9a3b2c15b828111a610342bd86fb17b224ac34f8289200a09c40f28e2484e305941dc8b7b22aa) (ReplayFast.packedGroup 6 0x25c4ac94690e7a1d7407283a100aa3adc1c382c302a2339c11980a312ed0f5e432899910ca0f5c1e583c327b227121ebc09710ca260a1e5d02910ca25ca1dec097130504c650982dc818f060440740a98ace152c2c085030f9a3b2c89887cf0e72152c1d5861512f2031c0988ecb07a208940544311812e2c22178c73f16350a0e04b8b3c84933b2c40c822d89ca44c20ccc055177905ae9c794651965056e1ad828282a32bec58f946514e5042e04b8a7a82073d4438f40978206056c04b91e9006d025e0a8815b020600dc28d8499033e1d3402a9171021605ac0f481eb14f2025c1bb415b833205448a883e7071e056c1c681670aba015411680450a4e168424d8b728333040c0cc82f10492120c13f8bc285e3266c2418be283330bc4188819922e6120c2fb873686231c7408189d685e32b941cb881d1d9e0ef2140c3411569092608189988333040c4eb891d020626d40819093103a16a40b0cf311345040e0818f3102c2092414082f1123a46ec0cc8bc085e3040c6394281a37631aa124c1611e62040c63982f117950666745831118010586124810382a24f6c42f81991e6224740b0810317de32e41408c2882c32a545638a9f2376058455d431185560c421decacb1ec62a62178d3db283225f2124c15110be2ad2081cd1127b60154629810317d906660cc82490796424c40e82f11e62247417f83a70e2646ec60a82ab17b10bc60cc815110be2d42124cb410333066435f9093103e1dcc48e87b50f1906661df80550332331462e824917f106660a8885f15c9040e2a583cb06b60bc4394832523c602dc60d81030332049a0edcf6317cd05861ad866c82a305840a889cd03b632cc89d8be683b70544798816103b627321a5c2ef1f45076e2418c1882a305840a880550af60d2c48e83bd006e47a40cf864f0df634e40b181db00863f2a1dec91d077a120c87b85f710150ef64da8d2b21250d2e0b083338e3a275a0b0c34f02a105568bf86aa82a30584199854b02a247a4798891d074e0ef40aa856507ae2f44607917322da0f3c1a543d78aca152c1e286eb175620dc3c0857d1ec105561eb8c9c82a30ccc0b0815102aa0ff401b83ff04fe2f121ffd1730e6e20648498c7a87fb332c5f48563115a45b20aacf31123a05840a8899d13a205544ca43d797d23ae461243bd82c205444e6433395a205860a8816107ae0ef42b2891d26e21cdc39c88190f9e1aac77685091e6200dc8f4833310dd0ef602a83bd0e721f3c355803723d232ba1ebc16102a23cc448e93710e721e0c4a383d7074226d43758837174d0f5e48e93710e721e0c1d0883718610ef69b889ad23b22efa0b0c161077a47a456043bd8a8a054457285650cf216043e68819006e0e5e8498ab482c33cc448e81610aca2a6c55b883f15490586798891d04ba0e740a883e30f061ce43c08819072e00dc2a281610a1221bc1fe43978a8a158c285816084bb0f041e28aa482c30e747b0415184ba3cc40b091bb27b60542178c56522de0ef41c9819f22e2152c84f8c030282142489b839703d1054648e8151199631dc5f28c210e52325a0a8c2f102a23272178c2f106822f14602941918d90d068498ebd128d097648e816115a62ac412e93db1599097684988250e22251c12e42f197d231f465a83bf04930d6c8f141618a8a3cc448e816126e20e9c39b873910321e0c3e782490d5624742a2834122de0ef40cf9171123a251c1f082f106b2159487c91d30d6a14248a481ef072f02444614341928e301c39f8bc682c346ec79893db02c22b5a17ec35b15690a0615583c7062105467988c0f18c20544991425da3762ae2124d1bb0492247479891bd27b60ef46478bd3182217f463142498ac6142c24a8caf123a054c94c81811226317c5e0908f0e6e1cec3be87ad08ad07b60658ae482c3247408291bd25320ef40c08ae502c21d6442480b712262a4454e8aaf26da2a0c119896882c320643d888571da6195481a4155939e26c43bd890482a32f442d48c6081df05b43c340cb8d7e2ad202fc1911225015602f80cb00aa0c3448e8269061a03bc02ac1510a9201520a8c05f0197471415b4055861a01540658155079a0adc0d98151075a100439f876b0f02089417e8aca82a30c3402a821915322f843d48ecb11a5032e186805502aa0f3415b805f02da086426d891d07620dc406585090a92054416481eb013a02140b081b082a3017c18682b700aa08640aa91eb072e054455a931915c90546140840c8197152418682b706e20ec402f805502aa0f340b692210302032c3e0839307d9032e18680550432055415b805f23d6129c0d983cd244206448b5825d1056283202fc30d00aa247410c856300be38e426d94090492160202fc30d00aa086426d815500be15240a884490a164fb448a8cb3019631ea0a8c05f061a01540aa83cd0432158c2c092210f9e1f5c0c88ecf0e22216439f8bca80bf054418680550432136c15b837100be07b4284867902ca46da0f6c05f061a0adc2a4805502aa0f340a88219244206040c881ed02ca2ad202fc30d0a92015410c805f09b63ecc28582bb890632ca02fc30d056e0dc402a8155079a05448c9916b244203ac4b9818102ca3b7c498805f059109761e6922122d606444b34151861a015410c84db123a0544a0491cf04931f3440c8c6516bd))) (q (q (ReplayFast.packedGroup 6 0x31c9d78a8d27322df2064c09f08de46da063caab164a159c0bf8213079230d2054c09f10ca04bc05580e7008201140f492d3112d001600080550a9202a41ac8375000a32246678cc118b62e841d282ff0d4a190c11990ea800b001402a800101520dd432780c7189e32cc0648b94818f1664063863b0d4a3a4a064c63d03b5031e02a8481189502a6000800500aa0ed404b8f8b018e2d746678c5b185e0e9487b82ab079a02a2063c05f0a12000404f81ef000a0ed47c580550a92025c2bd86f7210e23c488988a315ee2dbc0e78ba481533dd464440058002017c28480c7015206240028ad1024a0dd40648cd0824b027c09283c918f50326667809f074a12040648c190ec231b2064c54b01921cdc3fe41258a96159c16481ef0282060457c8614800b062405480c7000201542a2938f0ace2b846d2880b1d9604941ba8004824b027c08783450302066c0be8ab500820f248a681248313025c5a7810b0152031c00080970afe0e941ac8375166625043ad40a9818e017c33c938f0152333a063c0551556316c054c63b117e387202fc05f0152031c0a8c09f0a42219409780ab01ae376c0f4884110ba10a420b86170895031e161856702a2027400083750a92031c0c48581271e08ac3e781810e7216cc0f341898586031c0a8854926da03ac1d286b10d9e20443b6880b1d962ad4141888515ca0f2417f86bd0d72197c395818d03120d1c15682af046e0c7a063c0c70587054404b8055164a025c53d8b4f21ee205438792510a610a0e3588ae513f61b3a0a8c001012e0b8c0a885490506159c0028581271e1f3c63d8c230b523342141c3d3074a159c0028581271e1f3463d872319a100161d286b1156a2a340028f110d9d054604b82e3018f01545558151189502a6000809700aa15ec05488f70b321bdc84388f10506159c18882c3018e2e82161c2331c92190c16143118af61bdc2cc8055127638ba141c57b0dee0a0c5a486431f3e2bda063cda50902202c5c88b69103250aa054c0550af61bdc18880c70c9e046471880a90d61031e2a480c6862300042bd86f7210e025c171c05514f62c941d58af7046637541918b4e85072c8c2408b1e80bf017c2a383bd0505067624a819c8507017c04b8f6310162064138cb5f18ca2d520edc23311e506767b1880b205e0fc20a8c5670a8e0334274405f812e2d2465b8cb3198a017c63940c78ace316c3858da48153159c2a485810f9e1ce46a693710152333a000c00117b200040638b5b0339031e000815100aa15ec0638c9303b6166437e87a4818f031c284800100aa15ec9f6819d013e193c7708e310c861bf4715867f2721031e0a882710796031a138c00100aa193c7708e230a42031e000819d0a92025c063838683b7027c0b383e70a4e1e1c1c6839106ee1874263844d1f7a462c8a78f2e833b000464940c78ac6159c59c4005874a08cc0ce400180022f8406380050002076c141803717960e742a383c30ace0d6c731827085070e742b3815b179509c61e1856706b6167c4a340c7800a00040a88be10332031c1e5854717ce1a944148bca818f151c1d1856704e21e243bf85810a12031c22442718332251c5e541db80020662063c09f02ce1e1c0f48359018d00961e084f6800b0c44000c05507ae000424189ab121609c2000c3d702a200042b383c31ec60a0c4058ecb042603ac096812b010a2102000c15102320f5c0ed84db012e06cc02a8b251ec61dac40b8711004a251c17183fd0c9e2bdc04e8b2d1bca36ac68380010e320012171c19b03422ba458785b105c50ff60b3851b09320f9c7fd81eb03d20e3c068808511a90fc62598f6287af076c0a8809716920f0c1eb8fd10d3e21121ebc0550a92312c65986a5105231ca1e5c1670a36455c7fd804501a2376c45e428387863d8c14188150a121cba1dec567070f33a42c0434d8a1632ca0edc09703b6046401b8e33112a120c3c08ecb241231ca0edc1db006e0ef4166c9d705134c644da41db812e05440ed816707ce3fec1c6839105120b349358cb6859b025c0a881671ff60f9c1c6839105120b342a483c302ce0d347b18283102a142486e434d89ae3312161c63b19810a2605b82890af61bec2cc8e2f0c862d22141cf630c86202c8c18ecb06b2287a0edc0550af6076c37d864f1a1e38c20edc055012e0a0c2a482c3115a142c1248cb31016076a161d3e701d62192141c2cd1c725024141858085132d24169914f16350a0e3e78ecf1ec639d47078b1e84e3251c4da419d86ba0c7a0a8c2710586152c1418151069a0a220a8c15101d609c41618097070e159c39b87411d96205c0ce8212869b45841a6438787e22bfa141c27102a203ac08382830ace1004a188ba90e8a4a9a141c27105050bc61e883cd182d0b0e5608271870e0b0c17888cf04e226621c3c2f10ace054407583c30c36084a178c09704e24ff404b82c304e20394967946512fd09c6161815104e2159c07583c304263b2c3c092b484e30c4404b82c302a2041c17882710f050b0e0a880eb0216159c1e182131d961e0444a8a9882a321940a882c31322120c5e742c390ca05441e580e500aa26f40608d2d0906338c61c80a301322e041278d44845b20743a287cf045a16020a8c09710ca01541e5854b07ae233c4ac94690e721e0c0a88afb128e2bf20a8c54b119e) (ReplayFast.packedGroup 6 0x8b2079c3af079a02d43d4822501e507764b580b5000a2c640d984a712e620e44e280f3875e0f342b380b50f523b2c40c82492262304c36d86d9239e1234506818f01e6196c32c86b70f9e18fc0ee859482bf057c12a818d186202d451185491a8d057e0c6822b04c247ac0af8483063d057e0af895a84c3098424182891176324a144c483105a3252130c0b50599095605a800516320a2461840b9817216f43bb422b84aa01c401b82610456098405a8289a632302a115c071006e0f4411542618a9202d413088cd02aa3092130c0b5090623e48b54255816a01c401b828900e200dca2f80b5139e269428583cd244206444db425182fe120c50d422f82fe13ba115c0b5090603c41a68549232508a61ce883683bb1ce41d38689122224320c6c071006d053e79d8004802b02d400a8004828b04e40bd4071816a01c40708004823702d40028a0922da277a030c4830ac60ea42a480b507823d9424387810f061e24870920f1ec21ce435186a11596241c0fc8225029e051418980b9023e046c38982b10c8a1fb422887010dfe1df420d826109be01820bacb190009057e2a480b502e9050e18b80b5831a02d4885848307ed02d636f80b5031a49640af40b593f207740a140158452055c1c280b5002a08e2114cd33045e0e4c1dd82011a26081205ac57902c6055c1c28229016907762bd886d03ba134c11590ed27360772115c2e5031a039419181dd061a1b7c2f780c10cce1a149b182511a8a0952101c35b040507760ee90ec841307b456b41dd898607740bf86df210e08220eec30d04560ed40ee86df27024f2c12a85ef0dc6236c148422b83ba1b7c9c085490646095417285ef04660e9c98a916083bb0c8c12a8d9521de03c43a4876303ba17bc11586e283bb063458c81dd0dc50ef64d089d6864706346e1420d80ca06a2101c39d207d06667e490750405063636f90ed031a421c0cc80711205063610690ed03321b7c4fc9119031908361de807121da0ef48f48d950ace1b8c1e48549041a0c8c172420da1da1b7c12a830d041a0ed49e593af0bdd0ef60cc890287574da43444265875208cc15583c705fe0d7488b86cb0ed107761ae83aa833305fc0ee90ed03320f4c2b186df05ca0824371854b210e496484c89f9072209946ca83c90645066636f90ed033205fc1de4199a4b206621dec2090dbe43b41fa8359210e136c4fc86e304aa0ef46ca83ab12f90ef68dd90ec87570f34465426984d232ba1c3c49508b50d465e580cd18e50d1e288873683bb0d1c36f857b10da32ec0bf83f51b2a08241b883750dc647ac10689f911e209540c886f10bde08cc285835103ba36721a8cdaf2226076471d43478dbe36b4876430f816e0c3a18fc17f14a50c5e05982b686233b3c39c83af1d6a07ec31880b720890bc67458c17078e31aa059c69b0165034e30e937a8197007417840b38166034c1e680cb013e2194075834681a700140c482bb063e25f2059c09f000a06241458b1b06a20aec36e8865166603ac06980b305e22d7457b882116bd034e00281890576003c0e584cf016e0a2c36e80cb0a96034c59982ff074e2d5404f8b5f04e2207439c908d03f62d3c0a0878706220d6418b4351800a0a2c58d800505162cf41e080cb01ee2d221a3c56704261d1439c926f025d0d1640588151d961c3c109888f11c90c8e04f8865025e03ac05b82131fce239218fc00f0395034e48e8b24819700141618005013e04bc06c80d30576072c145886501d62b9453d8ad7019642ba059c0b324b10abe12d82ae8623149c38a42f186e6056465242af85fe0d7415742e39ed60c22170c667020e4db4681420da10e3cb41ca820c8593062438241cb8942072a161c0db077608040ab8d3317661c1a15dc4cf0dba037a123c557048d0ad60388492855f0f241a842ad84ea27d2141c56909d909a626d862c846f1b9499e422b878e289a10cd3e310f1076e1e182f0839f0ed47c5419d919a2ff2000c2bf0001066618682e0831b0c3410c418981a60ad20bfc1b30989042e2ae883081db0ea431540c78dca1fca002c00101da00142418998800b2f84000c001018e00141d5810b22e6120c39b8ecb21de30741e98cc50e4631ca085c0ed081a0016000800501da47ac07cd02912e503b60028527000247ac04b80a8818f000400291eb012e09a2002c00517ce0014063819921ee202c0aa8bed041e2fe2063c0971612001606382bb000a2734063c05501da031c4a290f71016206407c8483041e331207cc09716662d7c2b2852101f1031e00080c700aa001404b89ab074a1a944c190f710221db4405810b13460aac1e6872b05fe26d2085c3a5076a3e2c89a8359131a44244da40c781da031c0bf90f71016205438791730216083c572417f8a8a025c02a817f1556458439b820f18b905fe5398de5253903b6002809700aa00dc0bf8155075a2c9446880ed18b905fe00280370a16158c02a8545135606744e240c780aa00144d5938f12e5017e9fb8e86800b000402a805f0a12031c002809f10ca04bc064837511e205fa002c001000a031c02f850900aa142c04f886502a204bc62980c906ea23c49d78b98818f000402f850900aa031c04f8865025e03241ba8fc902ff313c9d78b94824b11bc0f840c78002017c284809700aa027c432812f01d603241ac83751f92)) (q (ReplayFast.packedGroup 6 0xe5415a85d90b46146c7048f4504cd0ade0008adc856b0b541c1867f0d5d006e08c825102120dcc00d8165006e0c148938d3301aa08e46ed808b03cd0ac623584f08517156c8fa416b802a0026000800900fa334c0008cdf10da32f40008453190901f6004807d15ae224c475407d801201f414590b902d61b7c2c78509070e046a145d19728ca312a03ec00915ca2aac03e869b154501f637283c5073e0aac2b88b4d15a2492487b83671016204c546872b0eba0c3c298400980123364000800919be0ad40048ae500fa0a2c5fc407d96be0f0c1588ba500fa15c45a68cd08123024414842b580123172158c53126da02dc07591b31fce4862004c0090cde1be43748dfa8013000400486fb10da055456e8cdb17e621441e2878b225a19540008cbd19a615a42ab8683258618c47898eb51c2610fc1a240098562465c5558bbd189600241458b248013155c1d088d10366046434d8bff00120b144068b7685630ac454c86e5271e42e45f342b185622b5c449938f21723322158d0b905161b9415a82b114f50ad61a0938f18f50ac655a82fd0b8d0a4606f812e8287042401b9171028645ba085c109006e21d4085416780022bba085c109006e148414481670932042c7ea4289800220ec32786fb10da38c2140c0010c0d09860d081e100d2081429b8f7c80b737a46ec8da11be2016c6fb42559a564772128c2510ab6042485e803684a300041dd83e715dd092637c910c846f15cc463422f845e1bbc3728ce0845f32ac3708cae845b00043ab422b80022e72114c0011909089e0008bf283bb00045ac418d89b61b1c4ff417f8dde316a0bad3330d9d057e2b592d682b7000401489d282ab000462b414f8dbe130408d41099a3204220a1c38d24a9046e3728cd08213000426d875681f3000442a40f780024c22079c485198903865eb8643192102e631d8639179d02d60008c2a81671a54252409780023332038c00113a501860008cdc80ab000466f40158002329a002c38d043500060008f31000a0adc00a80b500aa00041db807100c2025c784881d18c9025e05c8061816a001402a82b7000201842a48071002a0edc98c822d1e122ad2038c2b7016a02cc1994005828605fc04b8483000a01c4515400580e202d4002801501c2280c1994097935601c60a1809700e203cc00080b5000a0ecc07b8333002a3c2440e909304aa26d207bc06101f103ce04b80f300e305fc038906f206d03ce079809711320ccc00a80b5000a3a341a08255000202d44e287a904923cf44c140f3812e018407b80f3070103de0848061016a00541408ae481e7143c4f34097816a0c5c04b40b980c229ea04bc0b502be03cc2b280970a9616043e7873908e602e40ad815512b502e62b280b50a9616043e7873908e61f5c38887cd103201840a782ed1066046c3608b18812f03cc05c8565016a15242c087cf0e72025a05cc0f30a9202d42b285810f9a20640af80610a2e27746a380b914e903ce0af80f701e5057e05a800502be056c05a801502be473c3e6881902ea424c3e782ed106631a20bac15f016a00140ad815f016a00548e787d70e2202d46458947195d057e00a8563016a018407985490b021f3440c839682b7000405a8b19076623a48e74155a2da284207bc381016a03da0a7c953128e2542084c061158103de9c18a6e81e70184572409782fe018400a8b19113d01860bf80610906025c00080b5044e16b205ccf310001025e04b80b9000202d40028109002a09fc59940b9812e000405a800502122d7a04bc061012e005405a8260812f02d40028015012e02e407980f724123b2c3c08483239231347e18b9081ef120c63a40f3812e00542b180b5073a056c64540b9890e120c6614097800202e489191eb012e317205cc4831929025e05a8155002901860a1895b000202d40028109002a0b344c14015816a00140598b18800305fc00080f3016a018400a91bb163201c404b8a1c80c3136c000897c802b005400080f3016a018408c8b19012e02e451240618286018200ac17f002902e605a8097140a276c3758a1880c3000405a8175129900060bf806120de0002030c0b5000a00040308119163209fc12a4001800203cc8dd895b000203cc8dd8061016a00144f78b18800303dc83780f70232005403083cf0aca03cc48e80b50002001458c8549090e053c11486cd21c23b0c3c084830d421a8c35d881901721b6c32c8ff50fda21c4380414fa7ca03de00a80f7016a0c5c4f240f780c2053c1e780b5016625cc07b89c4829f02d405989bc802b03cc00a906f01e6050c00a895a80c305fc537806101e602d4002887b174a322c46d8eda80c302d4059800516320004079891d029e32bc03080b50166275a0a7c15f029e29ba0afc0f3123a02d418b8071006e05560aa8cd081e7050c0799406817302d41e785631eca3b0c42787f90f061adc35d84dd046e45ec32c80b8829f02d40a740f383ba03cc12880f303ba120c15a815f03ba03cc11790ef0e96208c2b383cd016a1b6c32c80f1215e17943a284830d6e15248b58d4709ba1de405c89e081e7268c0af81dd045608bc0c680b512d6129c6a3894901e625520eec1dd05121c7205ccecf0e720ebc8d98ed71d6a244405c4289816a001458c8261a63209562418c7283bb268c0af822b03ba275a116c567016a) (q (ReplayFast.packedGroup 6 0x14dc824433586fe1acc43042ed82f20bb2100cb4919262b2c3d78cb2836b36a468281b51b09036e2b68d5e8123174c0484069a66a0edc06d820102ba0b240344333824e2e1a195c36d06ca31a2188cea108c2356a182c79903062d0a093c36d06c62df2034c069024d0b8677b866a85a332c463686bf196901a61db818920fa0804201806920190b3e44882cf036a070c6d342cf9a0206e467742cb80ea19a422542c387464ac215dcba5173209fc5be421583b60852154c5391f8909a60048ee0849714e43c941318aae1e040988782848b202c40a8ecb0e1e485c8ac946884330c5c10c89d515c2434c5ae8bf70b723b1c3a28ecf1ec6330211ccc5b029a2b3a10cc31704323224570818706c6275484590d3185e333c6708bf7213a1afc3b88c5a84333384286849515c20c5c64485b90505084e1e287d88423155c46442078c5a09a465141cb8c760eb41df836321c5058e39685730ab621040b188c31e95068636a93d6805f18e4017419b878649fc90c41758dca0e8c1e2856906da39048688935127a131c761416b844e08cc0aa413b80260ada076c6390c762c02074c9cb168d02c60c28187166101761af82ff0d4a3e62009c0130bf646ec0384013802624a402e80ed059d017600989290aee19341ea93370bf6312402e8167080602c4195405d80260ed42fd805d0052091202ec013125204ec08c8ff90d9201141ea8577043631240b5805d09f2463c074416b87aa004c2bb821b0c9a24a427a92a51ff10176074816b0c3a004c1da805d048905ae09d83b50026046449492550a6e47a402383d50aee086c2fd8175076a004c08c89290276495429b857702d505d62db8221045505ae1518f31049503a60748cba8277004c1ea8577043639fc92240ed807600e47fc40e98bf61bda02ec5fb0051004e8dd803702124ec4916805d02d60ed42bc88070026080202ec3d5076a0fb41ea8591076a0f5402e91bb006e04240238f310bf61f24008806b01d208e40888491091e04ec22883c705520b2c28680ed08260dbc46d9331066614ac71d416ba37600dc08483d5076a4e143ee899304350176103805d0a6a4cda02ec201040e3d3c02e401387aa4ce4009821a81d303541ea80dd01d23dbc2ae8119006e042402380290a560864262890882770f541da816b043604ec1cc416b87aa0ed429a87bd1edd05660ad84b2827b06cc253410f8c3a0a9207bc397064612a41c340ef8b9a174c34340cb87ce486c1fb40918092105a017c3af114a249c70e880b005e3b2c112821111c2084a026c0f701220b0c0b583b70586027c0e581890232219436e82bb099e03bc0838159001e032c18281250abe079c19c8335027a175c168819504564b9c22384f3009a19bc1219453005a33ea026c159076e10ec7e0804d0c3e39e4a068338809b036402640918396043c0c4809081ef062407b8175012306846ed819b012105d60e5810f01ef0ecc0e583ed07260fd436f82c31f1646ec07b86c705c209d497382b703ba02d42438449045201542aa83af04b647740ba8e5b103a1a7c1ae831121760552170c22903960fd407b86df23760774224822b00aa4db48ee80eb0b89072e0e582e109de0dd436392e7045603dc05a822904b6395a277c2e10586072c0b5837325ce08ac05a8edb04510b86170828089db03dc3638e9c89d318e437783c321a1072e04f8189025e04b406c81010396007a272c1d911a9000600083a321c5137e1c386e50709135e9ed800889a715ac0c28922898f188434585bd16ad00060009278808f000402344c5800220ea261c001274d13060008bf0897f000489544b380024d4a253c001250500a600080288943000485a449b80024cb224bc001252d124e0009246892300044d9448f8002267a245c00109151236000892c890f000465e448380022702240c0010a2511ce000849088df000424744658002145222dc0011865115e0008c8688a300044e444498002334a214c0011771106e0008c46882700044d4440d800228b2202c001187510060008c5887ff000453443fd8002299a1fbc00117910fc60008bde87cf00045ea43d780022db21e6c00116c50e9e0008af2872f000454b438780022af21c2c00115bd0e0e0008ac8870300045544367800225ba1adc001173d0d360008a8a868b00045c643338002262a191c00115410c7e0008ada862f000466d4313800232fa187c00118590bf60008bf483a7074c33192d485db0dfc23284051afd05fe0bf8c3e85cb112c22382cd8a46418a15ac0ab02464e1a14dc3c50dca23d213ec55b1dbe042a126c14b0aa2143424a856b041609340fa41218aaa030c09042738ada125a133c98706ca26ba121ce531a3e09f4737416d82da29fc0628a8682db03040618b60811700049548aa8802f0ecc1ba8f33210e21f41c98395002e090419383351d8205b431286f6802f000484386df10fa21ec00b8cdb000230ac00092fb00a9005e00d887b1e6621f48438375045a0e541d98119011619fc82282d504860a6c00b8fa92591022e00d887b10fa0ad405b808b00f20b32045c001003621f41ba822d04ce4e2c00b85f91bee3cbc139883b0aea1a5a00bc375002e022c0d08e0903ce146c0be42cd80022b746158c5716b20ea4162c55701e2048215ac0a32489099e11683750c9e0ecc843887d1e66) (ReplayFast.packedGroup 6 0x1f409e814f9dc2046c1a08c7a800f046409e810b15a23b8426280071ebe47540a7817f98460e6c6594007996604f477083c309b604640858ad1036601f435186a1018635cc39b8ecb1032334408d82170ada304c8988e1d09aa001c36d413d860a131203ec07d0dbe1314886807d027a28c413991971dc104f60d98179189e2aac0a5813d098a01f436f858f189605fc7af91971dc20a5c8dd81f98206072e0728d2e82ff313c126851d1a1d01f609e84c500fa09cc8598aab098a04f403e86f5189e0c4c518407d80fa0b0c0e5817f1355072e2628ee100fa07e41618245096e2aaa03ecee11ebe01f4555820f098a434c5de8939102e1c440e5873f17fd072e62e81cb0d3628c2107cf5f00fa2aac4d5810b02ff28c409e84c502fe3d7c13682971e62312c5de913b17fd05fe262813d02fe3b8462e81cb874624cc61a417f989e42cc5558c5d075e0bec1e8873709a6083c687413d98b6072c4d5831f039605fc1908f5f18b6313c2a784c518ba1b84149810904a2343c5de813d0c7624fc32a8628852705fc26283b50ab642540e5926724ba05fc2628c5d06423d7c0e589ab18b64c845ff855b218a0c2c4598d0e839705fc1908f5f18b6313c2a784c50396434c62e813d1276312c37080db127e2ffc32a82731fd2073c08382f505260dea0e5c4c502fe0c847af8c5b155609cc5188c4b075e313c17d8741102e09344528d0f0dbe22ba0bfcee102fe0c0c7af417f9896131416182fd1dc2316c0bf8bbd0d5a00945ff417f858628c40bf8ee118b6313c2a781cb18690bf651882fd15550c8662d91bb1356004c18fcaab18ba1b84187431382f23622185cc5d18b61b8437c830b1ebe004c8dd8aab13560c3e89c8c4a8617316c3708a31189e143424a8569098a06142b8830f260a113c3dc84eb08320c2c075865f0e96208c7da912c861f0f443a291c28617313c982844f1f0509ce2628c5d06161bd462d8c4b05863d7c26284851d9a346404f8fe9155609cc5ff430b9f6e1312161cf3117fe312c16184c5237626ac294913f090a316a182c6f51f6d0b0e1618aab069e042a161cee1232e07cc7708c4b0736135c7664245989e091477041f9878a317203ecc4f0a9e3b841d184c507860b0c1f1814b0f0628c439c807d03f226ac0618c4a848b28c44268e4080fb07cc2a783a300fa15bc28f835d18ba312c2b691e7048a1cdc97681f886070f0c62d84f718950bf66278ee10cd61d0440b8c5b02fe229462542e798b61a9466742bd8ada203a0a8c3cb02a10186030822c8183039469a853f01820fc2155cf170641097e6c886751b25087e30682b3043d09568d58640810b0214272424f99c242ac64440938126182a11cce2d0ce23a5a111c3f507a60fcc111839106ea087a111c3d303420f4c1f9839107ea041c46f8fe8843f0f4c083888884230c143cc8c6e834b05e420f9088833b166c46b418995ea2e8c12a8b92819314a4267809f019204b20b9cf63090d05c60a58c4e828f2e543528b76805f0f44017413d87520eb45de413b849e3f2401e812e818b031431d863916c10316660864316c903060608483019a0d9a060c0c501820e0a099ce41139904a662d8149047103e60a581a281ef13ec5f040bd8c2605c205dcfa31f9d022e3278179129e3b346cb406180c2022c2bb842324da3ff4280408b80c2004c0d284a701761314793406180c204ec07c4061890e03dc0d280470452246439d876d0642162c04586df00c202ec8c080b5098a126c24c926d0a3206047ea86b506a5022e04580f7034a011c0a4892722725194318831701ee0694023822912320bfc1af83a90b1605241d582310e6e03e48c080b5044e02f484840f9811602ec0d28f3101f20e04206819d08b610141d783c106c60f743c18739259a106a07cc1a507fa04a407c84df1bf503e64368f3101f104a679886df056e03e600a8493042103de05d8154811701c434e808b01ee01c48dd80150176069420d80f90dca015207cc04704220e0a07bc0712376032e25f8014811701c48dd80150746041405d81a50aa6011c25f869d01960e04200845b0dca0d8c9728289064a43443c18429016e18c4045818902523f6401e821e819701c48dd886d034a011c03891bb002a12fc431869d056d02f61d992aa8177056c0b981a5008e056c8dd813d02b646ec00a84bf0c3203e405d86e7063e130486840bb82b60414095815b017646ec00a8619016e1f0c187829b064502ee0ad86192376005425f830d034a0bf415582e7008e1b9416f83a3237603e406587810f06206439587391d9e17a407b822318e246cc75a8ed70266051c2de868f01760fdc18186350b2902ee11182bd0cb21c0412f87ed017602f47fa42ab8556089a17ec4bf070a0ffc22b82fd06c6479418942e7834a011c0ad91bb002a1b9430c81050746032c3c18ecf0b161b4426086e501961e043af82df097e0b9c32a915d06161bec20340f781ee0e0a065c73f01950a261cf86e512160f820d2d1e9204a147c28d8289204a147c0d242358aa2068a0d2d3db02b5068e1d0923f106d01760a6805c82e7062408291bd25320e540d181a502e6466c11a40f9a37619bc07c43c7802a434c560402f8dc20ebc06d802e867b0edc90790e10d3e0cf2017c56d005d0efe1f7861e872f052c493438799de369c0e38da286bb))))) (q (q (q (ReplayFast.packedGroup 6 0x3b66228b2117f60eb406d40ad95e22e2c5ba8b6b074a036a044c12d011204f42ad8f6f223a04b40f08047039e41f407f866f0b3244341da91bb1e3a16c409b8e1f088223c400c8dcd0fa602b41cc83e90c0a2bc40768b78839f44742ad8f6f1fd2073c08381e10dba387c1b3837a827b03fc337824881ff33541c1855b01fe328466c91bf16aa03b464040ffa21a1b7c1c1855b20fa2fb409e892f06da1f841b38b99196e02dc07f82d3184d04f62ad907d17da336409e8cb6871711c422343858142475a1c1cd1914c10e0636e83678ab603d2143c6c71bf20a1c5c44311849e1582107c31108c6083a070c0b7109502e605c80e084cf099c54c435f960a26621adcba50dca2e1a185c30b19250046091801086a7304c89680eb0a5d0d3626085991d290d26225801b08990d0628e83fa8657039415993488313062462d4109821200da194c119248a4cfc96443238052042a057c0af1f050be61b980848497028c04241e783ce24da11ec4ab0a0a1e543db846484373dfc2454203972e2a3c2698b9a835f06bc67e41df83be26644c187210e8a1ce4233880512e5079628e8423203d077e4e3899b12ea0e2c4d241d9938a190c4cc4191938a25cc4e691211331063e211823c831b494c33540f1892e0052042c16b03ca163c195809f010a0dc40ef816b03b207941ac86df006e1b1c0c690951dca063c53d8b5f16661afc17f91051d1237045a784e301e23a0a0c7d095031e06446d0418f956a4e3c2708c7b01e310cc8254085810a07940b5809f03b210cc19180370d8e1382042c0850436077c0f2816b0ae2194c17c8b4e814f450c83d4085810a05ac0ec81e506b2027c19580370ad60d047db86df06ba09f439380a701e2063c12583a3040624d43c086551d96450490b424b86520f0ca0787810f063b2c39c921701d6092c1a48aa48497092c98591b3016e1fdc60f418f93ae0f0c2b583a30406203c10989350f0625cc41c818b031e139c35d86b70e723b3c2ab90d1127a1de454085bd0c421dda078cfb70dbe2b044de8caf192603c46208c1281e303ac07887d50cce30521a4c6670fa90d060f290e702d50cce89c8caa865705ac0ec81e5111a3db2191c56f08660d7427f427d9f0a0dda042c16b04fa077c2ad8205071e1f7c0f280d106ba021210dc1df03ca07640b58099043507e61ca838d03f1086e2b9821b07263db49f4831486434b34243416b82d6027c038416b86420dc400b903d1b9a0dc40b5432180520dda0e4c36d03910ae615982b8863f0ee41a4402d805a514a087c0a1021d058e0d986b282af055c0b1400987b60022189c11904f9042e08c810a85e32cec178420b8a9a082a16ec55705b9031e45d80c686171b94662403b8ab61f7c01d8edc838f0adc0ee80550ada08a4384815481db03b413f803681db16e4886855b20fa004c0d981ab03061bd40e386f50ab641f407641c797ee33042298cd481db166436380ed0d7e2fb465b863d1b7503b62cc8fcd1c5903a607680e88037071c00d8433061604b4038430b8bb6012c2b88fa1085e1622183cfa11165071e83181c7097a3c8c1478433085e0bf20e3c42f1e460a3c21984cb05f9006e2199245038e3c8c02583070232011c364801b1f250c1e21992c8838f3c8c14781c71bd106be73581bd1b65004600881ae838f10cc964842f060e071c6f74307860e10cc9224307885e3c8c1478433035e4e740088cee8607111c23886848603095467942fd83e206bc023416583d2059216fc2df15850be62568dea85eb0efc22641bf837e071c0dd8db6856317fc2fa844684c3098465040b3832a0ac425c80b285bf052c64e42c3999e052c57042af83b64f52149c5a51a750a266f986711be9006600c8df284e7117c660426d80520552133c14902962ed2130c50d193509461de89d0848b275c37289bc842f085c19583011495085e1998a00841f0c4422f8d5882d7005c0b5822a84071b94a0741e78a6e14ea0b2c2cf008d056e1338988829f434c8a28250827b0f1414440638c62429200bc063027a053c00b820303b9005e026813d002e056c038827503ba08a405a80f104b64f440b2401783ce005c1ad8063069a0134038814f0dbe0e9c10b82df041d085e17583d6841f077405a92410e8a1ce415b8d73090d080e36f805505d60ada00bc04d002e01c20f3c87b0455056e026815a839702644604165845202d40ee8155055e1122031c04d104e47ac1d98251021205948938edf06e200dc06a8539200a376c00f893103ce09840318693060e3c1c17c414f829e072a0fcd0cf1fb1053e0a790c50169053e9c0814f00aa07744a18486829f053c0e5c04d00e1053e08c802904a20ada09ed1e90459046e34586210d7a1fea003c11b1ebe01f42628013027a06cc0bc814f000e2b420a7c013023205340fc411b80fa1a9408d84c5000e42cc568413d829e04f452c411b80fa046c3528119098a001c568827d14b1046e770807d073a053c668811b0ada199463d414f8d4a01f2003c14f1a1e001c52c811900fa13140f98557029242a40bc87371d96072c7708cd103f23d7c9778c7a83f30a5c0fc41cb8aae42a439c8783040631ea0a7ccb300fa334410781cb0d62053c85984c48397011c2a9811900fa13140f990470186052485481791dc21cdc76587211ebe0a5c0e5420f99a2) (ReplayFast.packedGroup 6 0xbfe859800085e71f2c00042e98cc20002171c7e300010b4e87f8000857b32a400042b7a12a000214ec52d00010a368df800085034514000426d8fea0002132d0710001096e8398000847f42140004233a0020002116d0d3000108ae3ea800084531f1c0004227a036000210dcfa10001078e329800083bb15bc00041d38b0600020e7c5230001071e28f80008387147400041bd8ae200020d0c5590001065e294800082e715cc00041678dea00020aac58f000105462c68000828b162400041438b0a000209ec55b000104ee6f986751be1046e7f2844682230f7c1714051823237346f58cfb00a23762085c251028503c62a0841f0289032e7b68000816b04f4000409d9f9e000204bd10d0001021e88e800080f31acc11f40719c02368c2718dfe80d300041dd90d680cf0ef41b48dc480c33cfc000405d8c6e18ec11d4055a066408a000c0010501013603387d280533e740cb40178de63d2498840158dca0e8c15e4001802a1b7c00080170052497c115402984ea005436f8001002e08a40269119016a436476d4017802a01840ee822900021b7c014807102aa015415b809d07fa421c00b822b044e04ec9d74055802a055411480010dbe36b405a8055210e005c1158265044d015600080150dbe00a403883f5090e154c0aa83a9045201341fe837b0c3a1a1c3188055025a021c440805d012d0156014807105de028483282a2809b005436f802900e20184342800103ba08a4261804d07fa060c034822b00f2055417f809d056e3cb46d6839507ea02d414e8299025a192c0758227274a1d1432f8054813b078c38440798dbe497a034c015009a000436f86850c061a0c13a8069013a446405a9083265e09d436f800103420e541fe8069094208a403081dd0c6203ac06580790d3e0cbc07882b7075e155c95782d281e300a4038909d0c96170a065c22907fa01a436f8001223202d412d806103ba060c7c78d9e80f31b7c0148071223202d412d827507fa508411891a5025e01e4169828d0eaa1d1a04ec0011ac60052034c27500021b7c9eb404d802a01840ee84c30452000401480710dbe1a0c318868524b2421c1fa801702aa0274113812d025e0ea417f9373016e08ac1328233016a1d9c1e982f2802b0154000802900e2005400b822d0aea059c02683b11dfa0dc41c9876f056e42fc40e874506a501360b38015009a0adc000822d002e05549c780970a3617ac4058173044d0136014807102a208b200ac16707fa005415b802900e200041168229090e4bbc0c1874513e63b3c32a8f6322ba089c4408069012e43dc0aa40158ada01840f981c7061a123411492ef030624943a2874b13e63b3c4118ed71d6a046c8ee40018df60004026831700c2121c2a981dd000200541d184a710da032c1f087810f06206476786d10c621a0c32a912d00a901362438015094e21b406583a31dea1e6a000c02900e2013437d886d069a042c014886d0df601c4026811110e603c49758e77013a03c443686fb00c200540e7848725f220042a9925b0002118c6ab416780c20772088cf37021721b437d84ec818300fc184402980c2042c08881190052005c060411187fa00a413682b700aa077419182288053042c01481bd0222042c08c822d0436161c8d1855d1ede004c7a0926c822300a40b38281021608b42ba8587022210b40e181d31a5201ac96441c38a3208b20acc379054d042e085802906f204640ac8de8821700a400a811902b2070c3c187390215070e43683e48217042c19082b6837b47ac0b3411f823e353c0de8d30823b070c08e8d60843700a40b341e38ada01520c8c21b083905866a184611c21054e2e985d0817b418c16b85d30c1100be038802f13aa1bd405e87f506e2163c28f852503c609443638ecd0c9e366c4d58153139902f601789d5075e271402380bd00e21bd44e2855503e6260c4da83d5052e1b5408189ab029206440fd90850e6e18044e840bd80e21bd42b689b5124a1c249778183139a26ac3a287470e96421439c87731046274412886c7230e46cc0cb91ef133202dc32a82630d061a144d186470c5e02f44c6402f875e27142aa86390dc2447c4058819005e24fc1a189c50aaa0ebc3708639127e447c405875f02c226d43708071130647b41ea91e901d6011c80d89cd1a9226ac76282e913190d0e37089d125e60582017c02f0cae05860b08982805f00bc4e24327a69a1b4a191c56d0e110c26022812e85a70f2490942418ad20f1475f90f8840b0f44269416b8a52011a04ec09d02d5055e096922f0605053e28689cc8287270c9cb413d87f64ef431440d787620dbc7628241064e3fac85040d193ae01c42ad88b313de00da002c13d05a6053c2b9855b0286055c3ef820501ae03441a1800485a704f40098323069e01c209ec13d05a5056e4c3815a85a7004c10b8de88583051c70242499d9a38120e7c345079a0f5c5c2866c827b004c1be4137a68a4e4c0d440ff93aa25cc4c189c509d226f2076c0e50206350206dc639196502b61608ce48113336409e8381039e03fc8dd855b20fa02245ee8bb716062eb41d480da811304f40e7855b20fa03fc3378599223a15c478e80d723763dbc83b8089024604042d8813901da04dc05686c70612078412493ad085509264f6801883c33ef48a38195088d04de13a88f1275d)) (q (ReplayFast.packedGroup 6 0x111402483a4807b065c0aa8099007a106418380b481e3092c0cb9391060a18740b4837681d3143410540b9827a059c1c140b1892a052c0fa85511201024e0588c7f03062d4a000c001006d00ae154802a80ff0f540d5407da6ea3d541b881c4805f00bc4eb405188be371a027c1bd08e901061b689bc805f00bc4b940358cce0032019c6270ca100ae0918390804f073c6f98027088200ac32780330cea3a3a019c07d0c720ce2015c027088202840e181cf032e05ac01586870dbe059c327837f00f200cc03e8e72806700cc0108c9b19a2411c4628ad1000a2d3a019c00115ae33648238ca0805705ac01380a118b600ac1b58ba08057073c0cb802701420b9c327843d1be60dec1398ea2804f065c01a80471be6070c0e7812f025a00ac019804f02f20104013813d000208b4002819900a2373406280e904f206146d8847d0ce236f2028c197039e05e4002907705ce03a40c28dbe809f00cc0158197006a011c6f981c3039e0464028804f025200b408c8d8d085e10ec9b58ded1b2212ec6e6405380f237a2028c02b025a00d46f986750512041c6f840338056065c01a80471be6070c0e7805300a2017415b812d0512041c019405d86fe0dca029c02b025a04bc0cb8035008e37cc0e181cf02f20104013813d000208b4002805320ee0b9c074818519e9014e33b86711a4a02e4690402b805633ea028c04f025233aa019cced1a3a19d4094402b832e073c0158093006604b40bc817b027204f411681e0806700ac0cb8035008e37cc0e181cf1afa07046f482990276013c094402b84ea065c01a80471be6070c0e78dcd006600ac02781291af900ae2e0802b025a046414484711bda014c03f87171e4a1d3c11d863d1ee604ec21d8dea806700cc096812f032e00d402381c3039e05e402081fd004e017407881bb1bd237dc09d847f07f20142078c197039e070c013864f1b7d02e60e980f080bb065c0e78179045a070c00081f3008e37cc08c821920ee02e417480b1049e1b1c6e4404f823207cc00082b7045a086405c403384ea04b40978197006a37cc0e181cf009e00d46f98dcd0066316c18d8d7c806700ac0968119051211c46f6805300fe1c5c792874f0066097c99d843b1b19013e13a811902f20104013817b027204f41738dcd005601743a8871b00fe013c02981951b690be61af8cf708be0be21b9c07919f900d667d8035032e073c0bc809702ce19bc6f9811906e610ec30e837f00f200b47344373806a065c0e78179025a04bc04b81d3008204f434080f188da03c201ac66f1be6046401a8ced005a3634217843b1b1e364425d82e51b9900d63378df302320dcc343843b006a00b46f540358232345c22f85bf006a46521b9ccfb02d6059c0cb81c11de50ce63528cb2820f041c7d84069930a00bc4af403980723e4c0348fdc850b32bc3908b3c84ef224c6504233950a476c5c14015802a29ea113c4f90355086e58983eb076e0dda0f5cfa3046507760d080ca838b3b54a0640ff860a01dc04c803d0832071c05ac1dd028a0d74221821b038a13f203bc0a3007a10640e381dd06ba01da01ec0a3007a07ac30180b4807b07ac07f8e0d044e00f414242278872071c0ee835d03d6089c04284fd09fe3a7c72390190b96075472f8ea7067609dc0a340ff838e07740f580ff06ba089c26d81b3016a10e427e85cb1c2a386419c8e1a860f19f41a2428582d24de20f5c03f03d6176c18341eb8866374c0f58433010a37fa0f5c43f0866385c1d3843f03ba071c219808509b606cc2dd8285073207ac240835d0f7e16dc3f485e306e50e660e3843307310e9e0e38433074e36641ccc1d507310e9e0e38433087e3aa41428f690e9e1f9c07f8eab0cea164a1b9ce651b1638d47b487bb09010ce619c840a82db03140b68d5086bf33fc6ee82791ba10ce678c848080a301446f5845f1be50be6239860f20b105a6211822701fe071c0ee835d09fa172c0b4843f20c60e9406080450bce49141af4169838e05a419c8fc105f2111219cc22703ba071c1ae84fd0b9617c40b480ff0d8a1a641b98445010a0cec19c83b720d50dce1b992050f1d05a60e381dd02d20d7427f81d5088a0e962e6830687330d74777401b854a006c15340ff838e05541cc819f044e03fc04892d28733089c07f8091016b071c05a40ff838e055407f819f0732071c11380ff0fd6054c7f5866f093e37e21ccc0ff038e089c0a9809f0c620e640aa86df044e029c5688cb3227a27320cfc67f2066028c81140ff838e4e441d282271e9a03042e9922f038e07c41ac81e9033e05541ae839903ba10c433f84fd0f220dd492280fe874b071c9694089899e02ac0964001811200021b3c3670001063e0c7800082d705ac0004341868200020f3c1e700010c161828000815f02bc000439f87f600020f2c1e5000100ee01d8000873b3e94000439990ea00020d2c1a500010e467c180008193032400040bb81760002166c2cd00010e0e88080008703211c0004307860e00021bcc8af00010aa6154800086bb0d740004369969a00021a9d00300010a2e1458000869f3edc00042e585ca000211bc23700010c4e1898000869b16bc00043458c5200021a1c7ff000109ee13d8000852f0a5c000432fa7720002191cd1900010a5614a8000864344fc0004317907a0002184c8b30001) (q (ReplayFast.packedGroup 6 0x33145a48205196d01f617f80e5052a493a03bc6e1198901ce08e8d6a80b711a453d404b8032002437c834e8033065c00c401d890a2b2a00cc019013e007403b8109005d007600e80770032027c04283f5006e1b7c08480092726039415a8f010f921b1c18c84e11e5e0cdc6448c7322722ad200ec01901320774025801900ee027c01b80090d8e0072025c04b0032028c046808507ea01dc04f81090012040c1d98f01208a0fb4135819f1fd60e4c0fc825303aa016a025c01900ee027c0428037021200240ce801d02060ecc47d82d8803b01f46aa4019803a033c00c844b215a032200cc01d0896012c03981e9099a3f5c9d8801d0bf203241b8936b037a01dc004815501960da436f813d012200640be4073809600742fc80c906e24dac03b800903ae0adc03991bb118201140aa80ff082a086a039c0c903ae0adc039804b003a17e41b8936b037a01dc00481b1112e0d3c1b486df1e9a193c00cc0bd08e200641278128817b06f41b4834f009601dc004886504564e4c05e80fe8193012c03b81f103de012409a8073118206c2025c44d003b033c03b815500960dd406481ef006e045c085887d0039045e03b80091bf201f61278485022d012e0ab800900fa033c0aa807700aa032c09e81a11f720bd4060804500960b5c07f415780fa3fca067c0770d8d01f603b83230d8e01f40f7807303e204d40aa807703623cc400e407d82aa10c42f9807700120dd4067807d05ea3c8c2e7815708e23ec443288ed01fd055e03b8df9001206cc1278b891a4638ec0ab86711cfa08f469041579cf608f468f412984720b9c691818881ff042c072924480ef002407f812906ea01dc0ab8344825303fc0048077038e04a2042c375010903fe0e380ff2721045e63986bf198901c60b589a7006e1434065813d03ba06cc0db8da300e220bc0c381171a6e1184636416b934e4a640378da282d333645aa8ad719420f447204117835e10cc6fe401d8192042400e8f8707aa0fb41d980e50216072c922410b82ce042a00ec117032e1f2400e81f1026a06c40398228822f0324084811700e605a43e481b12726492c0174169822e3cbc0648109032e059c7c3906107aa0fb46a583b3005e16641569245014605b208bc0c9032e426c11488c11f0d00760d580c9032e019418c801d022e10e41144159a04e10ec2208cf909e6173c7bb866f005a090a0abcf770b9a0d0a09cc6df02a904960e7922e81a7034c07ec1670d0e055c09740d3825e056412b802727fd031e21b843d0882002433780791bfa380c69b87db1bfd02fe00480468153073c06540a7a332467c36140899a6e380c8188dfc80df46ac4718b5480c726ec4e28999134622e44b6403d8f3e2f6200dc557064d00260318305003600241898ac1007a35cc649403d860a00f459e83470035018e04483a30dca022403783c300360024182831307c61e041128063018e2b2a031c01b001201bc0448241078619bc031408980de0f0c00d8009060a0c4c572808903263312044c01b011230c403783c3032e1b7c05387371d964864075816a814f0c1400d800906261322044c30500360024189806f0ad62594346874480df00f4182801b00120c4c3378b5f0ad20f1453d889b00de155c87e81391d860afc870920f0f02064c35d86b70b7a20643f786da80df29ec584855702723ada031c3a107c61e04765856b0336481c0c584e707420f8c3c18ecf0e721c443c081930aae483c90191b31d6a089429985bd017e3bfc31187f10c8900f6182801b00120c4c0cb803d02e60d4c1a781e30d8e150c36f806300de028c0468099046e0bc41358df912fa08241038b890736068c90782d102821a7c25780a7087e377a037c063069e1b7c1a98543007a1b1c182801b00120c4c0cb81f1028201bc09282e31bf2082410381a312f901be00d92450011018e1a786df007a006c004830506b2092c3638313248a37e405b8209040e494c8d9401b807a00dc07e803d060a00dc26780b701920d640008b5502f2332456b82770aa2219c6504009832e032c0cb801b013e05a443280c902f2002414080eb02aa1b7c1ae84cf01120c1401e869b01fa02a406c8fb900de007c13e818100c6202c765881902f609c2031c063003605e4004819701920a040aa869b01fa02a41db84cf01b20c1404f808901a6150c43286df03ae0b24a1a941e80c7006c0cb817900120a040aa869b01fa02a443280eb0dbe027c18280630d3e0cc40c0818310163b5c1e341839d962064594817b8ad6085207ec09f0821018e182801b019205e4004803d032e081c04f8089099e055434d80d30a86219414080b701d61b7c0548ac100c620743a28b2923ba12746354063875e1ce476781fb1d6a050403140d38502010c07380fd07b2221a004c169099e065c432809f060a00f4327832f027a0024134869b170e0b2c69180d327fd05e60cb81dc82d3133c0cb809f10ca18740b4844d08e21a0491780f1837a078a00dc9d7007a04244b98305048a15a407889bd075e18740cb80a3089a05a401e801b06b20944109416b8cce0a72098c45d026103c64eb816b060a00f44c686e5078a15a41d1825101e21f620b5c305137905a60cb80a3122d017e16b805e8277059c342405f80be266209cc6e516bd03c64de8361136900f60cb80f1007a04a60f884230896) (ReplayFast.packedGroup 6 0xd1433e818e800701440de8145000610d44c0804503c6012c023830902a21b7c0b38441025e02dc36e867f004e0d9c036800f008e02149f7836d1fa62b5c0488a7a801f1b740de814500a2000c0a884350cfe009c1b38441025e02dc09680eb130218740b383090096011c0f18045171e2bdc0ed820318261d1439c823310362a32001c1bd028a005c028830900aa078c36e8003001e0254148811b00de028c98d4017837a03ec22a92730259000e02881bd02a2051400b806f014210dc4c08003013e19ec02680510cde046423787a10f2e015402c8d6d1c4e38346f08e1708be015a02ccd6700b237b2001c051037a051400b806f086e01540f1846d02461a0404980770006170a049c051002e11b434081bd00de048c3378119028a10dc23787a70fd22604050830900aa024c0539125233237e47568f71171e177c04c409380aa000e15f8deb00a219bc08c846f0f463c9469a80030e06385a03bc0510cde04640de8145086e015403b82bf1c22386c0018d4280ef01440de8145086e26040508055224a46647568f7102c22e3a037c055025a11ac22340178dba007c02881bd02a2059c0a2804b008e078c881806f009e1a0421b8425025e01dc07385c301ea024c137816306fe005c1604093837a0514027843703c6014402580d281230e8c8c64077835a1924323811080df06f402886dd003e05440a2830900aa012c02381e3008a19ec01383671cf2046c050807701ce01ba03bc167037a012c1db85410812128c1be928880ab01440de81e30dba030483185d7082e17342e9868100aa051421e8027025a04bc1b380fb08da007c07388032149015602880c1037a078c20b80ef0b9a050c02a84230169015602880c1037a078c20b80ef028617342e9868100aa028429e8e1f08e2177202ac051018206f40f18417008a03bc0a1808b027a17342e9901320c6012c02386dd00aa3dc45d28b99172a0814546405180a2070c2118345073e0d74421903a80a30144015812d008a04bc016822f1bf5015603a87d31f45014637c804b008a06ac36f80bd00aa02b402883110d8e02840258047037a078c02280771b8202e41048b89010a02dc066901105ae0d445d88bf9113a2c2203bc04b008e06f40f180450422158405c820904aa024c05b80cd01222fb2028c6c7015a012c02381bd03c60114831805100ee37e4049c0450096011c10881bd03c6038405c4077837a078c83186c70096011c0228dc1017202dc037c84b010901463638cc10126093c0288e2c80ab02f4050804b008e01142cc903320f2015410f86c3081e01bc6fc8077049d02f605686df062204bc05b804b037a078c02286c71bf202e610480471c3a18e404240ad8dba06f409e822d070203d42cc8026808b46ec02240ab805610bc21a8302808b02b429c804b02e604642089299020a46f41a084770056028421c8433235a011405584370df235fc337846f0f463c946f78e031fc237f2056c04b0612104494c8105237a02840228de90157085c3e481aa8147467c340409f825a2374115402b82aa10dc015809f00e637ea04fc155087a37ac2308d34813338342308d3e8123418c0a982d680af17b402b819080931b7c1bc403f807e012419f82ce811b02b46e6408b8272022c0438a7a81170c8459e800913ee35e40458e41169e06845af85ab0f060d7416e408b86422cf400489f706b20db457b80a10c3a043c1a4838480f333e413a8f231b9e09d467c808d26e611e202ec27500f2017403d808a811b33e46e782750cfa11f43338075012102061618a6a80ff09dc0b440779b7219cc6de401784ea0dfc00b406d99362b040fa873719423b2c142404580fe0df2018c3011a4d00b61fa802d071e0e4c1f9402d813a04f415a81a1003202ac01683b10766020490f80e7001e01140188379035100c66be809d034204f40aa8019008e099c36b8643036a4d5c03b82c6805b01b404e813d056a06840aa8019015600c407280e7096a011402183f3005a01dc1638598805b00647ed8155005a0dbc013402d808e06d408c809d03420deca109361281a023433783431bf22e241af802d05f102360628f55251d00c6036809d027a0ad40d08155218a493c08080df01b20fcc1ca8031024a418c16a403187e60e5404e813d0a6e055400c81bd011a0dec0188471058e089c09f832d239601541bc82868063027429b81551f46111c018810705aa41742e79053027e1dd413d408d855200641b781a5027e0de40d5406d813a04f415a80ab00da02349bf80e501ce088c02282b11e890236727834a80ef00c41c54073805201dc660402986161b7c04680990052028c4e2809f00e5028e17980fc813f04ec13a847d0d0e00640238221234a4912039c08d025a4b244e240298616026409d86550dbe1a1c0468019008e33145c780a304b2027c153835905de31cc3e4812d0052271403980368147006402382a3054a08c42ea836f1f56095c6258c73052e096c5a4831d1595027e17285d5051e393c7958faa81331b7c04c830b07aa1b541fa93b10c3a1d4c0aa40998dbe025c185832103861b7c1798019010a011a039cce70232006402380b9038608fc4179345272635ac0398ced0372069c678409185520e42046c30b0dbe0c8417981c3088204ec32a8019008e32cc6628cb706aa31ca042cacb1966)))) (q (q (ReplayFast.packedGroup 6 0xcc60a88ef195e155c1d783cf192646c4090913d0e6e1cec3a080eb0c6618fc22c88190e66205c76b8035006e15a436d86d90efa03a42f286b709ba139c47386a6806b4b0497b87e48067000c8ff836d07461e043c1818d0e724b3460e83c1044a32cc6629047062e05d401b402b80160014546801100f600cc0058005158209748ff836d0f0a1ccc5658553241e1a7c0158181039207440a084af057a2b42015c00b004600ac019c0030016001401b8ac115ca0824761402b884621ac0f34023801600140118ac10046073c284801100122e1c64d8a4b00f60ebc52582170e61008e0e7800900460e840158a0116de2e5417088368057008c0088009008e0e840e7850900f60db4398817e8047000c02881cf001600140048ae513ce2b446048ab48023000c0058005017e005401181cf0386004401b8187005625cc0018e3d026500ae00189ae804702fc00a800b000a000c4de897313ae38f472085ab21a20a6c4e6878303420c5c01b89c50ad204c200ac00302b5004600181cf0a12002c05f8005131a004400189bd12e64a4c4e6401180060102006c00906f9002e011800d0016059c1d9801100660a8421a801510ee000c17f807d008602ba00ac0030066004400a80230056002c17f800d054210d40e1843b006e002402382d700fa4d1409b826f006a01a40c280030d8e09446e04035800600dc01a86c723562e243928d64806b01ec04140338006008c00581670d0e192400881cf001a0bfc00a8045088e049420b803519ce00ca022c00d08e201d400881c30016059c34382ff0012011c00a803319ce469411082ba8067000c01740118642002e0118009002a011c00881cf0066015402b83b7001a00ac005804d04de011202bc00300ba0bb2022c003002200540224055800600cc00881cf001a00ac0048023002a0dfc1db800b04de0134022d28f06b60114028c1c3006d013600181bd0cfa0a840a89329086a4032005c0030016109c9a292451c86271420b84470542212a019c0030022073c284800d0012011c0118015037a04f40308f8d012e037406a81410cfa00cc1ac837f0b4e05742138447082e070c2cd8037094a1504157846d25920142019c00d012e19ec33e802300c2035409e8f8d077600440e78009008e005401985a7084e111c166829f05a900ce00180150012193c0b18b0d25920922008c003001a00540aa867d089601d436f9391006e4a3c022400d8006002400a81bd00660d1406581e3073a08ac09e800d278205dc008403180060df410b86c7035600c403d8066808b000c5c3898d15ee2dbc1d1815e8067000c0198009008e070c01b804506b62e1c9f78af723863b2c3c08ef8808b0054022802b11624a3a022c003038600dc0048047037a10d423c8fbf00d6011402680518006260a022c003086a11e40de8fbf00d6070c0228af7000600dc0048047009b06146d040458012011c00a8f048067059c09d8321005b10d405d402b8006198c2cb8015165e184416d8425001a105c0e7844a8047008c33191990c221a02013c66302ce46643414023802a008c19081cf00060c8417f80e50012011c0e18037248a077a011c003002a06f401180f1004e19fc33d802b089a174c0198417001a11ea015c0030012011c00a8143008a070c01b802b0652018c4c189c5049a25ca015c003037a0a2c1dc92551069009e0018015004603c40048047037a00ac0a1802d23460394948826f008a169c22a91af0cfa4b249478026808b0dfc00b402d800649144e28df308c634d2015c0030012011c00a802b008a00b419481d91be500b60018009008e4154016816f02ba00dc7dc888b037e01341968051029e143408f8be7011a347a028c0031a36047c02f404d80e239aa022c00906fe058c6f4402da0aa05bc268402b8006021c072402780062632011c003002a025c07283290e3e34d200fc1bd233e172401184352011005e00181cf0c9e058c7398d15028e01ec76640158006002498f8017002a00dc00f843708f201340238da1030a009c57b84412881009e0018009263e007c21b8027002e005401b8047088211e41c88455009a00ac9c38da1030a00241bf828b15ee0cb47b8402b8006002498f801f086e10f40018479201a027433d884b24962712013c00300124c7c00f8437037a40340b38150803f000c004801f084e35dc98f924b0006002400f8433084e35dc0aa931f0456000c4e2867b1095007e0018009263e08a200bc00300124c34032820d014a108c0f281c3043900560e18fae8023222c0b2400f8136023c00f4003837a014402a80030a72440c00786df00e600ac0aa812d060602ac7d182a10022341422f8cfe8023003c36f8155037a01440018539220600ac0968055060602ac7d18045025e00b430e835b0dba4644025811906fa0562007cdfb001e06f40288003027a0154025804703c601140b381430116004422680a1002a01b405b812b01d64ef43408631002e304c3a28ecf1d6a2b0200bc2df124e2b0a00ac04b008e00541d08027231a005a013c04b024e011a00acae510a6005c0c28014802f01fc664401180a2059c0de80030a72440c02281430116076c007813d0a86012c02381e30cfa027c7d180eb087204bc05b806d00220c94572940318250046097804b008e0d649ce8011070d003e02a805106f2) (ReplayFast.packedGroup 6 0x4f400483a30342150c6598acb271e48046258be1001e0f8c90787830e72091ca3481f705f602dc0a084b1008e0cf40cb90631c15003e1e183c100262d22004c015000204f400484f707860f040078f3122722a8a007c015027a44e453d4009800204f4560913900290006003800f0196073c6598309196e002400c804700022b2c66083af198a021417d8f310e6e4c5c60e40139e623072007c0030012006400980470612032c0e78037002a001c0618485199e3c4c0074013802a001c000848515c1002600380010012004c00d8ae100b62b0200dc007002a004c004800b0665004e001832f008e00040048acb1692324c95a87810f063b2c39c8ec70cd600dc18b8cb280171f4400a4009815200540058f3100020cbc0238009090a004a00bc4850029004e6598c93183a154407c400b800e00045708acb15823cc40128aa28013001c667808115c232ac11a8c2e800302a41848007002a000466784851965000600a80010196142400b8009008e002c24a801316be0a0c5994017800e00542848001002e03cc6704017802a0024023856b092a061439089f30e8a1d1c32a870d09d61064027844f26090056001801501a200ba00ac003137a00540258046802b001c00183a313aa1bbc4e2879b102e1c4497289b48023001c188400f8a1a02c2005c007069900160028ba0801300641894007800e002c634800302ce00241bc8036801306f4004816702a2011c154800504da0dbc09e81a5000e136c3638df903da504c4fe8c36801706f400880070016078c55a905f001e00542a88c8b121e2f2a00acc7d178a155c487400f837a02fc0f18007000a31ec0a585510346302c9c789270566141c61a400b802a0d640038c8b001228fc1ed80f118f64e3461a828b02ba0ee413280050016006c01e80d5001e005a00dc007191600444908c72802f0d5c0024015800606f4003813d1916002451f80f118f64e3461a828b02ba05bc0a083c50746051428481510dbe0f843c287330386073401b8181062a46aa008c003136a001e0de80090022059c0a88047000a09b40d0894b027a0dbc15481a50a860054003801715a22aac0a68d86802f361c1558170802b06f4001801102ce054409e802e8023000c00a8caf04fe004401b4015802a00460e1800b0846004200ac003037a002401b86c704fe23f46fc83a306c6061c00a82090d22078c6684015800606f401b800911fa061c1b1827f027a05440a286df0a12486c3c28733039a078c0a08cd10516008462e4011a13602d2006c00d0022155c0a48015002e4a8c0398639055631e200bc30d01b60b9a00ac55721521d0440b83a9061a1b4400d8073090a0b9a008cad1001b1a940a6830d0c9e00642da400b8c3a001600286671a060014089800d052a3cf400480470016070c0088003006e002401882ba8023000c00282b30012011c0e7930d09b202948cd803900760dfc00f400d800a199c006813b00120df4001800500220454333800d0276002400b80e501d6011c0058023002a070c01340158cde373c8209245002a0222013c003006e0d6c57b8b870746066a011c0030016002402380050cce003409d8011002e039400f8113039e4f0c26c833b0b861a0200fc009039e031c02b4017800a0044089810d0cce003409d801f002e0c7c0048052802f000c00f813d000a004408681150cce003409d8009008e002c39a86c9214e495c2238017000607fc0598488803f04f4002801102260434333800d027600242d3837e80230014333800b08f210dc001800500163cc40048667037a11ec22a800d0276011c008925701ca038c145801780460cd2008c003000a002c7988667202a003409d801104ca0ae41c682f68023000c0048047039e14246738999002a260c0e18037030a007a006c0050cce340c00580050cce04340898011004e00340168003001211040238143248a005c2d380e4801b004400640278006002c002801102260434004866713322714013837f005a000c00281430cfe169c0728b051142212a013c0030012004402389c5004e19fc001800b002a110421d820f131a496c03c402780160014333802c8047070c19f401f800625cc1c489cc8023059c00286670d06002c013801e801700a40158003001600240088427084635dc011402b80060024023800b000a199c014813b002200ac15984270846008c98684d9014a466c106837f036d00ae04380030012011c00581bd000a199c014813b02aa1b7c008810305a634f42118037010a09842868d7915a24f645f3402980060014333802905fe059c14a802f03d6039421c92448053000c0028667037a00240aa867f0056021c07290d5056608ac014800300120b4c41782fc8057002410b80870012002c0de81550cfe011c36f80050cce0b4c1ce82010862212a014c7ab06fd008e0028667037a0024340844d008e0b4c01f8f4c8023000c00286670012112c210847880173cc4002c003000a00440118244800b00440118009008e0d6c03d800300221b7c0aa802900160014004866f19f610f421b844121aa37ac04c82930fb634d2011c00300221b7c0058005052e0a341ea80e503421b54327802f0206001c6a94011801600140088297000603940b381031aad00460048047004600ac0088b6f170e0e6c5c740238006004403d802b0046)) (q (ReplayFast.packedGroup 3 0x2d22005c0010012006402381a1027a002c0098acb072e32ca009c015090a0012007c00700061664076400b802a0014000813d0016121407b400b800e00540008009000a002c09e81a10032011c006800f01ae0c3c00e400f802a00640238639159632cc5c791db0e6e3b2c662800f24822d22007c0150032011c03d814b27620604840836518e5002e31c8c1c800b00540038009000204f40d08019008e00346608ae118b6030c1d7913d28ca18c45fb80d7000a01ec0058c2f02420b1407587c916b9002e00183d31e362c541954009802a001c000813d001233045708cab073630bc798800a8013002464980150002) (q (ReplayFast.packedGroup 1 0x11c006800500163cc4009801b155618e48f0800f151a098c03d93451aee33ea00dc015000204f4004800500163cc489c8013802a2b2c07b8cc505d6) (ReplayFast.packedGroup 0 0xc0008073002e0042001c0490003000c00a8007000204f40d080090032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31463 : (runProg 6 (evenMask 217) (s31463,get4 s31463 0) p31463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  intro h16 h24 h40 h60 h62 h80 h88 h91 h100 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s31463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3855,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z4949 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5521 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,(R (R Z7437 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z166 u36 36),Z4175,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z999,Z5075,Z999,Z999⟩,⟨(R u40 Z2044 40),(R (R (R Z5695 u60 60) u91 91) u124 124),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7653 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4596 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1266 29),(R Z5213 u102 102),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2238,(R (R Z6786 u16 16) u80 80),Z2238,Z2238⟩,Z3318⟩,⟨⟨Z512,Z4780,Z512,Z512⟩,⟨(R u29 Z1468 29),(R Z5364 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2458 u16 16),(R (R Z7192 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4975,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u39 39),Z5566,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4244 u60 60) u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1037 u88 88),Z5110,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2953 62),Z7692,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4683 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1330,Z5241,Z1330,Z1330⟩,⟨(R u100 Z2277 100),(R (R Z6825 u24 24) u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3385⟩,⟨⟨Z547,Z4822,Z547,Z547⟩,⟨(R u29 Z1503 29),(R (R Z5412 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4046 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R (R Z5001 u91 91) u127 127),Z920,Z920⟩,⟨(R u100 Z1864 100),(R Z5607 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2752 62),(R (R Z7509 u24 24) u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z261,(R (R Z4410 u60 60) u124 124),Z261,Z261⟩,⟨Z1114,(R (R Z5145 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2174,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2174,Z2174⟩,(R Z3023 u60 60)⟩,⟨⟨Z459,(R (R (R Z4725 u60 60) u124 124) u127 127),Z459,Z459⟩,⟨Z1362,(R Z5278 u102 102),Z1362,Z1362⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6941 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3458⟩,⟨⟨Z579,(R Z4871 u102 102),Z579,Z579⟩,⟨(R u29 Z1555 29),(R Z5443 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R Z7341 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3733⟩⟩,⟨⟨⟨Z113,(R (R Z4112 u60 60) u124 124),Z113,Z113⟩,⟨Z955,(R (R Z5044 u60 60) u124 124),Z955,Z955⟩,⟨(R u40 Z1937 40),(R Z5656 u91 91),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2817,Z7591,Z2817,Z2817⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4510 u91 91) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1164,(R (R Z5187 u60 60) u124 124),Z1164,Z1164⟩,⟨Z2197,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2197,Z2197⟩,(R u62 Z3266 62)⟩,⟨⟨Z495,Z4753,Z495,Z495⟩,⟨Z1418,(R Z5318 u102 102),Z1418,Z1418⟩,⟨Z2382,(R (R Z7041 u24 24) u88 88),Z2382,Z2382⟩,Z3538⟩,⟨⟨Z606,(R Z4912 u102 102),Z606,Z606⟩,⟨(R Z1629 u16 16),(R (R (R Z5478 u60 60) u102 102) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2578 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z722 u77 77),Z4955,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1712,(R Z5527 u91 91),Z1712,Z1712⟩,⟨(R Z2651 u36 36),(R (R Z7444 u16 16) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4179 u60 60) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1009,Z5081,Z1009,Z1009⟩,⟨(R u40 (R (R Z2051 u36 36) u39 39) 40),(R (R (R Z5702 u60 60) u91 91) u124 124),(R u40 (R (R Z2051 u36 36) u39 39) 40),(R u40 (R (R Z2051 u36 36) u39 39) 40)⟩,⟨Z2893,(R (R Z7671 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z340,(R (R (R Z4611 u60 60) u102 102) u124 124),Z340,Z340⟩,⟨(R u93 Z1299 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R (R Z6791 u16 16) u80 80),Z2242,Z2242⟩,Z3327⟩,⟨⟨Z524,Z4788,Z524,Z524⟩,⟨(R u29 Z1477 29),(R Z5372 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7201 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3618⟩⟩,⟨⟨⟨Z35,Z3983,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5576 u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2714 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4302 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z5122,Z1042,Z1042⟩,⟨Z2146,(R Z5746 u127 127),Z2146,Z2146⟩,⟨Z2982,Z7776,Z2982,Z2982⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4694,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1344,(R Z5247 u91 91),Z1344,Z1344⟩,⟨(R u100 Z2286 100),Z6838,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3417⟩,⟨⟨Z560,Z4833,Z560,Z560⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5420,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2515 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,Z5008,Z924,Z924⟩,⟨(R u100 Z1868 100),(R Z5621 u102 102),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2773,Z7560,Z2773,Z2773⟩⟩,⟨⟨Z265,Z4426,Z265,Z265⟩,⟨Z1120,(R Z5160 u102 102),Z1120,Z1120⟩,⟨Z2178,(R (R Z5840 u60 60) u124 124),Z2178,Z2178⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨Z471,Z4733,Z471,Z471⟩,⟨Z1374,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1374,Z1374⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6961,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3464⟩,⟨⟨(R Z586 u16 16),Z4884,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5449 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z7395,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z981,(R Z5050 u127 127),Z981,Z981⟩,⟨(R u103 Z2015 103),(R (R (R Z5660 u60 60) u91 91) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),(R (R Z7633 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z299 u102 102),Z4534,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1171 u24 24),(R Z5196 u91 91),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2209,(R (R Z6736 u24 24) u88 88),Z2209,Z2209⟩,Z3273⟩,⟨⟨Z499,Z4757,Z499,Z499⟩,⟨Z1425,(R Z5331 u102 102),Z1425,Z1425⟩,⟨(R u45 Z2394 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3561⟩,⟨⟨(R Z613 u80 80),(R Z4920 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1639,(R Z5493 u127 127),Z1639,Z1639⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z4963 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u100 Z1752 100),Z5536,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2660 100),(R (R Z7450 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z178,Z4190,Z178,Z178⟩,⟨Z1018,(R Z5090 u91 91),Z1018,Z1018⟩,⟨(R u40 (R Z2056 u36 36) 40),(R Z5721 u102 102),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u49 Z2908 49),(R (R Z7677 u24 24) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4656,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1315,(R Z5226 u102 102),Z1315,Z1315⟩,⟨Z2255,(R (R Z6806 u24 24) u88 88),Z2255,Z2255⟩,Z3339⟩,⟨⟨Z531,Z4802,Z531,Z531⟩,⟨(R u93 Z1486 93),(R (R Z5389 u102 102) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7232 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,(R (R Z4988 u60 60) u124 124),Z883,Z883⟩,⟨(R u100 Z1847 100),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2734,(R (R Z7487 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),(R Z5131 u91 91),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2156,(R Z5796 u102 102),Z2156,Z2156⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u1 Z408 1),(R (R Z4699 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R Z5254 u91 91),Z1349,Z1349⟩,⟨(R u45 Z2306 45),(R (R Z6920 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3433⟩,⟨⟨(R Z564 u91 91),(R Z4842 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1527 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4077,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,(R Z5025 u102 102),Z931,Z931⟩,⟨(R Z1894 u39 39),Z5639,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7572 u24 24) u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z275,(R (R Z4457 u60 60) u124 124),Z275,Z275⟩,⟨Z1140,(R (R Z5175 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2184,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2184,Z2184⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z477,(R Z4739 u91 91),Z477,Z477⟩,⟨Z1381,(R Z5297 u127 127),Z1381,Z1381⟩,⟨(R u45 Z2336 45),(R (R Z6977 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩,⟨⟨(R Z590 u16 16),(R (R Z4891 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1569 29),Z5457,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4153 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z986 u91 91),Z5058,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u103 Z2022 103),(R (R Z5675 u91 91) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u40 Z2843 40),(R (R Z7639 u24 24) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z308,(R (R Z4542 u60 60) u124 124),Z308,Z308⟩,⟨(R Z1195 u88 88),Z5202,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2217,(R (R Z6767 u24 24) u88 88),Z2217,Z2217⟩,(R u62 Z3280 62)⟩,⟨⟨Z503,Z4764,Z503,Z503⟩,⟨Z1451,(R Z5339 u127 127),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7095 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3574⟩,⟨⟨(R Z617 u80 80),(R Z4928 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1655 u80 80),Z5499,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4968,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1765,(R Z5552 u102 102),Z1765,Z1765⟩,⟨Z2667,(R (R Z7456 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u100 Z182 100),Z4227,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1030,(R (R Z5099 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u109 Z2110 109),Z5734,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R (R Z7684 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z353,(R (R Z4663 u60 60) u124 124),Z353,Z353⟩,⟨Z1323,Z5231,Z1323,Z1323⟩,⟨(R u100 Z2270 100),(R (R Z6820 u24 24) u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3355⟩,⟨⟨Z539,(R (R Z4810 u60 60) u124 124),Z539,Z539⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5405 u60 60) u124 124),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2507 113),Z7258,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4037 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z901,(R Z4995 u91 91),Z901,Z901⟩,⟨(R u100 Z1854 100),(R Z5599 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u62 Z2748 62),(R (R Z7501 u24 24) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z249,(R (R Z4359 u60 60) u124 124),Z249,Z249⟩,⟨(R u93 Z1082 93),Z5141,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2165,(R (R Z5806 u102 102) u127 127),Z2165,Z2165⟩,Z3012⟩,⟨⟨(R u65 Z441 65),(R (R Z4711 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5262,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨Z569,(R Z4850 u102 102),Z569,Z569⟩,⟨(R u93 Z1532 93),Z5438,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),(R (R Z7337 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4098,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,(R (R Z5039 u60 60) u124 124),Z936,Z936⟩,⟨(R u40 Z1927 40),(R Z5646 u127 127),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2802,(R (R Z7577 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z285,(R Z4470 u91 91),Z285,Z285⟩,⟨(R Z1145 u88 88),(R Z5182 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2188,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2188,Z2188⟩,(R Z3234 u61 61)⟩,⟨⟨Z488,Z4747,Z488,Z488⟩,⟨Z1413,(R (R Z5304 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2356 109),Z6982,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3527⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5461 u60 60) u124 124),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,⟨Z992,Z5067,Z992,Z992⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5689 u91 91),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2867,(R (R Z7643 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z328,(R Z4551 u127 127),Z328,Z328⟩,⟨(R Z1199 u88 88),(R Z5207 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2224,(R (R Z6780 u16 16) u80 80),Z2224,Z2224⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨Z508,Z4769,Z508,Z508⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5357 u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7117 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3593⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4936 u127 127),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3857,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z719 u77 77) u80 80),(R Z4951 u127 127),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5523 u91 91) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R Z7438 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z167 u36 36),Z4176,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1003,(R Z5076 u91 91),Z1003,Z1003⟩,⟨(R u40 Z2045 40),(R (R Z5697 u91 91) u127 127),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7658 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z334,(R Z4599 u102 102),Z334,Z334⟩,⟨Z1278,Z5216,Z1278,Z1278⟩,⟨Z2239,(R (R Z6787 u16 16) u80 80),Z2239,Z2239⟩,Z3321⟩,⟨⟨Z518,(R (R Z4781 u60 60) u124 124),Z518,Z518⟩,⟨(R u29 Z1469 29),Z5366,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2467,(R (R Z7195 u16 16) u80 80),Z2467,Z2467⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4976 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z5569 u60 60) u124 124),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u49 Z2687 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4250 u127 127),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1038 u88 88),(R (R Z5112 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5742 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 Z2964 62),Z7694,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z380,(R (R Z4684 u60 60) u124 124),Z380,Z380⟩,⟨Z1333,Z5243,Z1333,Z1333⟩,⟨(R u100 Z2279 100),(R (R Z6826 u24 24) u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3392⟩,⟨⟨Z551,(R (R Z4823 u60 60) u124 124),Z551,Z551⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5414 u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2512 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4047 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,Z5005,Z921,Z921⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5618 u102 102),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u62 Z2754 62),(R (R Z7511 u24 24) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z262,(R (R Z4411 u60 60) u124 124),Z262,Z262⟩,⟨(R Z1116 u24 24),(R Z5147 u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2175,(R (R Z5813 u102 102) u127 127),Z2175,Z2175⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z460,(R (R (R Z4726 u60 60) u124 124) u127 127),Z460,Z460⟩,⟨Z1368,(R Z5279 u102 102),Z1368,Z1368⟩,⟨Z2329,(R (R Z6943 u16 16) u80 80),Z2329,Z2329⟩,Z3460⟩,⟨⟨Z580,(R Z4872 u102 102),Z580,Z580⟩,⟨(R u29 Z1556 29),(R (R Z5445 u91 91) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R (R Z7342 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4118 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R Z5046 u127 127),Z960,Z960⟩,⟨(R u40 Z1940 40),(R Z5657 u91 91),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u103 Z2819 103),Z7594,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4511 u91 91) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1167,(R Z5189 u127 127),Z1167,Z1167⟩,⟨Z2198,(R (R Z6716 u16 16) u80 80),Z2198,Z2198⟩,(R u62 Z3267 62)⟩,⟨⟨Z496,Z4754,Z496,Z496⟩,⟨Z1419,Z5322,Z1419,Z1419⟩,⟨(R u45 Z2383 45),(R (R Z7056 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3540⟩,⟨⟨Z607,Z4915,Z607,Z607⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5480 u102 102) u127 127),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u49 Z2579 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z4960,Z724,Z724⟩,⟨(R Z1733 u36 36),(R (R (R Z5529 u60 60) u91 91) u124 124),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R Z7446 u16 16) u80 80),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z175,(R (R Z4180 u60 60) u124 124),Z175,Z175⟩,⟨(R Z1010 u24 24),Z5083,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u40 (R (R Z2052 u36 36) u39 39) 40),(R (R (R (R Z5706 u60 60) u91 91) u124 124) u127 127),(R u40 (R (R Z2052 u36 36) u39 39) 40),(R u40 (R (R Z2052 u36 36) u39 39) 40)⟩,⟨(R u49 Z2895 49),(R (R Z7672 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4612 u60 60) u102 102) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1304 u91 91),(R Z5221 u127 127),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2243,(R (R Z6792 u16 16) u80 80),Z2243,Z2243⟩,Z3331⟩,⟨⟨Z525,Z4794,Z525,Z525⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5384 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2484 u80 80),Z7218,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4001 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4982 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1808 103),(R (R Z5578 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2719 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4304 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2150,(R (R Z5747 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2992,Z7777,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4696,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1345,(R (R Z5249 u91 91) u102 102),Z1345,Z1345⟩,⟨(R Z2291 u124 124),Z6873,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3427⟩,⟨⟨(R Z561 u91 91),(R (R Z4835 u60 60) u124 124),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1508 29),Z5424,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R Z5009 u60 60) u124 124),Z926,Z926⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7567 u24 24) u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z266,(R Z4436 u102 102),Z266,Z266⟩,⟨Z1127,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1127,Z1127⟩,⟨Z2180,(R Z5842 u127 127),Z2180,Z2180⟩,(R u62 Z3169 62)⟩,⟨⟨Z472,Z4736,Z472,Z472⟩,⟨Z1375,(R (R Z5284 u102 102) u127 127),Z1375,Z1375⟩,⟨(R u45 Z2333 45),Z6962,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩,⟨⟨(R Z587 u16 16),Z4885,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1566 29),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z983 u91 91),(R (R Z5051 u60 60) u124 124),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u103 Z2016 103),(R (R Z5662 u91 91) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),(R (R Z7636 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z300,Z4539,Z300,Z300⟩,⟨(R Z1173 u24 24),Z5197,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2211,(R (R Z6749 u16 16) u80 80),Z2211,Z2211⟩,Z3274⟩,⟨⟨Z500,(R Z4759 u102 102),Z500,Z500⟩,⟨Z1427,Z5334,Z1427,Z1427⟩,⟨(R u45 Z2395 45),(R (R Z7075 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3563⟩,⟨⟨(R Z614 u80 80),Z4922,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1645,Z5495,Z1645,Z1645⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4965 u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u100 Z1753 100),Z5537,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2661,(R (R Z7452 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z179,Z4210,Z179,Z179⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨Z2083,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4659,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1317,Z5228,Z1317,Z1317⟩,⟨(R (R Z2267 u36 36) u60 60),Z6817,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3347⟩,⟨⟨Z535,(R Z4804 u102 102),Z535,Z535⟩,⟨(R u93 Z1489 93),Z5399,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R (R Z7233 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z894,(R Z4990 u127 127),Z894,Z894⟩,⟨(R u100 Z1848 100),(R Z5593 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2742 62),(R (R Z7489 u24 24) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4342,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R Z5133 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2157,(R (R (R Z5799 u60 60) u102 102) u124 124),Z2157,Z2157⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u1 Z414 1),(R (R Z4700 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R (R (R Z5255 u60 60) u91 91) u124 124),Z1353,Z1353⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6923,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3434⟩,⟨⟨Z565,(R Z4844 u91 91),Z565,Z565⟩,⟨(R u93 Z1528 93),(R Z5434 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2520 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,(R (R (R Z5026 u60 60) u102 102) u124 124),Z932,Z932⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5640 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7573 u24 24) u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z276,(R (R Z4458 u60 60) u124 124),Z276,Z276⟩,⟨(R Z1142 u88 88),(R Z5177 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2185,(R (R Z5854 u60 60) u124 124),Z2185,Z2185⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z478,Z4740,Z478,Z478⟩,⟨Z1383,Z5299,Z1383,Z1383⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6979 u24 24) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3498⟩,⟨⟨(R Z591 u16 16),(R (R Z4895 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1581 93),Z5458,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4155 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z988 u91 91),Z5060,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u103 Z2023 103),(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u40 Z2846 40),(R (R Z7640 u24 24) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z314,(R (R Z4543 u60 60) u124 124),Z314,Z314⟩,⟨(R Z1196 u88 88),Z5203,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2219,Z6768,Z2219,Z2219⟩,Z3284⟩,⟨⟨Z504,(R (R Z4765 u60 60) u124 124),Z504,Z504⟩,⟨Z1453,Z5345,Z1453,Z1453⟩,⟨(R u109 Z2412 109),(R (R Z7108 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩,⟨⟨Z671,Z4932,Z671,Z671⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5500 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z4970 u102 102),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1785,(R Z5553 u102 102),Z1785,Z1785⟩,⟨(R u100 Z2670 100),(R (R Z7458 u16 16) u80 80),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4241 u60 60) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1031,(R Z5101 u127 127),Z1031,Z1031⟩,⟨(R u109 Z2115 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4664 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1327,(R (R Z5232 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2272,(R (R Z6822 u24 24) u88 88),Z2272,Z2272⟩,Z3357⟩,⟨⟨Z542,(R Z4812 u127 127),Z542,Z542⟩,⟨Z1500,(R Z5407 u127 127),Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z7290,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4038 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R Z4997 u91 91),Z906,Z906⟩,⟨(R u100 Z1858 100),Z5603,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u62 Z2749 62),(R (R Z7505 u24 24) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z255,(R Z4368 u127 127),Z255,Z255⟩,⟨(R u93 Z1083 93),Z5142,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2166,(R Z5807 u102 102),Z2166,Z2166⟩,Z3016⟩,⟨⟨(R u65 Z446 65),(R (R Z4712 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,Z5263,Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩,⟨⟨Z573,Z4852,Z573,Z573⟩,⟨(R u93 Z1534 93),Z5439,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),(R (R Z7338 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4109 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z941,(R Z5041 u127 127),Z941,Z941⟩,⟨(R u40 Z1928 40),(R (R Z5647 u60 60) u124 124),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2805,Z7586,Z2805,Z2805⟩⟩,⟨⟨Z287,(R (R (R Z4502 u60 60) u91 91) u124 124),Z287,Z287⟩,⟨Z1146,Z5183,Z1146,Z1146⟩,⟨Z2189,(R (R Z5863 u60 60) u124 124),Z2189,Z2189⟩,(R Z3235 u61 61)⟩,⟨⟨Z489,(R (R Z4748 u60 60) u124 124),Z489,Z489⟩,⟨Z1414,(R Z5306 u127 127),Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z6987,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩,⟨⟨Z600,Z4907,Z600,Z600⟩,⟨Z1606,(R Z5463 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩,⟨⟨⟨Z158,Z4165,Z158,Z158⟩,⟨Z993,(R (R Z5070 u60 60) u124 124),Z993,Z993⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5690 u60 60) u91 91) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2868,(R (R Z7647 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u103 Z330 103),(R Z4552 u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨Z2225,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2225,Z2225⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z509,Z4770,Z509,Z509⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5358 u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2435,(R (R Z7173 u16 16) u80 80),Z2435,Z2435⟩,Z3594⟩,⟨⟨(R Z696 u13 13),Z4939,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5515,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z4952,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5525 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z7441 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z172,(R (R Z4177 u60 60) u124 124),Z172,Z172⟩,⟨Z1004,Z5077,Z1004,Z1004⟩,⟨(R u40 Z2046 40),(R (R (R Z5699 u60 60) u91 91) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7659 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4608 u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R (R Z6788 u16 16) u80 80),Z2240,Z2240⟩,Z3323⟩,⟨⟨Z519,(R Z4783 u127 127),Z519,Z519⟩,⟨(R u29 Z1473 29),Z5368,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2473,(R (R Z7197 u16 16) u80 80),Z2473,Z2473⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4978 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z5571 u127 127),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2708 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z188,(R Z4266 u91 91),Z188,Z188⟩,⟨(R Z1040 u88 88),(R Z5114 u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2133,Z5743,Z2133,Z2133⟩,⟨(R u62 Z2965 62),Z7722,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4691 u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,(R (R Z5244 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2281,(R (R Z6828 u24 24) u88 88),Z2281,Z2281⟩,Z3393⟩,⟨⟨Z556,(R Z4825 u127 127),Z556,Z556⟩,⟨(R u29 Z1505 29),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z5006,Z922,Z922⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5619 u102 102),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2757,Z7521,Z2757,Z2757⟩⟩,⟨⟨Z263,(R (R Z4412 u60 60) u124 124),Z263,Z263⟩,⟨(R Z1117 u24 24),(R Z5158 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2176,(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),Z2176,Z2176⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨Z465,(R (R (R Z4727 u60 60) u124 124) u127 127),Z465,Z465⟩,⟨Z1369,(R Z5280 u102 102),Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨Z581,(R (R (R Z4873 u60 60) u102 102) u124 124),Z581,Z581⟩,⟨(R u29 Z1557 29),(R Z5447 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z7351,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4124,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z968,Z5047,Z968,Z968⟩,⟨Z1943,(R Z5658 u91 91),Z1943,Z1943⟩,⟨Z2820,Z7599,Z2820,Z2820⟩⟩,⟨⟨(R Z297 u102 102),(R Z4518 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1169 u24 24),(R (R (R Z5191 u60 60) u124 124) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2199,(R (R Z6719 u24 24) u88 88),Z2199,Z2199⟩,(R u62 Z3268 62)⟩,⟨⟨Z497,Z4755,Z497,Z497⟩,⟨Z1421,Z5323,Z1421,Z1421⟩,⟨(R u45 Z2385 45),Z7066,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3542⟩,⟨⟨Z611,Z4917,Z611,Z611⟩,⟨(R (R Z1631 u16 16) u24 24),Z5488,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4961,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1735 u36 36),(R (R Z5531 u91 91) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2653 u36 36) u60 60),(R (R Z7447 u16 16) u80 80),(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4187 u127 127),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1013,(R (R Z5085 u60 60) u124 124),Z1013,Z1013⟩,⟨(R u40 (R (R Z2053 u36 36) u39 39) 40),(R Z5718 u102 102),(R u40 (R (R Z2053 u36 36) u39 39) 40),(R u40 (R (R Z2053 u36 36) u39 39) 40)⟩,⟨(R u49 Z2901 49),(R (R Z7674 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4619 u102 102) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,Z5222,Z1307,Z1307⟩,⟨Z2246,(R (R Z6794 u24 24) u88 88),Z2246,Z2246⟩,Z3333⟩,⟨⟨Z529,(R (R Z4796 u60 60) u124 124),Z529,Z529⟩,⟨(R u93 Z1484 93),(R Z5385 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7228 u24 24) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1809 103),(R Z5580 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2720 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4310 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1050 29),(R Z5126 u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2151,(R Z5749 u127 127),Z2151,Z2151⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4697 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R Z5251 u91 91),Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3430⟩,⟨⟨(R Z562 u91 91),(R Z4837 u127 127),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5425,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2517 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,⟨Z927,(R Z5011 u127 127),Z927,Z927⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5624 u102 102) u127 127),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2782 u126 126),(R (R Z7568 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z267,Z4442,Z267,Z267⟩,⟨Z1128,Z5172,Z1128,Z1128⟩,⟨Z2182,(R (R Z5844 u60 60) u124 124),Z2182,Z2182⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨Z475,Z4737,Z475,Z475⟩,⟨Z1376,Z5292,Z1376,Z1376⟩,⟨(R u45 Z2334 45),Z6965,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩,⟨⟨(R Z588 u16 16),(R (R Z4886 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5453 u91 91) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4142 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z984 u91 91),(R Z5053 u127 127),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u103 Z2019 103),(R (R Z5673 u91 91) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2835 u127 127),(R (R Z7637 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z302,Z4540,Z302,Z302⟩,⟨Z1190,(R Z5199 u102 102),Z1190,Z1190⟩,⟨Z2212,(R (R Z6752 u24 24) u88 88),Z2212,Z2212⟩,(R u62 Z3278 62)⟩,⟨⟨Z501,Z4761,Z501,Z501⟩,⟨Z1430,Z5335,Z1430,Z1430⟩,⟨(R u45 Z2398 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3566⟩,⟨⟨Z615,Z4923,Z615,Z615⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5496 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z750 u13 13),Z4966,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u100 Z1754 100),(R (R Z5539 u60 60) u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2664 100),(R (R Z7454 u16 16) u80 80),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u100 Z180 100),Z4212,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1024,Z5096,Z1024,Z1024⟩,⟨(R u45 Z2084 45),(R (R Z5724 u102 102) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),(R (R Z7681 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4661 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1321,Z5229,Z1321,Z1321⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6818 u24 24) u88 88),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3351⟩,⟨⟨Z536,Z4806,Z536,Z536⟩,⟨(R u93 Z1490 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R Z7237 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4035,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z898,(R Z4991 u91 91),Z898,Z898⟩,⟨(R u100 Z1852 100),(R (R (R Z5595 u60 60) u91 91) u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u62 Z2743 62),Z7492,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4357 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1076 93),(R (R (R Z5135 u60 60) u91 91) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2158,(R (R Z5801 u102 102) u127 127),Z2158,Z2158⟩,Z2999⟩,⟨⟨(R u65 Z434 65),(R Z4706 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z5257 u91 91) u127 127),Z1354,Z1354⟩,⟨(R u109 Z2313 109),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3437⟩,⟨⟨Z567,(R (R (R Z4846 u60 60) u91 91) u124 124),Z567,Z567⟩,⟨(R u93 Z1529 93),Z5436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4087 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z933,(R (R Z5028 u102 102) u127 127),Z933,Z933⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5642 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R (R Z7575 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z281,(R (R Z4459 u60 60) u124 124),Z281,Z281⟩,⟨(R Z1143 u88 88),Z5179,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2186,(R (R Z5857 u60 60) u124 124),Z2186,Z2186⟩,(R Z3232 u61 61)⟩,⟨⟨Z483,(R Z4742 u102 102),Z483,Z483⟩,⟨Z1384,(R (R Z5300 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u45 Z2338 45),(R (R Z6980 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3510⟩,⟨⟨Z593,(R (R Z4898 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,(R Z5061 u91 91),Z989,Z989⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z5679 u91 91) u102 102) u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u40 Z2852 40),(R (R Z7641 u24 24) u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z317,(R (R Z4544 u60 60) u124 124),Z317,Z317⟩,⟨(R Z1197 u88 88),Z5204,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2220,Z6776,Z2220,Z2220⟩,Z3310⟩,⟨⟨Z506,(R Z4767 u127 127),Z506,Z506⟩,⟨Z1456,Z5346,Z1456,Z1456⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7112 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3589⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4933,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5502 u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4973,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R (R Z5556 u60 60) u102 102) u124 124),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u100 Z2673 100),(R (R Z7459 u16 16) u80 80),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z184,(R (R Z4242 u60 60) u124 124),Z184,Z184⟩,⟨Z1035,(R Z5103 u91 91),Z1035,Z1035⟩,⟨(R u109 Z2116 109),(R Z5737 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2942 u125 125),(R (R Z7687 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4671 u127 127),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1328,Z5236,Z1328,Z1328⟩,⟨(R u100 Z2273 100),(R (R Z6823 u24 24) u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3359⟩,⟨⟨Z543,Z4819,Z543,Z543⟩,⟨(R u29 Z1501 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4039 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z4998 u91 91),Z907,Z907⟩,⟨(R u100 Z1859 100),Z5604,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2750,(R (R Z7506 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z256,(R Z4374 u91 91),Z256,Z256⟩,⟨Z1091,Z5143,Z1091,Z1091⟩,⟨Z2171,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2171,Z2171⟩,Z3017⟩,⟨⟨(R u65 Z447 65),(R Z4719 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z5265 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3455⟩,⟨⟨Z574,(R (R Z4856 u60 60) u124 124),Z574,Z574⟩,⟨Z1553,(R (R Z5440 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R (R Z7339 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4110 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z953,Z5042,Z953,Z953⟩,⟨Z1934,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1934,Z1934⟩,⟨(R Z2810 u39 39),Z7587,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z290,(R (R (R Z4503 u60 60) u91 91) u124 124),Z290,Z290⟩,⟨(R Z1147 u88 88),(R (R Z5184 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2192,(R Z5865 u127 127),Z2192,Z2192⟩,(R Z3237 u61 61)⟩,⟨⟨Z491,(R Z4750 u127 127),Z491,Z491⟩,⟨Z1415,(R (R Z5307 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2362 109),Z6992,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3531⟩,⟨⟨Z601,(R Z4909 u91 91),Z601,Z601⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5475 u102 102),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2574,(R (R Z7413 u16 16) u80 80),Z2574,Z2574⟩,Z3769⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4172,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z997,(R Z5072 u127 127),Z997,Z997⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5692 u91 91) u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2871,(R (R Z7648 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z331,(R Z4594 u102 102),Z331,Z331⟩,⟨Z1254,(R Z5210 u91 91),Z1254,Z1254⟩,⟨Z2236,(R (R Z6782 u16 16) u80 80),Z2236,Z2236⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z510,(R Z4772 u91 91),Z510,Z510⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R Z5360 u60 60) u91 91) u124 124),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u40 Z2440 40),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u40 Z2440 40),(R u40 Z2440 40)⟩,Z3595⟩,⟨⟨Z714,Z4947,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R Z4954 u91 91),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5526 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2650 u60 60),(R (R Z7443 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z173,(R (R Z4178 u60 60) u124 124),Z173,Z173⟩,⟨Z1005,(R Z5079 u102 102),Z1005,Z1005⟩,⟨(R u40 Z2050 40),(R (R Z5701 u91 91) u127 127),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7668 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4610 u60 60) u102 102) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),Z5218,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,(R (R Z6790 u16 16) u80 80),Z2241,Z2241⟩,Z3325⟩,⟨⟨Z522,(R Z4787 u91 91),Z522,Z522⟩,⟨(R u29 Z1474 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2482 u104 104),(R (R Z7199 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3979,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4979 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z5574 u60 60) u124 124),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2713 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,Z4290,Z194,Z194⟩,⟨(R Z1041 u88 88),(R Z5118 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2136,(R (R Z5744 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2970 u60 60),Z7738,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4692 u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1336,(R Z5246 u127 127),Z1336,Z1336⟩,⟨(R u100 Z2283 100),Z6837,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3395⟩,⟨⟨(R Z559 u91 91),Z4831,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1506 29),(R Z5419 u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2514 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,Z5007,Z923,Z923⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5620 u102 102),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2764,Z7522,Z2764,Z2764⟩⟩,⟨⟨Z264,(R Z4422 u91 91),Z264,Z264⟩,⟨(R Z1119 u24 24),(R Z5159 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2177,Z5839,Z2177,Z2177⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨Z470,(R (R (R Z4728 u60 60) u124 124) u127 127),Z470,Z470⟩,⟨Z1370,(R Z5281 u102 102),Z1370,Z1370⟩,⟨(R u45 Z2331 45),(R (R Z6959 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨Z585,(R (R Z4875 u102 102) u127 127),Z585,Z585⟩,⟨(R u29 Z1564 29),(R Z5448 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z7360,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R (R Z5048 u60 60) u124 124),Z969,Z969⟩,⟨Z1949,(R Z5659 u91 91),Z1949,Z1949⟩,⟨(R u103 Z2823 103),Z7622,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4519 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1170 u24 24),Z5194,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2205,(R (R Z6733 u16 16) u80 80),Z2205,Z2205⟩,Z3272⟩,⟨⟨Z498,(R Z4756 u91 91),Z498,Z498⟩,⟨Z1424,(R (R Z5324 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3559⟩,⟨⟨(R Z612 u80 80),(R (R Z4918 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5491 u60 60) u124 124),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u49 Z2587 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4962,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1736 u36 36),Z5535,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2654 u36 36) u60 60),(R (R Z7448 u16 16) u80 80),(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4188 u127 127),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1017,(R Z5087 u127 127),Z1017,Z1017⟩,⟨(R u40 (R (R Z2055 u36 36) u39 39) 40),(R Z5719 u102 102),(R u40 (R (R Z2055 u36 36) u39 39) 40),(R u40 (R (R Z2055 u36 36) u39 39) 40)⟩,⟨(R u49 Z2902 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z343,(R (R Z4620 u102 102) u127 127),Z343,Z343⟩,⟨Z1309,(R Z5223 u91 91),Z1309,Z1309⟩,⟨Z2249,Z6805,Z2249,Z2249⟩,Z3337⟩,⟨⟨Z530,(R Z4801 u91 91),Z530,Z530⟩,⟨(R u93 Z1485 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7229 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4987,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1846 100),(R (R Z5581 u60 60) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2731 u125 125),(R (R Z7482 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4322 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1051 29),(R Z5127 u91 91),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2152,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2152,Z2152⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4698 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1348,(R Z5253 u91 91),Z1348,Z1348⟩,⟨(R u45 Z2302 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3432⟩,⟨⟨(R Z563 u91 91),(R Z4838 u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5426,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2518 113),Z7313,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4074 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,(R Z5023 u102 102),Z930,Z930⟩,⟨Z1871,(R (R Z5635 u60 60) u124 124),Z1871,Z1871⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7571 u24 24) u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z270,Z4452,Z270,Z270⟩,⟨Z1131,Z5174,Z1131,Z1131⟩,⟨Z2183,(R (R Z5847 u60 60) u124 124),Z2183,Z2183⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z476,Z4738,Z476,Z476⟩,⟨Z1380,(R (R Z5295 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6975 u24 24) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3489⟩,⟨⟨Z589,(R Z4888 u127 127),Z589,Z589⟩,⟨(R u29 Z1568 29),(R Z5455 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,(R (R (R Z5055 u60 60) u124 124) u127 127),Z985,Z985⟩,⟨(R u103 Z2021 103),(R (R Z5674 u91 91) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,(R (R Z7638 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z305,(R (R Z4541 u60 60) u124 124),Z305,Z305⟩,⟨Z1193,Z5201,Z1193,Z1193⟩,⟨Z2215,(R (R Z6764 u16 16) u80 80),Z2215,Z2215⟩,(R u62 Z3279 62)⟩,⟨⟨Z502,Z4763,Z502,Z502⟩,⟨Z1450,(R (R Z5337 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2409 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩,⟨⟨(R Z616 u80 80),Z4926,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5498 u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z4967 u91 91),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1763 u102 102),(R Z5541 u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2666 100),(R (R Z7455 u16 16) u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z181,(R Z4219 u102 102),Z181,Z181⟩,⟨Z1029,Z5097,Z1029,Z1029⟩,⟨Z2107,Z5732,Z2107,Z2107⟩,⟨(R u113 Z2933 113),(R (R Z7683 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z347,(R (R Z4662 u60 60) u124 124),Z347,Z347⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨Z2269,(R (R Z6819 u24 24) u88 88),Z2269,Z2269⟩,Z3352⟩,⟨⟨Z537,Z4809,Z537,Z537⟩,⟨(R u93 Z1493 93),(R Z5402 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z7245,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z900,(R (R Z4993 u91 91) u102 102),Z900,Z900⟩,⟨(R u100 Z1853 100),(R (R Z5597 u91 91) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2745 62),Z7500,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z247,(R (R Z4358 u60 60) u124 124),Z247,Z247⟩,⟨(R u93 Z1077 93),(R (R Z5137 u91 91) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2159,(R (R (R Z5804 u60 60) u102 102) u124 124),Z2159,Z2159⟩,Z3011⟩,⟨⟨(R u65 Z440 65),(R Z4708 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5259 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2314 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨Z568,(R (R Z4848 u91 91) u127 127),Z568,Z568⟩,⟨(R u93 Z1531 93),Z5437,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R (R Z7336 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4094,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z5038,Z934,Z934⟩,⟨(R u40 Z1925 40),(R (R Z5644 u60 60) u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2796,(R (R Z7576 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z284,(R (R Z4460 u60 60) u124 124),Z284,Z284⟩,⟨(R Z1144 u88 88),(R (R Z5180 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2187,(R Z5859 u127 127),Z2187,Z2187⟩,(R Z3233 u61 61)⟩,⟨⟨Z486,Z4744,Z486,Z486⟩,⟨Z1385,(R Z5302 u127 127),Z1385,Z1385⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6981 u24 24) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3512⟩,⟨⟨Z594,(R (R (R Z4902 u60 60) u124 124) u127 127),Z594,Z594⟩,⟨(R u93 Z1593 93),Z5460,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,⟨Z991,Z5062,Z991,Z991⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5687 u91 91),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u40 Z2854 40),(R (R Z7642 u24 24) u88 88),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4550 u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1198 u88 88),(R (R Z5205 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2222,(R (R Z6779 u16 16) u80 80),Z2222,Z2222⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z507,Z4768,Z507,Z507⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5349 u60 60) u124 124),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z7116 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3591⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4934 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5503 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z776 u77 77),Z4974,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1789 u36 36),(R (R Z5558 u102 102) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2676 u124 124),(R (R Z7468 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4243 u60 60) u124 124),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1036 u88 88),Z5109,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2121 109),Z5739,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7688,Z2946,Z2946⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4682 u60 60) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1329,(R Z5238 u102 102),Z1329,Z1329⟩,⟨Z2275,(R (R Z6824 u24 24) u88 88),Z2275,Z2275⟩,Z3373⟩,⟨⟨Z545,Z4821,Z545,Z545⟩,⟨(R u29 Z1502 29),(R Z5411 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4040 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R (R (R Z4999 u60 60) u91 91) u124 124),Z908,Z908⟩,⟨(R u100 Z1860 100),(R (R Z5605 u60 60) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 Z2751 62),(R (R Z7507 u24 24) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z258,Z4378,Z258,Z258⟩,⟨Z1095,Z5144,Z1095,Z1095⟩,⟨Z2173,(R (R Z5810 u102 102) u127 127),Z2173,Z2173⟩,Z3018⟩,⟨⟨(R Z455 u77 77),(R Z4720 u127 127),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1359,(R Z5267 u127 127),Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩,⟨⟨Z575,(R Z4869 u102 102),Z575,Z575⟩,⟨(R u29 Z1554 29),(R Z5442 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R (R Z7340 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4111 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z954,Z5043,Z954,Z954⟩,⟨(R u40 Z1936 40),(R (R Z5654 u91 91) u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u103 Z2816 103),Z7588,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z294,(R (R (R Z4504 u60 60) u91 91) u124 124),Z294,Z294⟩,⟨Z1148,(R Z5186 u127 127),Z1148,Z1148⟩,⟨Z2193,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2193,Z2193⟩,Z3264⟩,⟨⟨Z492,Z4751,Z492,Z492⟩,⟨Z1416,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1416,Z1416⟩,⟨(R (R Z2381 u102 102) u126 126),Z7007,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3536⟩,⟨⟨Z605,Z4910,Z605,Z605⟩,⟨(R Z1628 u24 24),(R Z5476 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2577 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3771⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4173,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z998,Z5073,Z998,Z998⟩,⟨(R u103 Z2029 103),(R Z5694 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2877,(R (R Z7651 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z332,(R Z4595 u102 102),Z332,Z332⟩,⟨(R u29 Z1255 29),Z5211,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,(R (R Z6783 u16 16) u80 80),Z2237,Z2237⟩,Z3317⟩,⟨⟨Z511,(R Z4775 u102 102),Z511,Z511⟩,⟨(R Z1465 u124 124),(R (R Z5362 u91 91) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u40 Z2452 40),(R (R Z7191 u16 16) u80 80),(R u40 Z2452 40),(R u40 Z2452 40)⟩,Z3613⟩,⟨⟨Z715,Z4948,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31463 ok31463)
