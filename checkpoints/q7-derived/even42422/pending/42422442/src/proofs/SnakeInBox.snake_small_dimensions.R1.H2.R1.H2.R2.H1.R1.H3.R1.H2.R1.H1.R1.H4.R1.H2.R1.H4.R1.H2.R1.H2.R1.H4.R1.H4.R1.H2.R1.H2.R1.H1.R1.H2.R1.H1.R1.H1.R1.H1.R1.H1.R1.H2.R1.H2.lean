import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28928 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 891803990382477350) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 864776895597117468) (lf 96218610196615) (lf 96218610196615)) (node (lf 116561454579844) (lf 8265105215404137693238) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925315) (lf 1130538760896692312) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3506557) (lf 9002902928456405270596) (lf 42334217805837)) (node (lf 131403384938639) (lf 86866519457822) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 137998641561608) (lf 5436465225) (lf 5436465225)) (node (lf 9224444023324234301610) (lf 1098987168514752520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 11677491246) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 6641611587432091074604) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 738675561106538518) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 936826793187737614) (lf 7852564533) (lf 7852564533))) (node (node (lf 972878684850667668) (lf 95667712540696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056347) (lf 864786791201767470) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130534359494672422) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 17181229094) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 936856480001851440) (lf 4630585349)) (node (lf 1044936279962468516) (lf 1008892084881047580) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 12885540928) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 936825693675814920) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 10201096216) (lf 8781587036667273412678) (lf 43433863667727)) (node (lf 7583834161) (lf 131951999451166) (lf 7583834161) (lf 7583834161)) (node (lf 16107962577) (lf 127553751547912) (lf 16107962577) (lf 16107962577)) (node (lf 131957302001836) (lf 6051171644292049518604) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 30238650327059) (lf 12886237248) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 16845832248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 9076842997451894620174) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478164998020038606860) (lf 963853888912998424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 963865983540903982) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 138004682096688) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 134152767569976) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 972891874627551280) (lf 2617319431)) (node (lf 33538393350181) (lf 6641602572536254922782) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 14227767368) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 13153894408) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435924489) (lf 819744752982736926) (lf 1153049061915164752) (lf 5435924489)) (node (lf 64324987297813) (lf 95668786544686) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1130534357749841932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 17181016076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782145171) (lf 123151745400899) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703145) (lf 963864884029259820) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288969) (lf 16375832692) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 8560181044298291658772) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 999903581552459926) (lf 7822131141761518780444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 864790089602433076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517712) (lf 936856485035114564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326251) (lf 17181491270) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205143286557491204) (lf 3342703) (lf 140753998102576) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 810734799580200990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 16107044940) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 130849266073608) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 954868685393788992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1071941932995690510) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314385) (lf 9076473702282449567758) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 48929945346057) (lf 8264843990133075312664) (lf 48929945346057) (lf 48929945346057)) (node (lf 417835) (lf 123156845821996) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1130522264732368932) (lf 761931) (lf 761931)) (node (lf 141303352131776) (lf 1153022669743390742) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 95119098552453) (lf 6715398554930970476572) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 8265096207105371308084) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 1071965573368102982) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 135255768875116) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 7674737338654227218470) (lf 1335429)) (node (lf 100617059360903) (lf 8855301932278463594524) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 105558351347776) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1130537662458789992) (lf 1876069) (lf 1876069))) (node (node (lf 85771370446980) (lf 702645109250031640) (lf 8707800059272789360708) (lf 85771370446980)) (node (lf 1071961176664260750) (lf 954849988058906654) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 137999715434504) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194605) (lf 1044949469739221000) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136348821) (lf 1008905279020490804) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 783720898397323308) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 1130511268676403222) (lf 122610110881943) (lf 122610110881943)) (node (lf 134705544077493) (lf 140747018207246) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 8855301942174068244526) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 107762541953072) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 14496235568) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1071964470836232240) (lf 4630683653)) (node (lf 127555698237604) (lf 117658213859356) (lf 127555698237604) (lf 127555698237604)) (node (lf 44535120453641) (lf 116561118134336) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 78068546912264) (lf 15906676933) (lf 15906676933))) (node (node (lf 86871016292486) (lf 783715955829489692) (lf 8560262136579375169606) (lf 86871016292486)) (node (lf 12282405043) (lf 864785697729937452) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 138005084798984) (lf 14430150867) (lf 14430150867)) (node (lf 110620845065368920025317422) (lf 90169349013516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546404981246148614) (lf 5235081283) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 864785691690139692) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 13288824902) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805122822326) (lf 101165002326036) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 990895282651873428) (lf 116558433779736) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 7896161322331974303790) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 1130511270958104632) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 114362363281476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 1107999865461932080) (lf 4764852231)) (node (lf 59926403915789) (lf 774706002561171486) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 16107044936) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 15570108424) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080049508360) (lf 86866653634590) (lf 1153056758496673872) (lf 1225023080049508360)) (node (lf 101716973740181) (lf 11678318638) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 698140415144149006) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129454063665) (lf 936825693676109836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145159) (lf 14227767363) (lf 118209782145159) (lf 118209782145159)) (node (lf 7084382990303170461848) (lf 963864884029276204) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123709622509781) (lf 16846340214) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 101165136543766) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 774711505353801756) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401323098192) (lf 1044942876092203076) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522861) (lf 134154378182736) (lf 3522861) (lf 3522861)))) (node (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 7969885253729721565240) (lf 80396297311661228071944203)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 15033172046) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789388457) (lf 936849882931986440) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801187861) (lf 94568939356204) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 123156577386572) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 10403086356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 108861181181966) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846101) (lf 810740302104395800) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 7822230230848925761582) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1130534359360454692) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 11006246948) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499013) (lf 7895990175650529263644) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 140754334302278) (lf 942147) (lf 942147)) (node (lf 3473729) (lf 17181818990) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 8781623047872106397734) (lf 1204363)) (node (lf 8486285992611741450374) (lf 963856087936204828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 105558351380544) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 1130537662861443182) (lf 7047258149) (lf 7047258149))) (node (node (lf 94568470126724) (lf 810737553325326360) (lf 1153035866970128452) (lf 94568470126724)) (node (lf 3288719405) (lf 963857187447881758) (lf 3288719405) (lf 3288719405)) (node (lf 6510223437) (lf 138001057775624) (lf 6510223437) (lf 6510223437)) (node (lf 7315497005) (lf 1107999865461932040) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957885309074) (lf 954863182198366262) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 8855220876281263800364) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 1130537656955863062) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 7674728318260832927758) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286299) (lf 100065759117336) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 954858784151896110) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 114359611818032) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 16375513136) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 936857579513495600) (lf 13221601413)) (node (lf 11611234443) (lf 783718704742776862) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 131954281152576) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 936830091722391560) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 954852741669879836) (lf 9076843028238220197958) (lf 783713206178758790)) (node (lf 16308953267) (lf 954857690277511212) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 10403020812) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 107761535320076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87421443301511) (lf 1597512) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 105564659515436) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 14496235547) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913337) (lf 127553281785876) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551816850382935736334) (lf 131951596797976) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 117659421818926) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1130531062167699512) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 134153572876356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 1071975465952673840) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 8855211861385427648542) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 1008922871206674508) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 91262686642184) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 1080953531370700830) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 954862088324022324) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 137998239137806) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363565) (lf 140746883989516) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7896026202252887867526) (lf 15033172035) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864792845495894168) (lf 7896161321232462676012) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123159866687700) (lf 90170355744804) (lf 123159866687700) (lf 123159866687700)) (node (lf 208914457788476) (lf 127553416003606) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1368227) (lf 1008898685977493532) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 12080185396) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890961617) (lf 1130537660042870852) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 130856380121176) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11476787339) (lf 3506553) (lf 9076734934150581715000) (lf 11476787339)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 131955623329876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957033582760) (lf 972885277557686280) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 99516071190675) (lf 11543085091) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 1008922876038611028) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 882790749048438804) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 130851414065166) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988168) (lf 11275534360) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 7084369475098456277038) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 137999849750566) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 135250937036836) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 810733699665920028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130534362313244752) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 8781397866791225835556) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1089541) (lf 3457359) (lf 1098979471933243440) (lf 1089541)) (node (lf 128104447402149) (lf 1008892084881031196) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 12885524544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 140754334679156) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301854223) (lf 83567984533528) (lf 9076843027138708570180) (lf 5301854223)) (node (lf 7583703087) (lf 116558836432926) (lf 7583703087) (lf 7583703087)) (node (lf 7584096337) (lf 138001997414408) (lf 7584096337) (lf 7584096337)) (node (lf 131957302051044) (lf 140751984590856) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 810742496161595436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 16845684774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1153035863346249742) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 963853888912949272) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 963865983540887598) (lf 499741) (lf 499741)) (node (lf 761933) (lf 127553751547952) (lf 761933) (lf 761933)) (node (lf 3375389) (lf 108863999754296) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882795696851353733) (lf 3539291) (lf 1071965570347876400) (lf 882795696851353733)) (node (lf 1417261) (lf 1008898686111711262) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 622664) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 11006148616) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288457225) (lf 1080949679992627228) (lf 8781623070961850581072) (lf 3288457225)) (node (lf 31339638579221) (lf 11544100908) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 1130511268005314572) (lf 64327135158341) (lf 64327135158341)) (node (lf 131407344877742) (lf 127552744914956) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879239) (lf 123151745384515) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 1080958476085690412) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 15838961772) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852597337) (lf 17181081620) (lf 7852597337) (lf 7852597337))) (node (node (lf 86441664369572064459407374) (lf 7084261378811794538524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 7084369478396991160372) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 1130538758749208632) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 118760544075846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 1108013059601662000) (lf 13355901063)) (node (lf 130304812884133) (lf 7895990176750040891422) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1080981565829988428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 114354578391048) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 95668787241006) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 100066833006646) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 891797947900542990) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363537) (lf 1153035863212032012) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13745439023113) (lf 756690509505986584) (lf 13745439023113) (lf 13745439023113)) (node (lf 499739) (lf 8265105209906579554348) (lf 499739) (lf 499739)) (node (lf 123159866687640) (lf 882795697320525860) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248944320) (lf 936831191234248726) (lf 17248944320) (lf 17248944320))) (node (node (lf 10773348923200854310916) (lf 774704902646890524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 12080218164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 1130517868967493702) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359035) (lf 134155988795496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5167489035) (lf 3391869) (lf 1153049060304551992) (lf 5167489035)) (node (lf 61026049777679) (lf 7822284265248361283614) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 131956428636256) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040960235) (lf 140750642249736) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 864786796906020910) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 14362673238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 1130537656821645332) (lf 65426780905495) (lf 65426780905495)) (node (lf 958579) (lf 7674593210272011567118) (lf 958579) (lf 958579))) (node (node (lf 119309428007063) (lf 8855211858086892765208) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 8264961095818015064110) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130512369261789222) (lf 2056415) (lf 2056415)) (node (lf 3211529) (lf 118758396592166) (lf 3211529) (lf 3211529))) (node (node (lf 10847144907794593103878) (lf 7084369465202851627036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 12214435894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1130531064315183192) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 8707755005684329529380) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 936839987327270950) (lf 1106053)) (node (lf 127005338443943) (lf 7822284264148849655836) (lf 127005338443943) (lf 127005338443943)) (node (lf 125357547602052) (lf 117659958689846) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925283) (lf 140754334449752) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3539325) (lf 1153030369411907652) (lf 95118293049483)) (node (lf 855780147877691534) (lf 86866653675550) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192783) (lf 137998775795720) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 1107994367903711240) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 13087653934) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 7084333445201925619756) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 1130494776001740822) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852433461) (lf 972855590743572494) (lf 7852433461) (lf 7852433461))) (node (node (lf 972878684850667668) (lf 6715425574329711493144) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 7822284274044454305838) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1130537658029604902) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 12348489776) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 972885277557686320) (lf 1409392645)) (node (lf 127554691580068) (lf 10469621788) (lf 127554691580068) (lf 127554691580068)) (node (lf 40136939708425) (lf 7896161332227578953792) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 972854491231649800) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 13087473688) (lf 9002947965552190685254) (lf 96217938911371)) (node (lf 11216124835161333678124) (lf 783720904437121068) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16107962577) (lf 138004279394312) (lf 16107962577) (lf 16107962577)) (node (lf 1957999) (lf 639588116121894924) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 12885450816) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 8264961094718503436332) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 13153894427) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259766) (lf 1153055654555844622) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 103914386137229) (lf 10201186328) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 1008901980485697582) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 138005084799024) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 135252279214136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1062963868517138480) (lf 4764803079)) (node (lf 26941055082509) (lf 6715389548831227346974) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 1008923970718318664) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 13288128520) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219405) (lf 86866250981406) (lf 1153051260938453072) (lf 5436219405)) (node (lf 93091568025198314593337380) (lf 963865989043896366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 1130537656284774412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 7305649320498383061004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488007) (lf 639043) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 1008900880974053420) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 16846323828) (lf 53332287234073) (lf 53332287234073)) (node (lf 1693418338057388088) (lf 1153055654958497812) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 999903581552459918) (lf 7895918118056491204636) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 864790089736650804) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 1130517868833275972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391789) (lf 118761215164496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3375473) (lf 7674728341350577111096) (lf 1138699)) (node (lf 1062952877763674252) (lf 7822230222052832739358) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114897932) (lf 14227767374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161865) (lf 134148203610120) (lf 7584161865) (lf 7584161865))) (node (node (lf 29139004497941) (lf 810742501865848876) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 12886278208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 1130534357884059662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731837160) (lf 91268994875406) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846103) (lf 85772107743256) (lf 48932092846103) (lf 48932092846103)) (node (lf 352283) (lf 131952938975276) (lf 352283) (lf 352283)) (node (lf 761883) (lf 1130531060825522212) (lf 761883) (lf 761883)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 125905692598437) (lf 7084333436405832597532) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 116560312827956) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 1130534361642156102) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375425) (lf 17181802604) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 7969930279830390702118) (lf 1138823)) (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 954868679756546112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1130538761970434152) (lf 7315726437) (lf 7315726437))) (node (node (lf 94567463469188) (lf 734173610880778264) (lf 8781587035567761784900) (lf 94567463469188)) (node (lf 1071961176664227982) (lf 963857187447865374) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418185) (lf 137999849668616) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 1062963868517138440) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 12080930868) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 7822203208151649861676) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1130522263792844822) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615636) (lf 7969822180245194080270) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 237595) (lf 7084369463003828371480) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 105564793733166) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 138001863180336) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 15570108464) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 1098986069003108400) (lf 4630814725)) (node (lf 3154485291) (lf 8855446047466539712540) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 8265105220901695832128) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 972855590743293960) (lf 15906676901) (lf 15906676901))) (node (node (lf 95667109314694) (lf 810737553593761820) (lf 9002983994349209714758) (lf 95667109314694)) (node (lf 12148170899) (lf 94569274867756) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 138005219033096) (lf 16309199059) (lf 16309199059)) (node (lf 132507192090799) (lf 91268860657676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 116553870278723) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 7896071249239915102252) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 16845946950) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 108861583835156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990895282651873420) (lf 8265105198911463276568) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 8855392014166615818286) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 1130512370469748792) (lf 6510338127) (lf 6510338127)) (node (lf 3473695) (lf 118760409858116) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 140751447654448) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 7822194193255813709854) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302214667) (lf 117653516173388) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 16375513096) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023082331226124) (lf 954852741804097566) (lf 9076843038133824847960) (lf 1225023082331226124)) (node (lf 99517816152213) (lf 819754099502661684) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 738675560569667598) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312605488510795824) (lf 972854491231944716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6715326495144419672198) (lf 14362632278) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992488) (lf 1008900880974069804) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441764505) (lf 2097307) (lf 119311441764505) (lf 119311441764505)) (node (lf 208914994790492) (lf 108861718052886) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 352291) (lf 864783497901375516) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 105565196386356) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025179345) (lf 1130531062973005892) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359023) (lf 135253889826896) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 3277175) (lf 8560181064089500958776) (lf 9597722763)) (node (lf 26941189349415) (lf 7084369466302363254814) (lf 26941189349415) (lf 26941189349415)) (node (lf 61029271330887) (lf 16107044942) (lf 61029271330887) (lf 61029271330887)) (node (lf 131957033582820) (lf 140749836845064) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 83418980840614172431630340) (lf 954857689941966892) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 1376332) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 1130493676355878932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 114358739402766) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846089) (lf 819747501359153176) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548459) (lf 7896017207143898185774) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 1130537657895387172) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3416479) (lf 114360215797796) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 8264925057125391384604) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 131953475846196) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130522267685158992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 135256305746036) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 972878680487821360) (lf 1335435)) (node (lf 8486322021408760414342) (lf 10469572636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 126458200121538) (lf 954868679756578880) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852630117) (lf 1130538762373087342) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 819738698689306648) (lf 8560262135479863541828) (lf 1171471)) (node (lf 62125695688749) (lf 1008893184392675358) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583965261) (lf 107762541953032) (lf 7583965261) (lf 7583965261)) (node (lf 110016382146554406048989228) (lf 140751447654408) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230218758660702340) (lf 1080963977066709046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 95669054717996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 11007123492) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705476960436) (lf 7969930266636251168782) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1302683) (lf 7896071238244798824472) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 1008901980485648430) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 138002668585008) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 16509747248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 972886377069330480) (lf 11074183301)) (node (lf 15772000427) (lf 819747501761806366) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 5235114056) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 140747420631048) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739465) (lf 954848888547205148) (lf 1153049061244076102) (lf 1006739465)) (node (lf 16308920467) (lf 963864889532268588) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 16845471756) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 108861046964236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985504407) (lf 5235114051) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543129) (lf 94563100852268) (lf 4362543129) (lf 4362543129)) (node (lf 5973401673) (lf 16846094424) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 129752305074196) (lf 7986815065) (lf 7986815065))) (node (node (lf 10551960965571011592206) (lf 756691609286066204) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 8855446057362144362542) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 1130533261190987832) (lf 6375989279) (lf 6375989279)) (node (lf 3260709) (lf 135253084520516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 1098997064119550000) (lf 11208351879)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1080980466318344268) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 936839987327189000) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 10940039198) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 1008905283852566580) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 828747553117241358) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107217) (lf 7674737324360576057356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551489900678) (lf 15033983072) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845361676440) (lf 8265096202707324796972) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1008925627905638552) (lf 137999715532836) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1711431637323710524) (lf 135249997512726) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1400995) (lf 1080956280015552540) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 98961281613876) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474265) (lf 1130538759554515012) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 134154915053656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624270987) (lf 3187075) (lf 1153035866164822072) (lf 13624270987)) (node (lf 61026184060967) (lf 864777994706092062) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 8855446079352376918102) (lf 1712209) (lf 1712209)) (node (lf 131957033566376) (lf 1044942872669356040) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 117108257235091) (lf 11544059948) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 1080980470076670036) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 1130511268542185492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 134149948997646) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028832560971784) (lf 6420241640352802766872) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 819750794525327406) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130504672680280102) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 17181212708) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 7896017197248293535772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 105565330604086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130537660848177232) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 1153012775078117412) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 872488965) (lf 3375445) (lf 1107986671322202160) (lf 872488965)) (node (lf 128105521160359) (lf 10469605404) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 954868679756595264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 140754334695542) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301985295) (lf 954852741401444376) (lf 1153049061109858372) (lf 5301985295)) (node (lf 4362477613) (lf 8265105202209998159902) (lf 4362477613) (lf 4362477613)) (node (lf 16107962577) (lf 138002668584968) (lf 16107962577) (lf 16107962577)) (node (lf 1080994218402152620) (lf 1108013059601661960) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 30238650343447) (lf 105558217089088) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 7896017206044386557996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 393243) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 8560262105793049591822) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478020865789331144716) (lf 10201137176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 1008901980485681198) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 138004279394352) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 114361557975096) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1098987168514752560) (lf 1105927)) (node (lf 26941055131685) (lf 1080956280149770270) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 117653516173384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 11140382728) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435940873) (lf 10940022812) (lf 9002983999846767853648) (lf 5435940873)) (node (lf 31339638464533) (lf 819750800967778350) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1130517865075179532) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974385) (lf 129751768203276) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 1335372) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719529) (lf 11543314476) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288981) (lf 16846258284) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 1153022669609173012) (lf 7852597305) (lf 7852597305))) (node (node (lf 105014031999119) (lf 711654507863588892) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 7896026217641687826484) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 140754334187576) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 127556637229126) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 1108016358136594480) (lf 13356032135)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 14362001484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 118753161773064) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 98967322124340) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1008906383364194358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 936833944174329870) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 8707836057283482812428) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759301653) (lf 6346382606463792283672) (lf 31337759301653) (lf 31337759301653)) (node (lf 516147) (lf 8855401020266358947884) (lf 516147) (lf 516147)) (node (lf 123159866671256) (lf 1130511269615927332) (lf 123159866671256) (lf 123159866671256)) (node (lf 17248813248) (lf 7305739397988488773654) (lf 17248813248) (lf 17248813248))) (node (node (lf 10773348927598900822020) (lf 7895981168451274506268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922748) (lf 963869282075787316) (lf 140750441922748) (lf 140750441922748)) (node (lf 1013431976714764496) (lf 1130522267014070342) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391803) (lf 135255500439656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 3020136461) (lf 3416479) (lf 7674737355146901635140) (lf 3020136461)) (node (lf 91276186993368266130636814) (lf 8265006123018195828766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465229) (lf 138001057775643) (lf 5436465229) (lf 5436465229)) (node (lf 15906726091) (lf 936857579513495560) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 95668450983982) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 1080987067146436704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 1130538756333289492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679221) (lf 7969741115451901263886) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007061) (lf 94568200896536) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056371) (lf 100067235512366) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 1130517866820010022) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 130853024677926) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912192639614982) (lf 7822239228152575868956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 963870381587415094) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130533263338471512) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 8707836070477622345764) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1138821) (lf 3457353) (lf 972868784883105830) (lf 1138821)) (node (lf 100616656707719) (lf 7896071240443822080028) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 123157516910646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 1130533264412213352) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 3383707) (lf 7969930296323065118788) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 10603790366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223439) (lf 1269768) (lf 6510223439) (lf 6510223439)) (node (lf 7315742797) (lf 140750776483848) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516339626117) (lf 819754099167117364) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 783720897994670124) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 137998776008726) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 1044913185855242254) (lf 7852433461) (lf 7852433461))) (node (node (lf 118759605084310) (lf 7084360455804573614104) (lf 118759605084310) (lf 118759605084310)) (node (lf 1548349) (lf 7896071250339426730030) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 13288128560) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1044942872669356080) (lf 2483134469)) (node (lf 1044936279962468516) (lf 8265096193911231774748) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852103) (lf 8265096213702441074752) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 140746883694600) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 92369916755996) (lf 9076734941847163109446) (lf 96217938911367)) (node (lf 1466419) (lf 810742502201393196) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 138004547862536) (lf 5839167571) (lf 5839167571)) (node (lf 62129856700463) (lf 7969633027961332547596) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832446984211) (lf 10939367496) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655861) (lf 8855256905078282829868) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 13154607172) (lf 1777753) (lf 1777753)) (node (lf 135805928128694) (lf 82473304375316) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 846763051944411276) (lf 7896161310237346398232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1080959575597367342) (lf 12684992669) (lf 12684992669)) (node (lf 123160135106716) (lf 138005219033136) (lf 123160135106716) (lf 123160135106716)) (node (lf 3359007) (lf 17181376568) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1071971067906097200) (lf 1543626759)) (node (lf 59926672416805) (lf 7084324430306089467934) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 14362001480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986798663) (lf 13959299080) (lf 7986798663) (lf 7986798663))) (node (node (lf 5436219401) (lf 89620801486878) (lf 1153052360450097232) (lf 5436219401)) (node (lf 93091568025198314593337364) (lf 1008901985317683246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1130538755796418572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 7969732107153134878732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118208171532423) (lf 1008922871206674499) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 1080958476085723180) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288921) (lf 16509747227) (lf 6510288921) (lf 6510288921)) (node (lf 1693417238545760312) (lf 91269531746326) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 8191210140077751713934) (lf 8264852999531353325596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568176) (lf 7822284277342989189172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 972885282054144068) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 127557308317776) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006739467) (lf 3408241) (lf 1153029269094957112) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 7896017198347805163550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806791) (lf 1008923970718318670) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282160193960349040712) (lf 135247849455624) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46731190542357) (lf 864785690951942188) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 11274911816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 1130485979774369812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 9529851918) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759285257) (lf 6346391613663047041048) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 7084360467899201519662) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778323) (lf 1130533259848810532) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 9002893895968383074326) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063557) (lf 783712101901647900) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 8265105214304626065460) (lf 614467) (lf 614467)) (node (lf 827459) (lf 1130537660177088582) (lf 827459) (lf 827459)) (node (lf 3408193) (lf 134156391448686) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 8781587019075087368230) (lf 1204359)) (node (lf 127005338427527) (lf 85767007830044) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 1008911876090298432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1130534364192292972) (lf 7852597349) (lf 7852597349))) (node (node (lf 94568470126730) (lf 92369916723224) (lf 9002947964452679057476) (lf 94568470126730)) (node (lf 8781505959233624260750) (lf 10603823134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 10402267144) (lf 5436448841) (lf 5436448841)) (node (lf 7315693645) (lf 1071971067906097160) (lf 7315693645) (lf 7315693645))) (node (node (lf 6641530511650192507012) (lf 12080144436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 7895990184446622285868) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1130531059885998102) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 8560117990604973473806) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 253979) (lf 7822239225953552613400) (lf 253979) (lf 253979)) (node (lf 532541) (lf 95662612480046) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 108862053597232) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 15838576688) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 1107993268392067120) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 123155772080156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 117660629778496) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 140747017928712) (lf 16443547845) (lf 16443547845))) (node (node (lf 95668115988618) (lf 85766739353628) (lf 9076770970644182138950) (lf 95668115988618)) (node (lf 16308936883) (lf 94569274900524) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 17181925384) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 9395634188) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 100615582834835) (lf 1335368) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953542169) (lf 8265006130714777223212) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 13959913552) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913385) (lf 114359142055956) (lf 7986913385) (lf 7986913385))) (node (node (lf 8117414155484147122316) (lf 117657945423896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 116559910174766) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 1130517868027969592) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 127556503011396) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 1044953867785797680) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 7895981169550786134046) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128656485138570) (lf 639052) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577798375) (lf 16509747208) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023082331226120) (lf 954849988058832926) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 103916265447589) (lf 864790095776448564) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 747682759824424974) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577312604388730732592) (lf 1044912086343614476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 1080958476085739564) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 2097403) (lf 123709622509721) (lf 123709622509721)) (node (lf 208914994790460) (lf 114359276273686) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 417827) (lf 92369446338588) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 98961147363380) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345490649) (lf 1130533261996294212) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178801) (lf 17181573200) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11476770955) (lf 3424633) (lf 9076689898154307928120) (lf 11476770955)) (node (lf 26941189349391) (lf 8264961087021922041886) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 117661971955796) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080992019110461608) (lf 891820483057057800) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 83418980840616371454885892) (lf 963864884029186092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772698647) (lf 131952670539854) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 85222083657748) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 118756785979406) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428896601853558792) (lf 864783497632940056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548443) (lf 8264952088618760306734) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1130538757407031332) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 129753378816036) (lf 3449251) (lf 3449251))) (node (node (lf 125906229436549) (lf 8855220867485170778140) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 864791189248278582) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1130531063778312272) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 17181868148) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 1044936275599491120) (lf 1335443)) (node (lf 8486322024707295297670) (lf 954848888547278876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117661100425350) (lf 963875879145537600) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315693637) (lf 1108019656671526939) (lf 7315693637) (lf 7315693637))) (node (node (lf 3154239495) (lf 819744752580083736) (lf 9002983993249698086980) (lf 3154239495)) (node (lf 4362477615) (lf 10603839518) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 138001863180296) (lf 6510223433) (lf 6510223433)) (node (lf 132507057873069) (lf 1044953867785797640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957683957892) (lf 12215148598) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 7084360466799689891884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 16845668388) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 8707800029585975410702) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 8265006119719660945432) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 11677532206) (lf 4094009373) (lf 4094009373)) (node (lf 761941) (lf 118757658394672) (lf 761941) (lf 761941)) (node (lf 3490073) (lf 2097200) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 1044943972181000240) (lf 13221666949)) (node (lf 11745452171) (lf 864783498035593246) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 116553870311496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 10066509832) (lf 1892455) (lf 1892455))) (node (node (lf 3288457229) (lf 963856087935901724) (lf 8560262142076933308496) (lf 3288457229)) (node (lf 8929043885775664726162) (lf 1008900885806055468) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 1130493675819008012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131957436268718) (lf 114358605185036) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 118208171548823) (lf 116559171977292) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719541) (lf 94563235069996) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 15570526312) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986815033) (lf 134150351650836) (lf 7986815033) (lf 7986815033))) (node (node (lf 10551960982613777399830) (lf 6346391615862070296604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 123156980039726) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1130534360702631992) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 17181474884) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 1108004263508508720) (lf 13355835527)) (node (lf 130303739125925) (lf 7084333437505344225310) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 14227767372) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 107756703318024) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 12080971828) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 1130504671069667342) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363561) (lf 8707754992490189996044) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551422750854) (lf 16107044931) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 8855392013067104190508) (lf 516157) (lf 516157)) (node (lf 1008925627905638552) (lf 828752501791981604) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141303419248833) (lf 17181098006) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1466531) (lf 11275567132) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 954862082686812212) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474257) (lf 140754334285892) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359031) (lf 135254426697816) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7453250302387237781643) (lf 3219847) (lf 9076770962947600744504) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 864777994974527518) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523156041) (lf 123159664394326) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976939) (lf 1098986069003108360) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 11543273516) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 14228455508) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 1130522263658627092) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 135249460641806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462613) (lf 7822194189957278826520) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 7822239238048180518958) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 3383707) (lf 11140464678) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 12214403126) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 1130538760359821392) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 891802890870849572) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 140749836845104) (lf 1409359877)) (node (lf 128105521160357) (lf 954848888547295260) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453701) (lf 963875879145553984) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 9395339272) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863536651) (lf 954846689523949592) (lf 7969930297422576746566) (lf 43433863536651)) (node (lf 62126769446957) (lf 117658348077086) (lf 62126769446957) (lf 62126769446957)) (node (lf 1835217) (lf 118757658394632) (lf 1835217) (lf 1835217)) (node (lf 131957302050988) (lf 140753058463752) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 47830836387863) (lf 105558351282211) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1269808) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 8781623034677966864398) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164980977407000588) (lf 1008889885857775640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 11677564974) (lf 12953559213) (lf 12953559213)) (node (lf 761885) (lf 138004547862576) (lf 761885) (lf 761885)) (node (lf 3440925) (lf 118759604551736) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1107994367903711280) (lf 1006706695)) (node (lf 59926672416811) (lf 11275583518) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333810761) (lf 639048) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 393224) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219407) (lf 10469531676) (lf 9076770976141740277840) (lf 5436219407)) (node (lf 64325255864357) (lf 864786797241565230) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946225) (lf 134149814779916) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488019) (lf 622659) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719513) (lf 94563235102764) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385289) (lf 15973179502) (lf 5973385289) (lf 5973385289)) (node (lf 7852466233) (lf 7674728321559367811092) (lf 7852466233) (lf 7852466233))) (node (node (lf 855771350710796430) (lf 711654508132024348) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 8264961099116549947444) (lf 12819292319) (lf 12819292319)) (node (lf 53332555800657) (lf 891820488761327684) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309863) (lf 134153707094086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852209159) (lf 3211631) (lf 140753461166128) (lf 40133852209159)) (node (lf 846771849111306380) (lf 95668115193886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827885064449117683724) (lf 1080987063388209228) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 127550328537096) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 131952670957680) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 12215189558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1130517865209397262) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 1153049057351761932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48929945346069) (lf 6715317487938654404632) (lf 48929945346069) (lf 48929945346069)) (node (lf 516139) (lf 117659287601196) (lf 516139) (lf 516139)) (node (lf 778333) (lf 891802896575283236) (lf 778333) (lf 778333)) (node (lf 141303352131776) (lf 7969822184643240591382) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88255274414894044026257412) (lf 8855211860285916020764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 1008905279020580916) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 1130531063107223622) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473723) (lf 17181769832) (lf 3473723) (lf 3473723)))) (node (node (node (lf 5167620109) (lf 3441021) (lf 7969885260326791331908) (lf 5167620109)) (node (lf 91277957943850287122169870) (lf 8855301933377975222302) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412361) (lf 137998104625160) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 972886377069330440) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 1080959579020197934) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 15033761888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 10403102742) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 958549) (lf 882783596853985294) (lf 958549) (lf 958549))) (node (node (lf 101165338640532) (lf 7895990173451506008088) (lf 101165338640532) (lf 101165338640532)) (node (lf 1400987) (lf 864786790799114286) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130522264866586662) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 134151559610406) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 12214452278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1130534362850115672) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 1153055656032239652) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1204357) (lf 3539273) (lf 7674728331454972461094) (lf 1204357)) (node (lf 127004935774343) (lf 8265006121918684200988) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130534363923857512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774704907278172292) (lf 734172511369134104) (lf 8560226106682844512324) (lf 774704907278172292)) (node (lf 1071952929991475342) (lf 86866653708318) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583965263) (lf 2056200) (lf 7583965263) (lf 7583965263)) (node (lf 7584194637) (lf 972891874627551240) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108525670533) (lf 954862087988478004) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 783720898263105580) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 1130504671606538262) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706483601589) (lf 1071934784022118414) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118759605084308) (lf 7896017195049270280216) (lf 118759605084308) (lf 118759605084308)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 138001057775664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522835) (lf 13959299120) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 1062957271447273520) (lf 2483200005)) (node (lf 127555698237606) (lf 8265105201110486532124) (lf 127555698237606) (lf 127555698237606)) (node (lf 57729796874311) (lf 8855392024062220468288) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9529573384) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 774708756574732316) (lf 1153035867104346182) (lf 783713206178758790)) (node (lf 3691421747) (lf 819749701456150572) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 138004682096648) (lf 5704933395) (lf 5704933395)) (node (lf 13503521126143666995246) (lf 81373255860236) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447049751) (lf 5100863555) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 100067101294636) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 16845930564) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1153003977911222292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990878240020267148) (lf 8265096191712208519192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 11677581358) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 17181925424) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 108864805060676) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 1098992666072973360) (lf 2617368583)) (node (lf 59926672416781) (lf 774706002426953758) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135164195684672269221896) (lf 15033172040) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 14496235528) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225005487863463944) (lf 86866519416862) (lf 1153055658985029712) (lf 1225005487863463944)) (node (lf 101716973740197) (lf 1080959579355742254) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 698139315632504846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 891789696731316236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118209782210711) (lf 14228414548) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288604825) (lf 11543347244) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 16510050422) (lf 5973286937) (lf 5973286937)) (node (lf 2056435) (lf 10066722838) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 86871887822876) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 7896071253637961613364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457315920) (lf 1130522266879852612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506477) (lf 129756331606096) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 7674737348549831868472) (lf 2885787659)) (node (lf 1062952877763625100) (lf 8264952079822667284510) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806735) (lf 14362001486) (lf 61028331806735) (lf 61028331806735)) (node (lf 132506789404841) (lf 17180262408) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801155093) (lf 94568939323436) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1376328) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 9932333076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 101164599672846) (lf 1990771) (lf 1990771))) (node (node (lf 48929945329673) (lf 86871619387416) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 810743595270570030) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1071946881670430756) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 8560181045397803286550) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 783712102304301084) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 843843) (lf 1130538759688732742) (lf 843843) (lf 843843)) (node (lf 3440961) (lf 135255903092846) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1153035864956862502) (lf 1335431)) (node (lf 8486322024707362447522) (lf 85767142047772) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 12885491776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 1130537662727225452) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907278172292) (lf 774708756306296856) (lf 9076734940747651481668) (lf 774704907278172292)) (node (lf 35737416622125) (lf 954849988058923038) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 16844718088) (lf 62128917192781) (lf 62128917192781)) (node (lf 59930162339885) (lf 1098992666072973320) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7822122132367603810436) (lf 107214598111286) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 8264925065921484406828) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 1130534358420930582) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416484532) (lf 9076626824669780443150) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 221203) (lf 8264961083723387158552) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 95662746697774) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 138001997414448) (lf 794717) (lf 794717)) (node (lf 3375385) (lf 15972810800) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 140750642249776) (lf 11074117765)) (node (lf 11745468587) (lf 774711505488019486) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 9932275720) (lf 16443547813) (lf 16443547813))) (node (node (lf 95668115988614) (lf 85767007789084) (lf 1153040265150922822) (lf 95668115988614)) (node (lf 12282388627) (lf 94569274916908) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 698136016963354636) (lf 16309215443) (lf 16309215443)) (node (lf 131957436268774) (lf 101164465455116) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 118207768879251) (lf 589891) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 8855301941074556616748) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 16846028880) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 118757188632596) (lf 7986913369) (lf 7986913369))) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 8265105211006091182126) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 1130522266074546232) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 129755526299716) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 1062968266563715120) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 8264916051025648255006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710789) (lf 963886874261880908) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 2097160) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023082331209736) (lf 1008893184392585246) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 103916265447573) (lf 98967321378868) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 85221681004558) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 1062926485121531916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551489900690) (lf 15033720928) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 833265998702641304) (lf 11543363628) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622493337) (lf 1130494776941264932) (lf 123709622493337) (lf 123709622493337)) (node (lf 208914994659388) (lf 118757322850326) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1351843) (lf 954855490448949276) (lf 1351843) (lf 1351843)) (node (lf 1441187618913452080) (lf 954862082686779444) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345490641) (lf 1130534361507938372) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211569) (lf 127557845188696) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13624254603) (lf 3449251) (lf 1153030368606601272) (lf 13624254603)) (node (lf 61026184060971) (lf 8855256897381701435422) (lf 61026184060971) (lf 61026184060971)) (node (lf 100948774286038799349235726) (lf 123159530176596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 128108541542568) (lf 936856480001851400) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 86321931657363) (lf 1008900880973979692) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 1376334) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1130504671472320532) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 127552879132686) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560988180) (lf 1008898685709058072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056381) (lf 98967723868206) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 91269867372582) (lf 1810643) (lf 1810643)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 95667980976156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 7822284278442500816950) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130533262801600592) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 17181884534) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 1071957873766367280) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 963856087936237596) (lf 101716168335525) (lf 101716168335525)) (node (lf 126457193447558) (lf 1008911876090331200) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693605) (lf 1130538762775740532) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154370575) (lf 83567716098072) (lf 1153040265016705092) (lf 3154370575)) (node (lf 62126769446959) (lf 7896161313535881281566) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965257) (lf 108862053597192) (lf 7583965257) (lf 7583965257)) (node (lf 132507057823917) (lf 1108004263508508680) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957885309060) (lf 12214362166) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 810742496027377708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 11141341222) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 8781587005880947834894) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269899) (lf 105563317338136) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 954858784151928878) (lf 499757) (lf 499757)) (node (lf 6241820701) (lf 138003205521456) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 107764488110136) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 1062958370958917680) (lf 13221798021)) (node (lf 15772016811) (lf 92369580523550) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 131948912148552) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 140747554865160) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940877) (lf 963856087936163868) (lf 8707836094666878156880) (lf 5435940877)) (node (lf 1482805) (lf 1080958479844114476) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1130504670935449612) (lf 1744981) (lf 1744981)) (node (lf 131957436235950) (lf 118756651761676) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615582834823) (lf 116553870311491) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974313) (lf 963864884029227052) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401625) (lf 16846225512) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 135249863294996) (lf 7986683961) (lf 7986683961))) (node (node (lf 10551960982613777399822) (lf 6641539521041959993372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 131953073193006) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 1130537659237564472) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 114362497499206) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 1099005860212703280) (lf 11208417415)) (node (lf 103915460010125) (lf 7822203200455068467230) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1008923970718318668) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 108856349163528) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 94569275613228) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 864791195288076342) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 882790748645785614) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 1153030365653811212) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 5829873772398985314328) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 116559775957036) (lf 499755) (lf 499755)) (node (lf 119311374647448) (lf 1130504672546062372) (lf 119311374647448) (lf 119311374647448)) (node (lf 17248944352) (lf 828744798566744086) (lf 17248944352) (lf 17248944352))) (node (node (lf 1351717) (lf 6420241642551826022428) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 963869282075770932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 936857584546742342) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 17181638744) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155085) (lf 3375485) (lf 1153040264211398712) (lf 1155085)) (node (lf 61026049810447) (lf 864777995108745246) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412365) (lf 131955757547606) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742763) (lf 1107993268392067080) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108525670547) (lf 864786790262095907) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 1008923975550238806) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1130531059751780372) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507029) (lf 7895981166252251250712) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 7896026214343152943150) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 891803996086911014) (lf 1827019) (lf 1827019)) (node (lf 3178761) (lf 114360350015526) (lf 3178761) (lf 3178761))) (node (node (lf 10846928735012479320070) (lf 98966515908636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943860034904130) (lf 1008906378532192310) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 1044953871208480856) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 972867685371478052) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 891820483057057840) (lf 2483101701)) (node (lf 101166412513444) (lf 963856087936253980) (lf 101166412513444) (lf 101166412513444)) (node (lf 48933166964805) (lf 1008911876090347584) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 76969035268104) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750407) (lf 10939990040) (lf 8707800060372300988486) (lf 25840603750407)) (node (lf 7583703085) (lf 123155906297886) (lf 7583703085) (lf 7583703085)) (node (lf 1966289) (lf 138003205521416) (lf 1966289) (lf 1966289)) (node (lf 130307833233580) (lf 78074720927756) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47832447000599) (lf 1008911876090257472) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 2056240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805189939383) (lf 9076770939857856561166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 10201169944) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 954858784151945262) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 130852286480432) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 127555697705016) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 140750776483888) (lf 1543577607)) (node (lf 59926403964965) (lf 6420241643651337650206) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 1008922871206674504) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 12348489736) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288440841) (lf 810737553727979550) (lf 9076843033735778336848) (lf 3288440841)) (node (lf 64325255864341) (lf 95668786495534) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1130522263121756172) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 135249326424076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 117653516173379) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107875993) (lf 954857684640301100) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385241) (lf 16846274670) (lf 5973385241) (lf 5973385241)) (node (lf 7047159865) (lf 7674737328758622568468) (lf 7047159865) (lf 7047159865))) (node (node (lf 999886538786652302) (lf 711654508266242076) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 100067638165556) (lf 12819226783) (lf 12819226783)) (node (lf 12986944728738600517712) (lf 1130512371275055172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 135253218738246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899151881) (lf 3285391) (lf 140753863868464) (lf 4899151881)) (node (lf 1062952877763674276) (lf 810734799445983262) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 15033172044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 129749620228104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 1376419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 105564391145536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 972862741193359374) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347153) (lf 82472901722126) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 31337759301641) (lf 7895909108658213191704) (lf 31337759301641) (lf 31337759301641)) (node (lf 516123) (lf 8855446056262632734764) (lf 516123) (lf 516123)) (node (lf 761939) (lf 1130512369127571492) (lf 761939) (lf 761939)) (node (lf 141303352131776) (lf 9076626829067826954262) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99517413531813) (lf 94568469331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441906360) (lf 12080234548) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942032) (lf 1130533262130511942) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 134156257230956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5167751181) (lf 3473789) (lf 8560181070686570725444) (lf 5167751181)) (node (lf 105015105872015) (lf 105563719991326) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 137998238859272) (lf 62127843434569) (lf 62127843434569)) (node (lf 15772246187) (lf 1044943972181000200) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190661) (lf 11678277678) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 16107503728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 16845553686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958517) (lf 891790796242944014) (lf 958517) (lf 958517))) (node (node (lf 118757524684948) (lf 8264925054926368129048) (lf 118757524684948) (lf 118757524684948)) (node (lf 2056363) (lf 864786791067549742) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130533259983028262) (lf 2056403) (lf 2056403)) (node (lf 3457291) (lf 135251071254566) (lf 3457291) (lf 3457291))) (node (node (lf 100617059377319) (lf 100066027552796) (lf 100617059377319) (lf 100617059377319)) (node (lf 125358554259650) (lf 116560447045686) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990891) (lf 1130537661385048152) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 882796790993518630) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p28928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a40ae8f488e1f035408646a18e2617c4387469d8d4217bc34e52278b3201fc8de8691049e21fc3e2c8690f8948963ac85e08f931fbc3e452238c6207ca3bac4d10b0d121e243829f0ee948860358086a43f1bac38643078dd618b43864303860e0c0c1c1521d87760c4a90dc0d5029948662f685ef0d61485e405887b102d07660e380250492076290ac10905bd484e03580a68e5301ac04547258e4a17e4394520f81ee483a8bac1d1042b196c10a45e3876e45d22f0c5e30ada17823ebc86f0fad484638c8990a41f168c1e7520d8bda1ac2905c25f04ce08c404452098e461c84188851aa40f0c3428d41ab832206aa902c5b70bb5480e0358088a403065c0c88088a3ff12ac37a501580d602a2809d013202947f60e98231002d47ee86e8347021947e632586aea3ef0edc1ea51f58c92102e1f1840aa3e7195435751f187c6013c20651ef85520e0a8f6c1d10cae181a8f5c6b50eed47a606e85050969474e32b91d2a3cf21d43bc51e58cca07e48f1c6b510a51f3643987cca3c3003400880a8a3bf1cb46d251dd8882109c64c51db845e0a0a67ccdb7057633e2568c6ff0dfa2b428ecc4c123af21f440fc86f103d47563968fc8a3a71b4435748798c0e1bbe3a386ef0b0d07760e3915b03b91dae43c876b107e170a8e8c38b079121b643e87410edb1db443651cf8b1e1d2a1fcc3e107f1473643987f895b30bbc56c51cb838e07628e4c2830d65471e325866aa38b1d1c3768586a387470c06180b51dd5470e74f80bd1d690246224858d08b502360468005012143d61de90f4a36f46dc2e151c1831a0ec408d81b4a37f06341d980a1036d3c361d58f0ca37b0e5c3488750a3770e342c785a9237317148dbc3cb08c7211442387ea8383064c0e0445d88ba158423145398b1614e42df50eb8b321a1c87543df89fe045e8af87a882230444003811687bb0f7c1b383dc8ecf00d4200476580021d9c3b250598cfa113282ac06f0115106e02c841a8f2721bc3c9441b87d6145c32c841aa02b413480a873720b1404e8db90130e6a41528dbc73f0e66406a8dac62307fd46ce0e883090436084a790c043017e3c847c251a98c220762790c0bf008200ec79051a387d6468a790d1891ee93c7e18891a89e370ac41c1441987d6193c20c4f0f85520c52786c38d07953c2e7858f211e3e1cfc7874f0b9e1a3c6c39a8f0a9e1b1cdc3998f0c882b0fac20a51b18c520ffa8d7c22f04b91e2643a878899c7338c6708586a35b1ec442a51ab8c6200dc20147f590761fd23d8c8750f6146a63758726a34f0c844b444158a1a10528d2c64f232d468e2868418a343035c1c1519f81aa467601982d90225466e285872680eb065c03a516180e602a23d2d1610f4946661f58414a32f0fac20b51958caa464e32e8284a3130fac8c45191a2a2333a8c7c1e1002d1dce3d685c50ee621228bed17d0f494636237876f0f55462e33c86aea313197420b51878cb6084a8c2c1d10429460e06d814aa30303540a550d78b42435a8bfc3a5035145f6442883ca2f7041c07b8016a2f303cc0808016a2ef17fc3865175845e0a220d4c5a3035145ce1f5841aa2e3458c2e2516f87d6197420d516d83a2197410a516b873e0f6a8aec19122b9205644288148f17217c3c551698dd61c2a8b3c8750fe5459632e8212904b221441248198f3620fa3b7c76f10311f0e43d87c2a2c743a441f5161910a21da416c8471059457e3b68828a2bb0e7c0d5515b8fea20ec3da5159873a44aa8abc7d310de1e728aac1350309454e3f9887510a945460c981970151453e37f83930e9d453633c869aa29708bc14251498c9a19aa8a3c6210e1a17e433551458bda1c8a339c6730e721cec7ce46739f3e1cf47e746718ce217b433951439f423f4c39f8fd8a28317e42ff86aea27f17b42f786aea27b0a94161513b8ee2220289cc0770d0644aa89bc6530e45219e3b78866a21b0e548865135a1d24482899c39d07a944861c89120a2630d1c1ea512f8686436a896c1d303aa0e0a895c22f04c544a6398872f1f39449e1b58284a24b1cbc3968fcea247014405451218b3a1bfc3a7511f90c60f2288ec76f0f0a032a88dc7e50f3721ec3cd511990c60f1a88bc1df074209720e1c0a5038544563f287d190f61f42889c3ed07de161a888c2a70589443e25284fea21b16743448750a2170aa4884c22f07420e0a883c18b0b3a067a86fc32f0dfe0f1c3a68863a1d21f923bac3970d121b2c43188650eea1dac40a88790ea2157486f51058746440e07d83cea2031dd441284fea1ff06ac0d383a3022543f615382faa1f70cfc0c250f98b3a1d3a87bc103030d43d60c98133038143ce310866a909718b420246b78f5e1ad643987b6815f1ad42fb86b6815b02b400580ae8fdb1dcc3f647638ec6212c2f5427d84fa218c3e5c8850f9543c606a8016a1df064c0e150ed8952139a875c6cb0ea22194874c87b10f1439e3f190e5910a1e92871c07704c543861b48314a1bf158423850dd8682436e1cd83d4a1b30e8412f50d7874a06aa3d0c3ab0716062c14783cb00f61fac0d087718ee21e8286ac18b00f60684869c0cb0f3621ec3c14483890643462d585c48353064407e81a8879f06440d443cd879e0d541e650cf831616441c5819e8b9306342d683ad0369171e2e4855d0b8d433619383a90799) (ReplayFast.packedGroup 6 0x12f41fd52518c964942969c6510c4a084c10881f1221607ba968c63103e14b3e1ce83d506e6098a966c63103dd4ae63d881da8f671e2c3d9528b80824a2a935c6b524d647fc00892b890df1924027827308ca21ba935c649009e1ad493581f8a30b0a0432b918490d70a0443544cd89aa133278fc65b1e3d4b2e19e83d4a5930ed41eb52c78b864b163c3883ea5870aa416d52c1846e181a95fc64b0c3e1b3c33652bd8f36433a934c04b24d14aee2cf84e4a5730b9c0a852b78c320fea95ac1fb248e1032959c11f08194ac61b3831ca55f193433752ad8c9619ba955c39f079d4aa61dc81bca54f01bc04452718c9a49c2952d24908194a8e2db81be9097138442552a18c46100a943c379063949de03783eca4eb48c4307802910aa459c1fd49998a5e15144cc52678c76102a927c047250d48e631e81f8a463183c3325227a48e47fa904c7b703ed21be4379058a3cb18a420151a9a22619c28a1d13f238d444e3aa83dca1ff16dc87750d5a27e19aa442c64b231521ee2d081a690df1ffc3df81f890d7195c10848698f16000242fc6750d51037688980dc90a3196c904484f832243fa423c39521a9211631e91e49077182c9334129809e04a241cc397244d19ce3399142906f0104925483587c648e2419c04f24ed1fbe0e391a8812311dc048419f8316067a0d8c18d036106de0c681b683b7071c0ed41a1831606820cdc18b033506760c5819c87ef0f841fb43fd87c20ff20dcc18d037106d60c681b4836706340d941fd839207f20fbc1c903ed10361f1840c83f307240fc41c3877e070a207c3e3081d034e3f780d28f5b1fbc3d647a38fde1e8a3cbc7ef0f2d1f0642387c09023211c42247e1908e20423cac8470f2908b63f0822c8efb1f843be47fd90761ff2034c86900d1203e434880e900b21a4402478590d21e123e9c86f0fa51e1e43d87868ed321ec3b4480b90f6202a3edc8850fb51f5644287d49063217c43545eb90a217aa417c84f0bd515ae41c856a8fbf20cc2b547dd906a15aa3edc82f0ad51f0641b856a8f0f20c42b543658fbe0d923bfc7dd06c91da63ed8364845b1f0411640d38f0e034a034c77f00d100063b4800088db064493a4049809211b2902c5a12409488e2a49230a3ff013c92742e587d60b928fac1cf244547a63a391fe83b3185c0ec43ef87de47a282cc04f23e90fb61f69058a37f16cc8df476787d21d9a899c3b72265105602c8414a3630fa48d851b587d246d28d1c0592345435e0c890d681bf065406f46f58e8e1bd2108c1d10421083e0e8820e889b0fb422641a5832206920d3c191034d06b60c881ac83e7073c0f941f1839e07c20f7c1cf03dd10061f484008d031d2434042b583aa0ad225ac3ef096906fe0c981be838b064c0e241bd832606f287cc39921f1100e1f4840287ff0fa41ff518780ae461a8d9c057236545b602d916ca3570fa48d5529f86f20dcc18a529d89521462133c12b002d0986130836b04cd4a6e32c9196a53319548cb52978c520b3a885c3bb22151efe3f087bea52b15bc28c529386020e0a948c6530e4147960e482730d8247928f1d1e30cc9461e0e88311230d48b69218664a38b1964916481d90f6207206ed1c50b0e037425a528f80b645ba3bac0d90b0d137e26f8774a51b072413c81f887f70f841fd41fb839207ea934c1c90c7a49a210ac05703a20c4410a528b803a059c030524183924902944d189063120a62b5882910de20ca943c63d24954a1602a9172a507183c31b86c10cc94a0632d8720a4ff19ec2c3526d8cf21a62933c6c50cc91fce3f980608a2b1454933486180b249b2266c4cd0b0d105e1f5805b082d04a617b84f90252493a354c6a90f7e1f8443052538c46136492947d9910a1f641b2527d8c9e48aa93dc64d0cde17c4391527987420b8a925c1c9249511b6320846d081549de176924ea2cb1bac39144ed83a24592274c4e90ade13b2202c3e9080949d62d181a68f9b0de414147b78f9a1eda939c36b050549c633785f10e4149be1da831306d20f52934c2ed03f50b3e1f4926885930b3c1648382a4db193c8d1526b84d202aa923d2470ff949a60188402a4cf14442c3487582760612426c875109a17aa109c1d10425499632792638c4619ba930c3e100420fea92fc6cf0c961aca92ec6cf2315494e1f49252a47f48fc34c525b8ca219aa92cc79b0f4d479e11b83828fe7479c3f952578042148292ac6eb0e41494e01a8404a4a31b54335524f839219240fd51b38ca246ca926c3e90c461012925c27103f121ce1f1864509e210323fcc7f902be21cc3bb8060a493459c3fd524790761ef2922c653226e17fc35845098a1214142c35243a39a214a920c27303f148fe2ff870a8a430f8430c84bb07f5147e28f85750a41462602d9188a47b152c91dc4a90a39212e1f4884aa473191427c840ca46f21643bdc061063720ec3bd431986320dc418d52358c4219ba3c6c1c90f1948ce003800302951eee001814c8f1b18f402581fa88270fac209412982521eec42f878c85cb015420b42e185ca0da417052318b3e16d42ed516580b64592917c1350b721472273c0fd0b46139a916c50b082548ae311866a82a7054c79481671f39054e0b2816b1e5d053e0a9800d029d48a61d685ad236d1c4e3898f2f1f3a056c7a747138e263ca40b18f248e27)) (q (ReplayFast.packedGroup 6 0x366421d8d88999f09e466746b38cf2195436986b28f6700bc3d9542b8c3e50aa3d9c62b04b607ba30dc61b05821eca976c21d25d950963169424a88f1adc8e5544580624802a21c37d06da06440cb8089011a5106017825ea87f06540cb81d100b6005aa1ec191011950ee2a68412a873182c33254378b3a0e643a85435a1ce0f22a19c59d0ea150c61388aa2a85f115c583486990d203aaa16c6d7015d50ae36d866c9a2f345c1398d3ca4bf19e492f51a386fa0dd48d15429857a2a92a13c345043d471e30f91c6a813194433651c78d9e471a94cc13b0305468e1429408a2ef45dc34d51938dba1a7264bd299192e10ec2179426992f325c2108c9281630df41ba8197032602c48c982e499bf00f401f8cdf23463322a13d2991b794536314914c995f32bc642542589ae0ffa657d1511a3a02e405f8caea847013c422518b8caa462aa10c0430819507e1858722a83b06540c9850d0299506e30786111b1200dc6a8541982d60182a0bc61f0dba19aaa0ac2ef159532c668e8c85017e32c2a09c5d709354c463259310a8230a0405847cf8f621f3aa07c3092465355632e82e49a0306540c9815702ca05646aa8d010612052aa06c5ad27c1502e0209240a813065c0c980b0a80f0eb41e452dba5b61fbaa02c11d0365500e04081a0a80307fc19f8226a7ff18a431384e2a7fb163c88f8750a7f7080c32f53f983a6074414153f78b224d220a2c13f028a005a9fac58d273d4fce1de85b9028e0702388c5f90bda1c429f8c59127bd4fbe1de8133037906fe2dc8135037d4fb6237876f10554fae2dc813503814fa62c893df1032170a9f3c4850b564f962c893df103217129f1c099090a06dc8be85c6a7c306dc128d17d0b850936128835704994f3e2a593cea7bf0e5403d81a0a7bb16b453f514d8da645329edc1ff050d19ee33d844ca7b347ac0fd53d781f60b829eac201043d0a2e19f8205043d0a1e1458373050d4f4e07e846ca76f0e8c9db51bd8b1a4d548de53d183fe0c629e7c0fd09c94a7e0ff929f05094f3631281f2a797168488253c98eb217729d0c5b50a9a176a11dc6ff0d224e8486f887710fa1f643e9823aa78f1f2c13d420f8cb6083a9e2c07703494f0e2c7914ea78308ac1488838a77f12c406f53bd876e44c28b7c41b22de0c529cdd39b10f94eee2d98c3ca7731d5c1ee53b781f606929b1c0e126c54ed61db912ea76716643a853b18612015c8c053af8de2035a9d6c86d21f14ea603b93a8a65b167c99653ab88be159c2df53a981c206929d3c1ff05094e962c5853b0b7d4e8e29d84c4852708ac149824ea7431a442cc875286c316648de423b86c208ec161539f8892117a9cec5b50bbd4e6e40f84c4a733082490e53978d2e1a5430352cb876a4b2a9cac88326794dfe37f937ea7270cec1ea539183be0b6a9c7c1df043d4e3615482dea717218c3a75389a2321d3a9c3c2a70e0a4dca9c2c8630ea14e0e9948458a703168486b83cf005a020c0778016a6ff0a9c9b9c39326e54df63eb87a8a6f715342f053798c5a100a9bbc5a1079d208e3d18822a6eb097431581f0a6e70b143e9887d0e9d4dc61a38184a6df0e642ce936d8d061d429b5c0fb05bd4da60ef82dca6cf0e7499b53658952146a9b1c6f705bd4d862da854d0bb94d7e2248470a6bb040c16f535b80a6005a9acc49321d54d5e37e86ff179d4d5644088110b7d4d4e2ca914ea6a316dc87a534f8a5e171a9a6c65908254d2e03b868304c54d26071819ea68f187c34c85f70cd54d16874914ea6870de412f53418b2a1bf43a7533f8ace117a99ec6fd21f14cee08483cea673207c2605337876e0f6a99ac53321594cce2d092aaa65b16d4996532ba656116a998c59f0bb94cbe1a383dca65b15242ee532b901e1e7a994c7e111014c9e1c9914f01c622043b8819ea64b11342c3532390fe203c22f53218c4e1c342ff8698a63f1e8c4419120a1b70ed419a90daa2b7136c350477f83fe0a0a290c5a122b9112e2d081aa87b301648cc42f5876a0cf41ec424187764a4c146412580564bcc8ad852080d3071c1f187790eee1ec435a91cd239647fc205840d048208ec17a82f3024a1dfc3b2844b00d143c602890f0903719240fc44c78fb6206c26340d781ae0ad28c2c0532309467626d919c9e433c84030531d8c7a18443648664a637015494c5319804205ac3f98520a56f12fc95b52b589de0b9c95a486b80a621aa98bc39f07a94c5601781eea627492482c53118dae48aa97dc03325f54c3e2dc90eea61b08448858212a617209c27d530980621002012c61100494c0e3189302882f195c20b5307876a44ba982c02100c14c0e01b84048a0f141c28085868f671ecc0ed52fd8c1e4bf2980c4d90ecd1afe31882ce8a1318dc35f84650a114bfe31182ce909700d442552fd87f60fe42c984a50fbb117c40787dca5a7086496952418c86490297dc21d0c4a4be616881f0a5e70af497952f780b2469297ac61d07f14bce30d81daa5e30aa418b52ef8c9e0b923d9c7b301d54bb6327866ea45b1b2421386648a1348b420544d389a614228a9c3f922a61992012c0250486472a975c0290576076a974c4c5103e1f7a973c62f03e14b9615483bb062d4b8e2b6851ca5c317b48cb52df874244aa96ec12f01bd4b6e3d888550cc94b662ba85daa5af013c3249240a5ab) (ReplayFast.packedGroup 6 0x51c63f2946fa1d23322a36c053042551ae016808aa8d306ac1e7802d0e51519e88d83cca3870a6c41c40b7a3863ab47c380b71dc951961d48b78a8c703047565461855a0e0aa2fc5f10bda1c9a9c0d38105c52e8e7728a9395262e8c04c8a5a9527025c04d8a92a8bb50d48e0545b838243bc02880aaa8b300c4202545780220542a2ac2951589514e04c85b3036d0b1e1638382a8a30e8414a82a115f62ecc0ef9342a89f04240d64afb85422beaa26c2951e1935762d18d5ca89701fca24c47b273d4da63489368a88b01fc065543f8752447aa1cc7ed079150762d881b6a837046c0d84839871a0d8441c888306ba1fb41e55419877a0e0aa08c1df19a60b6aa02c1190301500e1d583a9176a442c6025191874646429fec1270b6206d29fac3a103be334c17153b38d0e4eca9f6c1e704514f8e2ce93dea79f0a5414d8afd176a2d840ef93b1845e4362886d10d0b3a44ec9ef53a383ce181a9c0c37904c94dae6ac8a2ca6d301fc12747c78fc21f1a9b1d33b0dc54d6e1d183cea6930e840f59343845e097a99dc6ab0d5a181a17fc42105fd4bf631e9438a5eb0e349fe52eb8b564f8a96ac04128314b362c593a28a13109c284522d8c7648b295bc62d07fd4a963119250a51712a49e7525d88ee4fd292bc5b12809492e1d1936a9e430e449a4401b80363c8291fc3a126d148e6221928aa40300a496a49998a8226620c7c0472495034e0c780d2845b072c1164d89872a3622663c399198d47d601592f48d63194c358481b809e206a8f1c0592839471e21c9256a38b00a495b51a382ea4ec28c8c5a326753c7e2878f1e906b0fac8e2404d809a20d286fc3b921fd375e1c690de8387064c0e14dc1873e06a21adc62b06b536f601b92cc9b3f00dc8fa4d9187724faa6c6c58d091e17126c4c59b280535de2db854f0bb935be2cd83c92236500a6b3d1ab252e09726aec3cf035601ac8bd4d59873216743cd90e9033e4d8c87c4d518b2a03941cc819e9a7307fc90e4d2987120a6c1e247778b361dda288c6590a2245ca680c3a5270133c667686070e8e0ab48844ced84061ab48a54ce38b5216442e14cbf86660f3265eccbf197a161a1efc3df036933861b3825e90d30e8c0d4406580ca008c4344cdf8b6204740da4cdb8b6e1d542ef477f87761dfa66cc4490b2615aa66bc133077a0c4a669c37906d2077c12f4ccf850a0a24035935a999b0e849a182dc99930e349a04cc78b3a06823bbc07d03410d6e017825b03e50bfe010860f0c760bfc03087790eee459c8e683fb0a56508217fc63b0042183c29f8537254a0fea17ec2ff06b60bf2353c6750d4d325e2d784a527da13f2437c04124711ece015861d07f506260ca819703111dee28587248c6f189c91f4585856e1a8225ed1e303f111ae27c8c0288d3183c21b88448033006464240b1868e087a047c02b0c3a472a00cc01908d101260299014803334740018cb1005e00c400c808f1a720df41ba80b108d6194431b85851ace0a24108821b0f66010c4378c9702ca12f4030877b0eee47340244c97996200b4671486f8172334a3bdc41702ca1dec3da47b3817233622c2c651196200c4a0b85848c6f023c235865124ba34e2235c46b1a72023c8e38003234602e4666446b816234e4047863708d6471c0fa8003234602e466c8cdb10de338231bccb1006211ac2c2c585084610d46eb45859b7a10a46e0446b8dba127a20bc61d25d502c600191a5011f34e4658808f252e512469a842f087636f49008003192e02c425e4189839e00bc00b408f9a6a32c469c808f07d60624658841708d634e494b91511b1212f605c8cd6882f32c420b846b8006480220bc41708d6023c25e86370b0a454467645859a720df41ba85848c6f34e41be83751b2216163599151050512f620b860f011e32c41be8375050a12f46b78d9f240200bc11180b1199e2afa25ed151017233342c280411089105e04783eb1962016ca1f802d1a3a02e420b9151198d105e20b83eb287e00bc32e805b0c1e02e42c28cc90c6e1b0442a885924ea1ec418d84bd0f6601848a88cde99db02e466d4ce399da02e46634cc98b0a4a0c68e45858b0a15ec2b9858122a2338a3d9cd0101ce076a235c4690006031405d919088d3480465841898032008400f801d287e4a5c6ac8cf10c561ecc12d81f305a2089a047ccb11a7211a40c4846b0032008400f8191032e023c12d92971ab111ae0c88197011250f4017802d000608e423587b10fde344a235c46b032a064c3bc87fb00c202e40ab8d290c7610342779151029a331c0ac8cc888d7065c0c98043008200f46bb941119b106266c680430322065c0c48019011106260c88197011218ec03b8189032200c4017941b1b12354404682390fde1ebc3da91cd0fea102c20683f9089216bc23d92fc88d332c42358d8d1b3e010c90080190c7601dc0c48191006200bca0d8d891aa2142404682390fde1ebc3da91cd0fea11a2235c5850af615cc2c080b9018a35742358ce31bc348046b3c00322a111ae31d81910d8211ac900808d003200c401782391ab2184496d446b8c76010c03b818900424a0c42a885322ce4734234c40b081a11ac23492fc9abb06446f09201288a023400c802f1b7a08e46ae9283235a1fba665c60f07f120de32488368d6319e436886b08093332c0248d66a893))) (q (q (ReplayFast.packedGroup 6 0x70402890eea82f14dc7235347a68e4f3e1a08afc9eeb3dd477282791f1d4f1e38582dca72b199c303534789464d1a9a4c75b1fad4d1e1d083d5185d443e3269416a21319343914ccd8732441c3d1939498a317c43364c3f8d4a31a2606c7d50f312ece02f8c0c85e70e641794afb894630ba0f5c1eb199905460038150931f0ee41ea497f876e437241ccecb1cb602cc78144a3878625fc117898f10720e8403384a3063e2bf40ef825f1ace4f1c5d944a392fe08bc4c783a10946077c12f93470451128e4c7806715f6128a5fbc3bf22112e6e34b9348931f019c4bf8afd16f2263c41c822f0742077c12f8d67180a0ea41c6911f0742097c3418b9a97670e8412f8683071a0f343f290e917372e6c3a685a302121bdc27584e909521562251d48912fe20e40c8806709452e6e12f868318a21d425c9c08504b9128e25183511f052bc6296910e93d704640e249a782360bea4cec119038125fe03389eb1072267419b83a103be0aa416d80e1071a269c43e88830f261fb4a26897f172652140b9c05f0a8e05ca4d3c3370742077c15482db021248fc37b8c510e9d2676033898f28ca27ac1c6883907921f943f390e90f2626744d382951726017c2a3817301c22ecc2cc8b9a934f019c41c89eb28ca263c1c683c90fca43a44ce91910ab62bc42a38f88933b0e3466489a7021226742cc8bb38ea21d3c34186f727e92bc66648c3e9457168ca2749eba8aa2b141d5883900ce0e34a4483c50fca43a48c88af092c3166422a87509073529c150896117662beca288a2b045e445c341838d10712586a53896113d62bf45bcc3bb045e0e840ef833703fe097c8a586cf044127ae1548295074251544f581df066e0e3416e82db0dee0384a50910692c3019ca538b7912c24f3c1c6868328f61d4444088830ee21fb45fb896f87520c9c1e44961871a08bc1d0896112de16740ef911704be01dc341869296f3529c14a806728ca25fc5bc8327071a0f243f2879b293151de88390f901c251daa53c75b1f29526e1c6874ea91f1d6c7d2548782060b82a3cc1df04c14a6619c929884f7025c13d5471a91e1dda92cd2590eed500e0f282daa7af0384081819f0336165c03d8b52a78f0a8463c538b811a3ab29b5c38b0eed4d2e01884e4a20701440bf501d82f20702033c067068a2bf2512c3ad28a51b3633186cc84cf462428f4067944a019c133901d01f60e8c6238b61153e31a424083ad0132514c3d387ab10161e1488181ad00ee0a6c06551038b46317c637869100fe12341f9845ca03b03ec1df919127d615440c34a2580ce099c57e8a2505520eec69c8137027645bc6238b6118ea31a414d84091f092b6e3d381b0944b019c1c68c050c262d841d489538f360a6ca57494f83aa51e23aec3a1077e4edc8818083010a15b42b881c3294a005a251d10b0eb6369a033c067188e1d7463c84970542128c82548398b3a01dc349c7512276331a033c2670742019c0c880fb129e254c34993cf15fa1a5434b81df19e20dc416d469381f606441c686930796347ca0146938fca43a43498afc80cf1aec133838d145a167403393cf0d061d4462f88810ee21dda033c26900ce0eb41d48a9f180a0aa466b81ff15f9019e1c6806707950bce874879b074216746ac8cc70ea20de49a5426784ce51d45b0883918bd099e13382a907420bcc07d924b05b61bdc0ef945514492a4e2c49104944b0e345da8c5f1e1a16649c542f3976a0bcc13347cb8e9208cc1c142f387560a541d082a9071a0f2c9b587e484f7063487287cb04f61f62133c26728ea0bcc587883917350bcea32826728ea0e341e587e521d2289456d8a9328ca51d41c683cb0fc643946028b6105e62a7a56dc3a3276e440c2b685890e9e1bdc92593d706e2529a512c26728ca51d41c683cb0fca1e6ca4d875b290d184e5b093e31459099e5da838d052a3c343f290e9144a03ec349875b15b64072098c13104cd08b61c694710795019e2ce83a104721f94a56879b21d2331c3bb90f90ea2019c309822c944b0e3414a8f0d0fca1e6c8748a25052a3c343f290e9071a4f1c349c3a103be1a4a9e3c75b15b63e92179c18d036208ac17993c6a95f1f941e5511da23a1eaa179c2f30fb1526ea4d8b2290b71204204846e8d270b6c1708cd30dee1a0c3a646778a9612a4273422d8cee08b442d8692a95b1f943f1818b1ab20a943ec54ab876606daa54d0e90ea1529e877802f0e5152960ca82ab2211528e2ce83992942067aa3fc0a528fd4ca61b093292895528689d90f8a93f1f143cf549d842a0892a4dd3e313f92bc66648af097ef27f43bb8bf6a93327ac3bb8b9aa92f07a49015495a1de01aca2d53c787563c3411593c70fc5524e38582de81eb03d40828016a9231c2c170498f86660ca44c74adb86522b6aa47d11b0795523687383caa42b0e8c90a548ba1ce06daa44c33312dd512e2cc8691289528960708103220e2892a43c3291f495216199897e97670a541508bb2a907047c0b7548186f20dac1be92c0a8ff028c00b41ef85ba0b7c01981ee8f2b1e543f5547d8d122d0aa3dc5990b3a2862a3cc2ab002d31462cc859518a109ee13d82f3036151de37b82e2a8db0a14a368288a8d70f3ca3581aa944b332451252c1a25a4b041c14a6d875a0ea45365475852a0a6c5875473805e4882a32c3ab28c9) (ReplayFast.packedGroup 6 0x13ee2d484faaae30e5c58154578016515aab7c397155155b69a08ae0aad700340018114837316c409381b88917122c36655699b12446c98a5567875a2a7aa9fc33d07b950ce1cc879b21d2331ca1980772a7d559635094b320bd558e1c1830105051f5e1d887d6a4730cac0b851eb90de47ac91c55618c5e1c32a59c6ff29654a2e2d1928aaabf168c0d540a7814e4f5a5c9c1e117250c3e04280f90349036e18780daaabb3ab471e80b31dc9128e00284a2aab7001400180a8814f004400680a6aab319ac11040db81b65442aabc34503ca087aa88c6f105694df61d8937ca42f512490b8470825b04b4a8855558272061217cc11b05f153560b694d5036152ce37e8be098bb3174a598c788e9b1a243a642c5870e0b126ebc6891bad554e1c68750aaa3459437594f290f3196443c49a7891a033a3ebc7a90fae269aaa7c3b118091d3637f874c934f0a9c19189a6a8f70014008811298bb30bc62e936718f251ec5da547d873e1c027f1d13f24d9317634e8fe318ba1a1ca3e4c5d98ba2d7a92cd25928a54fe6009800f27f1335e0ff833f19ad54561c89514a26b44d43f2954d865e0f32aa5c1e304c1552637f8feca72b19a49ca554787224c7c3bb55458026003c05355438e3214ac3a055418022003405542fb86460beaa9fc68304c1520e29b9482a2af455c79054f7873253da379c6f309620ad2161c2a7058554f60ff953b8776452aa9cc4b30de9412e76c8e671da203048254ed99db2030c0628e24aa6f4fac392535985424d6276cced9017e3a4a3a9c6ff0ea554d677b80b91c9d54ce0088007011154c60088088a6e71c142ca80e726e554be3ab9366a7270ed49c9552d852a51c61c59470aa570e4c9d95529a9fa44ec9a95527839e07441104471889211ec2384c3f987e2ed2898c3b9226154961dc9523873a0f6a993c59d264d54861b58048aa3f0edc9c94701876a0cec1eb46fb8df61c042f5551d8c9e181a61fcc3f18f153261de94c8aa371bac3888722aa2f545c3bf42f987621f5487282f9036207d40498282aa330a1419f951786f234e24c7c98f0f39545689a87e52a270cbc1e45511855e34e2a87c28506d60f52a86c0930efd542e0169220a2ef3e347c8862722ed54261048282aa0f08bc895950584be00bc31281f0aa071e8c441914eaa03189413054ff8f4a453aa7ec3910b2e03a40cf54fb8fca53e61d483c8a2730e642ce879b21d244e2a7bcafb22764eca9fec3b127f953d637f94a0a9e717b43865139998e44e43a854f1a4060972968c03725a14df609385b105f64df40da54ef8c421c32a76c3b707ad1d4e2ce83990ea6331aa75c26304be4b9e01792e6a9d3004c0048088a9cf00bc01682daa9cb3014a71c71918e9538605d8e3c82a34f3c0a8808aa9bb0e2412754bd8006043a024c28900920a129e7c00b0006022a033d4bd29ba4f3c03394bd29be019c6174ba387462e8aa6fc29b294d2e8e07d8ba3276d5376a53829b185d536e310870b0bf219b2a6cd181079d019e03394d7873647da62ec69118b908fe11f874ca9ab1e4c3d454d380ae0a1aa62c1d303a20a129fcc0a927f152fe315869aa977080c14351e78e92479a56dc76915b552de2fb869a82875304143413d828604f400b549f932a015c14154758762514aa30c74728c12b16016802f05c1265614482830cae084a251c0030155019e2518067132a529c9e78066932b2b141a0899493d7024c4f554198dd6451438554038962161a9dcc3a3020a500a98ac38907952cb63d4898f8f2605ba063d0e90f05019e0338b2d0eb6031c1d1898e97474e8c98a82da965b2cb40568ba2a7470b6c31782de80cf128c1ee8995185e019ca698f82970f0aa4a0c4995a8ea26545c34c258212485417082ad27452cb65da84a305222d824cac29505222cb23d0d49f049d031e0638a2c84f7051ca3240c78b3a031c5da87a12979031e251827b184a2e1c596807b27c64ee4148879f0f0a265406353d780a2052a612cbb50736062ca5f8399297a01ec148822b27c61e643cf87c50496075c16e82a5055253143ec46138062488213dd4bf094609ec5c38b2d072e4f8c03d829104561e7c3d187c51106092c0eb82e102064cf4612427b87362ed44c794bf094652dca5e8395052208ac30982a904f5184e03d839509460b7416f81d729764f5a13dc27b0c25534e19989aea9a3446c65f4bb390c60f2a4cacbb31329533e90980032441533643190f88993165c26451f588a247d2264c0e50a7e1322a65c3b921dd33360728ccca99316e40a381c4a98f196439154c5875e301213dc799153e09ec60254c38e321294295812709fd530632d8722a97f1bdca5e8a2d294352849f154bd89462d82a5dd49f049552e61dc912e8ea71e8c3a954b787662a7a562cac505222ad2a5ac47b0136032aa59c2a11f2952c688d83c8a95f00b490543df8b620f7aa56c597071603940cf4137826e4e62a4cc405260600c412e5489874207a45c946018bf618043574c518c9a3144391419d80fa0672a42c577010601d257dc3990eed128e2518afb185d51ee14c8f94a773026c60f51078732441a57dd3cf27722bec1b983a115fa077c12f83dd0db608a2a3bc4211cf551961548312a68f017c2a3817095f74d1c57d5455873251da349c3990b3a1a4a3a9c8830ea55146044825ca89f)) (q (ReplayFast.packedGroup 6 0x32b2b0dc1cf06f60ddc18982270c4a44243a487472bf6181c1f5837b06ee0c4c498961b2c3a32ac6f384231ba5587648c82ef05ee341ab0dcc8b1af2108c6ba561986de0ddcb0bc3d50eb15856b0a8c9f1bb6108c6e35615ac2a32542168dbeac2b107c21c8c98a2131d1c884560fac1e371c2198deaac27146c392561189b61c2a76ecedd1b721cec70b4edd8e6a3b72b07c437087a370ab06c27316ed582e39a8daca30b1cd46d44ed7a30a3b5ab02d6051a55582669384211a55581eb038427086636fab03cdd90842370a76bced71b5d58162158d32ac07196417256018e6a1ccc6d755ff8e8e1c82afec5ed0e4157ee3a48747039e0fa43188606abf31cd46e955f79c1a4a0c6e652678c7618f46bc51858e7e1ccc6dc4edd8e5a36da76bc7351c013b166ee8dcb0846328a755c60f0c1a37420cec19d011a1b6471247cf811e1f3c151486b848a472a40bc00b0899182e1228ec4833b023436c8ed1102e023436b86d30db211cc35186bb10d6010c76b8edd0c7602e475d8eab0c164bf425e88530522473459a819d23e13b7636c86d7011a3b7276bc42f1db93a862e885069d3f18b4876486b811a02e4759931b1d3d205e04686d923123b5c36c808d1da21b6436986d7011a1aec76e842f0c76010c23986a30172205c75d860b0cca214c8e692672842067414d82911d3e0a048898b7c902f3aec05c842f0c76010c351860b0cca214c8e6926728420674750821710d63a7a0cec5af16662764224859b08e2062c40b879b10161e1c0ce845b094a49d2750c29b048a0a447509185050221ac19d8b7cabeb0e7c0d246578c96195c11155f38596035a25ec63d097957c61d685ad237157be04c84852af557b619494f8abd716dc1dc81c0abd3046c8e083231659579e010861507f5077630e81dca5cf0b4c9735237804218ec91b9230abcb0b9c8ff47b7809e09cc92087b7054547c632491f0abc719043b155e186ce0da420d928f0625314e1cf955e96ab2d543488c52abbf16d49b255dd892a124461b41dd83ba0ff2839cf6b218e0af483954bd801a52f2aedc5450b8d576608d83b104a1575e2d081aca1db167c2a490eca7ff16742df916321f149fe9ff86990e9249faaeac29d26294d76154833926b94e96436949a889f14ec37e8599094a16a49d2883d107e207487484c10e9e1d2c1ac844f0fb556061ce92ca90e30c841e3482d905a21c2a9cc64f0825544e1c39512a98716a429785c2a7374d4c382939aa96316c4a61419d8b36067217fc04305fd06e61d881b8825b0cfc0964d778b3e35da9fbc39127ed49ae1599538a2df0df400c868306da098a808c01f1ed501a6027806884770e5c11d500580a249aa667d4c5199d3c7602c916e9d2b0e2ca5841eb8c4207aa738ce7108663a524b2c54512c93c0e16e884b05b53bee8028efb1e3a09cc7815005a022560480255d3872e1d3aae8c3950341573e2d68a3ca9530e34a5455a58a762702a58d4b103414b7607892dca8b3188ca2c55998b5a16a454e5577812e55daac8d13b06c1337e1d68cdea1c73564663837921c547461d691d0a957025ca55555dab2e19baa70c3c10705522ea7085c49d4b19743034839aaba564471380bf1d3d02d641c80b51c5602fc7525187a30e1462775d48b2b32389c0628eea9cfb41f47388e7d1d29388ead284ea816b02d405c8e22ab9b0e540cf55cb85222cc2ae4c29505362c4aae3c37106ce0b72ae2c5c708c60f32ae1c011000e022aae0c4571d6956e60e795b8a92f0e8412f949704c528ae03883828e0f0e8c51542ad855a1c1aadfc43b21092e1e0c98b869adf0e546b755bd806213a207ac0f5079d56ee1c581a0a0fb41f48498423215156e60e9825e9cfb108473e507d885e10ec83e49b9a7d226e2517ca2f146956de3418018a5bb12c496e4a0d8a8228324f2c54113c956d62e48a33079956ce09d946483df07bc2fc870aab63188431282dca8c7518c20055af86821d6aad6d0e7262956ae297853b152d56a6297853b18d9518e1d1810500620692061c0c328c5253e1d1894f05be0b740e780f4ab4f0e34a034215842a1462acbc1cf2b2d56968d582e0ab4701f44da55a18b5a1dcc0d9559f83ca00e2acec29b052a2382acdca451b1226e296ec2ab25b95666a4580b9017a3912ab7c70905b91c1e38391e8aadb55bcab6559783a2087aacac37106ce0b8aac9c31f079128ce51a8329146545c62d69170ab2302e405a8e1cab1f510c65842cd8a8a0b32a70d17d0369522e77294e11f0d09462d68251036926f603f807b137926961d6948a859b14bc29d89a4858f0b3416342d182fe0b440c25585947e5612061c0c31d6a02fc72240c38186031470e54639f0e518c71e4c238a5e14ec611558da2e6562e2fc84b4ab1300c413055878c4a4abaac1c05100a65192517c29b145d55ceab995828a1b14342a84f7b84ea09c47bd5585948a0a4452a5583957a0a44554501184ea09c4808558184f24142abfc5f90bda1c2a9e3c1cf03aa4f1a5d9c38d1766526aa13c1df284d28c651a829514614f1e30285f5278d55f6664838d223d28fe14d8295147d3fde76582491fed55ee2d683ad2af317148be81b6aaef0ecca064a438652290a605c5410a76302aa49c53b15114f862d683ad27c14e8e16f86eb2746524aabac8110b8d55ce14d82951545) (ReplayFast.packedGroup 6 0x2e465b872919a9006e205825b042e006c17f835b1bfe18340af8d110e6a385c28789028c1b10bc02192370d76586470c435b8086096c3a3862f009a0b641ad8d070ef2459c38584b71ba90d6e17f816502be33d46728f1f0e6a33ea026c7472ac1006e2058dd10036055c0b5816502be371c6798d0909b6467a00dc40b1ba2362c217863b0086006c026942080371ffc3fe877d10b2018400d883b003a32e46e68cf305b20d6a026c4ef04b610bc0268d092bf21d1c32d83110e5501362778747009a4a046e9440b84b6085c205873b1b51102e12d82170c1a10bc021802105fe375466591c509721e3442988590636341c217863b0086473420594210b5e13bc481873b18f636e466c804d0f2e05ba481c74725011e3631d92310e761aec481460d885e18ec3a387f1239a5084396873b09de4a046dc45098e8e228a1ebc72d1b05096e12d8d1885df1d1ca63425b8a12214c35a82ef04b6323c1eb8d0f19521cb439c8cab193e1834173830d0f1a320a306c7470ef644dc64c92d7194d1426177825b191e0f5c31e87490b060e042bc8571039e142464a83e90c62243c6878ca90c1a1cb439c86651956327c656887923ba326c2eb95af19b9243e3a486bb0d8a1a64652465f993610f464f450985de096c64783d70c7a14246548739193e1d1c3968cab195a197c2108c991147196428587208cbf1d1c91892830d76329c3ac833b226d142668782ee84b70bbc68783d7121e1ad44298da7085e0bbc32f8509114602fc31e87491d56199435d8cc10e5a330c12d8e0e99830f5c48786b510a6369c217863d0cca1aec02082ef0cbe142442288a30f7a02fc3fe91f109de340c66287250ca60cdcafb835b198133163a48fe1198a096e12d94be9a071d2435792b51c25142621780410c7a343c6d1872d0a124ad46d2465f87ae369c217890f0d6a214c020863d05de57ec687865f0a12368a32fc3d7121e1ef435a88531b4e10bc3fe91f109de228c66e95fb080e0f5c177821d066e077c68187250c1a1cb432f922d1fc245346fa4da7921e1ad442987bd06361ee48b383d705de369c8d58d0f1bba362c6cb91c71b45377675580410c7a3774010843b07f6341c9189283114614fc35d8dfd1bb6462c6fd4ddd9ba21ce46e34dd58c1e10ec9304da7a3560bbc687890f0d6a214c3dc916707ae3aac6d38dd5088210ec6e14dd58c7a19946ea8d8b0d92370a6eac63d0cca1aec02080211996124c6c98dd9108a228c6f8918b1bdd369e1778d0f121e1ef418d87b922ce01041eb8eab1b4e10ec9308d07096e055c2ad85d71a99369e6df8dd10e5a37546e985d70ef60cec3ad490f80820f5c177890f087610bc6878ddd03ce380c6c58dbf2482369a178cd93249e49041784e0387d218f402081fb05ce1d1c0e78e032482384430091371bca1cb46f34e118e92160c1c085790ae238446f188790e5a384a701c7490b060e042bc85711b1e368c43c91de9bbb377466e8d8a9bbb490466e8dbf1b4f18046e74cdd806e367a178cdf11bb24c6c66e4037806e0dfc1b782f0921f0bbc3a3890f1a860f5c8d58d1f0082380c42a91671d56490431e81fb05ce1cb46ee8da69c073aac31e8665053221ba6eec6fd24c1369e3a38dd3226e373a687c747121d1426306872d0e7219946d28d970d76194c6d38da10eae14242eb8d929a0718c43a482d303be1a7c7074919a92a030a487c2d32ac1228e36292fc8d7f19546ee46018e920dfc1bb865526360a0c35c43d785de087469b42f18d7e479413142ef844e340c300837706f60bbc333864d0c960c54178836f06ee58641eb8bf50652303a178c37b06ee0c540e786252a3a587c98182f11a1e379a178c42d2c3200dc1bf836f06f6380c92984d723ca4bfc16f82631b3d0bbe0e786252a3a340c30082f10e921d1cafd8607123236fc17784351bb219ac3708de885df1d1c17787210e46143c09d8ddb02d6228a177cd7906ee0dec18a8de705de243a48cc919084624c2913d22723e124663a38d750c9224646e987210e4613bc28782e72c2a47fc9239420923335d41bb837b0e2a0bbc18a89189a07583430082f1039e328c3128d032bf658a464a4d039916323c1bf837706f61934325831519560a146818ca6ac530fc4a8e8c9919161d243a386072c5232ac95a96150a1e1c8295ac649009e1d1c39092b50e4558a6645837706f61c541778315121e326420e8c9b0cd61b84656551d8e921d1c1f5951c8fe71fcc93056278e7e1cec6ff56258c621d1c70d56238e7632a2b10c653194d586e39a8caaac03193c1134dbb8e5a58046db84d72afd18063008da92bf658346d88667120758646dd4601844e3244b0d8dab084635cc1bf8377039e18946c386010c960a146da8273172918066c38d730e920dfc3a383770c0e18041428db504e6240a300c6010daa36eab0dc7490e8e073c1f5960d1b621894a8e560d8cc2089a982c7310e6e38246fc8e1b89ae1c2a683c43b26090bc61bd8377062615e42bf82272212586c333864b0c9e148c17896191c350bc61bb837b0626341c1788d0f86fe0ddc1428d8f1af2378c681c2ef08d709cc5bd42f186fe0ddc1428d0f1a060bc42354d0f85de58346878b7b04e63412b06c2ef08d5341e1bf8377050a0dec1898d871ae6341c6d58db505ee13e4b06561fac3237a4b0ecdd50846)))) (q (q (q (ReplayFast.packedGroup 6 0x12843ab8fcca0fb151483e4f7b876e452a7bacf7b1ee957de3cd883f2bb557761db9316ab83453c2979354a7ff1bfc9ff55af8a8a170aac8c39f2595558600d8d611ab612ec6b5553780363dac1228d92a7070dfc9c154fd884e110473654c7867a444a578c595094a039c9cd482990522bc2a5fc01b04b952de19e9132a917584416d5477a122429c2118e92a41b0e6c906507da0fa4fda73cce7928ee3a12898c39d2261114e22984511d7551de2108e9ca73f00649cf8d1ca83f0eac1e5539f8d8a34d29c4cfa92b823f1a9c1c01b04bd4df61ca824703414d1600d837f06de097a88ed11d036d4cae2978fd6a627337c987d0e7280d4c167d48fb708423f1297ec4992bb94b1696285c0a5f3203c421446388c60f22964c4770b894ace2df9293a68a20fa423c591108d4a06a7e8823098949d623c939ea48f218ca03523786820f72906c3352591467e1cd919e88bb4ecc343887f101e11723afc75f18b9477e15383250e324df28eec34307b9476e1c69388a2330e4c88c935299a7334c91f511ba236067a8cfc2a9066a0b7a8cdc38d12dd462e1548335076a0c4a8a6c477237941f640c85c69feb20fc7d7d0e926a515ee2bd85dc9e3f16d428d4eed87724c3a76dd0371fea09247634ec5876e476a755c5a10bb91aa623286750d513a96122808e9c330a040554e17877e4faa354c6410d51384e2b683ce9c13090c76d4e07a0fa10b4221843920fd24c620f842b1ce5077601581dc8be710dc73f43eb8b5a0ec4a4543e992620fac1f48e070be63824708cfa71f5a10bc7204e099262381c2f98e091c17108c2108e489c1324c470385f307d617ee7dd843b1c8517ce2fd85f307d6382c7db8e091f81382e70584231c9e382c21185fb0be619ac3708e449c1717ec2f983e91f6a3ea4704c6e10cd5381e49883eb1c0e10d420e8e429c0f0fac1f48fa708523902354c04f04e61aa49204e03887651da6d9cdb3220d37e615483a1272137a6ac88d889bc70ce4ad94ddd9b762bea6ecc1cb039a1da214bc2971e19372e2ce9383286d36ee03e932a9b730e6c1ed445588aa3eba6dbc3990f3643a44b08cc69b6744eca1b4db18dee0384a5144dd88ca1372182c305252535e62f694b6807f00fc6bc4da78d6a473495981fa9b0718443324d79803e057c0304d2f873e4cda688c5b70bb9343e7c48e4701723bb2686c39f1ab934269a895369a07340c7e78fc3084e3ee2435c61710d5340e6818fc508563eda681c43d084a3eea67dc59f0bb5137620e931323e9133e40885c28937189c1ff84dd099e1b7c93f85cf093519e633c920d0d310fee01583fa99ef37ec39f8db299e70e6488f943699cb378c70984f11bf933766c78da509e2365a66ac5bb0ead332e028901495b336ac1bb837b0c9a19446f38ad91af112f602084bc998b1cb46f24601a3121802661c72d0e7237d42848dea99831d248fc4cb98da23532572c45115c932de2788d84803b010c00e816500c132b63a380378cb6507a00dc03700362b9a56cc31515b131ee01992f8974b383c6fd872f1fc1243e61e86a5189117ae1398abe806f17ac01b91ab2c2a243c55d883b2c392aee55d84290846370a55dcc9b083a3252487d1ab0bd600dcb0a8c991b7e10d46ec883b1bd1228e2148d2e9077175c41d48798dc21d6241dc6e10ead1fe63c68c991bb210fc6ed478d8f1a326c2128c9e8f1b10a42168dea806f00dc69b472ba3ba326c2178dd8806f00dc21784210e5500de2f58c99087600dc6df46458d8609cc2328ba48bd71e342f586450ff246ac6e547f98bd6110c01b87471b8e1fe44518dd28ff31cd43968da91a1e37423c6c5eb0e5700dc64a46318e5a32a201bc01b006e36f22f5c72b0876073c2f5804d086e322c3a3874907d6181c32a85790ae2160c1c088791956327c00d837706f61054641831d05ee329c645837f06ee0a143188c8e8bd71cac21b843b0c5e18ac2f6860f07c20b94970803b00b2016c6418c8b193e32946548c7f0c7a1804653867504f207f42848caa83fb072437482f70bd61efc0fe472b9a6e19160e786252a3918c61398aba8c1b1d1c32c919a85b300fc0af8d0684b7589c6db87391b5d006e12d9189003634aa026c7490e8e0fac752401b8036183464a804d04b60864651863b042e32443a386310e7632a465695610e160b64b0c84b719021aec93a463184b6086400d8ca3042e324431796228c1b096c10c801b1946085c64895fb0cb6586a026c25b0432006c651821706de0dec210842b192a327c30693028037101c12d821704320dbc1bd801b009a10b476293031bf2183626b84d905be3372205c36f06ee0d6e2eb83d50eb5013612d821900361d243a3804d0c6a19143208e0b1c0e1c8c0ff86b8809b096c10c8217003636c4021804d0c5e18c47048dcb0e621cf40108e0b1bf2240c277850f28421fe4686404d84b6086410b801b1b62010c20387470af215fc0268dcb00420d6c70487311c16240c27794210ffe1df403088510a1e057c686435b8042096c10c82171b621d243a395610e16077c16c84b719ee0594030877922ce579c34f8e04809b096c10c82171b621d1cafd865b260a382a00dc25b003657ec32d804d0e761cfc39a8e012c4a385a026c25b003657ec32d82171b7636e200dc25b042e102c00d8d871b6e01340f281df017e) (ReplayFast.packedGroup 6 0x4624111440f87ee03148c48c7f00360dfc1bb8223050650c464542f19bda0314651404d8f5e1ad41788d7b03a20134316840e85e3010417843fb87ee1d24314869e87ef006c1bf836f04ba4a5c9c14029817634dc0148d4d00361d241fd8f6b1b8600ac30e84511be20fdc2c2928310aa1ec434f81db0c4e1bfc6f9458588a237c41fb96070e92330c6f986270d3d0fde00d8f6b1b8600ac11c87ef0f6221541fb928288a3370c3688c9b08a208e434e44518da2006c7b5802b0e921fbc3d786790d321ad4134862710de103e6f9872d0d510fee6a680bb0052349c2198749081e03141fd91d3194d0fee00d8c890056183c3a4928310aa459c3d883fb011e076c11c869f0c4e1c0c654440f8866006c1118ae68053349c05d801b081e00a431985850c6a11447b58df308d6330cb03445187d218d4362801b0e921d1c2288433186e11ac49286e51ad6181c329872d1ad918d61f4801b06fe0dbc12f87490e8e358c6f6824508a21b1c5998b4511d2107437286bf0c0d16161f4801b06fe0dbc12f87490e8e18d430385851ac637b4122845111d116160e886390c7a19146bd8451124900a605d840f00360dfc1b7825f0b0a00a431c863d0c8a1aa42288b33048a35b46568d4e8d5337d46568d7a8c8b10ccb03960f0a1237d22c2c01b06fe0dbc12f80bb1ac61aa46f64029805210cc1fbc43b193500a63628615003611ac7b58451003619948a988550052459c67583f705aa12dc350446b8d8a1854015824525b5103e00d8def1aca3814364802b0c3a10cc207846b246221548b387b107f6076c25b858488d718e431e8fe1195a35fa207c3e91c0a006c3a487470c66383c20786350c7a181c0e88d7e881f006c6b2861d005648c442a91670f620fec38181da81770fa46a6801b0e920dfc3a3836f01760744328821b195a181c338942b246a182431186d50dc2097c207846b1a76006c68a863f848a2aaa235c46b157646246df446b87d21d1c3a481d10c0e1824656846b1bde37cc6fa86e91be2006c7b581c707c219d431f87630f5e3a92235c41d086a462464c440f8036364c6a98da11b3a362c6d18da5038e19d41f0863f0dd220bc3fa91f5086a323a05dcd4d00361d241bf836f06ee15c42bf840f0c9e11ac05d86e110764bbc91587590ce219ac87984e3051a0d0430f825f1a3e1b0cb1286450872343a322c01b1aea356c6e786451b991b0e00d8c8b1912329c652864584e61af41228b1088d7193c98d86d5239102ee32785710afe11ac05d9265285648d427186451b2e364c6ce8d8b1b46114421884bb1869191693285eb86fe0ddc142801b06de097c32286c30bd61e346f58435193d1e3621c8431193517ae555878d048a17ac6bf478d8afe15c4271801b1a9e55841398b908d87006c1bf836f04be329c6fe8df124c610fc55540bb88d6006c3a4837f06de0ddc913828504be02ec3618ca71bfa37c47069263087e1b1c473878d16711b0e361801b1ed635ec6f7824504e61af445146c380361b0c0628c8b19123294139824511472c44470878c8177365c6b88d931b42323c321843f0176334402a84191146106c6d2872f1b4624b4310951c9147006c6a9801f0082365c2bc857f0a3a3414884816105ce4f64030446b86fe0ddc28482851a3e0dec1bb8861063a3464451846b1a91228e4308cfe88d734fc17b846a8f1b19a4a8e46a9848a11445a346459b86031464a440f9a9a34ac207883b0c8a19c435d86d50db61aa226ecd711b2636746d084dd1b151aa635488a315cd19161f4883b1a561d243a386450d761b5436d86670cd2181c35488a312591aa664d8c8b191e329c3548ca48c8b20ec695837f06ee3304142878d1146326c6458c8f0c8a329a3c6c37f06ee0a144878d3e881f35343a491f91a9a103c69584650af20dfc3a49227166e0ddc142857f0a321e344878ab318752cde00d837f06de097c2bf85790a3236846538dfd19ca498c2168b369877319c5d886a518ed2ace66e8409174e09cc65b8d7c921f243c5ca478d87d21d243a386e10cce19a43c6962688cb15fc2bc851900360dfc1b783770ce21b5436d86e1050a097c5608ab31af635f46c28d81084a11942788c3a958315fc2bc85191b2e33746c98da1084a119461d4ab39566498c1398abf158210245615263803635a41228e0c95672abc55584091565489e30f86db0d3147e636a91f8881f15e42bf91092c520c3428d8d2b07d220ecb1484ef22120b9c32687490e8e489cb178649009e47fc3dc87bd0f621ff4207926306762aec3ad86230a92181c0048404a4c720eca15867124c61b54b15962d2c6210747528deeac63370c2328dceac5f35ec2148c8aac5b006c7b5841d1ab558ae6c5841d1b25489e9138d18ac531d1c3268720ac4f24b4303548b80361d1c1b7837b0c42522ca7756258d424d5c6a1562386ce0f3a868c48521a1587e1969312ab0712a42a484e2a31f0fa4131825f00d6463aa84c3e9077608bc154910b294a065c8b794e7002e560ca844f299e9238fc0ac8f2892d3587c4b6832f12d1587e1988333159906261f4818919611eee00387baa72303ec9c852e586724b92b0ec29b262957b61c595eca5e30ef4099833925e1586e40f880cac23126415095c4a57b4af441f560d870e0cb41e455fb871a48a27bac0931ee93e1627c8f84abf3)) (q (ReplayFast.packedGroup 6 0x6d2559c2a927312aae2cd807d1d292a96204933492a73e8c7ce87331f3d253e1d5828f2ad124b61d68295291a52aa492c3bf21fd243e24a85c691d3163424895f091cf047429882508f1b0efc3c648e1a1ce46fa451c5310b8521461cf85a1089621441e74585a1de513c2c248638b52194a428d5eb0d62437a41dc38d270a0f2a417c38b00f6254cae847f981c21e6c88347b7a1ca17223c6c5b721fe0fa40e0475d965a06d2396c333071a4c4a395c6ff065e4e92363c59701d24a02361c01f0082511c0fd425584aa09641c146bf80a63862358c06b005a0fa2354c29b28ce4f7a33cc22f19c2452a32fc0552331194e2c585c280cb441c0328cc68c8b0e349a08863233518fe2da929c8c731b84338463580de11321f4c3e921e118c61f48d0c81eb0fa407a462987d2253a09ec3e9027904c61f481308c4f0fa4612460d87d251fa303c3e9258118061f494808bd70fa43ae458587d235722bcc3e9199d14261f48cf0897b0fa4680449b87d24e5a232c3e92675102e1f49362828b0fa40a2440787d245e21c0c3e922f50d6e1f491fc860f0fa48f642f187d2181a00bc3e9002d0bb61f195e284b70874ac340c1a32e17dc22640bb8eae3172014cd4d005202ec060825b05da102c39584150e560ddc1bd83130c1a0c1c178835b1bea10cc6e9435b86b610ccb05435b85e24612183c72b06ee0dec189860d1db9096e1768d4d005202ec060836f06ee0d6c12d42ed81761984014801b04522b9a12dd1890e5504962ca939a8183030405d8029024a1d1c2bc857f10a23b5a092d189018302ec33080291a9a006c1bf838106de0dec112825b01820bb4183812508ca322464f8ca9086e3254316884b09360b3c16d8c81194a31f4132840688cb006c1bf858307020dbc2bc857106f615fc221843b1ac237fc6e3862d1096126c16782db19ea37ec1328cbd080f0aec1248aa4860f36bc2218c9085db322c2218d7c824b006c1bd836f0dee0b74330822506ee0c1c6448c9f057a10ac0928c9908360c4c64182ed15950c1e00d837b06de1bdc16e8443085e35846ed801f08ca4bcc20387af08361ad49348d0a84b702ec014801b1a9a0dbc1bb837b1dae096c18384bd2c2d0c1e42582db060d12f635d801b097a1cfc64f8d971ac235f46e3863d08d6031467b86df1bd512f676b801b1b5e355c6c38c911ae636a430884bd0c7a0104234846b04d236d43588cf685df15e42bf82ef2c2511966d782bd1bfd101e1bd8377062a36bc6be94151c0104966558c9106ee0dec6458315282902ee69b80291a9a006c3a4837f0e8e0dbc31494ef017620ecb0c86db04be16142328125080e142492985eb1ed636b415e8df28bd717ac30084351b520af46e8460195561bfc1228e0e8bd7006c6ad8d65086a2b92203c01b06fe0dbc12f8acf154a101c21a84290bd609146ad92651abd17ae6e692651bbd11963138c8f08ca364a2c2c3e92b2e4e52232cacf086a10a46c592651b1d049600d8c9119121614a148ca881773534014836f06ee119405d86692c2d02ee2bf87470c5253bc2b884650c46138c30f86710daa1b8405d8d971b46364c3138d8b191e12ec21f8bce817702ec8c485ea8177006c1bf836f04be1d1c2bc857f2c2a02ec42886010c6236ac6ed8d5f1b7e04946f2463180362e9431f8d57191235846b58d5b00864c6205dc01b0bd602ec6a9446587d2006c3a4874708c918a61f4801b0e921d1c1b7837b05ba56c4a4584658c525474303865108ca087c33844658ca2193437087f90cce119456c46298bfa5572313c01b1b0e354c15e8da28c032b046c74509803614246ab8d6b057e33aa284ccf9057a0b0467744dd872e291a1fdca1317a254a462043d7999a310205dc4dd1b1d00a601480bb1a6d00a601480bb1a9a006c68f83fb0c02088c573842f0876189ca0986d90dbe34ac1bf8377050a142431483d71b0918a631482731a7d18a600d837f06de097c5518d15048a34ea313c4431a6518063138d4d017600a468f83fb0c020dfc1bb828500360dbc6458223194e1b041398ac70dbe097c2c28aa28c4f353401486270c52347c1fd8d2b085618c4b0294130bae1aec36f875b0786322c65385850f6d18c63a385790afe1b64a098e01226e481c94846278c4e18a21ebcd7505e20f5a314cd1f07f618a46958d19009e1c541fd92671a3e00a46a6801b0af215fc318871923e231143ff87fd0a321efc42c941324821aec36c8d831ad118c63998d4d00522fd4573833b0eb6175c69946298036322c6448cab1932184495a94232c410fee1fd8c868c4f189c64c43fba31232b43148d4d005232b431884ef1a9234ac1fd84f90bae33fc0bc85588c6335340148cad07f6006ca098d151a9234ac35d86391b06490ca104629888610bcb048ddb1bce0bc46624627ac1210ac64f82f10c610fee6a487331a650fde2eb855885e31d1c3168e1a8183197c22084431bd500a60148d1e809b00948d6931c805300a41fb80bb009a03041fd82f0881f18ec6c143fb8e562cea060c01b07f64a5c2078f6b1912030465a440f848632ec0628c7c87f7101c0628584809b00a405d83fb009a103c2c2c01b19120914652440f817600a41fd804d018a101ea9b8dee809b101c00d82f1081e3dac64d801f009a1fba207c2f100360fdc1fd86c9081e4c6c3728ab708a3) (ReplayFast.packedGroup 6 0x73c07388bf11760e2ca1987e511960c7c64582a111a2237466b891291970a842fe85f503a2073caac88dc917f073c0e881d329d2098412e8367050a1b3c11188de81cf0e340734891868a2242073c3a52b72180c2fa8699074a56e434180e7035e4fe41dd88a7063e224448248a7a80e1f9449d90e9117d039e45381d511be234c66b81a9122a039c4a348bf8b32554a453c31f11be234c1df8c7c9137180c2fa8c908d373dd434d48959de209cc7714887910e021a162c321054e0b12423c5ab23711fe61db88868d373b8c77882731dc915ee150829911f10b8e148809b108d09ee1c887768493132c1f741478da60a1a058c5d71f29005600480150492226c0a38549021e09ec05885490d3617d4302870b1e6909ee44d8249028e15242bd88aa828f226c12488bb05c6229c45f8147129623ca0a3c14706660ca444a414783a2073c13d8ca706ce51940a38cab0ff122ae2fa8009002a18140e7810f292109ee1de827a914f226c12488bb0bea002400a8605114e0b8c65b88ba85c7226c12488bb0bea002400a8605114e22ec124889b11960b8c2da857b095214740a3c3a91156051c48a457b863e226c45d85f500120054302810f0e1615ec4a58ae491970c7c1c583c9184a1f9437b879b220e03848768bce84eb1bdc13a42e38bfa181439182e3117f226c12488bb0bea002400a8605114f1c3408690ed1969226e12488bb0bfa181444d88a7067222fc391854d191218fa45fc249113622ec4538339117e0c7c1c585f50c0a1c2c465859d07921f943cd819f01c215ec4758de91269232e45d82491136229c18f83392afa22fe1d393eb11ad229e18f85f50c0a1c34453869b071622fc61283a7075a4fac46548bf87163094a9483a7075a4fac45f48a78a9a16d4876817519124d9244dc5f50c0a330438682491176330c44d88a7199e528c07090ed120e54a44854907865e241a667c249198217d4302870d00121a6c662c59f0806560a453c59d0716073c1e48c2519e63a543f282472866229a482c32f0652241244dc89b19870e9c1d693eb11a5226e2ce85f50c0a1c341c583cb17661f9434d879b1135330666081d1049222441b395b327d6235c45d81cf0ff13306124889106ce4fac1d08caa8ff316741c583cb0ff22eca65ec1d303aa34f469f8382997750cc3d34cb78742329a65ac69b0162528a2bdc1d5039e49e22b9c5730af532b625286c6968b0cdc5a247f98dee1f943fc82e099574fe4ace4ca783aa073c132c2dd1b620b6a124c8bb04ca0922448c1d5039e2242132c6050bfa1c8413281d103aa073c18f8333065e0c5444f8ca7121509962ce81d3039e252c4798cab0f3643a46639437229e01dc3418265121532ae1c581d103aa1f94a0383c911a60e9c9a88315113e4c9c171890a9297167435442e3866e237a124c6050bfa1c8445d838b03aa073c4a58915195616741d487192bda3a546798c250fca1bdc37f879b1216441c07082e3074223cc1248f7099570ca448a426587420992654c5950dfa14ac9d24ca786ce2242652c58f19470e341979247229d327e2c78c7f1937458ca614c838a5e094261bcc371d7630d661a8c831d513206153937298ff163ca4d4c25a99a0f223a0c5370e321d025e7c38b07921f943cd889f295a251a56dc5b50a39236e29d865291af0eb41d488c08bb316d42a485d8916316b42a288a58b1e170a44dd10704eb038487640e984f209d480140e7875255f2058c0b101d2226a058c0e71162241a043c0b1010d224616d8103278d02c646f83412b2d021e04383b911a6224405888de9123021c1db88ff11e608ac485838f076a2454153818d074e227c08d8891114a024c56d48a5876e23fc1da8915113e046c00a800f0772052c0e88f4504e23b7a448c3b5122a227c08d8015001e0ee40a58f46911f16b4a5543d38dfe242a043c029010e0f4c44883dd073e0e6c4478c7f0bea18140e7870d11ae417c1228ffc911f17d400480150c0a073c05891fb0e1a223c4538f95048a3dca447c1cf20be3ff44478f4291230f4c1ed488f848a223a1e9c08703a607541e9838307a60f540e781910bea002400a86051a26347412288d721ba02c48fd88a70e1a223c79a469b8dfe30921e9c3d32b2e237a043c019225a0e7c1cd8009002a004c0438c9b021a1a6c5e788a511b63204446469b873e002400980870c0617d40e881cf043e088c44880c30dba1a6a64dcc9b016307440e780b099372f3c452875311b522461cf839b001200540e7834723f63aec7998c37111d221e0e981d5073a56e4adb838281d3224407488869163038c4584c9990fe220c3e287ed29ba0d741e348d1879a501c15088d0992b180c2fa83a519231a64adc4c8ba86653ea644c5fd001e465a455c3ad11a5039e07280e71155320e1228eac8f171cc47d240ed8f1603b2471c58f2985229e37f88e2911f238c44780e3114d32060718ea698ff1bfc46d49a5934a0f3263ec1d103a6549c367828498bb058c7234c37986a3db41218f8c986b09241238f68984b1bf44834bcf91ae01ec45242fb854e0bea23cc47926bd2e963279284968b07fc7874b3980fe01f44ef4b37926239b2596c289298a18322bcc01b06fe4e0c12e86d10af12b965ab89df199a25ea56cc00b00060222567c98f220d2b0609383250e320ec487e4abba86a))) (q (q (ReplayFast.packedGroup 6 0x459c6ea84b705a61c44021406380c23fac437801d1fb600947d98e4d0042459c6ea84b71fde1b7c31b406190de00747ed8e4d004a3ecc01091671baa12dc8e3873b238a3f547d18fef1e6e175c0bd855a80870b940534041803a3f6c31e81ba803f00747ed801f1f961b247c9401f9c9a008400e8fdb004a3ecc8b386bb1baa12dc0208fd50e723fac31b801f1fc100fe7c9801d1fb618ec0128fb31c9a00848b38dd5096e183c17f8fd5007e48b49188fcb00831aeca098fee807f18ec021885310b2473418d94211a0e13bc0ab855680433e4c42a87fb0ef200947d98e4d003a3f6c307928301723f9c77a931b1f7e0bfc021863b245a3f542068d071f9613bc0ab83f6803f1b147c9401d9c9a00fc7bf80251f6600747d1802108463efc7c9801f1ee218949764021803a3e8c01f8f7f0042103c7b88625043a3e4ca0592ad1fcd008601f8f7f0fde1ee48b3801d1f4600947d992fb043a3cdc8e28feb25ce3afc05f8f92803b00fc7bf8041004a3ecc0108d45081e3dc4031801d0f721ef48b3831b0ffa4b540308fd502ae05940af8f371ea60354430919d1f7e3fac8f890590c3216bc1fc92610892164c25c882880c700947d9842300c5007601f8f7f008200947d98021003a1fc43fb91cd0efa4b540308fd502ae057c0538f5310c23efc8f884ef2009007600e806380d23efa00ec40f1ee200fc7bf8041004a3ecc0108d471a9220cc40d91ff1ea609a417380630ffe1df496a801d00c23f5479b8157006603548ce8feb0c32498425b811305960b5c04e80a78d7e3bd204ec0510156029a031c03f1efe47fc174881b04d220cc2078f7123e241640318fe124be3f9ca058f9280c716bc02080251f6600840e48d450c2a579c1fc84a50b26112403187df0ef2457c96a84fe80c711242d78f53039e00947d983e11a8a12941fa85930fbe457c27f92011e6e034c019876500c602741f48ef481a7129c0698cd8881f103c01fc0251f6639347c9803f08461aca01fc4171e6e211410c8f711c9a086c7d18f9303a202fc75f803f0ef21ec4308886e807f02e401f86c08c2300947d9884504323dc47c98e4d0042086c3088fa280d301a47c94417804a3ecc4228e4d04363e8c7c982191ee2105c3da831b01723bd446b801d88460072437cfcb10de3932422ce4d108a3f2c437c0c51f250fde1fb8fee908b19c43708fee8d7f02e47c94025804a1afc7ed8837806a4a823f7c8371ee11b067a986b11de91afe0129301004a212c7f587391fa9103e41b8f7e804b00947c941bba3123dfa075c02301d502ae05581bb1455009643788d91dea21147ed8f37004e103c42a87b1004a1fbc75f823900621ca2207ce4d003e3dfc7ed88dd1f7e103c05f86c11d7e3f9c03586be91bb007c6aa8f7e881f10bc20748d981723932437d1ab1ee121167c992ff1d7e02fc72648379f26007e726801f11b23f6a359cfbf00d302e4437401f803e3ecc30e804100d23efc31e843b08d620dc42280c51fc209a47f386b31f95007e02080691f7e23647ed801f2482493c7f3931b1de9007e00f87b90f6200944358ebf252e3f8246cc8d901723bd246cc06911af4bbc7df486fa5de3bd241bc63d087621bc35a88d68c2321ac04792f31fc208e47f586dd1af243ca034ce4d018a3f2c03480bf1d7d01a600f806925fe3ecc30e86110f5e21ac8e58fe10472464a308c649009e1ad492081f91fce09a4a1640699fb6184472680bf00d118467ed842f1c9901a675f86110c92013c6a28e4d003e235c35a883710de3bd4134806b015601447a98da700d2018246bc01f0c221ebc42991cb053e1992469c003233121b62c786ff10da453a468c33d0e491fce01087f291970e2c8db48c5865e0752460c38b0fc61f94872879b0b9205740cf42e3890a0b8a12ac01b04a922fe1c3961e9153064c5fb48a7885a24c244ac4331c05223600d92d28bb3167c2ec463f8a9218fa445c39d29d9216e2cf95828e9b188490f42b986e60ae2284cb9b0a11181e1dd956282a3515c0a840f5874603d2300c38f0e990a7614e8dd68bfb0caca41457b8b5e216a231c39726d10dfe8c8946283d7187c0f542c780360b1a15cc37f0c0109be19789a484d70eb4b0e41d588c6170a0e9c6db07a2549a073c8f301ce074c1ce95b90c0617d434c88ff03a217f41dc954503aa1b447ba889483ab3e041388ef683a723cc0e981cf03aa56e413090d9074a242c03b86071175075607388f3124207541d381cf0d06074414a88fb071a16643a8888311b21fb41e4831f043d0756341826f03aa17f41d2826a83ab07540e9801911f600a44458383074a22a2137c2950af623f2135c3ab11760e2c0c5868303a2073ca1b8cf310ee220418f8771196e441c48582b905761f64135826f1fe61b447f8488b80fa1a4a3fcc31f287117f63418019225a074468c8d4d04e61b4465e40e781ce17f449046078b3a540c66345fd91e607447bd87f9268a0e7465c889a81cf23cc073888d0bfa066400481d3039e004c303836728a1181e2fe819903a2074c14286030bea073ca7482610d321b443698ed88bfb180c2fe85f503a2074c30281d5117606441d295b90d32222c1428cb90c0d222e45d83a52b721a0c1dd83bf11160e34453488b91162314460919b0b3252a43f2488d911a0c7cacb488d86662232073c8f303aa) (ReplayFast.packedGroup 6 0x172c2238801102a1de417387bd1286183c46a4447925e11744a6853508e6111a2d3c3e707c61fba26dc593129206646e0919109b6201c36088a1125e243429983310cc61bfc2d88605105a1d1226dcdc1073e16840cc83e307ca136c2ee85e10d82228449785a708e614d4302894310561dbc23780a1266e240226dd1911b821684955819908ba0f841f184db09b21b04450890d023a1bfc7b283d92101164e22e894c8987164c22d961b098518461f083e30f39117622e854d0a92149441486110c3224dc44c84471006189e40e84c08c33184441487ff08ba15342a4852507c20f9430c889d088e200c40586271166148403b859908b5189e1f083e500fa166c22d461988ba14942c986191042130230cc61110521ffc22e854d0a4a0f841f28805101e111c22d807700fa1484444461190521ffc22e854d0a9214941f083e5124e225c49585930c2213044568821104e1482260c3e107ce1302307c5b30c31117635989230b6a0f8449e860f0b42148475585db00ee1d542398807125e117433183930f6224342a391051141183e1f0893d125e20cc3aa8627105220ec30788bc907722e41f083e51bb920ce7eb8fb5265a46d47ee84431c9d20a649e848d08f624a23f8c5470fe11ec61f083e30f61209e407807708b5201e3aa89548fff1acc491471187ce0f8c38847798ef22532359c6b3127916be1f383e50ffe16bc3ed880084eb43a43cd910704ea43e23ffc3e107c6198c23f8444807f16d401f47df8052161a3dec8a11286245c49793f3077a25342d783e707c60f9429a844710022054412846f13d613f23d9c413233217b400184028f2f01648cb46bf8ece4c24aeb46b38d7e1ef43cb892f0d66488c4a689430a6611d47e146b388e623544a183ad0d651afe3ef892f0a8e1e5c3de85b70fbe33ec4508473125e1afc3ff8533116e45fc3d947ff837e04d491e84a90ffb580c28d47df925e1e5c3de87df117a250c99488f522fe1fc445047bd8f7a25221fcc3a521ae020c1e7808507f11ef63de860c8ff710041ff800325c11fde1f083e726a61c148ec47f180be391a3dec7ad12911ece4769329127d1ace04c86b28f5b14f449747978f661fc445e85a10f7a253449785250a9e22843d6833311aa16dc2468447100e1e5c9a3817302320384b1181c08fe31f7c49747ef89e24c2a3efc48d0d7d111e1f083e300be111a3e3c5ef08991ef62a487b38a4a18344a447b19f563f3c93e8fb88f5b16c4302811719bd1e7633184448f2b0ccc65f8795268d1e3600284028f0f234c200460f87c20f94307477d86662aaa363c7030d8d1de648b87658e4a034a39fc3292af91c46278882709f9118643f880f08c118462ce83e107ce1bf43088d508d831b0446a46c98eaa548a362c5b70b42177a360c3f511791afe1f083e526d6166c6dd46b387c60f942d9918d036d1ac60c683e707ca15ac3d681b48d3f0424876463b8fc60cccad34637831a0f9c1f285b10a6e1e1c41386048c630a842cc8687107518a637e8bb2898f0f841f383e50b2a1bf426346278b3a1664457461987c60f9404c846e8c2b1a1ca1b4611a6721e72307c6871b9518361f083e70dfa16548ec8cc889831bf42ca84c08c0b0f9c1f1811d09f9180e1cd91ee8beb0bdc36145eb83c619a41144585a2c631fa286c5452b8914261178369055e097c89584ff805e005a27ac4f52136108c85944f5887610bc841427b903209ea17dcf21181a0bea278c3e507ce1e1a25ec3bb253d12e622481b70f4e1eac40587850ede116c064842308dd129e194832b064a261204ec38d287e526a009c0130139126e027841f10e649243d9446b805a54c408744658b6e04f40e044558b8e17142d6853b1531114e148822b28961f1c231441789ea13c47ad440f802e043408980832abd10361d281aa88173d6c7af84f11eb9101e138804703ed002600486b087f300243c643f7801216121fac00910a10fa6004950887a700248c7438180120fa218dc0090c6103d600480f4827b002409e4131801204c2178c0090c4d0ba6004860c85b300242f542d780121422169c00909350b2e004846483a700242054145801205120e8c009080d073e00483808393002425e40e780120bc200bc009002d021e2b681c080c3163c2a085ab08fa4aca00ac5bb294d002646f8015010e039c030919100120cdc490889f122a19144a340e78bea181438683d30c0617d40e78f911ede039c12282390d3e3f7a0ddc5a12741021e0438c95010e08e4073839d2b72347c7ca81d3110d005646f81d1039e0054043839d047256e40738d1f1f2a221c1e882210db6226a00ac8bb0376005449041bb839e1d6c7ca8f7301ce090c122869281a71c6400e40ab8b6e35dc2a786e119f5029e4708f0c813b114c7584013a712114c22a400f866634a2004c5f50012003c30280130e1618a445540698b1e4342031c58f26aa4d4a030c3a31121010e19791da8083163c41d403f8952152428e402583c64d0a00fc4ed230d007600e8fdb004a3ecc00f843b1c99008670981c0803f39340128fb3003a3f6c307802122ce375425b803f1f7e007c43780410cca216418d80431f461cfc16c8fd51fde3d4c2eb850c808700fc7df8041004a3ecc00e8fdb00c63f840218f7108d63e4a021c03f1f7e00947d9801d1fb639340308feb0042)) (q (ReplayFast.packedGroup 6 0x1d144be89a127ce01a44bb883f21d244e489083a1130d1d162c7944d0fd6204486889a08e23189c3888a290e7a319c034883f0f3644e49fb83a117cd0b5e1d082d703be1a549a1473d8b1e30b45d8944d0fd62044395d0d118cd1c6e14a8bb08e2318dc51446278c4e31d2360cc010e4a1acea71801c8d6344e441f80688ccb4f8c57d8b408c6f319c9f38b5c8c4f16bc4d6858f0772151462d84910b8e20fc874914f17ce437457c4619890a319a307d14f16350d9624c849118b109de13b83648b5f16bc30789ab18562a6c0338be5075a58343f190e528a63192308c32728b9183e2c78a9d0c1e57bc633460f985a16be2d78c748bcb019c5f286ff18e62d64344829f22ed16be2d78a9d0bca26b2306d12117cd18168a789f28bd344e441f45af935a2a745d885af111d179e37f8bd68bcb2be42c785452bb222c4601883f067643a48a794d717cd16be872883d1161169e8a78b6a80871bfc0214597877e24940e0812b05d105462d0844b079e00b42c941058746112c2d0935b020a164ca3481512545164e1de846500d643fa284c2d30a1115ae1da833b262d14363eb91c084cb0e840ef82a904c913c60ef943289830ccc2864445866607521f3d34122c6236a1f2c7e3107a21dc1e488a50e7a31fa1acc3ad051e56b48df431b85960122126c7551a5d062e03b824c810f021c1ac8923071611142c8818b07ce0f9449e84c106361112260c7db0f3220f443b8cc712c217121acc4c109e223546c8894d06b2021c222859103160f9c1f2852f258d130622284c1088a021c2c883e707ca062c18d92c689e311142d680870b22062c1f383e5073215ac3e084f10f46220441f81a10b8a258449e435986b2111227ec3ab2a59132607183312221131e41184c885eb0eb4abe408785ea021c4a841c5823653520a2c5b9028a0712162d1150589021e04388bc89874be4048446183520d9c9f54087810e1184260c5450a82225a05ec5ad0b1e0e341d685c5079602f40db4461810e118429d894888c3370449181a9070a03f42c7852507ce0f94230818d0b5a0eb435887db02321f8cac9818088c306a41b3846127d623521acc5a906b11186297894c88bb04e40bf43e3a526170a0d6c54b2691021e04388bd035a25321f0c5ab229906b622281ad11aa16e41f089230a522524260881d107e171c248893c87c318341f08949232224321f0c58f0bd2179c2f286ff0e560cbc8a7809d0e36584443e888110621db440888570e8a171c24a866486b316ac49f431b8b56250a0d6c5ad0985041e2d5846e810f22f40438359020e06b42d4859707c20f9418d891b092216fc8de883f11ca202c1d293c508b50c6e2d483e707c6229418d883d107e209487484fb0e6231fa0d6c10706b2165c17a893905ea247c22e89450b4606b4230869122fe23ba230c3e107ca1184aa941ad85ea01dc03f81ad074a23ba083c3590b2e0bd41f083e52bea01dc0838939098e181422d44c785ea37042c98944820f0d64afa8dc10b2e041c2cb84fd098e121449944c78b520f9c1f284c70b5e231a263d2ab0ada0f8c1f284c7077243bc08c8093192e24ca27ec5a90b4e57d2083c5a900ee0f841f383e307ca24dc248845b101220943ed84fd031a0464083460588f625021acc0fb01fa0bd41ac80fd01f2165c1f083e707ca16a496384011a450d661ac89448b5f063496245a789220f841f280770b4d165e17a858f0b3224e21acc3591211164e406881f0981136e09884c6898706341f283e70b1e4b1a223c3bf05d206f21acc5950fed021e450808711790c6e1f383e50b860c6c41e83590fb5021e2c984450b52111c277808712460f841f383e50b1e0e34963831b09b6348c698815b09b2339a1afc58f1936453a18dc3e707ca07541af92c6810f0e7c08e8119010e0f3c2d18107898e2332043c11d0b520f841f28087119a231c2d1858d22ba01dc26185a6810f046408e8087023e4aa42cb831b1291021e1cf8107005a23340d583b9010d169e2e192f908b5165e08c800d00aa014c2cb8113231624422cbc3e107c63e9c26c8fb88b2711142d483e307ce13f48af88410b86163449e4553839e11b2294c39f07720fda26dc2f50aa634c2263c3b9010e4aaa261c2f5119e11dc464444785ea25442d484470ca5117617a860d123d111e313883e888b254417ac44705ea20a43ff8445117a168429092ab00ee038449e83e107ce0f9426144478f5a111217ac59308ba16c4263852905ea047445042f58ffe117426385b10a52049c48b83b5023211142cb818b088e0cf417a836909b60c5a294c4450b2e062c38844c78a56111222ec445098e230c295845c898f111429488d508bb20a43ff844507c60f9486f95eb0126046464b8942888f20a426387ff088a11744a6892f117a201c294933d088e1842263c7ff088a06642d092ab01c2164c360818d0b62131a26dc7150b4d111e8748802888b1acc49184db129222f42cf8445088e153c4508525031624bc22e894d0b3a18dc46a8cdb0c0a2552223c18b125e11744a685e1100e250c299859d0b5d111622e894d125e14cc22388a10a9e11cc0c5859d088a23546bb88070c0b16bc4a1444588ba2534497853307c20f9c1f183e50b621c442d387db024e200448b8611088a0cf4403873520ed111e22387f1125d111e22e815708e6) (ReplayFast.packedGroup 6 0x1df21fccc2d000209dc30186c1010e28a49e583f922fe16143b98bb28d831b0403c8a288c0730b4301879d0efb51c462d4603985a09dc000860314511cf62a78cfa8c071cf454e860321ce1eb239ed3cb0f3a16dc9a8873d0b0a1dcc8ed804306522eea39ec1a927a618de1b394948b0b16542cc8c4e85b3127c36242bf89261ec213bc2bf078609da15fcc75185a0e342c782bf2b32021c30c91b8857f30b439e800105b228a415f863685b31b042c782d922fe1cac2c2877397ce1c1463642bf8b1e28a463390d1107e21243cd90e922721fb48838c7f07420f3415f8be68ee319a4a00473d8e7a31d2187c3a5061d1b066338b5d2652316a2f3cb5d18b64f045d844db8b562f9cad4806318d90d962d393b701f6020c26d4277800209dc616836500ce2f942f38b590d8253d451346c1ab221b022f3c36500020e743b9436580020d942f3860f8b1e0edc897872b107e1e6c874860527c6183a332c08d0e1e3b422f3c3b71b8244bc011c0230cc90d961b280010bce18641ce93b50ee256642c787d70bd217123b8d3b5045e0e741db9525277a4b2c7c386df0bca51048ac45e7a76a0e741db8d2f0b4e56449de86650bca3e1c24885e68bcb08bc36c86df28da097c2f681f086cb00041b28c730bca019c5f286ff073a19945139139224221944408771198e01dc8ac86831886125c36646659b821df21b2d52f06ca19923ebc58f138645c430246658d3a12847e3866518b21a445ad47c1a1a245f4a3a47958b1e1714388d16306c11bee2c78a9d17ce53fc44744538f36438a13bc0010df6114c13b87950e222ebc62b8a2715360ecc1cc925918c91c463888c5a8f2b09dc0008dc1075e019ca59877d8d423e423b1c39707cd0ebe2c78dc1153a2ec404b83b32b52503213bc0010ec609dc0338c57144e551c5f2427784ee02343878eac84ef0ee41ce9525259644bc62d8d1b09223e1c36c8f8f176228a46018be7073201f457d87d7075e0a9c3b882768ec71d8c0004773a5961b023b1cdc1077244bc3a2c6a100463e42388c491153a28a45d8807d012e1f5a387c70f00fe01f44ed470f968201ec50b4453982a30ac2488b8508a61c3c502445388a62cac248858f22fe308c2e3883f108643a43c2914f178e4edc03b94b51839114e2298c1c8e1f01f43eb809b18391c1e2d68773111d1bee3ab87448ccb1a742d78fc68c7703ec0c045af8d0e1a245a045a781f20214afa4111813216cc90b4001935a000408883f998b6470c5ae4095812a2a721abc3a91805029e3a38f1a800304440008087153a029c31d41fd814e2a72066c09908f612e2053d0e5012b514c6334087875a2a72000c001022216bc0438079145202541d48af918064c9c5bc8be6812b1df462d40878b5e00041ab80798b420fe2000c1110b5e000403c86650f3e1e6c40787e5010e51345cc408789fa2e84a258b0c80f316bc088800100f2025414a80cd052a470c52680a716910196043806482e7021c0fe410b810e1bea082c087109903b6043876280f3000462d85992386276c58683ab052a010c0828b1a8003000462d859d03320e349b5807d0f3e1e8c407888309fa2e84a2493410d0643e42d38ba90dee042c56140018002025414a8079019b2a2c0538c4a812b1c441c68a591742514c199930e80f30a54a2687e30fd243943c280950c0601e204ac9c3014e287a03cc5990e221fc4199957d008601dc54b870714c900063878bb10002316a011c6fd18d90006043944d0fce1e4c3f487850b320a545d987c1116a284419980430dfa017c3ca848d02e61fbc06680d1004601e404a80ed00011f0686b80770fde3112388c3ad07562962387c3ab075227a45bb83a502a109f604d86a504f9044608889ac8d9701f43d841118e2204446164603976246fc6334111945216bc1ab87550c0604449938bd707364cda088c3570b5e28a4301875515f61e643cf880f02222a743fb90e50e1e1f02088cafb0f3e203c03e83b70eaa16dcaf581192a464cdc889808d07360c7c36580e31d4e2b3c088852526611b2e5ed944b1635180e62d875515f61e6487286031bd22a745ae86cb0e1f0e743808af88c0701f43aa81930b6e0ee486f95eb2a460234659945b000a01c4a2b86030e1e3a9c0718be68fef319ca258b5c8f83300ca3a8c668d971f0436585b317422fec1d9941a8fe32964a5a8a908d9752ac8e08b768027004c9c44357945231dca7b8c5a84fb1a1c249829921d61b2c1ab835504f9042e1d093f503be042c90547ef80be269a3ebd0d3198d1c462d78711185a1f5c12680ad0eaa2a743e08ef68faf16bc3eb8a9d0a420edc03b8c7718b6319c2cc86870b660264994944916ba2024117881500921a8c23c47d7953a02b40578c3b1de21f0604b809917411ef6984876710f51ec604b80cb0f021e0c872880b267e52aa388c7110b5d1de61d181508e230fd461644878d4a026c24346278b3a3c822d7cc75135a1c442d786270c321de23d6d44d17611de63bc87ad16ba0efc2c78193074a08bc395883f109243a43f6955323361a0c895934515f2300c04283830efe0abc17447ad871a163c38d8bb118ce0eac423479d87562ec2313c6271859029611783a5077e064c5cd946129120b2c1448b2d014a028ca52857101e91de614d84c08e8b02bc61d8fe88e23189c388899312be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc8d793430da2012209fc22f073a178c76286d1042e097a052c899106244cc46483b7045e0e7477682e919aa04fc86e80a5058e525ca308b9b235e1b4434a86db01ce00c47bd865d0bf62b9a09fc5b9076e070409f8eed038644cc117839d07860d3c1e986d11ef61a743e747ef845e0e743f746af8d5e1ab43ab46af876e08bc1ce91e707061abc3689344919b01448c148c9803232c4463c68328851f3e35d822f04d208e410b93430dbe359c7c38f6b0f9e3ea2284c2b104161422461c2c704b922f630f95009177267c54695d917f122662dd849d113122ce6ac89d4913320c445980ad0772226245cc5f1228922de9078130916b1a8433948b38b7622c624e8eea915f12bc39148ad8a8a259a455d1892c021fde11387f7043d2286113821f0c4a494244fd1d51f89227694b8fa891373bcc7c880b91c9522662dc8918912f02b477547efa2b21fbc12f409b8136215e04b885681372a5404d8a5c828b0044003954102892246a8282628de70e0c37995110a391f2e2c087ca911b4bdc28c488982be38ba443c053044d21ce117839d26ea45620a9c1531c5e38fc0b48e4690df16043794865832a468242cc09b151d18ae131862b04b91036254840c8de715fc379838280eb005c098807490af02645d347cb895e1bcc3e580e690ab110c21b8e6e90a702843d6485190864342402c851100a29da428c0990136295213bc22f07424b7c12f94970dc62b640f48276909b0e840ef833728f252bc42248478c9a4592422c3a1282120ee254851900b248ea419c5bb0eb520c62dd875b105b16ec24e869d1f9920ae2a2899e905357bc5114827875229c2411ccc9151d20861508295176d207e14a89ec903b14ec50e446f8b56112423b846e901b0a54a0f48098a822a0a403c29514b9201604b8b8090071d6c7f648018dfe2f8a3ffd30304c11ff609a85b90ffa48ba3fbc6250cd51fc614a8baa8fdf00bc90145fb9c22382c2fd47e7832a500a3ebc03502fd1ec61d283ce8f5b16b4abc4745812e02645cf472b8cfa129e039844c82930524253872a8293129c3a241418292050400b47ab869a3e923cec1df21b11dbe2d68a868e8b0ccc19789828e57262c1988bb88e371bfc37e8bc48d730e940c883830f9608bc35c46fb8df64a2a387c56f25c51bee9bc86768d830aa418e46b19842026c5c544c58dfa131227ac4f51cf11a7624a8485092230ca30cc22f0c311a2e25786f48ccb004425893248c330e945c9460f810612822f2c22f222e183ca4485e48c1f0d140ef93d4817b21dc440888321ca20443f680bc8c1b21243f69512894304e42504131810604c2302c53b0a8a26a2301c3871189179e60c858d229e2f2a2f2c083002d10361d2856f096210341e78085022516fe22685ff0bee1c8a174c5b9077e43bc0e0813f05d116be24284911821161629d8a788acb162c2c68a888a7304e49b844f185a64d12247c53b091d136e2448538894304bc00b448f891e163437e8687239e21f443f8881103e203c40885bf0ace159422f93a9259912662d5847700c511e61918c80888f015400b43f9874a4e421d7c305014e0b2c14241c5876207121b2c00d0006044a1abc1591e7509de4468286849f12142e341d18a762d42098c085002d04ae1c484990b1a01fc34581311b1a159c22f88130fda1f240954131871220fc42487c30fda04ae095835d2ba904ae03f868b049d021e3f6954c804716ac04d86a508f10006011800101de021c09581310046021c5ae829f18ed06661a39112825704ac5ae409587764e9a043c001010e0e740e880ef00460004043809502631d549978af8812b2ec414c8c76810f09dc616813114522be404380950f4e32ec87481df0c1904c600080ef03320efc6849351185a09dc00e8a2906ae04c462d4277833203bc00093cb00f245fc3b98585185a526c43b90e5010e0252098c59d26d62aac3d187311106526a077cc75000203bc09885e70c1e0e7c0e8d3bd15f104c663a81d101de000413b93b5073a319c358813084ef0744077800115f21b0454e8bb11452223c37d84f10f4d074663a800101de18642d395911b820e740e883b7276a4d9c9de87730d423f240fec5e50941074607781d1000203bc30c8dc106ca136c63341d1875e0002077c0ef00460744616829b149a2d645a4858f2bdd07460cc80ef185a0e340e88af71536315c1d6806717ca31942d9809928a61eac872876f0fc611c4351953d18020c841e441d1985a03bc2c780872b3218642e281fd107903be0778c751452163c395883f0f362bec62d41318b1e287c302916321a103be01180ef02570a6c61640ef800206645ae8021877e08bc1d2830f0042111c1748131290a43ba010c12b01de00820ccc0230e3630b2011c27707f2008c0cc8603076e07443aa95230cc90746011819903a2023434e85af18b237a45ad45af83321c3c2d78ece83a30fe430183b70046066413b8001073a08bc9da9133296e4ef436587450a9e1e7456c899500d6480c0e895bc8f3b08bc1ce915904ba18ac63d92d109d11df656c90148d974c84a75460384ee0fe430187551f29180e01186cb18ee180c2498c5a8d97179c1fc80010d8344c457c46038b3a2ec462d8a9d0d0e1b2a011ca2904ee0fe400093cb1b82008a1fcc277000230b41fc8603010e1df2301d35106ae) (ReplayFast.packedGroup 6 0x2d1c9f38c4c8047008c2dc80a5001e2d1c415858f072e171c41f879b21d24f7c9a08a1b0a523152011c48f001f003c0119329001e268a011c0a512f5003e34e83f7001e1634011810508de0e2414d812b180e0ea48dc85ab18d511be052858d16c60a8444f87eb1022120c5a741058b1a53240498105053601fc09580cb18d61e144284105814a2d8c15084c08047008c00780a507ee1aec082838d115a20b2082c58d04d25324049882d0b56434441e883f10862054874878508e211bc320810505365112082c8f12aa6526c34686850d4e217437c810487ef1a7448b800f004602942dc83f7166214a42a28b57169e126458f897f157122b62d588cd115a21241d483272871003e472800f12cd23a614d838911d1239600780a50b5a25ec46dc4910f2923061a094ec8c571ab4a5d45e783fe0892138c6871699003e138800f107e43a4052891a82d30eec8f7400f8b7618ac00780a50b1a1d6c2a28fd702d246442ad416990921fb441f90e902d2179a315c69d107a43942d691c1014a18ac456c795164d18ae2c6883f21d2436c488400f801e09c631585ad092222b2007c0a5107e1e6c48588490fda20fc3cd883d21ca029413883ad0b92236c00789de84e309c441f879b014a2352138c4910b5a20fc05288ed21b609c2139c58d117609ca106c20d050d22b645685c68f6f2194207479983fe4a1c3bf413f803604fa0b4c3ad2c1a16b44728b1e82c70e2c0b488c1280e1e640b187b682d3433c1c588c102d2501a489c9bf1bd2292246ac8d5141524461b0914f163d23ce36c828691db20f441f90e50f364704488462b8b1a56ba1d7c22f235e45bc315801b075d1f862c688110fc24eaa46bc3e1152922ee23b8a948f4316ac5a7475d82360cac3ae448b9b1202043d0402380462e742c7848a9063164450d448b9062008c2458a8d0b72029445d8529189a2d1c62a85ab0ec522ee01180a5189a2d1c1718a1a8c0b0d04113448f8b1e20ac54685ad1176170c41f90e92786436c5ec448b80460ecc4768c4c804723cc01183f780fe05162c688d68047008c0a280a5106225cc58894f70d0e275caed883f21d24f0c8e78b010dee1bf45518b0b068212a42d181091c45008e4188145278202942c6870707ee008c4b285b90a52151429d897480470fdc1cf80230b7214a45b1848f16ad008e2e3883d102a16343838a51004629221fbc3f7091653dc2a28978891715144ad43f78b8e20fc421879b10ce2bec4ee82990d0e122c4ec4145814a05145899329174d085603f95a2828b20c448b8145042a0fdc2dc85290c090fde05289190b56233441e90e5237e22b210ac39f014a0fdc1dc85b9299607049f99469122615bc10a43f7814a247a0a2c525122e029448f85b91062532c25183b9028a0e7c0c880a507ee5254a2d94692bea01c42b8811305924c5a48fc5c7107e43a441e90e5123246fc48dc36114a524662c6870727822922489cfc31fae3de47c486d91225245e052808d0b76127459c8eb4922b16ac40c88cc84e723742e24271a1d21e6c138836113bd09c66c4907d163d03a613880e91e0209cc77c491384e63f42488c9ff1b122c9a486ca23237e271a485ca531b12271a484c29105322d8a483c5ab119924165bd95d914b909c6822900d04e23c5a480c981134646fc4b3435b82b64af203ac35b00e923062c888c0919b16349644173809605ca357c6af119922de1d288b689930e44264463b868618ea1fcc34507f1218e293886288cb0ef4232452d8a5a2bc2413c3ad104d23fe052800091fb08bc3bf48fb87762d12461d133045e0edc8b7839d118508ee197823a91f30e2464c4741875a2aea0b9c64702e5186e1958740804f009c30d43e987420fa247ac3ab075a2972479c48908ee30f2477c58f11d523b65ce882b01425032475c38d03a923961c484458a8a1112470c3ab1739237e2c8838b03a9233e19388ce91bb16ac54a48db8716433c0ad940680830eac0204233846208cc22648538766214a46ccb9d23862c4a46bc79506c21a442b3932291ab36245984041851e1a4402048d387560a3c98a48cf871653e2260c4c112f523364668b89053e2c0a466c29905222cba463d5c92b962e2a457c4c1133d227e4bd90cd164d22665c58b3127823062416cb4f238631323e7d1c3163d1abe150829505362c4234ac0bf1c7d04fe117813e83e308bc0f8946c8beb0064463916e88a743a422945798c9e1462229d36f08a508568b682148a1346ac6b3825e86af191c2fa431b86ae3d82052c0a510590bde4ea82f7198d0c06457851e85ef2bac03e89d4858f0ed405342a39e0a39740598ecc83fb0d1c113413f841214240c48382814b226409f8831296e029209fc8311132232405293b51b220edc117839d0b764ef409f955b23c221cc02486af056a17c48a081f183e21b4412f413f873a4ef49da822f076e265400181fd1dd502964188899076e08bc1ce85bb1192029489993f321b60cec66a813f2ab647842bc887306060ebc024801d0d2e1b6436a94eb0d3a227a09fc5e31d8a0c0435740a59062226446483b7045e0e742dd9133014a1a743ab813f058e51845cd831b235d04fe35d9133076e08bc134839d078608e41a7813f2ab647842bc8383119a544400e8695042e3dec36886d907a63e1c7a68f7700760a8c17b92088d2b)) (q (ReplayFast.packedGroup 6 0x113ea5c8a0b074606a460c8c2909224f0422788ff1661214e37e89ce90a31c645fe484d8d4a3082422c0d3132d210e248844e905b1a34069882d132d20c699e898c905b0ee486e89708f930ca43e4481381a626223fec725003a2dec38c8bb08fbb14bc1f047d396ba1c6459347d18b56288a359c489141d1a363598b6f0d66236447f85a907421a344f7838d07ce2eb40d487cd81a62602346c52f0742338c41f88490fda57b45648b7b03be1a323e4c71919511e6629780008e87150429d8c408d8f128c39446b3852a0f0c00a42f78b76266417b466188a620fa2a1c59111950b0e2a1890e847f0a9c1c787e5047e1f44161423f8fc61f943ec90e9047d181e21e86068c2b0da4958443d887a215415f443d886210f421f8e728c233cbc79281611c5d181e7388e868a1b00d420144f186e60de419f831285ab061416a817e84ab09548cb44459b3e08a20b7c0e302de1814222878e898b470428695e90f4e1cbc3e884c889730ea430844638e4a1acc602431d87761e62145c7cd063908c619c879d03be21140dcc28b046203c208bd4b1022e06e21d7c7fd037d0d8e078817c83030aa45d140ff8aa20602078c0f101fe005a174c33f2a2d0736252852b0d8d072e0e581cd0fb10b1e4ab812712b908ae25284c483d307a400b41c388921664348829b00fe512c3ee881306c61f2423141a1895215242cf85b70386249405182e9039e4d2c2a94111822226bc30a822b03421d549b342638bea08bc1db839d075e0b1c3be80490c0e1ab427841a18342267a0ebc7552a4906860eb839d0eaa5494a91837312c624042cd87a707321e6c87481a100ee4db413141d78eaa548c1d381d6891716649bf41d78a4201dc1fa81d70136268c2cc847b0b6612e44cd422b8c2a26bc088899f045609343aa9337073625ec4b189890d221d0a115c99f0916075c115448b835e08ac29089a3013601dc245897b130211ec2d983a705224472115c97b1302258c1ca86910455122e3aa916a845708ac148848a8c2b26bc08886610c2a265c3e9899e9057469c4b547d38b32268c3e9896700f2258c9b5879b0f461f9444195ed224226444b88b7913111f4e5128ca30f4e43944c490e90fc6526caa995a70dee1a0c18f8cd312e118564cf8997135e19844c085990756185414a85a1074a18a402183cf135204244c446618cc2267a3b7c36b046a51aa330c661132d0a5e14b84128ea7194414345e38bc60124aad88728e8702043a94693803a44947e987331fb1050e28d851f095e44dc0a14615932e13f44b142bfa10e42d421c8e88852f197c12a42939cfa381c59b42558caa46241434111935e267c14b89b102220954290933300ee03841cf86870b3225ec1cb836110fe1f141498981076e47dc18f89710ad643744c8937f131109564bd8de912c504464cf89b1022209540ebc3f512cd044608886870b320954290807713020a6415f41118222259c1fa81d6822308bc1db86870b3253dc4b1852100ee06bc02489a30d46044212ad4f712c5075e899831f045e0edc3438019073a258c1cc86150d2621f403b87d322b2230c12e898903ae095437f913c8c630344032461b8dee1a7a14bc61b135e265c4cf89b1071a4ecc44187ed052e260431883ad12ce01e4330d1c312f5190609890d68c37267c4b194f7136118164158f208a63213479044458abe44021efc71910d90cae2c7955283eb570c9e7814c81a7163c069416387621c641ef40d382c6034c01181f518b61dbc41f90e906be33245ec919118a907d60698c190046034c62d876f10821db40fa8bd902c6464462a86fd0c36436c5fc41f58046034c1af8c5a82c7034c418802301a607d450d838d02c6316c2d4876f107e21243cd90e90fda56ec7908a8d17b2554c4b78bf9055201dc1998445079a23841238641168d07d6069883101a620b44218c1903ea286a17ec235002d07d63b788410eda20fc874879b107a1f54298910721f2038437b919f17f2047c38c832b05fa1d0c0fa86610c0a2baa426c0e30662263a421c76f107e1e6c50d8f2117b120b601180d318b520ae071898e8f2b047c08e8a6a8edf16a44514765866e5192346c2a90d191be61aa87768d4f11dc429468da1d21e6ca2a4685846a05a2320c3a1045e52fc45445fd8dee31fa16fc37906d60b7a069c02301a6000429885bb0eb60bda1fbc86502250bde2ac8fd681a7008c17b80010046124406990db0e4a0fdc1dc90dd0b8300742a2c71915b90fde298858d089e15141a094d7120a0fdc8c88a988a8b28f4aec8adc81a7151439280d306be2efa2a2c56b06be2b5217bc02305ee2ce424885451452277c2d487948a8b57dc66342f78bfa163447f8531092216a42e0883f0f3616ec3ab8545246e0bda2fec58d11fe14c424885a90b8221043c9883f0f36008c2a286410e4a2bec4ff87190bfa0cac07082f7246e0d0483886df1089190647f858d0a6212442d485c1107e1e6c2a290e9073a0cd415488b3109a48fc34186f70e95151657d852d86be27da260c76517f912663b28a70891f2f7c2968c6289071c940698bf288e3047c08e8a7088df0dc46ac43f78766239a1adc5ab0edd07561d68a8c80470294011800f168e1a7414d88ae8047008c0078c1882c70e2c2c885ad075a058c2e181d506b60942095d2fd2bf1008e34e8022820b) (ReplayFast.packedGroup 6 0xce42af806912262a1a127d5a50b0a1aa441141ad8b5601040c083430b7606b4127804103020ce41a1831f0be5093e2d5804103020d0c18f8363145e1aac34293b700ee093c5228a750d6312440a246ab808216ec0d64685808206041a18363145e0c7c34293dd06c6093a342ca2f10ba170c42487ed079a1a122d5c04103020d0c19c831f06c61e642d546859372291232ac48501321eb229dc53b17dd17ce2c785ad0b8620f441f90e521d217cc1aac87d25d651d41aa934117dd17ce2d683ad11d516f60189378849f093c1e645ab8b1e0004acc85c3107a212487287ed0b562b5c9fe8a348b570f34517940727fa0e24553418186c601040c0818701f643dc2dd85bd1fae16ac24288a88b7b535c3ad45abab9e14ec55c93e5139d157e42487ed107a4394ada44fb855204dc17080f084d70144a6941818a4a0d8ca6b818104d5113ead8866e84d701042dd875b1f4a28cc135817d0232163c12883b115b909ae2d68041020603ec2c785c3107e212487487ed2ada09ac27d4181a9ae0602170c1970d09060602082a9077614941b185bb0eb6393c0c081030a960b840be95991e3a3ed408c8fc10846163c2e1883d21ca113a0c0c041030214941b1858f0b761d6c7ca8a2f0b5a170c41f90e913aa4cf457a4155a76e570c9e7815485c3135c170444f946e172456f43799f4a1cc47f64363889e0efc0208363074606a49f580010b761d6c99593eb0b7615421b1c04106f20aa40998339026e4fbc051836286f30efc02093eb06f200022aac8d5183113ee5548aa72bda2722227c3bf225e01021bcc725003a1c6422789fe86370eec10486c0860f29144368a7885fb16ac52442e19b7a136417042939cfa0a4c70388a70be50bde8ca928485e30c6c27d415b82b62222020c04109de0bf417b41e78c560e8c0f3828305121aac183870905e10c0686d875a85fb20cc15b809f01a625fc4b842cd85fa265211bc23705110836356820c83cf0de40f382b8858f0cdca8b4123a51e048c14342a58602146a136c39b11810106011804082470a0c8a0913f0caa0ae204fc09f21b6034c00784ef0cc20b8c0a789670766163c1528123096e09b2152c4ef0b7646442aa82cd1e9e049c4c8426d84da049c6414163a7fa049c872883d269e530c2af85bd02c509b6449895d0a5e163c3fc412389de0b34091858f04a220fc163812721d220c2091c5a909de0b34452409f8cc2003c069884505c6259c04f85a9071a0f9c4d4409f871a163c25b818d075616a42978c9f298623bc35893e104a21bdc41f831f051e09b404f81230f3637643b48065054a48544ad923f12b1003e00780008083034c4d6400f8082003c40c44538f9a277a007c66105c60f240528453014a003c6e088a3107e43a448d48a38b1a124422a4819804619844598041014a206450d85ad29561e9c3cd93f1168d206605285ad1b822d1c3b18c548f9b1a345ab46a7894205f2004c009030913766e084dd07ce2a22020c0410001114e5298de9138d0f262c683c88083010422986610b5a0e3449644538046114c2c780410e0e306433086a7096e0ecc0ab8a01123a1f343fcc3990b5a503412885c31032067a383c8690045114e330845300811a361cc83e688a7163c60588a287931244383404185c6198434688af116601041d583c90a8226ec13983a1071a20fc42487f908a50f261d0838d0756271c46183c9063e114c41f88bb0b8d230e3f287eb1b6e55d2020c04114a522ce1718a8c8c63237c18f8630915f008c434858f07560294ac28f0d0fd6204445780410922208c2e348af8c522a22456c0a1169d22a629d8c6291470ecc44fd40d0142308243ecc1b0ec62ca2411c53b1495093e3f287eb21d22044127882290db0e5c9ee83e690bb16442c589c0908750142e4482da71e077c11481eb24b51f362a08c088d1b0b8c53f466187ca2dba318c3a10cc222921f2c3e5105a0b8c3e683e514ba18c46e0868d13ae210c2a08b0490870e642d6858f0b8620fc3cd8777160d1a3652e86310d1a210c29281030686528437b9487235613a2421c5ad27d11a366e08a5d0b5a163c34689e50b851a366e0839b0b1e20f441f90e521d2574c37b935d13c251d44f346318b5a18c4585853b07ce0d549758b088c6316b41cb83e711b62e5a1f2c2e314ba18c41f2854117290f961c685ad075a0f9487285c9036e0f9c2c7818d0f9a055c2e188ef107e0c7c194879b21d237640cf8c7f0dee27bc1d180fb271a21a45ba46318c6215045be463191ee0b8c3e68a5d0b5a163c0ab85c3107e1e6c874863113c60e6487c933d0dee2e0c34683a126ba2dc41d88251033e5032346cb031bd22dfa318c8690d1a2e0c47f884316fd067e0228631033d215609383ea905b029486d87fc8fbb0e341f3468d94aa16b434646b18b1e57ea346cb832ae20f9a171c68d05c61ac45b794b917151ac617187cc8ad317e4a7942e38ad20b8c34686b1179644c456a46b18ad20b8c3588d91163e2f9c5ef87dd17b12096a3980c28d630b8c3468bca8ad30b8c409431b863605940af8f2689f738dc735815b1c65079e0f3956e85c720b434694b905c5113e2d4852f27d21f4a171c2e3089e23fc2c894c3107e20f41d08c210d6213ec5f982a90672356227dc825102a14bc38c8c0f081215ec2b484fa85c7113c59882e31841))) (q (q (ReplayFast.packedGroup 6 0x72e9e185410ed5019603280a18aaa306448a8c2080cb019403188f50142164410a85ad0396075430685c5120e12245c7894f166907562c88c39189a0c1c5ce41cb802a09bc33040a1802a1f4405089c68303163c00a81cb0302244c949890683032a041ad81810a824ffa0e5c2eb136d070e2c789c72b761e6c3f2883f038609cc0ea95128387297c4838a6080cb0a3c0e5824b047a01940e1423d875a093c2a0823d1871093e2c883ad0b5a170c46f8251107e0c8408c879b1b120ba2125c015163e092c2a08bd0849716442d685c3107e1e6c12741cb851e072c2c68a1a8397072c2d6824b141a09ec2e289070d650a3e031858f051e0512175ca411bd2297a147c8dd051e17142e1880908ee11f4540428f907e0bac52941c3875a070a137cbdf06b22c7a0e1c5ad038502864ef89ef13ee288c14780a104dd085646e8a5314ba2a142a0821486c724344f7435d80c6294a183c3b3014211f43d642e995d60ba45fc427b875a1832127cd8917b1092e1d685ad0c05051603189c6820b04540ca877480c7092c00080630d3a118408287a104f6277a082c24f00f60514082424b802a163c1258b1f06c60bf2125c30700c64f4c0d48077070a37042d480150b1e1a741ca8397053617148dc883f10920d743e190e90fda092c1e682bd2ba50e5e60c932918410e565ef932917b10d8e2488b46860f1a742d4830706c609ee2c88015168e2c7c13d85c486c7277c183c5a927ca005429642fd8b525702163c015163d093e4ef8a232652286a10ac3ab042908f61978d6e842b0a3c2a141c3865e237a031c06316ae318c9948c5480c7070c0318d911c2e2262031c0010a4e16a434e806303cf005458f8bdf07c22f620e1c38d038600049f58e17074e0b8cae483cb1f5e1f920e1c3c3002a16ec2d484a503861a843ad87031fd9070e34e8015163e2f7c0e18bd883671c0c0d941d1867e4f420e5c01513ed06d638c89fe83670c94aa1419f98da56a45ff832507bd0606244847d150d048615c868081ff034c4b3401581fe067c09082b7002a0b8c0c0858f001e0f94a61883f10921e6c3f688d30366566c53a41b3856e00541718181138e0adc020834307360054007858f298620fc237912e82430604090419f90d2010207fc2b7002a003c2d484ef05c60f940c095ab0aca170c42487ed01fe085451f8f0c81ff0adc00a82e30082003c2d480ff0302067c2b284ef2b56170c41f90e9123613720cfc9c10ec626d20c0c2b7002a003c277858f0f320adc00a957707c904b62a8863a81ff0adc00a800f09de0b8c07f95ab19c620fc3cd82c702430adc00a82e314a503fe15b8015001e14bc15b80410242164400a800f19c620fc3cd95cd01c216ec27783e50766094408c80ff10921fb4469889e81ff0d0c07f4121856e005400784ef03a20f941d98591115a503200ac015078616eca6f8120802b00541274121802a14ea022c79b21ca06340db81cb033d0056090800111c604b41d680450242010400a810303020c1c09583450b5a20f441f90e521d206dc0498725055a079c1b885fd249504b6090812d0b1e530c000412d808a04840008041002a040c0c083071b8220f487293fd17e5048600a8707008b163c02285ad0abd0116022883f21d21e6c1b093f1143501162c785ad008a170c032c541167501160c08041068a16b441e90e5008a000417e82a9077607fc09681370626555c00b8119046a54340d9404583020adc020801502ae08f425b8b27107e1e6c41e90e50b5a0ec40da81b711e2277c022812100c90c1e1d18345072e006c961412b8b7604aa17ed3fd164d00561b182fd0082005407d83a303020d141ca8a7106c6005417e830703020e8c02080fb068a0e541d484530752159454c829b0c51114e5258a432af90e5e1a283a3055204b417081372772005a183c2fd06c601049da830685fb06044bf82fd0b761e643ad83558aa23f5a17ec58f0e860bf41aa8389053648a21aac181008208f400a8a9312fe1d0c2d685c3107a20fc87290e906a90bf617e818112fe2cc21cac2a9274623ea17ec5ad0fba2d5a0e8c52f03a10bae3cd82c79b122a32127c36300824ed453f423d8776161200ac363002a08f4525836305fa0d8c34689b4847b093c00ac0150e860d8c11e8a9928de20fc46e8652847b01049da801506c60c1a00ac7430b1e010400a93b5072e16b411e83e7140508f62d685c3107e43a41cb87512ba620f4872818d075a48a49f088ef0b9208f4049811910a61f6416382eb08a500563a18041276a163c1ca85ad0b8620fc3cd90e90ea24df400a458583fe378a2afc69d0b8914ee1b18a5285bb0b7400d84fa88a71bf44fd424f8b5a114a10aca790ec629120d6c215137a291a0c0c04103020ce41a1831f06c606b4292824f01f644148c8817f0b1204642af85850b5e14ea2c2c5ad0b55157ea4985852386208a127c1ad0a4a01040c0833906860c7c12785ad0abe040c0bf81190b560104081817f0232163c2f986850b5f16bc1f5468593f24f9c5f645f396421f0459445ab871a1d022afc24f0b5a06b4020818106720d0c18f858f0abe14ec1d8865510f9157e2c785ad0a4a0e34ad387410fca04643cd817f01c2433caf7881c849f06b4020818106860d8c2a08a73035a1494020836303020c7c1a1858f049e040c0bf8119145e) (ReplayFast.packedGroup 6 0x4ccc0708dc101ae2eb2032c01501762e2403286af16061a24300887710fe2af43ea886715822dc419f81251706153c9128b7d08e61b32092c60110fe1f1434486ff056e12dc06b86a101c2406443d82bb031501968bf81251705005605d801500ca4ccc0708dc101ae2a62032c015017629f40328a45090e29da032c5a1074a45fc1e7810714f1005605d80651b82005463881072665005699980e101ae370400a8c5480cb025c05d81270d5e0192093d17f185204962d083a5079e041e07080d68177003c05d40d7894a14ac09240bd815a0f0c04d88c71dc902be0078bb4814b16c4496408781ae5382034cc6b092e30f2032cc31015a02bc4268f0680c3025c08b4041801e31a201ec00f185d008e0078c1e802b09f4631400f80ca008c01e800f002a04ac1178041077e064c1d0946117360b2c14494970b1e1a0c03085a90d3a171441f90e90656008c00a8041001e4ed411780a5007a0efc034848300c101a61d08b8702660ce4978890328c900f6011804100c2003c00a83a1007a44e441f808719c500f62c780230082003c9da8065138e20a45054023824e008c01e80bd010e01a2011c0bd0b22008c5e58bdf21a220fc3cd8106824f008c4094107a6d62f6205ec065004627da043c52f00c101a600788ff073a17a4671406580d2019402089890047008c1af800080cb0194007803d00422a3403280610b52003c01e8021045e163424885c5107e2104874876d010e29fc1958683017a29a43ce8a3c817b09bc0304087807a00849da8dc12b2229a454c81b314e101962c7800f007a08bc0308065020e021c05e81270d3a0faa05ecbbf071a02f43a886830f3a2b72043c08700c9041eaf7869d2af6024c47e8aee814308bc1dd80a7059603fa043c3ad036e0182032c08700ca5644610406580c2003c08393b51b820284032410798322fcc2488854814300f405280610142067a07fc22f0776029c8a5820b027e0b4c12f4087831a018432a8485013243441d895a1107a021c2248c192b222fe2043c8150b521f6c27b810680c323fc01e400f80d2021c007806105c5021e00782e304f600f2007c00f03d22972007c1e901fe003c04389c712ce29a49fb879b107e0b0c542400f81fe07a44e381e9007a23fc2c7852f06be530c0078a69039620fa07fc1e901fe07a401e88ff051e2a646e08a8d14fe124447a829523750a3e01e80a511fe07a443188490fda513453f9591093107a60f4803d11fe0a3c01e88ff111e439441e88e2851f0d7c33041e980d2267c1e4898082c70e8419c82e102c60aa4961813703d1036606c81128047008c052803c84f70d7c47f4273845e178a137c58f05f9094632883188497216452b422b85320a7c55141e78e322fca0ded19907b201540de41d58e0a4ba2030c9a300c2266a0dbc38703a9011602287e4801f29a40db85a9001d072e1a182f2836f29fc53488f50c61060619c83e882c70ce427d40d38b2a08aa067c595270d032e292843c813f19845b64087856e027a007c2b7001d01a60ab80d280c70654332403d80d200f403180871b82033c2c780cb167616b424485c5107e43a48a782c6819f06044da40cb802a2c5c5238b330b5a072a034c069019616b434e93e480d300f40438dc1002a033c4f893c3110220440348a0e819f163c06585ad007a021c6e08015019e20fc874914f13ed033e24a85c48197018c5428063002a29a40308a94810f021c5ab80cf019616b41c983e6819f021c16340cb810e0d72048c0911fee091c30540919ff6382482740098012061a043c7430b1e021c2d683e303cd021e03188d7151901960b18bbe807b00f4598803d00ca021c06581b70b5a033c2c6807f0922171441f880b0a5e1504000928b07e2024460441b781960194043803d00c629d403f852f00024a2c1f88a77098609ca065c0cb00fe1ac2065c01500c600f40654087807a302c04340cf807a3062065c58f14ea2f042d683e2810f019401e80630b1e032c04385ad0e22170a043c08714e5032e01e8063002a29d45e08c130b5a0e3c1f3408786c221fc407888110221a441258489237a1f842d6807727a629e201ec1b7010e16b42c6803d04f6033a01ec58d010e00f406541b7810e0eb401e8015162e544c3f190e528a62cf2067c4910b89032e00a95ef1631021e1ae803d807a23a40db403d836e16340318157002a29a414d807f092255343f287e90fd6202c3c288110196033c2e385c5007a159c22f845b0d1e10e404387f2849f04ec87d424b891216341f984db0ace11620dbc1b700ca08f400a8063151a16b41c48ca507ce2f5211ec0fd251611b401886fa842b026462641c3858a070a0eac5a90479070e1d48870836f070c031806501fa11b40db9599002a163c1d680fd042a0d840ea88810a4a133a11ec52f118908566528bd883ab0d84348887725ea439418f8842838700542dd81c30eb61a843b98fec838716ec3ad852f0b760d520dbc077151a0d84348887f101e497454a4145867e179a050cff510c5021e2c584b705361154424808714d102061b3952080cb02840a28065010216b404983ad036e43943f187a70b2255ec00a81c32a262c5c23b8b1883870eb43cd80151b12544c5e9847d179902060a2835d00c600540e18081151905160328145012616b41d681b721ca1f8c00a951313ed)) (q (ReplayFast.packedGroup 6 0x1b64014803b03224f3c0d190550116161c03684af033e0d2c043862b232e050a0cfc015000208f435080290076064419f82412ae62b447c8413f827e04b2065cfd301963f6209fc5a1002a000424f93a0825b0054000823d0043003c01040cb8e660072052c6070196029415f84352125029622095be80cf003c623403b8076169c00a80011b220e940c880a5045e0edc9de959126ce21cc04184a1027e09cc0cf812d0da244dc9a2825f00ce57cc1c1419f876e21bc8a08757226e2b6a09fc03b014a4d9cac883a5277a0edc11785a7002a00046c881910a9a00a43ab8383025a04fc15a412d8be217e40f840a58076005400080a50a9a16d42d093a10bba03fe3aa849e819f3f2472580c51f21029601d80150002364405688b080cf0c3c1d283cf034a183c387403b874a0054000819100ce15342da81c9035200ec09c80a5045e033c02a80532aaa147c28d857f095e0c0c89b82a52a3617b4326949905264d5c0ea8fd8819f02940338015000216d42d0854d0bba072409c93a10eb21b6410680ff050e016c15240a580ce0e942d083cf01c2005400085b50a9a17740d481c927421a8405286e10d7e04b40cf80552aaa0a4c18f8c0f019e0a549ab905703d2414a067cb9116ce033c5b941e9a056398c17f903a83ab3df47d88f911fa611a47f2419f874a019c0d48015000216d42d0854d0bba02940e493a10dc21afc09680290dbe1a8409c800d21ae06440df83c10ce60d2c3798253046618cc1118587040e1f2a096c6a10a9a4d4405688b5063e0cfc04f88f5015a343c0968739019a28c47c540cd819a3bba096c0ad1de60334518824b0b2a476a066d57d0e89029603385a1002a00042da854d2791027e350871b100a3bca033c00f074a06a4010c6a12966200a00ac00f002a4f2c0334015802a027c1cf93bd00422b5204fc021013e02943e78bd8814b027c010812c813f005405280210b4201e41d2917f079e03845e5809f075a16c486b807722fe2f8c5ec8bd117be1654066412d97822f0c9948b1481fb16dc2cb40d788123ef2024c22f0edd00860108015014a4ccc070839f277a370406b8af4804301240cf84ef002a029439281d501fa1bfc19780210a9e45fc0d493d306ce0dac09689251aee02ac90282150e520bdc36f871900620a4c7f08b3b0d2230e2096c82714e2294c14d812c80431bfc19784ef0e4a1a840f48021042a0a9c38c83a90f9238545ab823b18a90856593811717f107a653887c9153103f60ea80a5033e0eb42d8832f070e477cabe874117fe046407e854f02fd07560cf81e709de070a0cfc1d5014a4d440cf917f03d22a345299329152907a61d6832f1946569c2cc87e3042a4394a0e419f814a1a840f486ff065e4d440cf8a3c83d30eb41978ca32afa166462a40ff83220e9486b808301fd075605281d522fe0e5c59841d5802a4d442d08c2901ae038443d83cf06d20dac571833f0efe04dc80a41cb8de21ab43904049814a1d6416c81d50092072c38c8a71180e0eb4092829d17fe45fc59341d58092079c0e5c4ef0092070e392801c8093029400a80490eb21a84aa4404987764d442d080fd0a9e06a49e9875906d617742ba84e509ce18b438691410091067e19f8fa0814b06dc00784ef014a118a0c5c00f15f905560078a9e827f00348f08994814b5644052412d87260f1c8ed8563047d029637f800f007a0294083832f18be045e14d869100fe23e41b04107801e2d82052c00f002a00f41c980212ace0cbc052859918bd029688f874e812f07fca8c4061801e2fc48ef8a7a802b005404b93cb16de025c00a80a51b820fd49e5959114d22f8c0308bbe814b025c9e58015014a4d44083811701fa062a08bcbe30f922efa083c097002a041a052c097002a041c04b93cb002a29a41c680a4820f4f2c5e5409f94c614ac04f8cc881a714ac04fd1d701a5025e00a80970176027a04bc015012e041c1dc912f036d041e2778015012e041c39280650eb600f414a9060820f003c87a856d220a2fa204bc00f002a067c6e08c6f002a04fc0cf8dc1020e13bc04b81550259025e007912f06e20fe451c800f012e045c6024107801e041c5f0413fab22003c00a813e836f003c5f4419f801e04fe033800f1792003c1c680a514cd041e0078bbd00c2299a05dc00f00cd0056083813f017600540c580fd175904fe083819f002a02ec9a8818b01c203f409f41b396aa1a243438b3e833f005405d83f5020e062c07e8c28820f005405d8107031506361b39468831716842db887b0c6e0f3a09fc29507261bfc0e18bfe8177003c05d8bb48257003c60240bb802a13bc05d83c30eb60a54095872500ca4182095d3ef025645fc36393d28257003c14a83c30eb60adcab24127853230c205ec00f0ebd005605e801511ea0e4c197812722fe28fc02183c70ac21f8c40a809b152a15ec542412791ea201c1979119153102f62d8801511ea0e4c197892d2afa2eb48bf80bc824b16546514015824a370400a81271531005605d8125002a370415b86a1015a049c3a286ff0eaa3c8a093c125017600540569333222605ec2958d0e824b29fc44c917f185202ec2ca84a50b420e941e780e10b62063460c852b03aa112461040bb807a003c277959108c5019600794e4802b02ec00a806514aa3704999810714ad019600a80bb00ca) (ReplayFast.packedGroup 6 0x47e1ce9507257e187c17b40fb83aa09f48ef827281df0d1c0c540a38b4e00ec00a80fb276e0d0c00080830d4d010609580bb0082019637f81b6808301943ad80a3017601043ad82b900423fb42dc81352aa248f2051c2b101761eaa032c041077201b40aa83e304a601942dc899d0146151c03340a3870a028a032c32501de019408f816e82ab364415c404180da055405d81b707220aac02092590145046608c8ace87cf1bfc5f543e58a9a05fa147c24105220a3a1f1c0bb036d0f8612b829b04b101fe0468ead167201fc11e43dfa2ae13221ecc24104f6277a1e9c07309990e661cc80bb0eee4c7c12b42f7a8123dea091c2f702450f36238921080a71c9402943cb95a23fb21e4d195232d0f1e7a581591e550f062f895fc876715a492a428b8ad248d20cdc20d039237a40cd41e987760a2a03fc07f00f607a216dc23905b50e5e1c78cc4872b190c94643938a7e31021c7c85b006a43b21c4c29905422e0a1c3d2950bb9036e2a4863f01b64d921c2c59b0a610df6148820c86db446c4064361866e37e21afc56f25b10d7620b906c861f0c3c982889529f90d6e8f182c486b33d440ac8f3086ab0074197c54515f10cae283958c864305ac7a7415d8c2205740ac81671e9d0576723815d1c690c3e982830f086a107473f430f9ce610a483f43078e1e4e820f7c5ed03dd05be29b816e86074f2c088416f82de157430242ff895212c408942fd875a5452179c6a517f9079e0f38c2c85e31c645fa42eb891e319a174c5130b7e161a171d1b10ffd0b7615482dd27190b8609780f3277d05967948e3502ca3c9216dcb3900f6286a16ccde119610b1e08e811f14dd0b166748c8502b233f20c4ccb103120df41b680190d06097ca1e401b86f6006c16d427b87ea0ee416285b91b22044429493f3025609ec23c81b721ba062a11dc299052208ea162c2c507ea15ac0c542c587ea0ae2161c2c304a50ac601e80bb065e06da099c3bb03fe04cc66b84f105624e9c3b882ca85870ccc01e42bf87ea06e2007c00f187d044600781108573003c23142b5801e52ca155c00f2a9d0a960078a6c853b003c587428f801e296a13ec00f13f909ee0078c6e84e7003c4e2426f801e305a12cc00f1639095e0078bc884a7003c4d7424b801e2c8a120c00f149d08fe0078b4a847b003c5a1423b801e2d7a119c00f16a508560078ad2841b003c55a4207801e28e20f8c00f140d07a60078a1883ab003c4fa41c9801e27420cdc00f15d105060078a20827b003c5ee40cb801e31e2051c00f18bd028645c9148811355fc879404d8112030c24f808922de08bca9e88fd03fe0eec05082cb014e028c36886d304b21b3c98d8fdd1f9a3f042138f731fba3b047ca8f81009a3f32051c8fd0196028ca9e808902820044130800b027a1cac98d91ab0bf654f41dd8ced0142069416582b10d7245bc11780a7067e445c13081e1021a07fc0cd81c90d42155c38e868a839312ac0e486eb0e3a13ac2ac85d101850726158861523d2134c0a6419b91fa54f498d833f03fe0fec25584e909ca1bac2b686150a3205320a0d53d011204f40ff8226827b1b5436b904a8197022413081e12a7a028416582b111fa07fc09e821d0196487209ec1ff044e022413081e1077608bca9e80a1059633b40d282b10d72445c47e833f018604f4232849c827b1b640078111019647840868f391eaa056472740cb827a448a050c6972a95022647e806b011206441d280cb03aa009405040cb8112186447e806b019604f466540cb83fe0eec3b2800f011215ac0a0800101960444a9e86a3017a01e40cd81c9070e22fc54693591541072647e8093186229fc60c952b0f4a495a0cdcbcb0e5a29a20a0c3bb03fe022430c88fd00d605043b283a5019654f4206951f27e61d640cd81c91fc64d0a0e4c00f0112186447e806b02820e9411781910036405402a88870606148c2da875e8337003c04483a52a3e0eec0ff861911fa01ac0a087650196044411781912a7a22149a2825f0706087415782f102264cb43af4089aa7a022412b81ff0446195c86a953d0112095c1d0838506d223f403b81ff24061df4018822319ae1b5436b931b0336288c50d81c91425066e007811103d2038c890913b033507a65e88bd9091a51da0e4c47528ed022647e806b045e07240ea825f005e02220eac6830d2e006405041c9aa7a23f40ff822f15b254cc90183d303c249b430f822283731684882803683530b2c15c8288834b1d1c3a480e6833f067c4e4807f1399067e03d807d155906363fb86708287077c1d0911703724b0a09fcf830d2a3aba096c00f180a0c945f440cda4263baa065c03b07f20aac2f2409f8b424d6a036c00f145901161d6859d071647443a080450fc5014e63b8c49180e31ac38c8aa4806f00ec00a8001025a168401b81bf031a4faa01bc015000204b411e86a10a9a16d42d085dd005201b49d0803b032204fc37086d928d21ef4056836706d60a14029918922c20a4c2c39357095e032c01b8672810f392c7ec8fd323d63df2036c06d025a168400a8001274215342da88790bb901b60968015000215342da85a10bba4e8411e86a1027e1b640368673063e05d443d83cf0102027c68788f511364d5c37f87390a7a0334531406d907204b400a80010a9a05fc07c81850b424e842da85dd027e)))) (q (q (q (ReplayFast.packedGroup 6 0x102c7b481c70c9a443c2198e511cae397c02786490716185c72a92ff2622387c73081d90cea1ebc35a82ed03f61b9c1738722886719341eb8043203e48ac370903e8817102c72c83d72061102e1d383f31cad042e08583f307ae40c431c903e8217395c1d3810a84f340ec397903c816702cc932827907e6010c8108639205d09e672a83610217396431c8e668167193c7b4821b0166394413c8e5506c200ac30e8e5925de38a4205866b0bde187c3108e5f1cc6042c8f98e608217071c32180470cea1ee43df810b2571102e3708e6684f349f435d840b1cb210cc94b8e5f25de38a413c8e61254a399a13cc4670c86011c13c885e8867102c32782e5016d102e93e92ff25de4c4436e8e1f1c52398472f81d90d6e011a059c21b07e6010c20580b31ffe400c370927c8167102c02183f31ed2071c05990210c9e1b84879902b0e5e40b4335861f204e17c4977821b0812011421981111dfa0d1419f913720520a1c321804704f219d43df810b16d110ce32786e10cd617c48798111068e0cfc393885b0ec102ce327927d0c461b841678ec901660b94780440b808640bc97f92ef1da202cc78440e5a3660bc2069c0e501a50d76205835d20d213e483a435d89e60d72218c83b232d10be71f8f9d02c23d2211fd1bf047d10ae2d0842a885b1a84725442b802a4d84000442980be3872069c0d32681109e2ee86d90bb51096387936082e73f5c7da84171fb9026633a817280fb01f404c847b01921e043c190e50f361be4a29442388461094846838b217510961d383872129108e855908106c2428a210c2ab1475107e35082b51f21010e21c8042883b10ec0214417886e010a206c47f0085102629e804287f7125c02143f9886a010a1fac4330085017602e804287e710fc02143eb8a6a010a1f4c53300850f7e217804287af10b402143c58856010a1e1c42900850eae2138042874f109402143958846010a1c9c42100850e2e20f8042870f107402143858886010a196c44100850b6e59c82da84fb465413e43078a9a0c1a0a1c3450285036e2da80da85c74c2417142dd86720b72023c0470729006e1b7801a864f0cb41938aca86db20ac4b643618862010a17dd23b09522232071c0e30762046c17d855d09890bee19883df0c0a1cbc17d4329845e0e741db8382861f207c50443038b6a0e1a02fc05f00850bde240804285b70b6c5a342f1830e054c088415d82fe0572155c663008502960528042852713d4021427da51e4a1414142758812010a106c29f041909ce1dd950e84cb4c9c1f142478dfa200206bc4ef00860a5c06b424383ce0a6c3e941df8d5a199c9fd41a19db6068476182451da9068612182471ff105bea5087d282cb340c02141638dae05562fd804282a30c3c02141198526010a04ec3f30085019e0398446808b151c021c043181e019c04e8045022f4cb407f9222813b045c04e83d71425045e4cd811723ba01140338117265a1a849ab8fec822f045c3aa8066822f30e404e8a1329ee312204ec09d04f62a141cf8067022e1d541ed83b517ea0e9c99980e10b42011461e9361265a16cc08883930eb9045e6248067013a045c61c859902321d2ca9586f70dfa01145e8869f188104662cc852100ee21fc40792751879045e3438c38813b303c021c11700ce0f0c04e8a13037204441998045172a30e414a8117172a0eac2cc811900862f4208cc0670b32046430d91da813b05445fa811718724dac3cf87a3101e220c27e8b8f22422d9c55f809d28962c120a8c38b07520ca40a883290752045c5558b8c82a30a540a883c48233045c5ca8c41075608b208bcc39022e04646f48a12823304640338c390b32328c0b28bd08233019c0228a85077e4fac4cd8119142606849f98c410c8a2fd208cc045150a0efc9f5899b022e0a6ca6893e2822f2cec08b8a8502322f440b18a13008a019c1fd82750f4e05520b1c3ad00ce0f0c0dc899b03be583208cc067022e2a14117802907860e8408c8a13032206e40b4899b17ea0e349dd84b88233045c54280450052046496e816317ea0eb402280672bda0ca43f2957d02dd077e3f190e502a9046608c899a82ab289461e4117822e055459d416f84ea31020aac3bf008a4fac4cd8a13023330e49b5879b0fca233c573804d17e9045e03380791675027619b8264808b01144cd8117142604646078333264e2b9c5e8859d0d522cec0ef83a102aa03841b08bf502de02746798e950dee1a0c03b938082ab16741c58db306da1a0c9a18b9482a31f943cd936b1871046608b8a13188a01144cd853702a22f44071833102322a1408e8ace823301144cd815117a20cc408b8a1301c6311429b8067023257aa0a8d0db02a9011602281171426055419e815118924434ac08b3a82a3444c0334045981e019c6228117142605549a88a85075a1674a8a804517a22b9c18f8265105e2cea08bc155022e303c2b58ae6822f311408b80151335045e03383330e5a2a140a883a51676045c61c4045871a0eb498985b12afa266c00a8a132a2a01120b2c165075a4644abe8c4082cb0ccc1814091a0463bec048942f209d01ee59c8a1500f62cfa0aec15d0221056e794815b02c908de9818f0283ab113433e82368387100c74f840082df0ea45fa415583860bc462240978776025a095c62b0351028e05195810081) (ReplayFast.packedGroup 6 0x5400087252596436c1ce95e10215025e0618eeb0c26054201ec54d00360d1c19e800111a2170200ac015000100bea91839d06e62242010d08f214a0e54748401b805e00f401081b90a9a153c00d8097019a175c36e86d71192092c0fd82770d4203f4062c21b0189033677581b9018600243be40c5843a19e204bc02f00421534000854f003601ac0bc8097052e092a05ecfc5083a3ea204bc155012e02fc98481a0812f05547218e3509f20074a2f83fe805f00842a6854f00360cfc017806b844e08a4947930302a9012e74083871d1d00be010801b007a012c004802f112e175c0569534805f19a419f81ff043e00bc02681f2805f00bc06e404b8cce0cfc2a681b90012012c035809711f607fc0bb9255043e0b7c04a877f0dae2092035c08d015a20e2030c0c3299e3baa025c6690cce0694a138181028608c410286dd019900f600d804b068a00f4030882d0d5d012e00d80210a9e06e42a680010096048c030c33f03fe50040c6864d0c9612f2025c0610542012a030cbeb061e07343f88c2680970a641c48b65039a091a01ec0210a9a048a010c0bd007a002400d80bb006e055c158806b067e05e40bd80c51c6a38bc06880f11c86008472491891c76012c31e8125096e152c00080fb0b3a018414a82a503f21ee43c4951501d63a52030c06104ad049615a842c81e305e471a817b1c5e034405d815701e239241c98e41024a085c71c8129261246c41304129896e135c0138e4a824b39241c98e41044607840f1840281e3034410d821d1c7638e4094801d0e9a392c09f82b4818b006c00480bb006e00f4158806b02f605e40ab80bf018a02e40788125043608740e586dd0dae19e4056869b015d072e0618f4d1e5a3edc7bb8f6b01a20e540948fa9003a00c43a6924d1f9204fe25b8026824b068409281d9026f00c490141259dd20f7c77740f1818a008424e8eeb01863f1498d841d113a1b92010c01b017600f4158806b043603c47758ba50a960082078d2ef0dae1a6c14380ae80d717ac71f813f01723b9c1678f97072a10747cc92ef1f3d00f600480bb07c200dc01e829b13be0bf4120401b8036062c2a7854d024a01ac72580f11c7e04dcab987310e76007472481eb255d04de6438e4b190a035c8858ae305361bf455840f18a9a04da035c1250316153409b8125031615340dc801b001201ac2eb80c31dd62b1491083a101ae0b74056406b817202fc0048ef71d82332c035817d01e202b455980d6826f0ce406b4125831606e42a6854f0a4a002456a8ad1000204dc57a8cad024a26ca09bcae1195a272a00dc18b0a9a00042a7801b2ae6035c35082a9067204dcabf923524aa45cc00e8aef04ea3e6439a8fba81bb556c41c401b8a9e1a840dc854d0a9e002400d957f01ae0ce492a83a1055208dc91a8413015a054441c88c90ba2172c56c953329ce084400b8319062a01bc1bb80dc803715342a7957f039605e40bb801b0302035a0e5c54d01ae0604aff92e4837f3ec47de83931fb104d617b82751f6d049e17b8c6a81fb1c941bc801c812f025c0e881cb1a71002607e85b7057e00240c9826f04f2075c1a2812727d604d40df837702fe128caa080670229049e13c81d701fa049c0cc827c84f309bc07e93510b6e00242a6901d0772092a0ebc26f024e03f49a882bf0012075c3aa95730696092c1d093eb026a06fc1b982d1094653c20ebc0fd024e4d4415f80091a2215bc1d780010496075c046827884df03f4093911304de09f69a88009049509e61f4823a84df15348aa424b8e4a1ff400e829503cd08ee72380bf1d6d019e2cf84a926ca019c2c34127801208ec4108126848f282414c89e2824f049c5c5423b801208ec4848bb7053e2c4a115c22b158e0a4455b423b801244c4564829915fd03f600480fd015e0a54051803c81fb00240838291015d014e065823b053e0a72004c1af0012014c065829f017a028c6c894b907b208340008259277a0da466b824b0e321bfc19283e92759014e1df93eb01fa014c89893510012048a0e0c3e705421c6a091c0010e4a00740f382a1019f1c64603405381fa0efc9f5935100120704897932f277a0dac09180cf0e4a00740298243853e1f4a0e0c3bf27d64d440fd410b82160a7c5f58aed13a6073413a83e915e6153c7dc410b8ce22adc55782ab04ea3eea004c009021603f61df93eb26a2035e00087250b81002608583bf0b6e4fac07e935103260664000872503f608bc16b81e104fa002406780d7015633ec08c86df2b11035e3508693048e1b848da8422819f153c2eb86a1048e033a004c3bf27d608bc13e935101fa1c9400e81e103260b5c2db81c1124a35dc17186a10012407438c878b01ae2ff2004c5e102321b7436b8261229646cc00441fb8e4a090c00e41f183e20e64137413381760082085c10b0266062a0ecc1d91f5a0e547dd41d987be10747d341a19d660f7c75c410b9c2e0ae2059c0b307e60d8472a40b39cb2010c810404f9ed2071c059810b0436102c219804f07ae010c81e82792002407c310864725fe4c4481f8ec720721b8487985f70d3240dc0d0861703b219d436187af0e2e03b2027c40b0812394472b8e6509361cbc72a8e671cc6188c97f93110dc243cc70f8e610bee013c34c8e5e809f192402781c70c2e076433a87af0d6a0bb438b81fa8867)) (q (ReplayFast.packedGroup 6 0x1ad407580b302ea450c0ab41758bde17b4a9c91970b6a002c22685070bb502ce31185ef0bda02cc8208e59072a40c40b9d539232e205c28340eb8cd201a404e88bd093e17b42d0859f15b2465c0bc8669093e188431185ed117a2b648cb804b0c4a01a47b58239011e1ebc35a821b0c3e055c90c8025074203ac3f781c082af055c73d8e5325ae3a320abc395025e502c804409d8c4a127c7b586230c3e18842f6817308ae127c04e817502ae02340bb824502f339641ca903082ef127c13881b310b6000400a82750222017c73d417585ca465c9e780b682e7410c745816f05ca02e478a416fa13e0e5474541579c420e5476941439c8a0e547db40698cd201a409341418c4a087a09fce4107863e9a034c40d0cd201a209ec5ed0f8e002c8cb40bd824602f4720813787ea392205ec32d017904be1ca83f9214102f67d683f90179012e02590a31d1e0e54846412d9c9e3ed41ca8fc082533dac808802b1cdd012e0259081078639d2025c3f90095033e0678c76824b0f7c7224123817a391208fce47078a390a035ce4900d6391a08bcfb51fae010c727410b9f6a3f341c38fc081fb03f42a6813b06720612080c1730baa029207ec10102760ce407e91890632142c0c240fd820204ec07e856d0ade146c2a585a4820304040c540fb8ada15bc07d410785521d6c337839b066a56c2080c301066e4834161948e81fb168405d40fba40e1462011c023027903e633493ec81e740bc81f83951ccd03c67498395214d03be11783bb22160fda075c36724e501fe051807e8047008c89a8140819b57d46298112817f0cec0ff8272815f017c72740a1a5de1b5c143409786da2b5c1918acc810f39041c58e8480d7105c72040678ce20552032ce991d3a0f14742401f8082007c032803d00ce0d1c043806b0039021e0cc80a1068e1c9429c9175044d019e0208065068e00f4033801d0e4a22e4a0c86eb22ca487c2cf84a92982193408184e523560882033c04100ca066400f803d0e2a021c03383470a7216d40cc80972afe08a4317870b095e465c28c4097893e488a043c0010ffa0a640674067833214e404491a50c7d019600f803d00ce007404b8087015e0194a6d806a815f00241a186a1015d021e00f8097045601048bf859f073a019c01e80d70b6a00fc254812f017e0f541b9837506ee021c2c340bf803e010403380d7001202b4254803f0b3e00f40ba8839017e16f427240978082019c00e801f007a00248898755068602b46878097265a0d5204bc6a10e5e226a033c01f0082002403391130eaa0d0c056872511724cb490f8ad11135019e00f820f008200f411588b9248a314404b806722d20334339834307a20f2a066c009225e02be56880ad1135019e39285b50b3e12a4033927f2689025e68b939f158d019e39284a9265a45fc2cf85b50b0e019c1b8837307a20b84043c39d24fe4b3c12f806f15b213fa033c725117244bc90f8396803f010400f9113007a019c339806b01420072035d1291f421cdc7e940678082007c88983b7225e00f42b49165228e019600e89530e6e1cd47e7401f80ca01041db912f04d200f41a3806b073a08bc364811f01ae16d443780670d42025c0bf801f15a2021c79a4097873a08bc1db886f068e05d4ab5851d132a4ebc17782d90651019e035839d045e01041db912f068e035c4378065007a02bc0ba809700cd02be117817f2576527c968813704b901ae1a38041076e02bc03580bf022e44bc2b49165003a0d1c19740bfa1da035a035c0af076e44bc350806b007a0024725889b017e440c80a8ebc815f01941db912f02ea025c03386a11c96226c05f950b1d79019e0ba834700820edc897803d01e6040406b85b5007e22e4177921f1a82019c44d4097868e01041db803d0dee01ac06b85b5007e216c9b288b90cb20b3c172883880d70d1c8978ad080cb01041db912f1b820e7c999852101f200ec35093bd15a21ca444d406180a6028c065829f020d01060c58053068e018403280af076e4c5c02040658176014c051959100da0194a50810680c3014c051837d068e0024134828f052208fc3d3806113be3704ac8806a80c30a4402980a3017609641c8879b0eee08f2029c0bb006e01041588053067e523a029c0bb006e002402981c9040e0bf410a4053817600dc0f8403d80a6152c01e80bb0036028c0309591056a025ca50806c812f0964119952913bd0186029854b007a0184035c0bb0d420ad40968fa080c300f4077801a80a700f400d8053067a0ae2029c06b00360f7400a803d0176028c00482b925960ed41b48315251e014c0c581ff00c21b84222815480a7032c02981ff041901ae01e82b9007a006c00a80a30336006c965836b07ba01ac0ff88a1012901ae00d92cb2bc200f41ee85510176028c004805307820ecc03586e10dbe01947d081bf1fbe13641678d9f186a3cd47b782bb04b101ae00a80a300c100f600d854f0a9a00f48898097019a0f048a4806a819b025c00d803d07ba175c2a68015001200740669393076a56041b4831503fe0182066c097003600f4889854d002a00040da80cf05321ff489980cd12fe1ff4148829901d5033612183e702dd025e00d803d07ba175c2a680012352033404b85c081d71c645924097802a4b2c1da8369073a0c549478096819b006c01e91130a9a) (ReplayFast.packedGroup 6 0x89c01993cc8163554428f40a38b42017c088842b002a03fc9d04065885e057c190403f8c32080400b40379c7a3e2c1c28f88804700dc24e8022806f028c01185d50a9a00a4032813b030a093c0bf8339067a18e401b803f2ad602c48cb871f0d2502c62a6817f0b6a3c7c08c857d0fae041201fc54d0276061419e8339006e05fc2da8065007e577c1c7885b0e3e465c005802915b232c405840a381464cb40208f94814704ec051854d08564d8421283e5030a03ec07e871f2ad6465a051d53f0265023e18582668047023c9bd80a3011e0194099804101763f3433b82f70045028ea9f808f811e153405f80a28197010420f40bf867a1d6a051c08f0a9a1d6c047854d014602fc2a5813b019603448c582250632367c285815081a346240a893030451032e047854d031502fe047854b0a9a019409d80cb0eb60cf405f80d10bda041c15a804b106a4a22068c66f255e0942065c08f0a961534032813b067e02fc3ad80cb24de462402540cb876a44bc15a40bfa4a605f2047c13b011e061419e80fb27421d6a05cc3f3074e0d84736408f827646240478319067a0c1c3ad40b18ece100c3e384de811f1c7c1728eea80fb19c4007914880cb0194047807d0161023e032854d0b6a00a409d81b90162167c254803f011e4d9438f921f232e17bc0058ad9089a32c42c340b18d4201942a6813b05a9019605880650d424c1c3ad40658276152c032875a816304ec05880b9067a04cc2a5817f09c2045a05cc0b1017204cc1da8db90d4102e609d854b030902c699680b106721a82058c54d10e9023e2a68103253101f62a4813b00cb0cf40c2402f811e0194046802f012620e2032c49d016200be047849d005e044402f8755035e11cc05c806501921e0487280cb00fa02fc131888a817f1274017811100be023c239806501921e0487280cb00fa1e0c3cd80b9033a02fc66389d481970ec4a0d40b9811e00bc088805f035e11cc03280c90f021e0c872879b198e0d8a032c49d00ca02e41da808f0d920b6a032c02f0222017c1d8811b03621ea43c980648173023c017811100be01f64ff8bf900fa2ff2047c49d005e044402f81af049a02b442b8e26805f1274047875508560b6c0478077093a444c0cc833d06861d540d786c9073a4d9c01783730a1202b405c801f054638a420e8efc817302c424e402f8dba00ba047c49d22260cf43aa842b003e023c9c580b18eaa06bc9b3809a811f1274889833d003e1d5421581af01621b241ce936706e614240568efd011e38a4751841d15b2469478240b1893a444c19e801f0eaa10ac0468ed080cb046c022923880c3019474c91b500c1026683c9065072641ba04bc75b1c9d00ee9e5803a80db01b41328110809f018484b804f1d31021e81187b3206501a62cf84d90996135c711405d864e025a023c6d7093d00ae338800f0cd500861fd8126801f003c03486250c46187c310866900423dac0158087231202c4025805d008e0af48a180990d7a2facae390dd0eb102ce0a18fa8813302cc746402b80d20084311802b23120262058c1792041026607890908057008400780690cd200aa023d06320ce0e54734402b8c4a3dac31186210c12424480790730056076c3d786b50c42431c30f90c30c4a3dac0e385ed0c12450c86286430cea011c0768f190dd20b9486490a72bca22e2047ce291dfa0e5477f4087801e0502030c08707ae010c841404f872a42ba013c3b707aa450c893400f801e0086334849e801f003c10d80690c4a188c30f86691ed604a4013805d10d61ebc35a80b10cd2188c034821b001e18947b5804f0042009c310804b0252187c02e886b0f5e1ad404783951e7e12fc07480610139023e737900720f6502c40d80992115009e02780210c4a01a47b5800f0436188c30f86210c12218404790891cde401c8468f3d1ec60914068835702b2009c847803d096e142c2ab408f809e023c007803d013b017c088408f809e008431280691ed6003c30f86211d163a3c7188245058212fc0ee808f07c5013e31280690c4604a47b5800f0436187c31086690be2182402780b9013a03ac7458e8710d612ec3da87f507fa023c06586bd1d1a4c6c77540eb8172013c021900b216e21ac3d786b5281642e498d8f13080e063c1738647226e42f205cc04f211239bc803886b0f5e1ad4a05908b263602e4788404f809e421473783d720f5013e0278043072a4272027ce7b07163a1a010c17b009e0082074c62500d23dac00786230252187c02e886b0f6a1fd4304808f07f9008631280691ed6003c31181290c3e017443587af0d6a0084088405d82de4222010c00f043601a43118669016219a40348623001e086c02e80eb281602cc90c826903f207dc32382e701d20082075d007072a4022074c5f1281644dc059c12f211502c67378e7b1ca6055c40d809984d24862027c069009e00a404c80691a5902662f785ed02e5013e0bd84d50ab6174c7e6400f80d23e1c0078625009e3e22007c669282619a405880b324324bbc04c800f20b902ce977821b22860a1a058c6230162175c07940b18c4619a43ab80f2813302c4430821b00d2187c31086690c12410c8238f59106a41248a1900301d202648224091809e0244765409d9d1e010c85d408f843601a4312861f0cd2127c7b5809d04724d142fa808f0f5e))) (q (q (ReplayFast.packedGroup 6 0x6c605880a70f0d06be8cc8413001a562a01fc03f1d060cb4852418b83163a0c1e28e9a83170f5c1c290b082d742cc1968e8481d703ac0c54167814a02ec26587de82c305ac1eb816702c20e148358f4123463d9a075c1af07ae03aa0d7ce57078a3972090c0c9014a12a43ef406b80d6048420e83851f5506ae327802a810f3f740438e4e834b01e40964087883a3ed202cc0a5010e366c6cc8e5d209a0f5c02c9034810f02941f88087191e396c64683c51cae01668cb87b300b2032428a923a810f02941c283df1b2a365c04390330192145421841a18146024c04280a50aad06761ad8110833712b42ab419995b246620c7c0cd07a6154a0c6c063000a213a0c5d04d1cb60f7c81941819d2e432c1ef90ac82430484035405b80b6409482680431cb905fe3dd815c82433f3c0218fac823f047c1c283df1f71040604d80ad1e1501fe05380c9020201fa073c0e705960482009c261002630dc5a3417d819200ac03e857882f30ea439f4177875a08b20acc4a902b1017602e8fab1f720e1c7e14041a98e01020bac3e5008101a60348040820304040204173884e01020b7c42b008105b6aef804082bf10940204159a57601020abc5730081054618180408293070c0204143837601020a0c307008104ce9ce804082631de4020412f86be0102094c73d0081027e04f8040824f1ef4020411b8d92010208bc5930081044e1268040820f1b1402040ab81560102082c5d9008103fe31f804081fb33ec02040fba666010207bd5eb008103ce750804081e3336c02040efa8760102076c44b008103a687f804081c34cb402040dfa44a010206dd35100810366951804081a3444c02040cd90f60102065d223008103262da8040818f173402040bb8b96010205cc549008102c62a78040814f153402040a58b3e0102051c5b70081025e3aa80408127178402040858bbe0102041c5dd008101fe2ed804080f3175c02040778ba20102036c5cf008101962d0804080bb02e47db838b1f51016e02d9023083a396a02dc385082e395202bc64f23120b94143404d809a015c74883f51d35015e20e83f9217d013684c8e77065a423a01fc3ab07be3a4201dc587099a0362012c0410b420e941e7804100ae0094026803f007601e41a9807f00b613b402e807680b70e94117806d0776219402d806480ff015c02d804100760e942d081ab116e155a036c041004a00ec01f835300f2015c02d921b009a0dec1bb8903062e01746904065826201b202dc041007600fc012804d041201741a4809680af01041d285a1079e0104026803b00ca000c02d805706ca0bfc2a48f1e80cb01043208041004a013401d83a50322001c00684b101ee035403280410b6a196c32e852280cb084c01480ee804b0104026803b0b4218640ff820100ca16d401294c10bfe1d1c03f80830a92018c08940838082013410081ff00f200ec0328025298201fc8c084af23123c7a03fc0410e8e17fc2da83a50b42575c0318130804b0104032804d040207fc30c803b074a01e42d08025079e01042da918101450096020806500fe0134100861900760e942a480250d4249ac09881132bad019602090d70082013403f808300f207fc01d814f0222080401f83a5026202141a68064810b0214012c20305a64d0c10c802500820b2c0e985d70dc9021625982b30dea456c06f408383fe1c9203fc041009a08040ff8619007e00ec1d2822f00f206440a4834d0106024c042857d0afe0e0c13f8075096201fa042c04100f200fc049803b009a07fc1a682030402186405287251172029c3bd8549080a00ac0a885d70109029e020804d074a07fc03c803f0402024c05287250b6a00ec2d080a729b2146a053c041009a07fc392803f012600ec1a681490a2e10ba052c04100760d340a483a50b425364020807f0b6a22ac2914083808200ec02682010c320e94117837106f61edc041407f80fe0002051c2ff0a3902660a4834d01d90136020803b009a00fc1a68149012f03b40884093808200ec08840858292026202ec05d06d9020e02083a526ed01fe392814f00fe3d7c80d879505420b1a03fc14f03ce033c1e682a11ead01de000814f0e4a0d72026c041074a168402683ce80cb0194074406da1ae0102026c04d008201b404290d680db010401d803f06a601041d285a10356020c0c8822f0776029c01d828505060e0418c831306f60abc077840f00aa036c948403f80820e941179333049a44cc01f856b00da54ec89f926d18f6097a036c041049a0e94117803f0ad61b2c290808322664ccc0c88209060a073c5688d42807f010403c933301c244cc18f803f14d22a342458a70807f0104051913300760d3c18f83b70a4201dc99980e102220934117803f1d8a024c03681c5177d01b60368bf9180e124ca9580c7019100fe020852101060edc99983a5045e00fc643886480db046c153816d05f21e3a029c651005501461da90e125950106029806d0082014403f406d80da0146029827b017622c48f0955b012e033480a805500a2029402980bb01a206dc37f8e4a814b014c05d86a10b464aac8ad80a501620ae2052c0530d42168c95584e10ad6127414580a4812f032c029c05304a6017c04b40ed80be38fa075c3852069014e02994a681d338d462e842e81a3028c05d809d0197370406540bf843e) (ReplayFast.packedGroup 6 0x6600d800702ba0064004826b004602a48f093d700e20eec142830905e1008e0ae801b000e0064135828704aa039408c40198dae1ab43cb8118800b00140ae8009000a556c0018007003604440a9940f04aa0a1c36b8118800b556c00180050036002405d8077004600649198505077607540c487de8033008c05d80290032556c003801b001204440ad80310776002408882c50006095418e81e90a460d4c105930d095e027c04681a903da00e2018d55b0006001c00d800906a20d3404f81e52b3e095404681550dba4ec2011c0192ab6001c00d80090222155c3dd801302b618ac18e834d23220794156959f011a0b4c9d84019aab6001400d80090222006405d80770046155c3dd83c10e4a004c16283bb02560754377402380ee02ec00481110a06143c0ad82c50fbe11341f685ff0bee19fc39183bb06160a3200cd55b000e006c00481110032008c38992330622106c08c8047050d008eaad8003000e006c0048023061a48ca011c0430afa14442578119008e1b7403f8287011e22e200cc00902fd001e00381910036002404e812706fe100c01285ef0032008c26880310192048402c905501d900c600381270012006c1bf80250032008c268809d080617bc000803101da011402cc36f06ce0194024819102e6161c2538288808b001c0008031001204441f58019013a4a8420185ed024e15dc11d80588063002408883eb00360dfc0128019013a1ca46874023813a052406681f502b90066093802901764c0426581c6800f008c34191e52362006400280070cf6059a011c0092356006c0888023008a00c42008403014a004c2f78091019205240148063021a4ec4046819f0851024600087b307d6047c7e740318012008c0228111000600d4018800700f2004c1ff85ed232e32bc0db80c71c9d001eaad80350006001c00d8009022205740a987bb0296503c18688f30192055c0a880830ae204f2022c0090dc246d441b92a1015e03840bf402380464bfc06e92a08047006c00491ab022208a4111845103fe563c0228079284a4c041a686e32b2a0a040114045823e3f3c0b08e488047006c004834d05ae023441c401b81360024088805f015a011471580791c59005608880098036008c0008009002a4a8400291b50156000c05492ff07d202d200ac023002a0024a9c86e1009d0206a21808d045e09dc04088908013008c00487b300d50026048800901d50246011800107d2024413a811f2151024657781192356008c04880b910a2051419f81008173062c0c04091a3560f04392850d028a0cfca4e8182802b030c00d801480bb18ac0734015802a017203fc2cb0ea6039a02ec05d25fe059200ac023002a0662021c0c90a364a6c28e40238046010c03f83ff1172010c03f92b7236a029c349407f8052010c01180a701920294464813d02da03fc02bc8b90f1a0ba2021c043014e01aa021c0a700fe1b8402780a700fe1b840b786d70dba010c8c492ef234a4bdc02b8ad902be05d40c2825b2ad60d0c1a282612ae6024203fc043014e01fc02e91a525ee050c01180a7028211740c2956b068a49ea021c0a7014a12a427180230192010c42382fa8087029c08c80a702b2040c05284a909c615a401180c9232e010c005813910760bbc90f87c70a2902ce0928122803702c4053801b01de06c48cc9539035e05dc2fb800b017202ec03b81b4803702cc03c801a816702cc00d8d4b037102ce0d2804c807b007401e80d0809b04fc0594041814e06c4026401b814e05dc09a801d0e4a0104053801d0e4a036c00d8000826b05dc0538001026e010409a4177814e06c4a9c80bc826b036c00dc0b1026a006c6108a9502ee318a09bc13510a104ce0328097026504960e083c3065a3eea091cfb7024a3f12045c7b10116033208dc197032206540ce94bd002d03467c28f46818f0f1c1ef8358817334d4692841d1909027601880350199010e04e80b91bee010c6e440b9870a10746e2409d9942327420b8c9280cf0f347aa403f807e42fc74d83c321610136a9c934d0099004e058809d018e02e4009801d24e220d40aa4013818e3904009806700f2025c7228671026d019e00980b900ce03440004067816202e408880c70ce2019c724841501ee06ec71a40d18162004c09180d1069e0ed41ed811b073e023416d8e1c824748342a24013817202c406381c31c8207148c880130ce2048a0e2c35312d238fa0e1ce410176070a009c0c71c82004c091ce4907ea0214091401380263914042c0791c9d004e06380b9014a11cc09f80850832193c36d8ad90cde189400941c39c8a04fc1fa95391c91031e058811100be132c26c80af018e00a40e38079038a070c1d58e4925fe030a0e3c0a5032211b43d88587006241520e1c0b9190a390c32f80b70062070a0e2c0af00f239120e1c4cb014a4a9c2c340af816202ba0e0ce490756390a057c0af022105ae0e1816b03820f0c74e41c3a182429c1ef8e9283830eac0b541bb95f20474210413f827e0e1c0dd41bf9f2e0e1c7cc41bb87f2390a0dcc0770176029c05883ff080217c42f78005000e113425a87de836f01dc05d840107fe00142f885ef049206d622687de836706cc001800b0fbe113433f905515b217bc3d8866f0f3a0d920d9c06515b104f63d980c90ff602942548587027a100c00280030181)) (q (ReplayFast.packedGroup 6 0x1c1fd80051c89001e002800705ee017c722400381be0054005805f00063912003c00718d5002e17b80068013002c08840018222002c00487590012127c00080b1001a46d4085400d82d6000620a8009001a01f40d580a7000100360088079001a06c4043400d802201e47278fdd07be3f02000c03d0001002e00683dd0026002c058800f00f2005c3c380b3249a516425180b6802f002c03c8009009a06ac05e401182ee02ca006c011001a0d1c19e800f065e002c00483470ce2010401f40138016004c07d817b2bb9004e00580090042004ca5b9367003e01e47c340138012002c01080b1011a004475a8b3900f6318437e82ab1f9202247e240118012127a005c00b002607f4007801101ad004e00980118016003c19e818507ba0044036816508364a3c028401180220cf40c3959121b600d40c280d5022a002424f81288027002c007928f003e03aa008c00b0232003c9478011067a49bc20d80508023002c00f805a801b003c468400b80120044005833d00a60142005c013001e0d1c004802b22861944013800b003e0032009c0090ce1004600787250c9a003c004833d2596061c0c2839d062200441e0866c8023436c05f400f801e0024053817d093e04ba007c0a7001e0cf400f8036801f029c0c2800f0232145c09d801f2025003e0538187109619ca006c72520a2405c39b905a80171c9400e8c3b0e32033c1798b7a800f001c006800b17be0f741a08aee80172bbc00481110016001c007800d0006155c0998a23002220d420a918901ee2a540718bfd0c2a1c02008c01100160adc0018c630e061a840254011800e000c00780090016155c099811107e20042005c009000e000c006810502220294078800f0026149454a8c6700be04740058bdf0662477c0b88bfd0f2251f43cd86271445002e0048007000600340828111014a03c454a8c67023a003c009920d04da1c94428814f015a026c7704007801a000c0048017020e308400381050015001e0048111066600340018017020e001a00bca2300120444666800d0006318c08281a10015003e006800e8023288c63186fd098e3542007c0030125003600780970012002c0078c670982003400780090222004400180a301fa004c19983bd037a005c511932717be0cdc7cd8069037d005e05183bd289e03a4001802901fa064c0c78117013a0132008cc67071a318c175817901a62ff40988a22801f0034001800901960444631833302f2001c9f98bfc801b025c610400b98ce30844d1872d1529001e63182f51529001624f80038012044402f80090006000404294170221000e0038003032600a409e8005010a01aa003c00327e600140428119000e000c9f980a30326029409080ff26ca160c02b4007a56e0ffc2f885ed0e461a4a002c08500061b8400380a30009001e00192f725de0362002c083014a0182001c01b000600bc0898097001204449b3808d035a017c71240038006001c00281190dc2001c001804f000b000c003801b00d646240504003800a00a405d8003001e00342669151001500360078009001a01dc05d8029000a155c23587e701ba043a007c009001a000c0029161001611ac41c400b8012000c03c8005000e006c07080130032000490d8155008e4f6c392800a801b000c03b80bb0052001400d800902220644024800d002604240e784cd00e61dfc04c400d800601dc002801b002200b4006905500de03d4012400d8036001c00180090aae00340028011005a06440148077017600ec0d1804902d21f7c257850300f2005c1a882930dba003a00bc01b000a00a4001819100ee01240089015005a002405d803b0aae1f9c3ef84af034605a4003800d002e0dc403a802303de113c0aa402380f2001c00d80f900ba1b74149401785920a2416680f90595004600180090aae006c03b8049032202ec0148005000e03b41b383a328f61a8405480110fbe00ec2578033002e1b4c144401785121b5c31982ca8023000c002800901da0e8ca3d80a906ce075400d400d832201dc05d80290012465c07985f7018218d40c6400380ee01e401480050036002400680030022462402a81470032155c1b2810f109e046c0798501082249dc00b401981c20a5a00bc1910006003403b80bb00f20024084884f03661b8a008c079000e04b2005c06700390016003801b0012044400c8079017601dc0088005058a1f7c00b800b07da04b48c48055050d005e00c80bb002201dc0048111000a0b143ef916102b600c441c40058022008c00c807701760014003801b082a055402386dd04d6563c3ef9161254e20e2008c0090032001c00d80430aae12bc1f7801b0afa006401485810012001c021855701e6140c25781550dba003c01c80050222056c1a883530636004400b400f83be003a021c57d00ee00a400984ab008a055436e8667001f003c07340398962066a008c019000e006c00882350afa01dc01480090072010c1a6804502aa011c36e86670436087400780e7050a1bb4aca40458b0215f4283829680870eec04a83c902c500e62c0857d00ee01e40148013065604b2018c023003201e400280070036480c046825502aa011c36e80c50101008e00c8077017600a4002801b001204440c887b10116069c024809f0016004403787290b0e008c0ad83530efe0d32011c5050299) (ReplayFast.packedGroup 0 0xa0024001800700010026004800780be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28928 : (runProg 6 (evenMask 217) (s28928,get4 s28928 0) p28928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h62 h63 h64 h68 h80 h88 h100 h102 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28928 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R Z7569 u88 88),(R u1 Z18 1)⟩,⟨Z968,(R Z5140 u103 103),Z968,Z968⟩,⟨(R (R Z1760 u100 100) u102 102),Z5693,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2516 113),Z6648,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3878,Z7738,Z267⟩,⟨Z1193,(R (R Z5268 u100 100) u102 102),Z1193,Z1193⟩,⟨(R u8 Z2037 8),(R Z5964 u68 68),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2731,(R Z6853 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z500,(R (R Z4419 u63 63) u127 127),Z500,Z500⟩,⟨Z1388,Z5418,Z1388,Z1388⟩,⟨Z2217,Z6238,Z2217,Z2217⟩,⟨(R u60 Z2961 60),(R Z7110 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4978 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5534 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6436,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7644 u88 88),(R u1 Z39 1)⟩,⟨(R Z1037 u88 88),(R Z5167 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1821,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z6723 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,(R (R Z4119 u63 63) u127 127),Z7772,Z320⟩,⟨(R u8 Z1221 8),(R (R Z5309 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z6006 u68 68),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6887,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z524,(R (R Z4550 u63 63) u127 127),Z524,Z524⟩,⟨Z1414,Z5443,Z1414,Z1414⟩,⟨Z2240,(R (R Z6308 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R Z3046 u124 124) u127 127),Z7161,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z5030 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5560 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R Z6480 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,(R (R Z7441 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7660 u88 88),(R u1 Z91 1)⟩,⟨Z1106,Z5209,Z1106,Z1106⟩,⟨Z1837,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R (R (R Z6783 u16 16) u68 68) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4206,(R Z7807 u64 64),(R u8 Z366 8)⟩,⟨Z1327,(R (R Z5332 u20 20) u103 103),Z1327,Z1327⟩,⟨Z2157,Z6088,Z2157,Z2157⟩,⟨Z2847,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z554,(R Z4631 u103 103),Z554,Z554⟩,⟨Z1450,(R Z5475 u102 102),Z1450,Z1450⟩,⟨(R u60 Z2259 60),(R (R Z6338 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7259,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z5066,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1604 u127 127),(R Z5599 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2457 u16 16),Z6538,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3525,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3825,(R (R Z7687 u64 64) u88 88),(R Z165 u20 20)⟩,⟨(R Z1144 u88 88),(R Z5239 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,(R (R (R Z5813 u63 63) u102 102) u127 127),Z1949,Z1949⟩,⟨Z2628,(R (R Z6825 u68 68) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1357,(R Z5366 u20 20),Z1357,Z1357⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨Z2883,Z7066,Z2883,Z2883⟩⟩,⟨⟨Z574,Z4916,Z574,Z574⟩,⟨(R u29 Z1477 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6376,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7352 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z921,Z5103,Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5633,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),Z6586,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3613,(R (R Z7481 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,Z7597,(R u65 Z22 65)⟩,⟨Z979,Z5144,Z979,Z979⟩,⟨Z1770,(R (R Z5709 u100 100) u103 103),Z1770,Z1770⟩,⟨Z2522,Z6664,Z2522,Z2522⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4051,Z7743,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1198 u88 88),(R Z5278 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R Z5976 u68 68),Z2041,Z2041⟩,⟨(R u62 Z2749 62),(R Z6857 u68 68),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z504,Z4451,Z504,Z504⟩,⟨Z1394,(R Z5423 u103 103),Z1394,Z1394⟩,⟨Z2222,Z6256,Z2222,Z2222⟩,⟨Z2992,(R (R Z7117 u64 64) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R Z4990 u63 63) u127 127),Z618,Z618⟩,⟨(R u29 Z1502 29),Z5538,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,(R Z6454 u88 88),Z2329,Z2329⟩,⟨Z3413,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7648 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z5182 u63 63) u127 127),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1825,(R (R Z5737 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R (R Z6736 u68 68) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4134,Z7776,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R Z5316 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z6020 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2810,(R (R Z6932 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z536,(R (R Z4559 u100 100) u103 103),Z536,Z536⟩,⟨(R u60 Z1420 60),(R Z5456 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2244,(R (R Z6314 u16 16) u80 80),Z2244,Z2244⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7191 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5041 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z5566,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6496,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,(R (R Z7445 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R Z7665 u88 88),(R u1 Z101 1)⟩,⟨Z1114,(R Z5214 u103 103),Z1114,Z1114⟩,⟨(R u45 Z1873 45),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4223 u103 103),(R Z7817 u64 64),(R (R u8 Z375 8) u16 16)⟩,⟨Z1336,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1336,Z1336⟩,⟨Z2162,Z6106,Z2162,Z2162⟩,⟨Z2859,(R Z6974 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z558,(R (R Z4671 u63 63) u127 127),Z558,Z558⟩,⟨Z1460,(R Z5482 u103 103),Z1460,Z1460⟩,⟨Z2269,(R (R Z6344 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5073 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5603,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6546,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3534,(R (R Z7465 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z218,Z3830,Z7698,Z218⟩,⟨Z1148,(R (R Z5246 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1989,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1989,Z1989⟩,⟨Z2667,(R Z6831 u68 68),Z2667,Z2667⟩⟩,⟨⟨Z478,(R Z4334 u102 102),Z478,Z478⟩,⟨Z1362,(R (R Z5385 u20 20) u102 102),Z1362,Z1362⟩,⟨Z2186,(R (R Z6174 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u49 Z2895 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z581,(R Z4939 u20 20),Z581,Z581⟩,⟨(R u93 Z1485 93),Z5514,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6388,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z926,Z5109,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R Z6600 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3617,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,Z7614,(R u65 Z28 65)⟩,⟨Z985,(R Z5151 u100 100),Z985,Z985⟩,⟨Z1811,(R (R Z5717 u102 102) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z6692,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4070,(R Z7747 u64 64),(R (R Z299 u72 72) u102 102)⟩,⟨(R u8 Z1204 8),(R Z5286 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2045 8),(R Z5988 u68 68),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u62 Z2754 62),(R Z6861 u68 68),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z508,Z4487,Z508,Z508⟩,⟨Z1406,Z5427,Z1406,Z1406⟩,⟨Z2229,Z6284,Z2229,Z2229⟩,⟨(R Z2996 u124 124),Z7129,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5001 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5544 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),(R Z6462 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3433,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R Z7652 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z5194 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R (R Z5749 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R Z6756 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4162,Z7785,(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),(R Z5320 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2835 u127 127),(R (R Z6936 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z543,(R (R (R Z4588 u63 63) u100 100) u127 127),Z543,Z543⟩,⟨(R u60 Z1429 60),(R (R Z5463 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,(R (R Z6321 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u60 Z3056 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5053 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6512,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,(R (R Z7450 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7669 u88 88),(R u65 Z125 65)⟩,⟨Z1121,Z5218,Z1121,Z1121⟩,⟨Z1936,(R Z5797 u102 102),Z1936,Z1936⟩,⟨(R u113 Z2605 113),(R (R Z6806 u68 68) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4238,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R Z5345 u20 20),Z1347,Z1347⟩,⟨Z2171,(R Z6124 u88 88),Z2171,Z2171⟩,⟨Z2868,(R (R Z6981 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z562,(R (R Z4707 u63 63) u127 127),Z562,Z562⟩,⟨(R Z1464 u124 124),Z5488,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6354 u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5083 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1639,Z1639⟩,⟨Z2472,Z6560,Z2472,Z2472⟩,⟨Z3564,(R (R Z7470 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3863,Z7710,(R u65 Z232 65)⟩,⟨Z1154,(R (R Z5257 u63 63) u127 127),Z1154,Z1154⟩,⟨Z2001,(R (R Z5849 u63 63) u127 127),Z2001,Z2001⟩,⟨(R (R Z2679 u100 100) u124 124),(R Z6841 u68 68),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨Z488,(R (R Z4365 u63 63) u127 127),Z488,Z488⟩,⟨Z1370,(R Z5398 u20 20),Z1370,Z1370⟩,⟨Z2197,Z6194,Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4951 u20 20) u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z5521,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6404 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R (R Z7409 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z933,(R Z5117 u100 100),Z933,Z933⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6616,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,Z7497,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3684,(R Z7640 u88 88),Z35⟩,⟨Z1019,(R Z5160 u102 102),Z1019,Z1019⟩,⟨(R Z1815 u100 100),(R (R (R Z5724 u63 63) u102 102) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2530 49),(R Z6708 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4087 u102 102),Z7757,(R u8 Z309 8)⟩,⟨(R u8 Z1211 8),(R (R Z5297 u63 63) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2050 8),(R Z5996 u68 68),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6868 u64 64) u68 68),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4512 u63 63) u127 127),Z512,Z512⟩,⟨Z1410,(R Z5435 u103 103),Z1410,Z1410⟩,⟨Z2236,(R (R Z6300 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 Z3009 60),(R Z7151 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z671,(R Z5015 u100 100),Z671,Z671⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5553 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6470 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3451,(R (R Z7435 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3741,(R Z7656 u88 88),(R Z87 u68 68)⟩,⟨Z1095,(R Z5203 u20 20),Z1095,Z1095⟩,⟨Z1833,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2577 49),(R (R (R Z6779 u16 16) u68 68) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z359 8),Z4175,Z7799,(R u8 Z359 8)⟩,⟨Z1310,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1310,Z1310⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6940 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z547,(R Z4603 u102 102),Z547,Z547⟩,⟨Z1442,(R Z5469 u100 100),Z1442,Z1442⟩,⟨Z2253,(R (R Z6330 u16 16) u80 80),Z2253,Z2253⟩,⟨(R u60 Z3066 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z750,Z5062,Z750,Z750⟩,⟨(R u93 Z1582 93),Z5587,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z6528,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,(R (R Z7454 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R Z7676 u88 88),(R u65 Z129 65)⟩,⟨Z1139,Z5229,Z1139,Z1139⟩,⟨Z1945,(R Z5803 u102 102),Z1945,Z1945⟩,⟨(R u113 Z2615 113),(R (R Z6821 u68 68) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,(R (R Z5353 u20 20) u100 100),Z1353,Z1353⟩,⟨Z2177,Z6134,Z2177,Z2177⟩,⟨Z2874,(R Z7015 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z567,(R Z4905 u20 20),Z567,Z567⟩,⟨(R u29 Z1471 29),Z5494,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6362,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7335 u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z906 u20 20),(R Z5092 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1655 u80 80),(R (R (R Z5624 u63 63) u102 102) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2482,Z6572,Z2482,Z2482⟩,⟨Z3589,(R (R Z7476 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u8 Z251 8),Z3874,(R Z7722 u64 64),(R u8 Z251 8)⟩,⟨Z1167,Z5261,Z1167,Z1167⟩,⟨Z2033,(R (R Z5865 u63 63) u127 127),Z2033,Z2033⟩,⟨(R u113 Z2708 113),(R (R Z6847 u64 64) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z4378,Z496,Z496⟩,⟨Z1381,(R (R (R Z5407 u20 20) u63 63) u127 127),Z1381,Z1381⟩,⟨Z2209,Z6224,Z2209,Z2209⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7099,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z601,Z4962,Z601,Z601⟩,⟨(R u93 Z1493 93),Z5527,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3352,(R (R Z7416 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z959 u20 20),Z5127,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1735,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6632,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,Z7534,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z7570 u88 88),(R u65 Z19 65)⟩,⟨Z969,Z5141,Z969,Z969⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5697 u63 63) u127 127),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2517 113),(R Z6652 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3879,(R Z7740 u64 64),Z281⟩,⟨(R Z1195 u88 88),(R (R Z5269 u100 100) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2038,(R Z5968 u68 68),Z2038,Z2038⟩,⟨Z2734,(R Z6854 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z501,(R (R Z4420 u63 63) u127 127),Z501,Z501⟩,⟨Z1390,Z5420,Z1390,Z1390⟩,⟨Z2218,Z6244,Z2218,Z2218⟩,⟨(R u60 Z2962 60),(R Z7111 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z615 u68 68),Z4979,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1499 93),Z5535,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7645 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z5171 u63 63) u103 103) u127 127),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1822,Z5732,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z6724 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,(R (R Z4120 u63 63) u127 127),Z7773,Z340⟩,⟨(R Z1223 u20 20),(R Z5313 u20 20),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6008 u68 68),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2787,(R Z6889 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z525,(R (R Z4551 u63 63) u127 127),Z525,Z525⟩,⟨Z1416,Z5449,Z1416,Z1416⟩,⟨Z2241,(R (R Z6309 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7171 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z714,(R (R (R Z5035 u63 63) u103 103) u127 127),Z714,Z714⟩,⟨(R u93 Z1532 93),(R Z5561 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),(R Z6484 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R (R Z7442 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7662 u88 88),(R u1 Z92 1)⟩,⟨Z1107,Z5210,Z1107,Z1107⟩,⟨Z1838,(R Z5774 u100 100),Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R (R (R Z6784 u16 16) u68 68) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4215 u100 100),(R Z7811 u64 64),(R u8 Z369 8)⟩,⟨Z1329,(R Z5334 u20 20),Z1329,Z1329⟩,⟨Z2158,Z6092,Z2158,Z2158⟩,⟨Z2850,Z6950,Z2850,Z2850⟩⟩,⟨⟨Z555,(R (R (R Z4647 u63 63) u103 103) u127 127),Z555,Z555⟩,⟨Z1451,(R Z5476 u102 102),Z1451,Z1451⟩,⟨Z2260,(R (R Z6340 u16 16) u80 80),Z2260,Z2260⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z5067,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z5600 u103 103),Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),Z6540,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3528,(R (R Z7461 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z194,Z3826,Z7689,Z194⟩,⟨(R Z1145 u88 88),Z5240,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1950,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1950,Z1950⟩,⟨(R u60 Z2645 60),(R (R Z6826 u68 68) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨Z1358,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1358,Z1358⟩,⟨Z2183,Z6156,Z2183,Z2183⟩,⟨(R Z2888 u88 88),(R (R Z7069 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z575,(R (R Z4920 u63 63) u127 127),Z575,Z575⟩,⟨(R u29 Z1480 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2301 45),Z6380,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3318,Z7354,Z3318,Z3318⟩⟩,⟨⟨Z922,Z5104,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5637 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z6588,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3614,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7605,(R u65 Z24 65)⟩,⟨Z980,(R (R Z5147 u63 63) u127 127),Z980,Z980⟩,⟨Z1788,(R Z5710 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2523 49),Z6668,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4054,Z7744,(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1199 u88 88),(R Z5279 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2042,(R Z5980 u68 68),Z2042,Z2042⟩,⟨Z2750,(R Z6858 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z505,(R (R Z4466 u63 63) u127 127),Z505,Z505⟩,⟨Z1395,Z5424,Z1395,Z1395⟩,⟨Z2223,Z6268,Z2223,Z2223⟩,⟨(R (R Z2993 u124 124) u126 126),Z7121,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4991,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5541 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),(R Z6456 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R Z7649 u88 88),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z5183,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z5738,Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R Z6741 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4138,Z7779,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z6024 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2817,(R (R Z6933 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z539,(R Z4563 u100 100),Z539,Z539⟩,⟨(R u60 Z1423 60),Z5458,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2245 60),(R (R Z6316 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3051 u127 127),(R (R Z7193 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z721 u80 80),Z5042,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z5568,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),Z6500,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3464,(R (R Z7446 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R (R Z7666 u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z1116,Z5215,Z1116,Z1116⟩,⟨(R u45 Z1886 45),(R (R Z5790 u102 102) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2602 113),(R (R (R Z6790 u16 16) u68 68) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4226,Z7821,(R (R u8 Z377 8) u16 16)⟩,⟨Z1341,(R Z5340 u20 20),Z1341,Z1341⟩,⟨Z2164,Z6114,Z2164,Z2164⟩,⟨(R Z2864 u64 64),(R Z6975 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z559,(R (R Z4690 u63 63) u127 127),Z559,Z559⟩,⟨(R Z1461 u124 124),(R Z5483 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2272,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2272,Z2272⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5077 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5607 u63 63) u127 127),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2466,Z6548,Z2466,Z2466⟩,⟨Z3536,(R (R Z7466 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3855,Z7699,(R u65 Z221 65)⟩,⟨Z1149,Z5247,Z1149,Z1149⟩,⟨Z1994,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1994,Z1994⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z6838 u64 64) u68 68),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z483,Z4342,Z483,Z483⟩,⟨Z1363,(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),Z1363,Z1363⟩,⟨Z2187,Z6180,Z2187,Z2187⟩,⟨(R u113 Z2921 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z585,(R Z4940 u20 20),Z585,Z585⟩,⟨(R u93 Z1486 93),Z5515,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6392,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3331,(R (R Z7403 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z927,Z5110,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5649 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6604,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3618,(R (R Z7486 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R Z7636 u88 88),(R u65 Z29 65)⟩,⟨Z986,(R (R (R Z5156 u63 63) u100 100) u127 127),Z986,Z986⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5718 u102 102),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z4073,Z7748,Z300⟩,⟨Z1205,(R Z5287 u103 103),Z1205,Z1205⟩,⟨(R u8 Z2046 8),(R Z5990 u68 68),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2757,(R (R Z6862 u64 64) u68 68),Z2757,Z2757⟩⟩,⟨⟨Z509,Z4498,Z509,Z509⟩,⟨Z1407,(R (R Z5430 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2231,(R (R Z6294 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R Z2998 u124 124) u126 126),Z7145,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5006,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5546 u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2334 45),(R Z6464 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7653 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R Z5196 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R (R (R Z5753 u100 100) u102 102) u103 103),Z1830,Z1830⟩,⟨Z2574,(R (R Z6763 u64 64) u68 68),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z354 8),Z4163,(R Z7786 u64 64),(R u8 Z354 8)⟩,⟨(R u93 Z1299 93),(R Z5321 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),(R (R Z6937 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z544,(R (R Z4591 u102 102) u103 103),Z544,Z544⟩,⟨(R u60 Z1432 60),(R (R Z5464 u100 100) u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2250 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R (R Z7197 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5057 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z5577,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),Z6516,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3493,(R (R Z7451 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7670 u88 88),(R u65 Z126 65)⟩,⟨Z1127,(R (R Z5221 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1937,(R Z5798 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2612 113),(R Z6810 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,(R (R Z4250 u63 63) u127 127),Z429,Z429⟩,⟨Z1348,(R Z5347 u20 20),Z1348,Z1348⟩,⟨Z2174,Z6126,Z2174,Z2174⟩,⟨Z2869,Z7001,Z2869,Z2869⟩⟩,⟨⟨Z563,(R (R Z4708 u63 63) u127 127),Z563,Z563⟩,⟨(R Z1465 u124 124),Z5489,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2290 u100 100),(R Z6356 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7305 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5084 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,(R (R Z5617 u102 102) u103 103),Z1645,Z1645⟩,⟨Z2473,Z6564,Z2473,Z2473⟩,⟨Z3566,(R (R Z7471 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3866,(R Z7711 u64 64),(R u65 Z233 65)⟩,⟨Z1155,(R Z5258 u100 100),Z1155,Z1155⟩,⟨Z2030,Z5853,Z2030,Z2030⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z6842 u68 68),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z489,(R (R Z4366 u63 63) u127 127),Z489,Z489⟩,⟨Z1374,(R Z5399 u20 20),Z1374,Z1374⟩,⟨Z2198,Z6196,Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4952,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5522 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z934,Z5121,Z934,Z934⟩,⟨Z1723,(R (R Z5662 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6620,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7500 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3707,(R Z7641 u88 88),(R u1 Z36 1)⟩,⟨Z1024,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1024,Z1024⟩,⟨(R Z1817 u103 103),(R Z5725 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6712 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z310 8),Z4094,(R Z7758 u64 64),(R u8 Z310 8)⟩,⟨(R u8 Z1215 8),Z5298,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6000 u68 68),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2782 u126 126),(R Z6872 u68 68),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z518,(R Z4519 u102 102),Z518,Z518⟩,⟨Z1411,Z5437,Z1411,Z1411⟩,⟨Z2237,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2237,Z2237⟩,⟨(R Z3025 u63 63),Z7152,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5554 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R Z6472 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R (R Z7436 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7657 u88 88),Z88⟩,⟨Z1096,(R Z5204 u20 20),Z1096,Z1096⟩,⟨Z1834,(R (R Z5762 u100 100) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R (R (R Z6780 u16 16) u68 68) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4186 u63 63) u127 127),Z7800,(R u8 Z360 8)⟩,⟨Z1321,(R Z5328 u20 20),Z1321,Z1321⟩,⟨Z2150,Z6072,Z2150,Z2150⟩,⟨Z2840,(R (R Z6941 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z548,(R (R (R Z4618 u63 63) u102 102) u127 127),Z548,Z548⟩,⟨Z1444,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1444,Z1444⟩,⟨(R u60 Z2254 60),(R (R Z6332 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3067 60),(R Z7247 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z767,(R Z5063 u100 100),Z767,Z767⟩,⟨(R u93 Z1590 93),Z5592,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z6532 u64 64),Z2435,Z2435⟩,⟨Z3503,(R (R Z7455 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R Z7683 u88 88),(R u65 Z130 65)⟩,⟨Z1140,Z5230,Z1140,Z1140⟩,⟨Z1946,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2616 113),(R (R Z6822 u68 68) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,(R Z5358 u20 20),Z1354,Z1354⟩,⟨Z2178,Z6138,Z2178,Z2178⟩,⟨Z2877,Z7017,Z2877,Z2877⟩⟩,⟨⟨Z568,Z4906,Z568,Z568⟩,⟨(R u29 Z1473 29),Z5495,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6364,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7344,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z907 u20 20),Z5096,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5626 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),Z6576,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3591,(R (R Z7477 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3875,Z7733,(R u8 Z261 8)⟩,⟨Z1169,Z5263,Z1169,Z1169⟩,⟨(R u8 Z2034 8),Z5910,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2713 113),(R Z6848 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,(R Z4386 u102 102),Z497,Z497⟩,⟨Z1383,(R Z5408 u20 20),Z1383,Z1383⟩,⟨Z2210,Z6228,Z2210,Z2210⟩,⟨(R u60 Z2950 60),Z7100,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z607,(R (R Z4965 u63 63) u127 127),Z607,Z607⟩,⟨(R u93 Z1495 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6420,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,(R (R Z7419 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z960 u20 20),Z5131,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1736,(R Z5681 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6636,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,Z7547,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7571 u88 88),(R u65 Z20 65)⟩,⟨Z970,Z5142,Z970,Z970⟩,⟨(R Z1762 u100 100),(R (R Z5701 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2519 113),Z6656,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z3881,Z7741,Z290⟩,⟨(R Z1196 u88 88),(R (R (R Z5276 u63 63) u100 100) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u8 Z2039 8),(R (R (R Z5970 u16 16) u68 68) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u62 Z2742 62),(R (R Z6855 u64 64) u68 68),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z502,Z4422,Z502,Z502⟩,⟨Z1391,(R Z5421 u100 100),Z1391,Z1391⟩,⟨Z2219,(R Z6248 u88 88),Z2219,Z2219⟩,⟨(R u62 Z2965 62),(R Z7112 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4980,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1500,Z5536,Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7646 u88 88),(R u1 Z41 1)⟩,⟨(R Z1039 u68 68),Z5173,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1823,Z5733,Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R (R Z6730 u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,(R Z4126 u20 20),Z7774,Z343⟩,⟨Z1254,(R Z5314 u20 20),Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R Z6012 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2797,Z6894,Z2797,Z2797⟩⟩,⟨⟨Z528,(R (R Z4554 u100 100) u102 102),Z528,Z528⟩,⟨(R u60 Z1417 60),Z5450,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,(R (R Z6310 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7173 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z5036,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5562 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6488 u88 88),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3460,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R Z7663 u88 88),(R u1 Z99 1)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨Z1839,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1839,Z1839⟩,⟨(R u49 Z2589 49),(R (R (R Z6785 u16 16) u68 68) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4218 u102 102),(R Z7814 u64 64),(R u8 Z372 8)⟩,⟨Z1330,(R Z5335 u20 20),Z1330,Z1330⟩,⟨Z2159,Z6096,Z2159,Z2159⟩,⟨Z2853,Z6952,Z2853,Z2853⟩⟩,⟨⟨Z556,Z4655,Z556,Z556⟩,⟨Z1453,(R Z5477 u102 102),Z1453,Z1453⟩,⟨(R u60 Z2261 60),(R (R Z6341 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7294 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z776,Z5068,Z776,Z776⟩,⟨(R Z1627 u16 16),Z5601,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6542,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3531,(R (R Z7462 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3827,(R Z7696 u64 64),(R u1 Z195 1)⟩,⟨Z1146,Z5241,Z1146,Z1146⟩,⟨Z1983,(R Z5823 u103 103),Z1983,Z1983⟩,⟨(R Z2651 u20 20),(R (R Z6827 u68 68) u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z472,Z4327,Z472,Z472⟩,⟨Z1359,(R (R (R Z5373 u20 20) u100 100) u102 102),Z1359,Z1359⟩,⟨Z2184,Z6172,Z2184,Z2184⟩,⟨(R Z2889 u88 88),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z579,Z4922,Z579,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),Z5510,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2302 45),Z6384,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,Z7359,Z3319,Z3319⟩⟩,⟨⟨Z923,(R Z5105 u100 100),Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z6592,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3615,(R (R Z7483 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,Z7608,(R u65 Z25 65)⟩,⟨Z981,(R (R Z5148 u100 100) u102 102),Z981,Z981⟩,⟨Z1789,(R Z5712 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6676,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4058 u20 20),Z7745,(R (R Z297 u72 72) u102 102)⟩,⟨Z1200,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1200,Z1200⟩,⟨(R u8 Z2043 8),(R (R Z5982 u68 68) u88 88),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u62 Z2751 62),(R Z6859 u68 68),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z506,(R (R Z4467 u63 63) u127 127),Z506,Z506⟩,⟨Z1396,Z5425,Z1396,Z1396⟩,⟨Z2224,Z6272,Z2224,Z2224⟩,⟨(R (R Z2994 u124 124) u126 126),Z7122,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4995,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5542 u100 100) u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2331 45),(R Z6458 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R Z7650 u88 88),(R u65 Z66 65)⟩,⟨Z1065,(R (R Z5186 u63 63) u127 127),Z1065,Z1065⟩,⟨Z1827,(R (R Z5742 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R (R Z6747 u64 64) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4151 u100 100),Z7780,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5318 u20 20) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2820,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z541,(R (R (R Z4586 u63 63) u100 100) u127 127),Z541,Z541⟩,⟨Z1425,Z5459,Z1425,Z1425⟩,⟨Z2246,(R (R Z6318 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u60 Z3054 60),(R (R Z7194 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z722,(R (R Z5046 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1556 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z6504,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,(R (R Z7447 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R Z7667 u88 88),(R u1 Z103 1)⟩,⟨Z1118,Z5216,Z1118,Z1118⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2603 113),(R (R (R Z6791 u16 16) u68 68) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4227,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1344,(R Z5341 u20 20),Z1344,Z1344⟩,⟨Z2166,Z6118,Z2166,Z2166⟩,⟨(R Z2866 u64 64),(R Z6976 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z560,(R (R Z4691 u63 63) u127 127),Z560,Z560⟩,⟨(R Z1462 u124 124),(R Z5484 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2275,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2275,Z2275⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5079 u20 20) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5608 u100 100) u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2467,Z6552,Z2467,Z2467⟩,⟨Z3545,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3860,Z7703,(R u65 Z226 65)⟩,⟨Z1151,Z5253,Z1151,Z1151⟩,⟨Z1996,(R (R Z5842 u63 63) u127 127),Z1996,Z1996⟩,⟨(R Z2676 u124 124),(R Z6839 u68 68),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z484,Z4347,Z484,Z484⟩,⟨Z1368,(R (R Z5393 u20 20) u103 103),Z1368,Z1368⟩,⟨Z2188,(R Z6186 u88 88),Z2188,Z2188⟩,⟨(R u113 Z2927 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4941 u20 20),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1487 93),Z5516,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6396,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,(R (R Z7406 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z929,Z5111,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7637 u88 88),(R u65 Z31 65)⟩,⟨Z988,(R Z5158 u102 102),Z988,Z988⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5719 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6701,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z306 8),Z4074,Z7751,(R u8 Z306 8)⟩,⟨(R u8 Z1209 8),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2048 8),(R Z5992 u68 68),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2764,(R Z6863 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z510,(R (R Z4510 u63 63) u127 127),Z510,Z510⟩,⟨Z1408,Z5432,Z1408,Z1408⟩,⟨Z2232,(R (R Z6296 u16 16) u80 80),Z2232,Z2232⟩,⟨Z2999,Z7147,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5007,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6466 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3437,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7654 u88 88),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R Z5197 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R (R Z5754 u100 100) u102 102),Z1831,Z1831⟩,⟨Z2575,(R (R (R Z6764 u16 16) u68 68) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z356 8),Z4165,Z7797,(R u8 Z356 8)⟩,⟨Z1304,(R Z5322 u20 20),Z1304,Z1304⟩,⟨Z2133,Z6048,Z2133,Z2133⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6938 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z545,(R Z4594 u102 102),Z545,Z545⟩,⟨Z1440,(R (R Z5465 u100 100) u103 103),Z1440,Z1440⟩,⟨Z2251,(R (R Z6326 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u60 Z3061 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z747 u16 16),Z5058,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z6520,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R Z7671 u88 88),(R u65 Z127 65)⟩,⟨Z1128,Z5224,Z1128,Z1128⟩,⟨Z1940,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2613 113),(R (R Z6819 u68 68) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4251 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1349,Z1349⟩,⟨Z2175,Z6128,Z2175,Z2175⟩,⟨Z2871,Z7004,Z2871,Z2871⟩⟩,⟨⟨Z564,(R (R Z4719 u63 63) u127 127),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5490,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2291 u124 124),Z6358,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3310,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5087 u20 20) u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5618 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2475,(R Z6568 u64 64),Z2475,Z2475⟩,⟨Z3572,(R (R Z7472 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z244,Z3868,Z7716,Z244⟩,⟨Z1158,(R Z5259 u102 102),Z1158,Z1158⟩,⟨Z2031,(R (R Z5856 u63 63) u127 127),Z2031,Z2031⟩,⟨(R u49 Z2682 49),(R Z6845 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,(R (R Z4367 u63 63) u127 127),Z491,Z491⟩,⟨Z1377,(R (R (R Z5402 u20 20) u63 63) u127 127),Z1377,Z1377⟩,⟨Z2199,Z6208,Z2199,Z2199⟩,⟨Z2942,(R (R Z7080 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z594,Z4959,Z594,Z594⟩,⟨(R u93 Z1491 93),Z5525,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3341,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z936,Z5122,Z936,Z936⟩,⟨Z1729,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z6624,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R Z7503 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R (R Z7642 u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1030,(R Z5165 u103 103),Z1030,Z1030⟩,⟨Z1819,(R Z5726 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R (R (R Z6716 u16 16) u68 68) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z316,Z4095,Z7769,Z316⟩,⟨Z1216,(R (R Z5302 u63 63) u127 127),Z1216,Z1216⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R Z6002 u68 68),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z6873 u64 64) u68 68),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z519,(R Z4521 u103 103),Z519,Z519⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨Z2238,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2238,Z2238⟩,⟨Z3041,Z7154,Z3041,Z3041⟩⟩,⟨⟨(R Z693 u16 16),(R Z5024 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6476 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3454,(R (R Z7437 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R Z7658 u88 88),(R u1 Z89 1)⟩,⟨Z1099,(R (R (R Z5207 u20 20) u63 63) u127 127),Z1099,Z1099⟩,⟨Z1835,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4187 u63 63) u127 127),Z7801,(R u8 Z363 8)⟩,⟨Z1322,(R Z5329 u20 20),Z1322,Z1322⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨Z2844,(R (R Z6943 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z550,(R (R (R Z4619 u63 63) u102 102) u127 127),Z550,Z550⟩,⟨Z1445,(R (R Z5473 u102 102) u103 103),Z1445,Z1445⟩,⟨(R u60 Z2256 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3068 60),Z7249,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z771 u80 80),(R Z5064 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z5593,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2446,Z6534,Z2446,Z2446⟩,⟨Z3505,(R (R Z7458 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z150,Z3820,(R (R Z7684 u64 64) u88 88),Z150⟩,⟨(R Z1142 u88 88),(R (R Z5234 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1947,(R Z5807 u102 102),Z1947,Z1947⟩,⟨(R u113 Z2617 113),(R (R Z6823 u68 68) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4298 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R (R (R Z5362 u20 20) u63 63) u127 127),Z1355,Z1355⟩,⟨Z2179,Z6140,Z2179,Z2179⟩,⟨Z2878,(R Z7026 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z569,Z4909,Z569,Z569⟩,⟨(R u29 Z1474 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6366,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7346,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z908,Z5098,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5627 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6580,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3594,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3876,Z7734,(R u8 Z262 8)⟩,⟨Z1172,Z5264,Z1172,Z1172⟩,⟨Z2035,(R Z5956 u68 68),Z2035,Z2035⟩,⟨(R u113 Z2719 113),(R Z6849 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,Z4406,Z498,Z498⟩,⟨Z1384,(R (R (R Z5411 u20 20) u63 63) u127 127),Z1384,Z1384⟩,⟨Z2211,(R (R Z6234 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7108 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4973,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1496 93),(R Z5532 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6424,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,(R (R Z7420 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z962,Z5133,Z962,Z962⟩,⟨Z1737,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6640,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R Z7565 u64 64),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3660,Z7589,(R u65 Z21 65)⟩,⟨Z972,Z5143,Z972,Z972⟩,⟨Z1765,(R (R Z5704 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6660,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4050,Z7742,(R Z294 u72 72)⟩,⟨(R Z1197 u88 88),(R (R Z5277 u102 102) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2040 8),(R (R (R Z5972 u16 16) u68 68) u80 80),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u62 Z2748 62),(R Z6856 u68 68),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z503,Z4442,Z503,Z503⟩,⟨Z1393,(R Z5422 u102 102),Z1393,Z1393⟩,⟨Z2220,Z6252,Z2220,Z2220⟩,⟨Z2982,(R Z7114 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4985,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R Z6452 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3410,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7647 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1040 u68 68) u88 88),Z5178,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1824,Z5734,Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4130,(R Z7775 u64 64),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),(R Z5315 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2090 45),(R Z6016 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2809 u63 63),(R (R Z6902 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z531,(R (R Z4555 u100 100) u102 102),Z531,Z531⟩,⟨Z1419,(R (R Z5453 u63 63) u127 127),Z1419,Z1419⟩,⟨Z2243,(R (R Z6312 u16 16) u80 80),Z2243,Z2243⟩,⟨(R Z3049 u124 124),(R Z7187 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),Z5037,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1553,Z1553⟩,⟨Z2382,(R (R Z6492 u64 64) u88 88),Z2382,Z2382⟩,⟨Z3462,(R (R Z7444 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R Z7664 u88 88),(R u1 Z100 1)⟩,⟨Z1111,(R Z5213 u102 102),Z1111,Z1111⟩,⟨Z1840,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1840,Z1840⟩,⟨(R u49 Z2590 49),(R (R (R Z6786 u16 16) u68 68) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4219 u102 102),(R Z7816 u64 64),(R (R u8 Z374 8) u16 16)⟩,⟨Z1335,(R Z5336 u20 20),Z1335,Z1335⟩,⟨Z2161,Z6102,Z2161,Z2161⟩,⟨Z2856,(R Z6973 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z557,(R (R Z4670 u63 63) u127 127),Z557,Z557⟩,⟨Z1456,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1456,Z1456⟩,⟨(R u60 Z2262 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5072 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),Z5602,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6544,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3533,(R (R Z7463 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,Z7697,(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),Z5242,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1987,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1987,Z1987⟩,⟨Z2661,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z475,(R Z4330 u100 100),Z475,Z475⟩,⟨Z1360,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z1360,Z1360⟩,⟨Z2185,(R (R Z6173 u16 16) u80 80),Z2185,Z2185⟩,⟨Z2893,(R (R Z7071 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z580,(R (R Z4936 u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1484 93),(R Z5511 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6386,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩,⟨⟨Z924,(R Z5107 u103 103),Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5642 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z6596,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3616,(R (R Z7484 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7611 u64 64),(R u65 Z26 65)⟩,⟨Z984,(R (R Z5149 u100 100) u103 103),Z984,Z984⟩,⟨Z1791,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1791,Z1791⟩,⟨(R u49 Z2525 49),Z6680,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4062,Z7746,(R Z298 u102 102)⟩,⟨Z1203,(R Z5285 u103 103),Z1203,Z1203⟩,⟨Z2044,(R (R Z5984 u68 68) u88 88),Z2044,Z2044⟩,⟨Z2753,(R Z6860 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z507,(R Z4476 u100 100),Z507,Z507⟩,⟨Z1402,Z5426,Z1402,Z1402⟩,⟨Z2225,Z6280,Z2225,Z2225⟩,⟨(R (R Z2995 u124 124) u126 126),Z7126,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4997,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5543 u100 100) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6460 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3432,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R (R Z7651 u64 64) u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z5193 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R Z5746 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4155 u102 102),(R Z7781 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6030,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6935 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z542,(R (R (R Z4587 u63 63) u100 100) u127 127),Z542,Z542⟩,⟨(R u60 Z1426 60),Z5460,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),(R (R Z6320 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),(R (R Z7195 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z724,(R (R Z5050 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1564 29),Z5572,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2393 45),Z6508,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3488,(R (R Z7448 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R Z7668 u88 88),(R u1 Z104 1)⟩,⟨Z1119,Z5217,Z1119,Z1119⟩,⟨Z1930,(R Z5796 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2604 113),(R (R (R (R Z6792 u16 16) u64 64) u68 68) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4235,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1345,(R (R Z5342 u20 20) u100 100),Z1345,Z1345⟩,⟨Z2170,(R Z6122 u88 88),Z2170,Z2170⟩,⟨Z2867,(R Z6977 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z561,(R (R Z4706 u63 63) u127 127),Z561,Z561⟩,⟨(R Z1463 u124 124),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2281,Z6352,Z2281,Z2281⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7300 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5081 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5610 u100 100),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2469,Z6556,Z2469,Z2469⟩,⟨Z3546,(R (R Z7468 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R Z7704 u64 64),(R u65 Z227 65)⟩,⟨Z1152,Z5254,Z1152,Z1152⟩,⟨Z1999,(R (R Z5846 u63 63) u127 127),Z1999,Z1999⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6840 u68 68),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z486,Z4351,Z486,Z486⟩,⟨Z1369,(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),Z1369,Z1369⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4947 u20 20),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),(R Z6402 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3335,(R (R Z7408 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z932,(R (R Z5114 u63 63) u127 127),Z932,Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6612,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7639 u88 88),(R u65 Z34 65)⟩,⟨Z1017,(R Z5159 u102 102),Z1017,Z1017⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5720 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),Z6704,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4083 u100 100),(R Z7753 u64 64),(R u8 Z308 8)⟩,⟨Z1210,Z5292,Z1210,Z1210⟩,⟨(R u8 Z2049 8),(R Z5994 u68 68),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2773,(R Z6867 u68 68),Z2773,Z2773⟩⟩,⟨⟨Z511,(R (R Z4511 u63 63) u127 127),Z511,Z511⟩,⟨Z1409,(R Z5434 u102 102),Z1409,Z1409⟩,⟨Z2235,(R (R Z6298 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u60 Z3003 60),Z7148,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5011 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5552 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2336 45),(R Z6468 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3439,(R (R Z7434 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7655 u88 88),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z5198 u20 20) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,(R (R Z5757 u100 100) u102 102),Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R (R Z6778 u64 64) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z357 8),Z4167,Z7798,(R u8 Z357 8)⟩,⟨Z1307,(R Z5323 u20 20),Z1307,Z1307⟩,⟨Z2136,Z6060,Z2136,Z2136⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6939 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z546,(R Z4595 u102 102),Z546,Z546⟩,⟨Z1441,(R Z5467 u100 100),Z1441,Z1441⟩,⟨(R u60 Z2252 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R (R Z7200 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z748 u16 16),Z5060,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5583 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z6524,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,(R (R Z7453 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R Z7675 u88 88),(R u65 Z128 65)⟩,⟨Z1138,Z5228,Z1138,Z1138⟩,⟨Z1943,(R Z5802 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R (R Z6820 u68 68) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R Z5352 u20 20),Z1350,Z1350⟩,⟨Z2176,Z6130,Z2176,Z2176⟩,⟨Z2872,(R Z7008 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z565,Z4904,Z565,Z565⟩,⟨(R u29 Z1470 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6360,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7332 u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z883,Z5088,Z883,Z883⟩,⟨(R Z1654 u88 88),(R Z5619 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2478,Z6570,Z2478,Z2478⟩,⟨Z3575,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z247,Z3873,(R Z7717 u64 64),Z247⟩,⟨Z1164,(R Z5260 u103 103),Z1164,Z1164⟩,⟨Z2032,(R (R Z5859 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u49 Z2688 49),(R Z6846 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z492,Z4377,Z492,Z492⟩,⟨Z1380,(R Z5403 u20 20),Z1380,Z1380⟩,⟨Z2204,Z6212,Z2204,Z2204⟩,⟨Z2946,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z595,Z4960,Z595,Z595⟩,⟨(R u93 Z1492 93),Z5526,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6414,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3351,(R (R Z7415 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5126 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1733,(R Z5675 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R Z7505 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7643 u88 88),(R u1 Z38 1)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z5166 u103 103),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1820,(R Z5727 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R (R Z6719 u68 68) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z317,(R (R Z4118 u63 63) u127 127),Z7771,Z317⟩,⟨(R u8 Z1217 8),(R (R Z5306 u63 63) u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103),(R Z6004 u68 68),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u103 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6886 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z522,Z4535,Z522,Z522⟩,⟨Z1413,(R (R Z5442 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2239,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2239,Z2239⟩,⟨Z3045,Z7156,Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5559 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),(R Z6478 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R (R Z7438 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R (R Z7659 u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1102,Z5208,Z1102,Z1102⟩,⟨Z1836,(R Z5769 u100 100),Z1836,Z1836⟩,⟨(R u49 Z2586 49),(R (R (R Z6782 u16 16) u68 68) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z365 8),Z4202,Z7806,(R u8 Z365 8)⟩,⟨Z1323,(R (R Z5330 u20 20) u100 100),Z1323,Z1323⟩,⟨Z2156,Z6076,Z2156,Z2156⟩,⟨Z2846,(R (R Z6944 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z551,(R Z4627 u103 103),Z551,Z551⟩,⟨Z1447,(R Z5474 u102 102),Z1447,Z1447⟩,⟨(R u60 Z2258 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3072 60),Z7257,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z772 u80 80),(R Z5065 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2456 u64 64),Z6536,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,(R (R Z7459 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3823,(R (R Z7686 u64 64) u88 88),(R u8 Z159 8)⟩,⟨(R Z1143 u88 88),(R Z5238 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1948,Z1948⟩,⟨Z2626,(R (R Z6824 u68 68) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z455,(R (R (R Z4310 u20 20) u63 63) u127 127),Z455,Z455⟩,⟨Z1356,(R (R Z5363 u20 20) u100 100),Z1356,Z1356⟩,⟨Z2180,Z6142,Z2180,Z2180⟩,⟨Z2880,(R (R Z7053 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z573,Z4915,Z573,Z573⟩,⟨(R u29 Z1475 29),Z5499,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z6368,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7351,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z920,(R (R Z5101 u63 63) u127 127),Z920,Z920⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5631 u63 63) u103 103) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2485 u80 80),Z6584,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3595,(R (R Z7480 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3877,Z7735,(R u8 Z263 8)⟩,⟨Z1191,(R (R Z5267 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2036,(R Z5960 u68 68),Z2036,Z2036⟩,⟨(R u113 Z2726 113),(R Z6850 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z499,(R (R Z4418 u63 63) u127 127),Z499,Z499⟩,⟨Z1385,(R (R (R Z5414 u20 20) u63 63) u127 127),Z1385,Z1385⟩,⟨Z2212,(R (R Z6236 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7109 u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4974,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5533 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6432,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3366,(R (R Z7421 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z967,(R (R Z5137 u63 63) u127 127),Z967,Z967⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5692 u63 63) u127 127),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2515 113),Z6644,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R Z7568 u88 88),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28928 ok28928)
