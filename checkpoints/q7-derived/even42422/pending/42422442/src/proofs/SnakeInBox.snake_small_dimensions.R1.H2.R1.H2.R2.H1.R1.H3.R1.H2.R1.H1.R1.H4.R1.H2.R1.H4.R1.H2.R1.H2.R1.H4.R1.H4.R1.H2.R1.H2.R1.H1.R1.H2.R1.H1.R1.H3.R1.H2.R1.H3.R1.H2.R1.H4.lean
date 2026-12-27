import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s36129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304157569248) (lf 891794095449096212) (lf 57349)) (node (lf 1351717) (lf 864790095440904244) (lf 1153049061109858372) (lf 1351717)) (node (lf 8389107757) (lf 7822338316140471222316) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 140754334285892) (lf 1728715) (lf 1728715))) (node (node (lf 4899151881) (lf 3359031) (lf 1062939679261065252) (lf 4899151881)) (node (lf 59926672416781) (lf 1135019269370642508) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 8265060178308352278580) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 7969732104954111623176) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854089) (lf 3342691) (lf 7305793449980110340134) (lf 26939175854089)) (node (lf 3691421747) (lf 7084369458605781860368) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1135019264605536332) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 1153052355618258952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237139) (lf 1135014318145765392) (lf 1108013059601662000) (lf 1237139)) (node (lf 135802505322647) (lf 7084369463003828371480) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762974726248130400632852) (lf 1130531059751780372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566579) (lf 9003083041655174840332) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1204363) (lf 3383707) (lf 9076861015148939018260) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 954863187500105782) (lf 9076843028238220197958) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1130531064315183192) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3195205) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 1062952877763625100) (lf 1135023665269669972) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57729259986953) (lf 7527172402059630149686) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 9002758780282980319240) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724123619464) (lf 3449251) (lf 8781623047872106397734) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 900799095546380304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364581849158054887438) (lf 1130481580922486792) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 7305649320498383061004) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677893641) (lf 107212584894488) (lf 1153029269094957112) (lf 1677893641)) (node (lf 3825655833) (lf 900803493592891416) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406036) (lf 1130522264732368932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 7305739393590442262542) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 1153022669743390742) (lf 13221568645)) (node (lf 3825524745) (lf 107215269249088) (lf 140753058463824) (lf 3825524745)) (node (lf 565315) (lf 8265042160611307880494) (lf 565315) (lf 565315)) (node (lf 17181712600) (lf 140754334629998) (lf 17181712600) (lf 17181712600))) (node (node (lf 112709673787531) (lf 3457357) (lf 8560262117887677497380) (lf 112709673787531)) (node (lf 96218744414351) (lf 7084234350616960499728) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 900825483825446976) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 7969822176946659196936) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3556974613) (lf 3506559) (lf 1071957873766367280) (lf 3556974613)) (node (lf 134702322458773) (lf 8855446040869469945872) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 1130481581190922252) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 1098955282677366796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307280490633) (lf 819749701120606252) (lf 9002983986652628320312) (lf 119307280490633)) (node (lf 105565532897460) (lf 9298113859841822457880) (lf 105565532897460) (lf 105565532897460)) (node (lf 135254024700054) (lf 1130537658029604902) (lf 135254024700054) (lf 135254024700054)) (node (lf 7047159865) (lf 7969732111551181389844) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 747687701318516772) (lf 4764917767)) (node (lf 3154485291) (lf 1008916280780783688) (lf 9076897081329353392216) (lf 3154485291)) (node (lf 125907840344261) (lf 9298167915131978907694) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 6124985639985762959368) (lf 1925283) (lf 1925283))) (node (node (lf 81605370723237347941498886) (lf 3277145) (lf 882796790993518630) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 8855211853688846254096) (lf 7583703087) (lf 7583703087)) (node (lf 15772246155) (lf 8855446067257749012544) (lf 15772246155) (lf 15772246155)) (node (lf 62129722712141) (lf 1153030365385375752) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 954862087049461892) (lf 878307490117713936) (lf 1107994367903711280) (lf 954862087049461892)) (node (lf 93696104730989123407855654) (lf 7084333434206809341976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933395) (lf 137998239137806) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363565) (lf 972854491232206860) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12751913102) (lf 819750800632234030) (lf 1153030369411907652) (lf 12751913102)) (node (lf 1564851) (lf 7527091331768779194412) (lf 1564851) (lf 1564851)) (node (lf 14564270233) (lf 138001057972280) (lf 14564270233) (lf 14564270233)) (node (lf 141304224719037) (lf 1062930883168043028) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 155659) (lf 141303352131776) (lf 972858889278717972) (lf 155659)) (node (lf 125906229502117) (lf 107214463942708) (lf 1153056757691367492) (lf 125906229502117)) (node (lf 16980123837) (lf 954857684640317484) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 1130533262130511942) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3391803) (lf 140748494602276) (lf 110511187370119)) (node (lf 90673421238059478307651596) (lf 123151745400899) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503777927) (lf 8265096207105371308084) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 9002749773083725561864) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398543) (lf 3211631) (lf 8707745999584586399782) (lf 44533509398543)) (node (lf 12282405043) (lf 7822239221555506102288) (lf 12282405043) (lf 12282405043)) (node (lf 1062962225558880396) (lf 9298167931624653324364) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 639588116121894924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1499287) (lf 878297595049787416) (lf 1108015258624950320) (lf 1499287)) (node (lf 9076653869361651925142) (lf 7822239225953552613400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 140754333892628) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 1153003977508569102) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 3260681) (lf 1153055654958497812) (lf 1597587)) (node (lf 819750800901554310) (lf 1008906378532118582) (lf 9076870049835984470086) (lf 819750800901554310)) (node (lf 1564855) (lf 8264961095818015064110) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 140754334449752) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476787339) (lf 3342661) (lf 7969885242734605287460) (lf 11476787339)) (node (lf 26941189316623) (lf 1080987066810892384) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745221) (lf 8855337975369133785142) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 891787497708060680) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731948680) (lf 3375485) (lf 9076843010646034153510) (lf 9731948680)) (node (lf 93091568025198314593222676) (lf 918813494055895056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 137997836484616) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927727) (lf 9002749775282748817420) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410057) (lf 1008889885857439768) (lf 8781541992974418231352) (lf 3825410057)) (node (lf 35737953542169) (lf 9298059816646293913624) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564352199) (lf 1130537657895387172) (lf 14564352199) (lf 14564352199)) (node (lf 16577880247) (lf 1153029266276384782) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 1153029266813255702) (lf 11074183301)) (node (lf 3288637449) (lf 1008911880586788928) (lf 1108016358136594512) (lf 3288637449)) (node (lf 1614019) (lf 7822338317239982850094) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 6124949611188743929864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 3457359) (lf 1153040262869221412) (lf 112711552868493)) (node (lf 131403384938639) (lf 7822104113566684741648) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502109321) (lf 9298059838636526469184) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 7305793433487435923464) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980840614172431630340) (lf 684626312694005776) (lf 891820483057057840) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 6641602569237720039448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192777) (lf 137998104920076) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 828739302619283468) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972861642219094152) (lf 918841537910636588) (lf 1153049060304551992) (lf 972861642219094152)) (node (lf 105565532881048) (lf 7084333445201925619756) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973385289) (lf 138001863180336) (lf 5973385289) (lf 5973385289)) (node (lf 1693417238545760312) (lf 747678905225494548) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 11745452171) (lf 1135017070347386952) (lf 9076897090125446414440) (lf 11745452171)) (node (lf 125908377247941) (lf 8264961099116549947444) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 8707529810309797806088) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96216999387275) (lf 3440987) (lf 1044926379994775590) (lf 96216999387275)) (node (lf 4362477613) (lf 7084333429808762830864) (lf 4362477613) (lf 4362477613)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 1098953083654373384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252013892092182534) (lf 89619861979152) (lf 129749620490288) (lf 1252013892092182534)) (node (lf 93696104730988573316399126) (lf 7822203197156533583896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728659) (lf 137998239399950) (lf 1728659) (lf 1728659)) (node (lf 132507124990184) (lf 1098955282677628940) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 532497) (lf 900827139535339566) (lf 1071964470836330564) (lf 532497)) (node (lf 2056371) (lf 7527136367765052981292) (lf 2056371) (lf 2056371)) (node (lf 123709622395033) (lf 1130534360702631992) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445872513900345000124) (lf 7231952420594004721684) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 8560262109091584475156) (lf 1138821)) (node (lf 1026915284114751620) (lf 1008913530995081268) (lf 1098987168514834502) (lf 1026915284114751620)) (node (lf 1135012671898681516) (lf 8855446056262632734764) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 794717) (lf 140754334302278) (lf 794717) (lf 794717))) (node (node (lf 110511187435657) (lf 3350935) (lf 8560118002699601379364) (lf 110511187435657)) (node (lf 103915460010125) (lf 131954482479182) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964805) (lf 9298239976024551850036) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 6789149491433807593480) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3375473) (lf 8560181054193896308774) (lf 3288473613)) (node (lf 16308953267) (lf 7379562399781945344016) (lf 16308953267) (lf 16308953267)) (node (lf 44535523139655) (lf 1135023662652096590) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007368016167116) (lf 6789068428839538032652) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 31337759301653) (lf 864780748853870616) (lf 1108019656671526960) (lf 31337759301653)) (node (lf 1515577) (lf 7379562404179991855128) (lf 1515577) (lf 1515577)) (node (lf 121510599237781) (lf 1130531059885998102) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461525) (lf 747675606690611214) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 3162383) (lf 828744798566744086) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 1071975465952673872) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 864786791201767470) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 1130538761970434152) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3260743) (lf 1153030367264423972) (lf 1155085)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933703852041) (lf 8855355989767643299894) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 1062924286098276360) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 3473789) (lf 1153055656166457382) (lf 3422740499)) (node (lf 134702322573477) (lf 9298077826646756917264) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412361) (lf 137997836746760) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058031) (lf 828739301008605196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84628054252196339615170568) (lf 1080953530968047640) (lf 1044936275599687736) (lf 84628054252196339615170568)) (node (lf 3825639449) (lf 8855355973274968883224) (lf 3825639449) (lf 3825639449)) (node (lf 16577667223) (lf 1130504672680280102) (lf 16577667223) (lf 16577667223)) (node (lf 7986913369) (lf 9076861011850404134926) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1105927) (lf 3211559) (lf 972859988790345750) (lf 1105927)) (node (lf 7046733833) (lf 1080969471201927232) (lf 8707908156658962727000) (lf 7046733833)) (node (lf 1613893) (lf 954858784151945262) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 8559919828922833928200) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3211601) (lf 9076843009546522525732) (lf 7527046280383705464964)) (node (lf 1071961176664260750) (lf 6420241635954756255760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 972888033719779464) (lf 8855355995265201438784) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449976939) (lf 8707745983091911983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 783715955024183312) (lf 1071964470836232240) (lf 99516071190661)) (node (lf 31339772796967) (lf 7527046284777389129752) (lf 31339772796967) (lf 31339772796967)) (node (lf 101553901350691461298487368) (lf 1130522263121756172) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129722499121) (lf 9002839847275296391180) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 172045) (lf 1008900885470511148) (lf 9076897063737167347768) (lf 172045)) (node (lf 516147) (lf 7084360466799689891884) (lf 516147) (lf 516147)) (node (lf 6510288921) (lf 138004279394352) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 8781397857995132813332) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 9076545771971115532324) (lf 13355835527)) (node (lf 1417261) (lf 954875284275494988) (lf 1153052362329145452) (lf 1417261)) (node (lf 7822338331541218279556) (lf 864790089736650804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 8559964864919107715080) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3375457) (lf 140748628820006) (lf 11745222795)) (node (lf 62126769446957) (lf 8264925050528321617936) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344237589254090412032012) (lf 8265096218100487585864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429613) (lf 8707836055084459556872) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893331) (lf 954870333050617872) (lf 1044953867785797680) (lf 10268893331)) (node (lf 105015777091735) (lf 6715425574329711493144) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158293) (lf 1130538755930636302) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 9002983962463372509196) (lf 7986913395) (lf 7986913395))) (node (node (lf 1297089473536000016) (lf 1008901984982138926) (lf 8707836088069808390212) (lf 1297089473536000016)) (node (lf 4362575925) (lf 8855301941074556616748) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 1130512371275055172) (lf 761931) (lf 761931)) (node (lf 210014640652350) (lf 8560117993903508357140) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 9076770943156391444500) (lf 1138823)) (node (lf 3691372583) (lf 864791188510081078) (lf 8707836089169320017990) (lf 3691372583)) (node (lf 532543) (lf 810743595673223214) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 138004682096720) (lf 8389369933) (lf 8389369933))) (node (node (lf 900803497552822404) (lf 3473729) (lf 7305793448880598712356) (lf 900803497552822404)) (node (lf 1062952877763674276) (lf 1008922875703066708) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874311) (lf 7822284278442500816950) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 7969741112153366380552) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957257) (lf 3252619) (lf 1062940778772955174) (lf 5435957257)) (node (lf 31339638464533) (lf 8265006115321614434320) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806735) (lf 9298167936022699835476) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 6789077436038792790028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972893719) (lf 900827138058944536) (lf 7969876246530466807864) (lf 5972893719)) (node (lf 3825655861) (lf 8265006119719660945432) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206549) (lf 1130504672546062372) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980596) (lf 1153012773601722382) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630814725) (lf 3162391) (lf 7231952421693516349462) (lf 4630814725)) (node (lf 7046750245) (lf 918839888039215168) (lf 1062977062656868432) (lf 7046750245)) (node (lf 1153027620231151800) (lf 9298023799943902789678) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652184) (lf 1130538762238869612) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42334217707533) (lf 3408201) (lf 1071946878650286116) (lf 42334217707533)) (node (lf 91277957880799342247591950) (lf 6346364587667236257808) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 99135164195684672269221896) (lf 8855392018564662329398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584161865) (lf 140746615554056) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013723795) (lf 3383707) (lf 101160438923312) (lf 12013723795)) (node (lf 101716973625493) (lf 1134986279256702992) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412305) (lf 1130534357481406472) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957436268718) (lf 972854491231944716) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 101715094462601) (lf 1134990677303123992) (lf 1107986671322398776) (lf 101715094462601)) (node (lf 106115288719541) (lf 1080947480969461784) (lf 106115288719541) (lf 106115288719541)) (node (lf 135254427451590) (lf 1130522264866586662) (lf 135254427451590) (lf 135254427451590)) (node (lf 7986683961) (lf 6125057704176870785044) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1543626759) (lf 3375401) (lf 1153049058022850582) (lf 1543626759)) (node (lf 7046897673) (lf 918844288233209928) (lf 1153049062452035672) (lf 7046897673)) (node (lf 97926681079912863791333380) (lf 8265096203806836424750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 639585919246123016) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3424597) (lf 9076861023945032040484) (lf 1171471)) (node (lf 26941189365777) (lf 7527046280379342618640) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663051) (lf 1080969471202017344) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 891787498379329544) (lf 16040943787) (lf 16040943787))) (node (node (lf 810731505810817156) (lf 878301992559493136) (lf 972886377069330480) (lf 810731505810817156)) (node (lf 30239992635415) (lf 8855211858086892765208) (lf 30239992635415) (lf 30239992635415)) (node (lf 101553901350691461298454544) (lf 1130537656284774412) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 1153029266142167052) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12751913102) (lf 1080971124496269356) (lf 8560181070686570725444) (lf 12751913102)) (node (lf 1564861) (lf 8264952087519248678956) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 138005219033136) (lf 14564368585) (lf 14564368585)) (node (lf 1711436585126035516) (lf 882786895388868628) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1122313) (lf 3424565) (lf 891802890870849572) (lf 1122313)) (node (lf 59926403964965) (lf 1080976068271767619) (lf 1153055660998295662) (lf 59926403964965)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 6789140484234552836104) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973581) (lf 3162467) (lf 8560118003799113007142) (lf 1140973581)) (node (lf 7583703057) (lf 7822230214356251344912) (lf 7583703057) (lf 7583703057)) (node (lf 112713566560397) (lf 9298167929425630068808) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 9003056017858387312648) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834823) (lf 1080953530431176720) (lf 140751984590896) (lf 100615582834823)) (node (lf 135802102669463) (lf 810731501045317656) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 137998641790996) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 8781713105571002810380) (lf 16577880275) (lf 16577880275))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1153040265016705092) (lf 1351843)) (node (lf 4094074925) (lf 7822320301741961707564) (lf 4094074925) (lf 4094074925)) (node (lf 1558297154291384394) (lf 1130533261996294212) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304224686305) (lf 7305793440084505690132) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 90117) (lf 141304157569216) (lf 8560181044298291658772) (lf 90117)) (node (lf 3557138469) (lf 900818892459933748) (lf 9076861041537218084932) (lf 3557138469)) (node (lf 1024061) (lf 8265060173910305767468) (lf 1024061) (lf 1024061)) (node (lf 2056403) (lf 138001997496390) (lf 2056403) (lf 2056403))) (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 1071946878650023972) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 116553870327875) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736546106338197510) (lf 8855355988668131672116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241445) (lf 8560027915313891016712) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 3195245) (lf 882796791798988838) (lf 44531361898505)) (node (lf 3691405331) (lf 7379517363785671557136) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629901) (lf 8265096220299510841420) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823917) (lf 9076897037348888281096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159251) (lf 774708756306296856) (lf 140753058463792) (lf 12282159251)) (node (lf 135801968320663) (lf 7379517368183718068248) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974708232082422267924) (lf 1130533258775068692) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 1153055654421626892) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1335435) (lf 3178761) (lf 1153051256911921172) (lf 1335435)) (node (lf 100617059360903) (lf 954863182198366262) (lf 1153049061244076102) (lf 100617059360903)) (node (lf 12953575599) (lf 7527091332868290822190) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1130533263338471512) (lf 16980386013) (lf 16980386013))) (node (node (lf 9597722763) (lf 3227973) (lf 9002893903664964468772) (lf 9597722763)) (node (lf 1433647) (lf 1135023662652096579) (lf 1433647) (lf 1433647)) (node (lf 48933703852101) (lf 900819986267308086) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 1153012773199069192) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724123619464) (lf 3539321) (lf 9002983976757023670310) (lf 79724123619464)) (node (lf 93091568025198314593337380) (lf 7822320286348798918672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465358) (lf 1130485978969063432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 738667310071709708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3825410069) (lf 954852741401444376) (lf 891813886658396216) (lf 3825410069)) (node (lf 466999) (lf 7822320290746845429784) (lf 466999) (lf 466999)) (node (lf 9002984002601856041108) (lf 1130531060825522212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974963) (lf 828740402130911246) (lf 974963) (lf 974963)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 7305793441184017317910) (lf 10000375941)) (node (lf 7046897703) (lf 954868685058244672) (lf 1071986461069115472) (lf 7046897703)) (node (lf 581699) (lf 8855337970971087274030) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130538762775740532) (lf 843877) (lf 843877))) (node (node (lf 112711552835723) (lf 3490125) (lf 8707836070477622345764) (lf 112711552835723)) (node (lf 131403384971431) (lf 7379382255796850196496) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125705) (lf 7822320312737077985344) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 8560117987306438590472) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5704458261) (lf 3539327) (lf 1098979471933243440) (lf 5704458261)) (node (lf 6936804533563976614036) (lf 9298167898639304491024) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 1130484879725854732) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1107962482066325516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119309428007061) (lf 864785697394393132) (lf 9076770962947600744504) (lf 119309428007061)) (node (lf 864792845495992472) (lf 8855446045267516456984) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777753) (lf 1130538757541249062) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 8560027921910960783380) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 6789149506826970382372) (lf 4765048839)) (node (lf 11745468587) (lf 1080973869248479299) (lf 8781713156148537688168) (lf 11745468587)) (node (lf 112713432342661) (lf 9298239972726016966702) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851))) (node (node (lf 9961593105863934074890) (lf 3342681) (lf 891803990382477350) (lf 9961593105863934074890)) (node (lf 35737416622097) (lf 9297933711458680799248) (lf 35737416622097) (lf 35737416622097)) (node (lf 1053954476615417994) (lf 9298167925027583557696) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 972852292208951304) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087250813060) (lf 900827137522073616) (lf 140750776483888) (lf 954862087250813060)) (node (lf 93696104730989123407855638) (lf 7379481339386699038744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 1130504671069667342) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 1044912086343876620) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 204817) (lf 819750794189783086) (lf 972885277557784644) (lf 204817)) (node (lf 1564843) (lf 819749695416352812) (lf 1564843) (lf 1564843)) (node (lf 123709622493385) (lf 1130522266074546232) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224653533) (lf 1071938082557001748) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 286739) (lf 1157563658807279808) (lf 1044916484390387732) (lf 286739)) (node (lf 125905692565637) (lf 954862087988478004) (lf 972886377069412422) (lf 125905692565637)) (node (lf 12685058221) (lf 1008900880974069804) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1130534361642156102) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3473723) (lf 7231952429390097743908) (lf 84122371432581)) (node (lf 95119232770189) (lf 123158389325902) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 8855392017465150701620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 9076536749378697986056) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957193) (lf 3244399) (lf 1153029267886997542) (lf 1140957193)) (node (lf 12148170899) (lf 8264961079325340647440) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464460) (lf 9298239989218691383372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 6789041407241773760524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 810737553325326360) (lf 140753326932016) (lf 1253401)) (node (lf 9076626847213796245654) (lf 8264961083723387158552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771155) (lf 1130493676490096662) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 738668407435853838) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 738672805482364950) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 1008913531129298998) (lf 1153055658313941062) (lf 1035927981531652258)) (node (lf 1564847) (lf 9297978763947629002798) (lf 1564847) (lf 1564847)) (node (lf 6510338127) (lf 1130533264412213352) (lf 6510338127) (lf 6510338127))) (node (node (lf 13624270987) (lf 3162439) (lf 8560181053094384680996) (lf 13624270987)) (node (lf 61026184060967) (lf 1080987068958376032) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166948361) (lf 9298059833138968330294) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 74772159791112) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731932296) (lf 3391869) (lf 1153049059096592422) (lf 9731932296)) (node (lf 101716973740197) (lf 7822338300747308433424) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 1130504670667014152) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 747674507178983436) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893705) (lf 1008895936929988632) (lf 9002902921859335503928) (lf 5972893705)) (node (lf 4362543157) (lf 918817892102406168) (lf 4362543157) (lf 4362543157)) (node (lf 14564352151) (lf 1130538757407031332) (lf 14564352151) (lf 14564352151)) (node (lf 16577781943) (lf 972855590743834638) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 891795194960723990) (lf 13221666949)) (node (lf 7046832165) (lf 1008911876090257472) (lf 140753461166160) (lf 7046832165)) (node (lf 1630403) (lf 8265060175009817395246) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 630578717843881992) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3490127) (lf 8707908128071660404772) (lf 112711552835717)) (node (lf 855780147877691534) (lf 8264825971336519286800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128106595131529) (lf 918839882334961728) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 882780299124572168) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 107757508788272) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 6715389545532692463640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 1130504670935449612) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856716849) (lf 7969822179145682452492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 972878684850667668) (lf 107213927071788) (lf 9076861034940148318264) (lf 972878684850667668)) (node (lf 516157) (lf 7527055302971760164908) (lf 516157) (lf 516157)) (node (lf 48933972287513) (lf 138001997414448) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072827) (lf 6789149498030877360148) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 8707610890496253411364) (lf 13355786375)) (node (lf 15772016811) (lf 112155421147203) (lf 1153055660595642472) (lf 15772016811)) (node (lf 117111747289221) (lf 8855256909476329340980) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 6789077433839769534472) (lf 1876069) (lf 1876069))) (node (node (lf 9731956871) (lf 3473755) (lf 1071947978161651750) (lf 9731956871)) (node (lf 3288702993) (lf 7527055287578597376016) (lf 3288702993) (lf 3288702993)) (node (lf 59928820162573) (lf 8855355999663247949896) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 1107960283043332104) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256632912558071889926) (lf 79170072240144) (lf 130849266335792) (lf 10256632912558071889926)) (node (lf 101717107957927) (lf 8264925054926368129048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1130531059349127182) (lf 1744981) (lf 1744981)) (node (lf 140753663541484) (lf 140746884251660) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 794641) (lf 95662746656814) (lf 1098986069003206724) (lf 794641)) (node (lf 2056363) (lf 864785691690139692) (lf 2056363) (lf 2056363)) (node (lf 1008925627771322520) (lf 1130537659237564472) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445872513899808129212) (lf 7305739396888977145876) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8707836061681529323540) (lf 1204357)) (node (lf 1026919682161262724) (lf 1080962877555081268) (lf 1107994367903793222) (lf 1026919682161262724)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 138003205521488) (lf 6241820749) (lf 6241820749))) (node (node (lf 684626317392527492) (lf 3375425) (lf 8707691955289546227748) (lf 684626317392527492)) (node (lf 130303739076749) (lf 138549404860494) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7231871349203642138632) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957261) (lf 3408241) (lf 1153030367398641702) (lf 5435957261)) (node (lf 8929043885775664726162) (lf 7527136352371890192400) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 1080987063388209230) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007368016167084) (lf 666609716033650700) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 48929945346069) (lf 864774695835664408) (lf 140753863868464) (lf 48929945346069)) (node (lf 35737953558581) (lf 7527136356769936703512) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 1130534358420930582) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 747675608838094862) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 1044917583901753366) (lf 4630585349)) (node (lf 3288653861) (lf 900825489529700416) (lf 1098997064119550032) (lf 3288653861)) (node (lf 141300197744825) (lf 7822284274044454305838) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510288977) (lf 140754334580840) (lf 6510288977) (lf 6510288977))) (node (node (lf 5167489035) (lf 3293511) (lf 972867685371740196) (lf 5167489035)) (node (lf 61026049777679) (lf 1135039058432458864) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874249) (lf 9298077847537477845046) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1071931485487235080) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3506557) (lf 1153056755678101542) (lf 10134659219)) (node (lf 103916265447589) (lf 954842291477528592) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434569) (lf 1130522262853320712) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957436268774) (lf 882782497342357516) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 84122774184073) (lf 1080947480969371672) (lf 1062950674377605176) (lf 84122774184073)) (node (lf 532537) (lf 9298077831044803428376) (lf 532537) (lf 532537)) (node (lf 16577618119) (lf 1130511269750145062) (lf 16577618119) (lf 16577618119)) (node (lf 7986913337) (lf 1153052356020912142) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1044917583902015510) (lf 1543577607)) (node (lf 3825606665) (lf 1135012670153392192) (lf 8781695132953935151192) (lf 3825606665)) (node (lf 46734412161093) (lf 1008901980485697582) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 8707493781512778776584) (lf 1876131) (lf 1876131))) (node (node (lf 918828891648401546) (lf 3244369) (lf 1153049058962374692) (lf 918828891648401546)) (node (lf 1071961176664227982) (lf 6715389541134645952528) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044945627757707400) (lf 9298077853035035983936) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 8781532959386884407304) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 810737552788455440) (lf 1098986069003108400) (lf 117108257235077)) (node (lf 31339772698647) (lf 774702704026288152) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553310987325458780586000) (lf 1130531059214909452) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 882782498147827724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 761869) (lf 1008900880973979692) (lf 1153056756886061112) (lf 761869)) (node (lf 516139) (lf 7527082324569524437036) (lf 516139) (lf 516139)) (node (lf 5973286937) (lf 138004547862576) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585663037532) (lf 9002758786880050085908) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 1153012775078117412) (lf 11208417415)) (node (lf 26941055131661) (lf 1008918473160097859) (lf 9076897092324469669996) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 7822284277342989189172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1153003977105915912) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222791) (lf 3408225) (lf 7231952430489609371686) (lf 11745222791)) (node (lf 62125695672337) (lf 9297942718657935556624) (lf 62125695672337) (lf 62125695672337)) (node (lf 100344827939109294114947084) (lf 8855392028460266979400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930162339885) (lf 1153040260990173192) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10268893319) (lf 1008895936393117712) (lf 1062968266563715120) (lf 10268893319)) (node (lf 135802505339063) (lf 7084360455804573614104) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133264076821) (lf 140754333843470) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 9076770938758344933388) (lf 7852679251) (lf 7852679251))) (node (node (lf 303139) (lf 1008901980485607470) (lf 8781623064364780814404) (lf 303139)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 138001863278660) (lf 778323) (lf 778323)) (node (lf 210014640521278) (lf 8707691946493453205524) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 9003056024455457079316) (lf 1204359)) (node (lf 6912598055) (lf 900819991971561526) (lf 9002983994349209714758) (lf 6912598055)) (node (lf 4228309039) (lf 8264952088618760306734) (lf 4228309039) (lf 4228309039)) (node (lf 761933) (lf 138005084799056) (lf 761933) (lf 761933))) (node (node (lf 900803498022609030) (lf 3522881) (lf 882795692287361060) (lf 900803498022609030)) (node (lf 1062944631225090188) (lf 1008922871206674499) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120453641) (lf 8265006136212335362102) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 8560036922513145774088) (lf 7986798663) (lf 7986798663))) (node (node (lf 44533509398537) (lf 3375481) (lf 1071947978161913894) (lf 44533509398537)) (node (lf 64325255864357) (lf 8855301925681393827856) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 9298239993616737894484) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007367613317292) (lf 1153003977374351372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759301641) (lf 918817891968114712) (lf 8560172056890246201400) (lf 31337759301641)) (node (lf 4362543159) (lf 8855301930079440338968) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 1130511269615927332) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 78070694674446) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9463472261) (lf 3211543) (lf 828744800177422358) (lf 9463472261)) (node (lf 3825606695) (lf 918839882200670272) (lf 1071984262045827152) (lf 3825606695)) (node (lf 140750441922748) (lf 7527172397661583638574) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101296856) (lf 140754334613612) (lf 15101296856) (lf 15101296856))) (node (node (lf 5167751181) (lf 3457353) (lf 1098968476817162276) (lf 5167751181)) (node (lf 91277957943850287122169870) (lf 6420151563962208682000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502125765) (lf 8855446061760190873654) (lf 119310502125765) (lf 119310502125765)) (node (lf 925801) (lf 7231952413996934955016) (lf 925801) (lf 925801))) (node (node (lf 14161207443) (lf 3408255) (lf 972878680487821360) (lf 14161207443)) (node (lf 134702591025317) (lf 8265096187314162008080) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843434513) (lf 1130537656016338952) (lf 62127843434513) (lf 62127843434513)) (node (lf 131957436235950) (lf 1044912086343614476) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 119307280507017) (lf 1135014318682636312) (lf 140749837041720) (lf 119307280507017)) (node (lf 101717107974297) (lf 1134990677303214104) (lf 101717107974297) (lf 101717107974297)) (node (lf 118761350283414) (lf 1130531060959739942) (lf 118761350283414) (lf 118761350283414)) (node (lf 7852597337) (lf 738671705970737172) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 2617368583) (lf 3424553) (lf 9076861016248450646038) (lf 2617368583)) (node (lf 10920940896786848202760) (lf 109956397858883) (lf 8781713147352444665944) (lf 10920940896786848202760)) (node (lf 97926681115941660810297348) (lf 8855392014166615818286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 8559928836122088685576) (lf 1892515) (lf 1892515))) (node (node (lf 43433863553039) (lf 3473749) (lf 1153055656032239652) (lf 43433863553039)) (node (lf 62125695688749) (lf 774698305979777040) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302231115) (lf 1135012667535769664) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 7969885227341442498568) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 864770297587589136) (lf 1044943972181000240) (lf 954846693886673028)) (node (lf 65424633258023) (lf 9297933715856727310360) (lf 65424633258023) (lf 65424633258023)) (node (lf 101553901350691461164236816) (lf 1130538755796418572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 8707754992490189996044) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1228942) (lf 1135001675037114412) (lf 8707755023276515573828) (lf 1228942)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 14564368537) (lf 17181925424) (lf 14564368537) (lf 14564368537)) (node (lf 14020088509751603462204) (lf 891794094777827348) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1677860873) (lf 3473717) (lf 90165322580004) (lf 1677860873)) (node (lf 59926403964941) (lf 1080976073842098252) (lf 1153056760509939822) (lf 59926403964941)) (node (lf 12027736546106405347394) (lf 7822320306140008218676) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 6778560549) (lf 7231862342004387381256) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3195235) (lf 8707691956389057855526) (lf 26939175854093)) (node (lf 62126769446929) (lf 8264952072126085890064) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871693) (lf 9298239987019668127816) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 9076842994153359736840) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268893319) (lf 1080943082922860560) (lf 1062977062656868400) (lf 10268893319)) (node (lf 135801968418983) (lf 8264952076524132401176) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9003074034455920082956) (lf 16577880243) (lf 16577880243))) (node (node (lf 1368227) (lf 1135002771931029550) (lf 8707908145663846449220) (lf 1368227)) (node (lf 499765) (lf 8265042159511796252716) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (node (lf 141304224686273) (lf 882786896194338836) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 155653) (lf 141304157438144) (lf 9076689878363098628116) (lf 155653)) (node (lf 6778363941) (lf 918833290969448500) (lf 1153051260133146692) (lf 6778363941)) (node (lf 12953559221) (lf 8855355984270085161004) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 1130522267014070342) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432583) (lf 3424567) (lf 1098968476816900132) (lf 84122371432583)) (node (lf 90671650296583557193433100) (lf 116561319460942) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503794375) (lf 1008905279020580916) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 8707601867903835865096) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288473615) (lf 3244397) (lf 7969876236634862157862) (lf 3288473615)) (node (lf 7717969971) (lf 7527091316375616405520) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097464516) (lf 8855392030659290234956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 1153055654153191432) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159239) (lf 878296495538143256) (lf 1071986461069115440) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 7527091320773662916632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726246480931749908) (lf 1130534358286712852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 1153056753933271052) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1597579) (lf 3211529) (lf 9003083046053221351444) (lf 1597579)) (node (lf 127005875364007) (lf 1008906378532012067) (lf 9076861042636729712710) (lf 127005875364007)) (node (lf 1581247) (lf 819750794927980590) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 1130537661385048152) (lf 14832804045) (lf 14832804045))) (node (node (lf 11476770955) (lf 3260741) (lf 1153029267752779812) (lf 11476770955)) (node (lf 26941189349415) (lf 1135023667417153620) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874309) (lf 7822320307239519846454) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 828737101985349640) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724123619464) (lf 3187075) (lf 8707908129171172032550) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 8265042144118633463824) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929432590) (lf 1130493675550572552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960495) (lf 7969732107153134878732) (lf 7449960495) (lf 7449960495))) (node (node (lf 5972893717) (lf 954846689523949592) (lf 7969885253729721565240) (lf 5972893717)) (node (lf 3825655833) (lf 8265042148516679974936) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 1130533259848810532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 8781478919489890746382) (lf 974951) (lf 974951)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 882787995705966614) (lf 11074117765)) (node (lf 7046750217) (lf 954868679756505152) (lf 1108015258624950352) (lf 7046750217)) (node (lf 614467) (lf 9298059828740921819182) (lf 614467) (lf 614467)) (node (lf 876645) (lf 140754334679156) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3359055) (lf 8781623046772594769956) (lf 95117487743109)) (node (lf 131403384971407) (lf 7526956208386795044880) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 8707691939896383438856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801155093) (lf 116561319460899) (lf 1107986671322202160) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 9298239956233342550032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 1130493675819008012) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946225) (lf 140746883989516) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119309428007049) (lf 900814494413422636) (lf 9003056044246666379320) (lf 119309428007049)) (node (lf 101717040857240) (lf 9298167903037351002136) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287332425) (lf 140754334040102) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862694456) (lf 8707601874500905631764) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 9597689991) (lf 3506477) (lf 747687703466000420) (lf 9597689991)) (node (lf 11611234443) (lf 1080973874818842696) (lf 9076861061328427384936) (lf 11611234443)) (node (lf 125908377215173) (lf 7084369478396991160372) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 7969660047360073564168) (lf 1990819) (lf 1990819))) (node (node (lf 9961593105863934074886) (lf 3359067) (lf 91264834207782) (lf 9961593105863934074886)) (node (lf 62126769446959) (lf 6641611572038928285712) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 9298239982621621616704) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 1044909887320621064) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1237015) (lf 918813493921603600) (lf 118753162035248) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 7527055291976643887128) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 1130511268139532302) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 1062926485121794060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 532505) (lf 864786796906020910) (lf 1044942872669454404) (lf 532505)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 123709622493337) (lf 1130531062167699512) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224653501) (lf 1098959680723877908) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 1062930883168305172) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 954870335466537012) (lf 1044943972181082182) (lf 810742502000967812)) (node (lf 16980091061) (lf 8265096202707324796972) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 1130537660177088582) (lf 6510321741) (lf 6510321741))) (node (node (lf 110510650499205) (lf 3506491) (lf 828752496758816804) (lf 110510650499205)) (node (lf 130303739125925) (lf 131952334995534) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 8855446060660679245876) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1153011673687425032) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 3285391) (lf 891803991053746214) (lf 26939175837705)) (node (lf 16308936883) (lf 8855256889685120040976) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 1008922871206674510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 639588118269378572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910037) (lf 819744752580083736) (lf 1108016358136594480) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 8855256894083166552088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530389) (lf 137998776008726) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664576213) (lf 738668409583337486) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 3178765) (lf 738672807629848598) (lf 1089541)) (node (lf 1035923583015338118) (lf 1080963977066709046) (lf 1044953867785797712) (lf 1035923583015338118)) (node (lf 1581121) (lf 7379562416274619760686) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 1130534363923857512) (lf 794719) (lf 794719))) (node (node (lf 13624500363) (lf 3211591) (lf 8707755005684329529380) (lf 13624500363)) (node (lf 61026184060943) (lf 1135030262339436640) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259970569) (lf 7822338321638029361206) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 972852292208689160) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 3416479) (lf 9076861025044543668262) (lf 1204243)) (node (lf 101716973740181) (lf 8265060158517142978576) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434573) (lf 1130511267736879112) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 747674509326467084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5973155865) (lf 1008889885857701912) (lf 1153030368606601272) (lf 5973155865)) (node (lf 3825639449) (lf 7822338305145354944536) (lf 3825639449) (lf 3825639449)) (node (lf 16577667271) (lf 140754334023716) (lf 16577667271) (lf 16577667271)) (node (lf 135805928259766) (lf 140747018469390) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221798021) (lf 3178785) (lf 8560181045397803286550) (lf 13221798021)) (node (lf 3825508361) (lf 1008913531800387648) (lf 140753863868496) (lf 3825508361)) (node (lf 1663171) (lf 8855355985369596788782) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 6789032397843495747592) (lf 1925349) (lf 1925349))) (node (node (lf 774698310208405636) (lf 3539279) (lf 8781695104366632828964) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 8855121781696298680336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128107668906121) (lf 7822338327135587500096) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033582792) (lf 7969876220142187741192) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 117108257235091) (lf 774708755769425936) (lf 972885277557686320) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7084324427007554584600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843385361) (lf 1130511268005314572) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 8560117989505461846028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972878684850667656) (lf 954857684640227372) (lf 1153051259327840312) (lf 972878684850667656)) (node (lf 499763) (lf 783720898397323308) (lf 499763) (lf 499763)) (node (lf 5973385241) (lf 16844980272) (lf 5973385241) (lf 5973385241)) (node (lf 2056435) (lf 7969741118750436147220) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 8781397866791225835556) (lf 10134610055)) (node (lf 15771984011) (lf 112163272900684) (lf 1153056760107286632) (lf 15771984011)) (node (lf 125907840311429) (lf 9297978767246163886132) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 7231799291609604079624) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387271) (lf 3490139) (lf 1098969576328527910) (lf 96216999387271)) (node (lf 7583703085) (lf 783705505234534416) (lf 7583703085) (lf 7583703085)) (node (lf 59928551661581) (lf 1008916274136858696) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 140746615816200) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252030384833748998) (lf 107212048023568) (lf 135247849717808) (lf 1252030384833748998)) (node (lf 135802102669491) (lf 8855220865286147522584) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972369429) (lf 1130534357884059662) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663541480) (lf 8560262104693537964044) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 794689) (lf 107214061289518) (lf 140750642348100) (lf 794689)) (node (lf 1126004373065187498) (lf 7822284272944942678060) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778333) (lf 1130538758749208632) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 828743700665794580) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 8781623037976501747732) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1135006073083625524) (lf 140750776565830) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7084360467899201519662) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 138004279394384) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 9002839860469435924516) (lf 7379382255801213173892)) (node (lf 130304812884109) (lf 138546787237955) (lf 130304812884109) (lf 130304812884109)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 7305658325498614562824) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398541) (lf 3457393) (lf 972868784883367974) (lf 44533509398541)) (node (lf 1482805) (lf 864770298527350800) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 1135030259721961550) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855504637150434525356) (lf 1153002877862707212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910025) (lf 878307490654584856) (lf 7305793459875714990136) (lf 1677910025)) (node (lf 3825655861) (lf 864774696573861912) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664330421) (lf 8560036925811680657422) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 1071939182068629526) (lf 4630618117)) (node (lf 3825524773) (lf 900825483422752832) (lf 1108004263508508752) (lf 3825524773)) (node (lf 141300197728441) (lf 8265006131814288850990) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 1130534364192292972) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3020038157) (lf 3342663) (lf 1044925280483409956) (lf 3020038157)) (node (lf 91276186993368266130636814) (lf 1135039055815114819) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745161) (lf 1008906378532208694) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1098953083654111240) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3539325) (lf 882806686598234160) (lf 12013707411)) (node (lf 103916265447573) (lf 1008885487811280912) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523123217) (lf 1130531058946473992) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080995317913796782) (lf 891789696731316236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 101715094462613) (lf 1080971123154092056) (lf 1071957873766563896) (lf 101715094462613)) (node (lf 4362543129) (lf 954846689524039704) (lf 4362543129) (lf 4362543129)) (node (lf 14161600663) (lf 1130512369261789222) (lf 14161600663) (lf 14161600663)) (node (lf 7986815065) (lf 6789077440436839301140) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 140747555340310) (lf 2617319431)) (node (lf 7046897713) (lf 1135012667535679552) (lf 9003056061838852423768) (lf 7046897713)) (node (lf 97926681115943860034904130) (lf 1080959575597367342) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 6124958618387998687240) (lf 1925351) (lf 1925351))) (node (node (lf 918828891447050372) (lf 3375445) (lf 8781713118765142343716) (lf 918828891447050372)) (node (lf 3288719405) (lf 7084324422609508073488) (lf 3288719405) (lf 3288719405)) (node (lf 1044953874296258696) (lf 954868679756595264) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726091) (lf 9002893888271801679880) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 819744752043212816) (lf 140750642249776) (lf 117110136316053)) (node (lf 65424767508519) (lf 7822194189957278826520) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901283135817486237712) (lf 1130533258238197772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 7969876222341210996748) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1279072875734794252) (lf 1008913530458210348) (lf 891820483728162884) (lf 1279072875734794252)) (node (lf 417835) (lf 810742496161595436) (lf 417835) (lf 417835)) (node (lf 12691792317210304249880) (lf 138004682096688) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711436585663037500) (lf 9076545763175022510100) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 828752495148138532) (lf 13355901063)) (node (lf 59926672416811) (lf 1008918479804039244) (lf 1153055660864077932) (lf 59926672416811)) (node (lf 8412670170696942895236) (lf 8265006135112823734324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 6125057697579801018376) (lf 7315693637) (lf 7315693637))) (node (node (lf 783705509597364358) (lf 3490145) (lf 828753596270444582) (lf 783705509597364358)) (node (lf 4362477585) (lf 7084360451406527102992) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939107644646129676) (lf 9298113886230101524552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 8707908112678497615880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282175639) (lf 1008885487811190800) (lf 1071975465952673840) (lf 12282175639)) (node (lf 101717107859607) (lf 7379508360984463310872) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 1130493676355878932) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 319523) (lf 1008913530592428078) (lf 9002983993249698086980) (lf 319523)) (node (lf 532541) (lf 7527172396562072010796) (lf 532541) (lf 532541)) (node (lf 778315) (lf 1130522266879852612) (lf 778315) (lf 778315)) (node (lf 210014103650366) (lf 9002839851673342902292) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1153049057888632852) (lf 1335431)) (node (lf 6912663591) (lf 900819985864613942) (lf 8707908146763358076998) (lf 6912663591)) (node (lf 516151) (lf 8855247898978539700270) (lf 516151) (lf 516151)) (node (lf 1024093) (lf 138005219033168) (lf 1024093) (lf 1024093))) (node (node (lf 900803498022609028) (lf 3547567) (lf 7969876235535350530084) (lf 900803498022609028)) (node (lf 1062952877763674252) (lf 1008922877850550356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57730333745223) (lf 8855301946572114755638) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219409) (lf 3408249) (lf 8560262118987189125158) (lf 5436219409)) (node (lf 64325255864341) (lf 9298023783451228373008) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929465414) (lf 9298240000213807661152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 738667307924226060) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 918841536568459288) (lf 8707746009480191049784) (lf 48929945346057)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406084) (lf 1130512369127571492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 1044913185855242254) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 7969822184643240591382) (lf 10000343173)) (node (lf 3288653833) (lf 105564055650368) (lf 1099005860212703312) (lf 3288653833)) (node (lf 140750441922744) (lf 900815588220796974) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589652184) (lf 1130537662861443182) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 81000834017446539126980612) (lf 3375437) (lf 1107975676206120996) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 6641512492847125954576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595147973) (lf 9298167919530025418806) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161865) (lf 7305739390291907379208) (lf 7584161865) (lf 7584161865))) (node (node (lf 945853788350218387) (lf 3441023) (lf 1044936275599491120) (lf 945853788350218387)) (node (lf 134702591025301) (lf 8855391997673941401616) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 1130538755527983112) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 1062926485121531916) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 119309428007063) (lf 783720904101576748) (lf 8560262128882793775160) (lf 119309428007063)) (node (lf 106115288719513) (lf 8265096191712208519192) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254427451542) (lf 1130533259983028262) (lf 135254427451542) (lf 135254427451542)) (node (lf 7852597305) (lf 6789140490831622602772) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 1153055655092715542) (lf 4764852231)) (node (lf 10920940896786848186376) (lf 109964249645128) (lf 9076861052532334362712) (lf 10920940896786848186376)) (node (lf 97926681115943859833552900) (lf 9298113871936450363438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1152999579059339272) (lf 1990891) (lf 1990891))) (node (node (lf 43433863536647) (lf 3178841) (lf 1153056755543883812) (lf 43433863536647)) (node (lf 4362477615) (lf 7822194185559232315408) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 8560181037701221892104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087250813074) (lf 864780748316999696) (lf 1062958370958917680) (lf 954862087250813074)) (node (lf 65424633159703) (lf 6641611576436974796824) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 140754333827084) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 9076689873965052117004) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1556630) (lf 1135014320024813612) (lf 9002902928456405270596) (lf 1556630)) (node (lf 1548459) (lf 7084369473998944649260) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 1130511270958104632) (lf 15101272265) (lf 15101272265)) (node (lf 141304224719085) (lf 81369229557780) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 40133852274697) (lf 3506485) (lf 972867685371478052) (lf 40133852274697)) (node (lf 26941055082509) (lf 1135019267223158860) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027628456416746422278) (lf 8265042163909842763828) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906709733) (lf 7305649318299359805448) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3260771) (lf 9076626837863919976486) (lf 44531361898509)) (node (lf 91882494649641645491191824) (lf 8855247882485865283600) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 130306960629957) (lf 1008918473160114252) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 1153049057083326472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282175639) (lf 1134996725959720976) (lf 1071984262045827120) (lf 12282175639)) (node (lf 135801968418967) (lf 8855247886883911794712) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632900) (lf 1130511268542185492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 9076861010750892507148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 1135014320159031342) (lf 9003056050843736145988) (lf 1400995)) (node (lf 8389107765) (lf 8855337969871575646252) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (node (lf 141304224555201) (lf 8560172037099036901396) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 90119) (lf 1157563658807279808) (lf 1153030366190682132) (lf 90119)) (node (lf 99517413499013) (lf 98966985883700) (lf 1153052359644790852) (lf 99517413499013)) (node (lf 12953559213) (lf 9298077842039919706156) (lf 12953559213) (lf 12953559213)) (node (lf 137453719142602) (lf 1130531063107223622) (lf 137453719142602) (lf 137453719142602))) (node (node (lf 110510650499207) (lf 3359035) (lf 1107975676205858852) (lf 110510650499207)) (node (lf 90673421238059478307651620) (lf 123156241842254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512007) (lf 1080962874132250676) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 8781388844198808289288) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957263) (lf 3309933) (lf 8560172046994641551398) (lf 5435957263)) (node (lf 92487031301390908245950482) (lf 819734302253563920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990904631520952460) (lf 8855446073854818779212) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091565) (lf 1153056753664835592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237127) (lf 783715955561054232) (lf 1099008059235991600) (lf 1237127)) (node (lf 9076653869361651925158) (lf 819738700300075032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400518164) (lf 1130537656821645332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566517) (lf 6789077437138304417806) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335443) (lf 3227913) (lf 1153052356423565332) (lf 1335443)) (node (lf 127005338427527) (lf 1008906383028650038) (lf 1153051260267364422) (lf 127005338427527)) (node (lf 12819292335) (lf 7822239238048180518958) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1130538760896692312) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624254603) (lf 3293509) (lf 891802891542118436) (lf 13624254603)) (node (lf 61026184060971) (lf 1080987063388209187) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 882780298319101960) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731948684) (lf 3219847) (lf 9003056034351061729318) (lf 9731948684)) (node (lf 93091568025196665124454420) (lf 9298059812248247402512) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644899552838074382) (lf 1130494775062216712) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 8781388846397831544844) (lf 7449927759) (lf 7449927759))) (node (node (lf 48929945329673) (lf 954870333587488792) (lf 8560181064089500958776) (lf 48929945329673)) (node (lf 4362543157) (lf 8855337958876459368472) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834291348) (lf 1130534359360454692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974903) (lf 7969876223440722624526) (lf 974903) (lf 974903)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 8560172038198548529174) (lf 13221601413)) (node (lf 3825606693) (lf 954870336271843392) (lf 140753326932048) (lf 3825606693)) (node (lf 680003) (lf 918829986730311726) (lf 680003) (lf 680003)) (node (lf 876647) (lf 140754334695542) (lf 876647) (lf 876647))) (node (node (lf 112709673787525) (lf 3408207) (lf 9002983975657512042532) (lf 112709673787525)) (node (lf 131404458746023) (lf 684626313432203280) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906181) (lf 8855337980866691924032) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582820) (lf 1153022668803866632) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5704687637) (lf 734170311808974864) (lf 140749836845104) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 6420241640352802766872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843418129) (lf 1130494775330652172) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 7231952416195958210572) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 828746454143238280) (lf 900827139401121836) (lf 9076843020541638803512) (lf 828746454143238280)) (node (lf 105565532897432) (lf 9298239960631389061144) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288981) (lf 138001057775664) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338057388088) (lf 9002749779680795328532) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 7969741127546529169444) (lf 10134560903)) (node (lf 15772000427) (lf 1135017065582231619) (lf 1153052362060709992) (lf 15772000427)) (node (lf 117111478853765) (lf 7822239241346715402292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 8559955857719852957704) (lf 1597603) (lf 1597603))) (node (node (lf 9731956875) (lf 3391835) (lf 972868784883105830) (lf 9731956875)) (node (lf 62125695688721) (lf 6715398548333900709904) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928820162629) (lf 918844280381472840) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662989) (lf 1062924286098538504) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10256632912558071889926) (lf 918841536031588368) (lf 127550328799280) (lf 10256632912558071889926)) (node (lf 93696104730989123407757334) (lf 783709903281045528) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 1130512367651176462) (lf 1990867) (lf 1990867)) (node (lf 1153054011731837160) (lf 1071933684510752780) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 794649) (lf 864786790463569966) (lf 1062957271447371844) (lf 794649)) (node (lf 1466539) (lf 7379562415175108132908) (lf 1466539) (lf 1466539)) (node (lf 119311307448473) (lf 1130533261190987832) (lf 119311307448473) (lf 119311307448473)) (node (lf 9445872513900345131196) (lf 140747420860436) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 140747421122580) (lf 1106053)) (node (lf 1026919682631049378) (lf 1008905283517022260) (lf 1062958370958999622) (lf 1026919682631049378)) (node (lf 16980091053) (lf 8855392013067104190508) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1130538759688732742) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370117) (lf 3522875) (lf 7969822192339821985828) (lf 110511187370117)) (node (lf 130303739125901) (lf 131948912164931) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 747672308155727880) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3309935) (lf 7969885243834116915238) (lf 44531361882121)) (node (lf 12282388627) (lf 9297978747454954586128) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097415308) (lf 1080980466318344270) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127393965) (lf 666609713886167052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13745439023113) (lf 819738699561877528) (lf 140753461166128) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 9297978751853001097240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007239381) (lf 1130511268676403222) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576181) (lf 8781388847497343172622) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 3195149) (lf 6789149499130388987926) (lf 872488965)) (node (lf 1035927981061849222) (lf 1135007172595253302) (lf 1062968266563715152) (lf 1035927981061849222)) (node (lf 4362543153) (lf 7527136368864564609070) (lf 4362543153) (lf 4362543153)) (node (lf 778319) (lf 1130537662458789992) (lf 778319) (lf 778319))) (node (node (lf 909820592747806859) (lf 3227975) (lf 9002902910864219226148) (lf 909820592747806859)) (node (lf 25841409253391) (lf 1135030259721961539) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333810761) (lf 8265060179407863906358) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 1044909887320358920) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3441021) (lf 1153052357631524902) (lf 1543675923)) (node (lf 134702591025331) (lf 8855355968876922372112) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523155985) (lf 1130512367248523272) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192090799) (lf 8560036924712169029644) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48932092846089) (lf 1008913529116033048) (lf 972878680488017976) (lf 48932092846089)) (node (lf 466997) (lf 8265060162915189489688) (lf 466997) (lf 466997)) (node (lf 14564253847) (lf 137999849750566) (lf 14564253847) (lf 14564253847)) (node (lf 7986913385) (lf 8560262105793049591822) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 7231862348606289805445) (lf 3211553) (lf 1153030366324899862) (lf 7231862348606289805445)) (node (lf 7046897701) (lf 1080969474624847936) (lf 140753998102608) (lf 7046897701)) (node (lf 1728707) (lf 9298077843139431333934) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 630578719991365640) (lf 1990885) (lf 1990885))) (node (node (lf 918813498284261508) (lf 3178833) (lf 9003056033251550101540) (lf 918813498284261508)) (node (lf 1071952929991475342) (lf 9297843639466133225488) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1044953874296258756) (lf 8265060184905422045248) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131957033566408) (lf 8560172030501967134728) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 117110136283283) (lf 878296495001272336) (lf 1044942872669356080) (lf 117110136283283)) (node (lf 1499191) (lf 7379472332187444281368) (lf 1499191) (lf 1499191)) (node (lf 62128917192721) (lf 137998105182220) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 8707691942095406694412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850651272) (lf 954870334929666092) (lf 1153052358839484472) (lf 972878684850651272)) (node (lf 499755) (lf 8264925065921484406828) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 138003205521456) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 8560036929110215540756) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 9002758795676143108132) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 954875276826345539) (lf 9076870070726705397868) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 7379562419573154644020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 675614716265152520) (lf 7852597349) (lf 7852597349))) (node (node (lf 11745239183) (lf 3318163) (lf 1107976775717486630) (lf 11745239183)) (node (lf 35737416605713) (lf 7822203192758487072784) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947140) (lf 1080973869248528456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429645) (lf 8560262102494514708488) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268893331) (lf 954842291477438480) (lf 17180524592) (lf 10268893331)) (node (lf 105015777091751) (lf 9297942723055982067736) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135158341) (lf 1130537656418992142) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663525096) (lf 8707836057283482812428) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 6510092305) (lf 954858784151855150) (lf 8560262135479863541828) (lf 6510092305)) (node (lf 1548349) (lf 8265006130714777223212) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 140754334187576) (lf 761939) (lf 761939)) (node (lf 210014640652382) (lf 7969822183543728963604) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 9002983966861419020308) (lf 1597573)) (node (lf 1368103) (lf 864791194952532022) (lf 8560262136579375169606) (lf 1368103)) (node (lf 4362592303) (lf 7527082325669036064814) (lf 4362592303) (lf 4362592303)) (node (lf 761941) (lf 138004547862608) (lf 761941) (lf 761941))) (node (node (lf 900799099506311300) (lf 3440961) (lf 1153022670682914852) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 138551552344142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933703852103) (lf 864791189248278582) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 747672310303211528) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288473609) (lf 3482023) (lf 1044926379995037734) (lf 3288473609)) (node (lf 29140480991253) (lf 7822284257551779889168) (lf 29140480991253) (lf 29140480991253)) (node (lf 61029271347279) (lf 8855446078252865290324) (lf 61029271347279) (lf 61029271347279)) (node (lf 9298240007368015970476) (lf 675616913140924428) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825410071) (lf 900803493190197272) (lf 882806687403638840) (lf 3825410071)) (node (lf 31339772813337) (lf 7822284261949826400280) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771093) (lf 137999715532836) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 8781397854696597929998) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 140747555078166) (lf 4630683653)) (node (lf 2617548809) (lf 900827140743299136) (lf 140751984590928) (lf 2617548809)) (node (lf 106115624304824) (lf 8855301942174068244526) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474265) (lf 1130537662727225452) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5167521805) (lf 3375433) (lf 1062939679261327396) (lf 5167521805)) (node (lf 91277957943850287122169894) (lf 1135039060579942512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 99135754527527676485877828) (lf 8265096208204882935862) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584161895) (lf 1107960283043069960) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161191059) (lf 3359103) (lf 891813885987192880) (lf 14161191059)) (node (lf 134702859493557) (lf 1080943082922950672) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192783) (lf 1130533257969762312) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 76971183046668) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 119307280507029) (lf 1134996726496591896) (lf 1098979471933440056) (lf 119307280507029)) (node (lf 466969) (lf 1008889885857792024) (lf 466969) (lf 466969)) (node (lf 16577519767) (lf 137999850012710) (lf 16577519767) (lf 16577519767)) (node (lf 7986815033) (lf 1153003977911222292) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 1153040261929697302) (lf 4764803079)) (node (lf 7046832137) (lf 918844280247222339) (lf 9076843038133824847960) (lf 7046832137)) (node (lf 97926090784102505085681668) (lf 1135002771931119662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 639585917098639368) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401540) (lf 3391829) (lf 9003074047650059616292) (lf 918828891648401540)) (node (lf 35737416622125) (lf 7379472327789397770256) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044953874296242312) (lf 1008911876090347584) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726059) (lf 1153029265873731592) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 819734301515366416) (lf 108857020432432) (lf 117110136283269)) (node (lf 65424767508503) (lf 8264916047727113371672) (lf 65424767508503) (lf 65424767508503)) (node (lf 101553901350691461298487312) (lf 1130534357749841932) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488510992432) (lf 8781532961585907662860) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12819030159) (lf 1080958479508570156) (lf 7969885260326791331908) (lf 12819030159)) (node (lf 1414164371881738282) (lf 7822230229749414133804) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101272277) (lf 138005084799024) (lf 15101272277) (lf 15101272277)) (node (lf 1711436585662906428) (lf 828743699055116308) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 882795691481890852) (lf 13356032135)) (node (lf 24741897609229) (lf 1080976071694614604) (lf 1153056760375722092) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 8855301945472603127860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 738665108900970504) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 3514795) (lf 7969822193439333613606) (lf 1187857)) (node (lf 7583834161) (lf 7527082309176361648144) (lf 7583834161) (lf 7583834161)) (node (lf 130305886871749) (lf 8855446071655795523656) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 8781695088973470040072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1253527) (lf 1008913528579162128) (lf 1098997064119550000) (lf 1253527)) (node (lf 135802102669479) (lf 7527082313574408159256) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 9003056020057410568204) (lf 16443662547) (lf 16443662547))) (node (node (lf 417827) (lf 1080959579020197934) (lf 9076770969544670511172) (lf 417827)) (node (lf 8389140541) (lf 900814488709169196) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 1130531062973005892) (lf 680011) (lf 680011)) (node (lf 1720439936224313406) (lf 1153022669609173012) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 9003074038853966594068) (lf 1597575)) (node (lf 56628540203047) (lf 100060793167926) (lf 9003056051943247773766) (lf 56628540203047)) (node (lf 516143) (lf 7084369475098456277038) (lf 516143) (lf 516143)) (node (lf 15101305045) (lf 17181925456) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3178821) (lf 8560172045895129923620) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1080980466318344259) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 8781397851398063046664) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3424633) (lf 8707836071577133973542) (lf 79724190736521)) (node (lf 64324987297813) (lf 7527172381168909221904) (lf 64324987297813) (lf 64324987297813)) (node (lf 100948774286038799349235726) (lf 1130480481410842632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 6789140486433576091660) (lf 7584211023) (lf 7584211023))) (node (node (lf 48932092846103) (lf 83568118751256) (lf 9002893914660080746552) (lf 48932092846103)) (node (lf 4362543159) (lf 7527172385566955733016) (lf 4362543159) (lf 4362543159)) (node (lf 8117540287063797563540) (lf 137999715794980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041811574325428) (lf 140747018207246) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 8560117995003019984918) (lf 11074084997)) (node (lf 7046832167) (lf 105558351306816) (lf 1108013059601662032) (lf 7046832167)) (node (lf 140750441906360) (lf 7822320302841473335342) (lf 140750441906360) (lf 140750441906360)) (node (lf 17181712604) (lf 1130538762373087342) (lf 17181712604) (lf 17181712604))) (node (node (lf 95117487743115) (lf 3391821) (lf 140748494864420) (lf 95117487743115)) (node (lf 91277957943849737030778894) (lf 6715299469142098378768) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 860233) (lf 828737103596027912) (lf 860233) (lf 860233))) (node (node (lf 1220629) (lf 3473791) (lf 1062950674377408560) (lf 1220629)) (node (lf 134702859460757) (lf 9298113855443775946768) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843418185) (lf 140754333794312) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1071933684510490636) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 810742501865848876) (lf 8707836081472738623544) (lf 101715094446217)) (node (lf 106115288703129) (lf 8855392002071987912728) (lf 106115288703129) (lf 106115288703129)) (node (lf 135254427353238) (lf 1130534359494672422) (lf 135254427353238) (lf 135254427353238)) (node (lf 7852466233) (lf 738671708118220820) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 1153056754604359702) (lf 2617434119)) (node (lf 1400875) (lf 954873077803057219) (lf 9003083083436616695896) (lf 1400875)) (node (lf 117111747322053) (lf 8855446057362144362542) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 6051198663690790535176) (lf 1925315) (lf 1925315))) (node (node (lf 9961448974183116652550) (lf 3211609) (lf 828753594659766310) (lf 9961448974183116652550)) (node (lf 3288719377) (lf 8264916043329066860560) (lf 3288719377) (lf 3288719377)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8707754990291166740488) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 864770297789153296) (lf 1071965570347876400) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 6715398552731947221016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7718215763) (lf 1130494775464869902) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107241) (lf 1153030365653811212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1556622) (lf 810743601377476654) (lf 9076689904751377694788) (lf 1556622)) (node (lf 2056381) (lf 7379517379178834346028) (lf 2056381) (lf 2056381)) (node (lf 15101272217) (lf 1130512370469748792) (lf 15101272217) (lf 15101272217)) (node (lf 141304224719069) (lf 1044916484390125588) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4899086345) (lf 3522869) (lf 1044925280483147812) (lf 4899086345)) (node (lf 59926672416805) (lf 1135019264605519939) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 9298059832039456702516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 738665111048454152) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973577) (lf 3309923) (lf 1153022670817132582) (lf 1140973577)) (node (lf 1466419) (lf 9297969740255699828752) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 1080976068271784012) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 9076861008551869251592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282159251) (lf 1134986279256612880) (lf 1099005860212703280) (lf 12282159251)) (node (lf 135802505322663) (lf 9297969744653746339864) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 137998642053140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 1153051256375050252) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 819754099167117364) (lf 9076843027138708570180) (lf 1466531)) (node (lf 499757) (lf 918828887218683948) (lf 499757) (lf 499757)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (node (lf 141303419248833) (lf 1153029266679037972) (lf 141303419248833) (lf 141303419248833)))))))
set_option maxRecDepth 524288 in
private def p36129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12029afc44b097e4d7a9fac077253d4fce2ed93f18ac616f29f7c57708b54f7e220806109264fa49ef816aa7db1a2c2c993608e77112439d53eb888612040b493dfa7be22c29f4c69b09014f9e0dd838d80ce02621c5c38b07c20e329d8c03b023e4ec29f2c05902d1168e2b185a2a7c719fc36553e1923220d29efc90d10794f76266809a869b01c42454349869a0f6c1a453db8c3e18ea97ac07725e94f660bb85bc98f34f6463c840117a14f661fb83f107e62f6a9ebc1f9008a08329eac3b707662dca9e9c13302b14f4679d8f370e8e3cfa3cfc61f0f37178c31d471b8f3e193c3cd47178e36193438b53cf8c464f363fc863e90c7245c43153cba7962ee42978bb0a797151c29d8baaa793200c32053c784c20aea40bc71f0a760bcc40b492b857624ac4968868a78b028c06653c38eea1e629e0c73d0ed14efe1ec81dea77b188c40153bb86960f0a1b9c37306da0fb2118c429085608c2947c71f251d4ee62138384a76f193439a53b5917e24b446353b3835a06947f65393a7263dc43de8f6ca7271f043df8f76a36f46dc91e922d0f7e46c28dbd1b724661ef48d751b78f821eec8db4f0d8eea4b62784cf0927263c340888f9aa763028c06853af8f9620129d6c7750f394eae8b4916b0e82459a9d4c70f10014e9e0f181eb17854ade95b8606a74b1abc11853a388464c1a9d0c4490c3e188423b539f884a10ea9cec943111f0f5c44e888ea7370d8c9ccc93d110b248444253978c961cd29cac7ad070616ea3f5c1eb0fd54e4e08280f91e6d4e4605180ce9e13041c089811d1e114e3e0fe826500554e3634f8732a717108c21b5389803a19a2930c69d08ff110c23f51c3a4c21ef43dd91c2a4c347443e09260a70f0c241f6532f83764cba9c2c7b30f6246f29c1c04b02b54e060fd86ab0cd14dfe355806904594df604c809b00ca049a57fd37d15fe1e1457c537d8f0e1e2459f537b82263d029bcd34f119d4dde455892510454dd66eb93738f5e37629b8ce1b26df1ebc70e536d89661264697536b84c60b2a9b4cdeb0632361a9b3c40726354d962be9363925e236649088d8a6c31124264935f808211d23bcc6690f9a1de4303535d915612029adc4c70d894d6634f86c6a6af105c218535581b20afa9a9c92f123f1f1440cc819123d1f4e30787d2a6a3110422c447b888611ea9a7c92511554d360f481e317354d2e0f28b1aa693019c04a53478216046408b8f36a68b06840ca81a91f694d0e16587368eef1f343bb5341888219c42528458a67f06942bb8bbc8eef1ddc303533d8f2a1fa299dc13302b54ce60ee842b0e714cde26d860d09e1035e0bb81e081a7034c00880d6a54b10a495247918c4a117c283478d8f221e34334533588021bd43ec53338c16171431a53318c321ba494747eb83c607a45cc443f8c521faa0b1c5370e3e492a0aec15d0026058a21ec1f9007e1a3419d8212813b10fc1ec843c81370274007809aa65f019c04d532d809611c2409c00d10262042995d28911e120fe490883ea6531a04237532783f60dd411753258d4a08ba991c67f0d8d48fe18883eca46b0c241c351b9a46a46bc8d887b5237148d691a922d0f7248fa91ac7c10f6e48d2990c44903f20134015531f8ac6181a98ec68709fa11da98dc263052d4c66347804d08e54c5e47788a6a62b1a8c98948e1921a2382989c44b09154c3635486b105994a7e225930c91934a7c46453118da61cca987c8c512514c36358848aa6171abc117530983f608c20a9c14d02a600aa983c26305a14c16312859ea60707ec3588230a603158c2d252ff881210ea462c939118920de4868836920b246448252fd8eea1e5a43fc6210a0d207e40f887ea5f7188c20692f98f961faa97bc92711414bd6358822e9037206c4644861925a2182979d28b11e54bc6314850ca5df101c96248df9142249c46f52ed90f2248442252eb82ee0732974c6bb22f94b9e3c383fd0fad4b9635d820320fd4b4e9698758a5c71a9c3994937926e24e443a52e184c60b32367c64b0f591b36366864b0d9d4b7e32b865d0e654b76325864d0e654a5e3179296a5b7207449952d98d4e1eb296bc71f259a4b563ad92d3926e24e448852d18d3e1b322d3c15708d6169a48ac81b12294ac61ff92b0a59f4a2449452cd8c5e1c7c3f752cb880e10da95ec3fb25794b261df9284a58f07f40ff83eca58b098c14e52c389be181a960c7cb081e1c3c3f652bf8d761d6a410c82111020d8a95ec61d0f0e1f5a421c92d10854aee9558430a57303cc0ef52b78276077243bc92d10ed4ad6226844f0c0d4ace1808324a51b032c103829e8ebb4a343ae52b18c3a1bac3ec52af86124ab6131840b07d94aae9458894902f100437587591222244c4108817118a24ac3ec85ed0be14aa60f281e915854a9e30e87d6a54b05d40ee473b8d1611d239cc7390caa1cea951c9430862226e40f889a90df207c43752a18e421e9c3f848f98e3e18bc3d387ee901f203c47c8648a53f245c49f529d8fea4a6e15d9299927e21b648b886ca52f1c7c3fa529585762444433c93910cd4a4e099802aa523158c2d0528f8eb21f64946c913251724b44955289927224da943c937127e208440d892911921f642f8c5f10a454a162028436a507102c14c5281926e24e4449481d903a212293fc2e50e461d6a93ec4dd0a09) (ReplayFast.packedGroup 6 0x2340d28fbf090222b449388a1285e3c8c01a93f921760cf49e9542f80c6047c83d8f8d055251f2a07c18b28a15016a0284cd033242caa02c18b013200f49f5c18d1f7d002e85a93ad1cfe0bf4853800b099a132c859909b27d620440dc8093007a00ec7df8f230aee2b242d185630cfe167c31285b9158a1a8427694290d8d204685993ad1cfe429c221902d00c251e40fa869d090222b449388a110225014049802d007a00ec7df8f23025e15dc00680b308ad50160309404a7d742d49d68e7f214e0bf400584cb21361334859809128f651fc83d941f20ca1a740318f23006a110c9f583c5285e0cf485d848128164fe29f5c06306f24fac85e82ab281e42e4456892711424fe485d90bf290319fc3b19358a8ff42d49d68e7f214e0bf400584cb213651ec7918035011a024426690b3088640b403094790d3a120445688b1124e2434450883d27f242ec0e88fbf067a0f141a7816b025a0562a3cd0b520ca07ec3529478a8f7429c17e800b0122133408f907b1f1a0174a3d90650d3a0aa441a902d28fb4fac1e39409884a077a9f5c69d03ea0d3c1bc8221217a215ca04940ea6bb110c44f892526b920d602e844309024fac4578009123220d406f547b83f61a949939479845e0ddc2df400b801640b40dc94518132504e01e803b285d002e00590650d3a018ca098f2328a2026401e942fa85e3efaa28c1bf28a111d62248474a82700eca02809880171b3422181fb0d4a4c9c11786cb27c640b41a783770cd619f485d8061217a42dc3b8869b27d222b44588927121a23ec41e816b0016504c85f42fda11a0bf4a3c818b013200f40d18fbea8f313340d690b2a8a716c485e42fda11a0bf43359453099a132c859909b28db19d4a3690b6a8ef0384a3ad3e1115d51b63dc90bf217a1d94a3754538d961a9443842fda11a0bf4816945328da51c2a39c67f28df1a84363546d899a42cca1dc1fb0d4a50ec1175453a8e207ec352822f0d960e0c33f90bd0f671ecc85d545183a23efa17ed08d05fa51c2438d06528de42322ccc3e705950bf6853806128da3c8c846844303f61a94a33822f045a426c1a782fd099a42cca318fbf007a21c404990b3084e1a9483d842f21363c8c1d787bf0f7242ec85e90bf0cfe1dd42cc86c70eca42dc28784ed16264b2457b4871a14e110ca33909b069e018426690b328c63efc01e8f23006a02440938443069e0184a318fbf1b3e0b0416490b90d2e514c2409451115a22c4493890d114220f422d93f902d615ac85d812d067e057a17ed467213600d435281fb045a0a8c22186cd0d961cfc33e90b709da116445388ef10e241ec140842f05f951b6846946d28e34194a37c23b20f551b684681fb0d4a08bca3684cd216651bc816943b870650eaa37d0a728da133485986a503f608bc1a7908d02db018422187bf217642fc33f86c70ec642e434b84811162243441e816ca8db1a940fd822d045e109c01d908d012e1b2c08f867f217651b481683830f6642f2a36c16503b151ae1ee82caa8d31a5ca0b54678d4a5196265944ca8c700dc2bb812f08b605ac44f93fd924a20e29d6d3fd2759515e224804728ad518619e83c8a8bf0cd419683eca8bb1b4437b545b867a0572a2cc6c70d9a1a042685453a8a642f242ac8551165515e280847289ff13fc27c86068b6716cc30354498af642ea9d6d0b5275a511433581fb0d4a08bc36386cb069e512485e943d211a4c9c8169457213619d4a14d429216d515e26384bd2166001485354498d4a5122a2ac057281d514e3dc908ca8a30dec1bf83eca85f074479153ada75a42d2002c19d0d3600129d6d3ad285e512e3529444a883249c47d8648a84307ec11753ada88a5104a1093ad289e426c85986a3216e07ec117943b069e4234993944b20594eb6a27909b006642cca28906500aa090484693ad1142249c41281ab01055146351944983f65124117544f8d4612f4a26c6810d95512e0ce8053088200cc04188251046249c49288a110724fe422c845b02d642ec276856b0aee04b47918fbf00860cf40b0544986ee50f48465421a8425102a23c8b30e5a23bc4875441a14e50f48469441288b4194a21c23d20f522ae2cd833d0f39001602b8443090222ac4588925121a208c41e8004a883015c22181fb0d4a4c9c117902d069e0ddc85e93e9115622c4492890d104620f4a2090b3033a0016041800502d5510602b941b287f0654041543d84a641eaa17c67d285d50ee3dc90bca8730aac396543786ee08baa1ac4410066116aa19c75f262150c6058812aa8331124a0c53f788864fdaa17d4290d8d50b69fd8710a8571dd43ee8796a8531d9485f5427855641ea9d6c4410066116c9fc8577275a42ec19e8fbea84b09ac1f6542380664fe29d6c03308b64fe42b590bb0cfe4eb22ccc5990fbe1e5aa10c6a308961304245541980965062a09c6490ec6504aa0fc6a5264d50762218480a83700b401980311f7e426c2ca84490d0250662638474a82f42e43b190bea82b110c34e8480a8271b4485c541180864ceaa07c44327d14eee21493baa81b003c00f868b0b2611d2a05d2f71159502644888b4a80f165c19e815e90ab23bc42a5405831606fc7df9403825e4faaa00c65d0e794ffe2d58606a7ef4fdc42b53fd822e41ea9fdc65d0f2d4fe622086790aea116a9fbc891116a)) (q (ReplayFast.packedGroup 6 0x516a9bfc25500094abe0498041099d223634394569093109c95742c790920f5c47b888c858701a40fd937f0d560b0c16394288917001424590a68cdf002c002866f0ce242ec9f6909a825b002c002812d21661f043da908d27bf42f4a0d93ad80d221c2096c12d2835215e4488856a173002c0e0803d000a04cca039426825b002c9d681c1007a429c0028069217240b49f7908d10e220e485e84c90f5e426c85d8597067a0f140af834f025a4f7a85cc0052172503c8465429845e50061b583eca5b31a9ca0092d8a75b4eb4a0dd41b20c9509e85d87af28a5506e0029403847e41ea9fbc04109924f9a9d6d3f7000a002c0348871217a4eb400593f700d2429c00281c52806123424980990082426aa01d3f71f7e001485386932172500c81650b9800a002c0348871217a1ebc85d81c503f6429c6cf8375045208bc1e283c70d561014197842321720fb41608f8d0a361e9c5c35419815603d2a0bc7c12165503e3db9452a617024c00880f4870707ec1c1930aa7ef42349f7c00504aa41ea9f4c1fb06ee1abc11553ad8f6a42ca438c1fb10e1235e49688d6a74b110433893ee9207240c85952f58882116a85bc40d07d942d603981fb07064e92005c00b20f53c8e342942a921716dc4854e7f92160012481c903000922ae0fd88aa92171ed485e49038f82423247dc1fb06ee4bd2455c37525e9002e0058e7e910f1dd434588aa90e31abca1b448b8d2650720b3c04b2675002e12b8005a16a002c351844b000a12340b3848b1cfd20d60df883482cf510c0b3458d8b1a181a0b3d0b500161a8c2258005091a059c83248558c92242449388fa90a718942d0483d8d461ece225848b80d6122a0b3c0770915002e0058051214e110c85a87b31cfe019c0348065205a41947c681f50d3a20f434f86a1217242f4159851b06ba059a41ed07b0f6639fc85a8005214e1234365867d216e1b3400580651f1a01a48328051282e0aa434e84430a3620f44858919115e120a41ec51b0da21d1439647b3a16a512c43890a682d7249c481416784422154241400ba14e001424690b50016059c859849f09221ecc73f909b20ca0104a3281f500c61a7404c869f0d42062c0dc81bf217242f48168fbf025e0d740b5883d121a214ca1382209063249441848519232242a0b3c443000a123485a907b110e0714366883901321cfc7df80410076426c79181670d221a9434f86a120ca42e485e81f50556018c3d3822110a2249c4819429114f0a0433a84ed28b9059e002848d216a1b3439f86cb0cd619f485b828109da059c45388ef120e1bdc3689416910f41ec85a8e7f110e1a9411e9064910f39fc438d0b5000a123424a944d2135002e00590a69073070441ac03d013105a6340883482cf1a0484d866b02d200dc22e400b801621c2004c00902cd002e3d9800b21651ece00290b5093e124473f94672135002e84690b50f66002c85a86a503f608b4117842703b1002e85a908d00161ece2d890bd107219fc3d94839a16a1a94002848d0d9520d62ca9418865b24e444383d6801742d4352908d000a123400590bd27c61eca005d07b216a1a940fd908d000a123400594670d9608b411793e3213619f4160837b217642dc196803d00763efc1a48f23053605a418e84ed05022f4c5eb86250a1d0cb685a867d216e42ec328907b211a001424680970132047c07481c11e460a6c0158fbf06920a0409e8169063a15945eb400ba11a094c73f4005801600140358e7f00ee5112002c00b216a429c002806920ca01947c6907b05521a74033902d00a2041419690b3033220d2196d07b1f1a40b4154869d03ea13349fb8221069e0d7485e86a10d96193c3d64149825e064c2bb80370291001685a8005001505b6205834a800b0014832907b047a39fa0b4c6810cfe512484d40059cfe05b4028801d00e601bc41c8073205a4fa4859806f1f1a05b435290a700a2007407f819d1b3e4eb40b480031f7e00141e283c704560cb419a842305460fb416190b90a3651dc4084005869e0ddc00290bca7d301cc816819502da506c0378f8d00e640b435290a700a2007407f93ad8886367c041882b112222d49f48811217a42e41bb83c5078e08ac202842305860fb419681691f7d20e67c6902d0d4a39fc853883928b203fc8168e7f1f1a20e4859818b0d4a4eb41a7822b054651a441a53ada05a001485e8377045610ac0ec4169806205a241cc18b2836070c7df80ff02d304bc0b4808282db05b4034887090231a5c28d847e82d3208c492883902d105b6846943d1cfd002e85a93ad1cfe51e400580f7275a39fca0790b5275a39fc005816d01ee06e40e2943b012e132c408543ba75a39fc85a800b02da06e40e280f700822046408909a82db03dc0b6940fa8f6024a240c7750f5905b6853947d099a132c0b681b3211a42cc84d8fbf2876419434e80630aee00dc2218481115a249c450946d08b505b6846947d099a062ca38908d205a429c85986a502da0d3c1a9940ea8db19aca36547d81ee025ca3dc03b1e46044483d400ba75a39fc85a800b28f3112c35184c5091551460fd92f4a85f06cc04c540fa0ca4c960fd9324a80b00f404942fd880e0a5a005d0a7275a39fc85a82fd0016062ca02902d283e4194a0784cd099642cc84d942f012600f40d28fbea85f1a74031818b0886) (q (ReplayFast.packedGroup 6 0x50ec912806b20b64c0c7d8805915ae3df401d925d045e123425f9203088219c40499451069e23f4a3f9020a88714ac563422fa87608bc912543ba4ba511482d530395ae3df401d905b24ba4624032809701261234a21912d00be520c912869d283a22b497b823b239606fc810823328764364932843d099649cc9819202a9074624262823f24c9510e0328ad71efa00ec0498097014649748c481fb0b2249bca219225089612fc26286b128a200ac9019265248a1da41168427061e1d241c481bf204204f408e85770aca2cf2a36c49728392b5e92e946d1f62520c56b5485807e0a6a56bc0650162462404b8041007e480c86c829b04fa52140888ad6a90b128c9225483a8da3ec403280b12312520ca219225097e13149019265248a14243a984e9165e1da411f8591225950ee8c48255049650eaa41c111231151fe8c48e39037e472c123825504764364a3ed26528f244b2a3dc1d1204151e6352868328ef5084116821310920842a38c68f042551b606c81daa8d3101c21b946387c60a72a2cd39d0fe1515e3478210a8ab019c0dc8092829300fc106400d806e1104097800d0291514e035944b898a025aa24c06b28f151160b285c3288711e42df543da4ba08e4121943ba1b2472c21e850f8f7649ca284c5090bfa143a22bc03708ad50de3848768906f0b2435593088b230b2441b458d8b221632a19c3bd086d50ae14786d7281d50a601a84e90c87155446888cf25ee4d3c32154278ea61d1c841541f86120d0aa0dc6af04590396135866881c7039400380e2a82f04f401547e18fc21c6aa0ac6550e210cde19b84350791504e36c940f814a09ba419c05901c9016e154810900b6028401a84e901c220cc418882f119e02f41768554a80f4b749ac54038d3e50ca9f7c56b006e4bd29a0c4e726814fae39d8554a7bf41ec9bc855288af15dc22b53dd8cfa1b1a9d2c66b26b14e563108504a70b00ec093537f829e04f27c7c0351f1d4d7633c92f4a6b70f641c7533d80824cde3408472a65b01a404c53298d421b2a98ec1d9085210ac1145319884a0762981c03727f14b060348096922f245c8489063047e41d295cc57b19d14a9e01a869326ba3e3a94fc6210c751cee46988a28b37166c39d52619b3a181a321d3510c8611fa49cc9392156129484c50bfa17241ea85ec69308fd42ee349875308fe42e69bc85589f1f13a49a049398932123c84f492d8d0e11ca493c9210d9924963b186cc92431ffc04e49198a2a144c7c74917922e41fc11d9068922f090c12a9060906f1aac116400d906e0032486c1ed17352406083811d1f1523fe031941491fb064ca3148f78d5e4e52453c745114d23d63d7938491df1f2c99e48ed8a564cda475c68126b5169e31285a688ab110422a44578882115a22ec44108b908860fa8220913b10ac95c447d888611f2241c443090519be254866e90972274425488991ee2222465c8f711e9230e47b88ca912323dc461482b912220aa459c8ef1165230648b88c09177245c45d485d922e217243cc92110f1216e490885a90e724b44394815925a205245fc92d117d222e49c888a910324e44404307921a0c1a469c91911a520be493882e901b2494406464992021922474c8ff0c91239e47e86488bf323a42fc48e591d617e2445c8e50bf1222647685f890e7239c2fc43d791160f5a40ac88907ad0c1e4398306801b2054006480d901a0032859c69d00c6145423f481180ba2042853c5d727b5426e0e293dca11b127ca2a434d88960d32118c1fb046141ee0319260887f1f2c21f506588924cb2816c42325953efe224931c9f1b1124994477d8f9a1df2137c1fd04dd08b60fd822c845707ec11544e3889a138a10ac1f90429084e0fc8212841f07e4107421183f20842114c1fb045111c6224847088ef112423b46dd8f9e1b723f4c7cb0fd11f9e3e587e6862707fc189420d83f208323f6c7cb0fd9240e20192a688e71124239446f889211ba1c1c07307051166039941e854301dc981412d88924c62005c62925810016002800b0542019c22c90a7025a01740318f8d20ca07ec481907b04aa3efa481c00b0542019c481941301253efe846837501de08a273fc3c5080a0f1a6cfc2c90e71242e2b185b892070a8400581b927d64232245c16f0055116615084590b5e42ca22cc2a112160012150c00b283601a481682a100c2429c3589313000a1164846800b205a0a8403090a70986505a150c45909150a6e14d83dd0541116622c800b120642cca0d8069205a01846cf90a688b3002c48184592165367e35884c32625240e005941b275a39fa450c6ad2625122e24589028cdf00dc9d2448b80161166096800508b2500c832445b8d524c4a22cc4c3045f01ac94f412d80160014853937f025a127424990b321364fb4a13412d80160014a03908d025a42cc3da93de825b41ec002940f217a4fbc9bf9407211a42e47df800b000a1ebc85d93ed213600dc85f866f00ce04b40c590a70886367c0fd848b06ea22b41e383c5045208bc4938433086a0cbc32b86590c96195445083ed08b61164134856b09ca1e5c27187df27fd503e2d8937ea80f4dfc9f5c0050f82503c859537f825a40b49bf93eaa7770f841ec93baa6ff41ec002937f27df08fc832537f801604b40c5800526fe42349d690bd0f5e1ed485d90b30b2e) (ReplayFast.packedGroup 6 0xc04a60c3fd0f16051c192887d10f2207449781d50fb602c436f829ca97f1cac3fa54aba9561472a5ec93b29774a2c97354b98fea232429154b7869652d61f38298a96702c40ea54b18f4e1e14317841d0fe64b3c48154af8c2a1e143eb54ad8f0a240aa55c8c90fed52a63e294a7903224f2444c8891281529646c857ca947108c21d458b8b16181aa50d2892939527e317949d883a526e3d387f2a9330c04196549787f2184c05d9495828e0752a49c0ef03bd52462eb863ca91f03bc16848cd8d4a08aa437c86f1199523640c892ea91700fc04c54898d5a1ecaa43c8911265520e346820ea8ff24bc40c87c8a8fb138c303547b926223042795479852e099c388545b8b421674a25c04b12595116210943b87724a12a05cf4f1ede1efc7bd53e18dea3dfa9bec683041d4dde341935d807e0842949c06d252542de3ce8797061242da41bc06f106d49de051812aa4cb062441b43d7857621b41eb518980e2116a86cc57b26b940869a7941c9dff206c472459180de164271cc04504212036a05907a80b31a3c71c402d80922032004c05924ca40840048eff231200b493b824921b14c9e0078212a4ef1a0c9ac526f845a2124a10525d80e64c9a922c01b02b14896024868d0682084a901cbb90a562f0a8e5c04708e144b6347804d08ed416e21092c8a0434624016902124ca1d8c93b50218012095c77f4fb184de0fb236cc6d904dd3df632e864d0f3938e60268474906716a4303482d8b2a4192408c04d28f1166e025859a901b1a0c287c3390425115e03a931483e719ec9a8412f86120e22086c681098e1b2a071c315078100b693780091dfe038c02c9265025e00b47be804503e500b602c9265005a003c0048eff231208f41298249021a44b48e590d908b20134024905b24064084029818f0106209497b924500123bfc0179225262a491426084e908ae4972097c12f21b21a0c24680091dfe462411e912d0d4a1b2a097c009025e3bfa02cc00900b23bfa148c6b10459016612b9188805f1a5c02b802f0a26043c02c847e81c7002477f80e303e74364097c2492311038e0048eff025e472c071912d047a4622097c0091dfe094c8c440e3a4de462492280091dfe38e408d825724ca1a0ca3c84590426014403b806f20b60ce49128fb12042126c018818f102201669bb8082801338e48c480092876472c02c803b025e1334932824b047e436489681f30586038a0f9c3330521038e004812f098648942468059007650ec8e581c523121334932823f225a01a4049811f1f62017434992450a2a11fc45793e101ee49bc15680e2825f016401d80092876472c0e291890132026c9f3805100d601a403280f720b648948968fb1248a1a74154851510664f84457848280b70714261809880b34914004943b2396071402c804109924df202cd1891efa0454a22905b2406110401a84e90a1e512c7d880a100b204bc0358069244a44b4247851500b504bea22905b1efa0024a1d91cb038a462441a8099204200fc09790d903e609f4406882d0179512e004943b23960714a22905b00ca20d404c9021007e0634a2590d88a1f00248c4848d09861334912926500c21d4c11f86430a1e44b2a22cf7d2876472c004918900ce4fdc9019445091a130c2669225248a499408a84e91f1e1d4c45188d3047e155489685130a2a0dd493788371f6151167be80672876472c41a947aa69306ec9a4543ba876462471c8247047643649fc912ca87b00fc04b543ba4ca09548c4527380ca047c0dd80948cf3133401f93e68a1f01a4289851524de16447d8422f8d1a084a004ce3924ba002486c803f045e01ac33c9265287644b4a28850f0d6208b442492728a1f19e4932800921b200fc92e850f042550ee33c943d24c942ce325931291fb102c9624679a89208ba1a7c0c90a1105c60b8813c845f0d3c912925d288a38e400490d927f244b401f8683042608bc8c486791f62047c8598f7d001223f486c46798cf249129fec0670372026233cce39001243649fc912d0d0619e4912822f01ee49748c485150c6642fc39f874b0d921a7c93753f9807e01a4a3c53038d06084233cc679248949ce108850f8d1a143a47ec33928f519e691288fd045e021c00490d9007e462471c84cf28f21a0c89682130cf242ce11d91ca8cf323f4901822f091a002486c925d087a0ce493990210cf200dc981889f269e42cc7d8811f287523f6265834fa4ca002486c925d0f7649cc3e0843d2395002692e822f27f2002408f8201053646247be827d27fa0d3c47e53fd80ca12fc22d931523124914937874b24ca1da42578bfca7f3462485d88fd91fa416a85dc16503b52b5e28a90ba869f05942df400995ae416c92e920303324624119912d00d2092c93286a528420d3c11682a3048e472c01c867b040208bc92284a300123ec408f8f7d05361424a25827d09d202445fa4009a4ba128c0cc822f01ee002444f930325ea4fe4810856b24e606fca2d400980b220c49fe800901bd512e901820123123df414d850904fa13a45a84ad791fa4622117cad7045d511624b9244a87707447be53038aee4bd256bc067231238e447e90d9007e51548e58255047651f247ec24b0466091c932912d08b2472a117cad71efa00eca1d922500d608bca25926485230a44106422fa31208bc11f912c845f)))) (q (q (ReplayFast.packedGroup 6 0xd12b1fc0f100551df60a5802a861b0c343be563d868a0d1c024821095572aa45558668ac771bac6015639861600aab1bc62508be580c2ce56358156028c2835633859a58ac168426f89ba137c1375631808e135a072d2c701ca0fb2b17c045260558b60378870ac5701bca105629861a0fb2b13c4490896133a14fc29f0695584e2059612ac4b07740ef962380da03d2b10c04708ed587e10c90f0ac3b01a4114561b87aa0adab0cc45f0a09585e054826eac2b081c14d56138532584619583ecac1f0ce414d560d8172582e297953eac1314ec3ac560788520fb2b02c86321951d7637485470eba555ab01c6010a09555e3749556ac03515c108803f09ad0a7e1f3829e8413102c10495ff84c60a62397c72f0e6219a2a72c41f29c9542e20e950aa853123ca144ad782122b5a3e9c62d0fa549960399264abfb188c31d52a789324a9aa95c41f2a55577e02b95deab4f14acad355978c5e565a3eac3af0fa900be24d802ea8db0184a36430783ee0c1a0f9c03903e5508e2559422a1b300dc86c55fb8d06084a8e1c51b0e8a1a5c15686d10e5947068e187af0f6e1ed48e05457809a515aaacc4092ab14cf6265933cabf31094acc54b58bca18f297fc6210c710d6e94487f106b60cb27cec2e526ad3e563fd92fe9f2305d421483849cb7102ca5a83449caf0fdca5744fd8e120a721e8c70f087d0d9e27b84fd0c0d0d961b383d106c908c611881dc9cab395472b8257048a3e4272bcf9d047a3e5272ace551cae08fc72d542d8d0a50b2afbc00f262557d6a069312abe7032438855f18e12033a9c4c01f271157be0a38143157957b63389350abd74bcc3ec55e7808a579a417c67d105d57a60218122abcf1a241498210abcb15ec62855e3899a16e2af0d3290b81577e24a847eabbb01cc1ba8228abb71cec9a854e98c3a53a285fc513217d0a4603b829095af126456b55d98e922992aebd445284157561258004aba70244365400789d2001a417c7650d8d02f626686ca800f123c01a855528522344003882f017957463a585130aa9573e35286c6ab9b02ec5ac55cb8ec21a9c98855c980964f4aae3c057283957163699380ab8721c42de55c186ee1eb2810c0630d3a4082adfc6550e3156f6483931726a156ee352822cab7308cc00255b78fee0d6c15b48ef8c4e103447747018df61c0433455b58d0e1a142ce55b38302061c015478d8e0a18a42b185d908be56442ce927d0f1956c6316861110e556be2df85c10ac617aaad6c5630bb2167aad5c26905a156a6224844d0a09569e306953eab4b1e3c3c98668ab2f098406d9596ab4710a4ad0c18903b9567e32b864b0f395676214817503b1566e0bb81daab3305dc0ee559785b2565620f872b2539564e214818503b15646360958f890a133aac6c1eb12b9562e8f28ee5092a4832ac4c48f094e3af2ac3c64b0caa561638c8768ab0302c406c8126a9371b5427150cb87e60b5cac049379d0a432c122906a864f0c04a4d8937064d0b4e2958cc0859f0b4c1f182ceab070b54ac0c261051155fe3828504aafb1e841c3553d8a5a54f2abdc6232a0955e64408874aab3188caac55778d5e08aaabac569027955ce01e8096aae3102497c556f881255b63fe843aaad701bc114556985b60984376956781760a22ab2c6bb24cd558e79d81d11fbd558635d82ed2305557e400809c86530fe410183af06514a1e38f9287252d55763448210aa93187437595490fb121be15d886f0a45556e21192c8aab31ff497c55578c321f62972c2ed25c955563d38301273a1fcaa72c2db29c9554e3ff863eaaa34d4c481554f8f8a529c3f9554d8d12083a96dc21905691f6e3ed92db03a91f5637584010f0e1f54497893110f2218c1768203050e0f54191554b86020e64191554984c224a4498886710c6245415b828704721d5aaa3c7fb0139182e30585c70c6955163d69180aa870efc04e549b8c5a526aaa0c26105b60a223edc6f50c321f6a99ac619266954fe26d84f2aa7b106438f89238c5e4b4a40fc81f124554ee36f87ecaa73088c9dc5537883210c237ec7030dfa19a2a9ac4190fe550ce2109432a99f4b4c3ac85f5299e244aa99c301073253f2a98d2892a5f18b4a4e552d8f4e1f12a70c40f29c154a60629528aa571c843fa5529817e00aaa93c68708e9549695d87d6aa470c04a90c78b29f9547e30a87c5291a1f5aa8ec43125561f62a8dc6010a155466a4384eeaa2f4e643f9551589b613baa89c6bb0f8d544618094fd87fa53f2a70c62329c1543e3458472aa1b1aac115550b8f4e1fcca5387c2a4ff14b493f5431a8620752a84c5650279541e11b90e8aa0b177c31d54e18ff25382a81c7f90c81540649492e6a9ff0a5c3448212a9fb0c9443c892f0fad53ee201861d0dbe1f62a7cc407294553de2b185baa9eb08641b054c38c3a530aa79c5df0c8153c631194ef8bbe18f2a76c4db0a4553ae30c86e929d3100c3ec54e78d761f0aa72c72125a5538e3c2878718f50a961528360a9c31c1c97c54918c3e5242a6fc933119618d2a6ec7a7295252723e9d49d0f0a24ec94587d2a9b70e943d3949d0f0a1734a5454d980ca522aa6bc70929ab032414e54d38c2a4b9aa68c33d0e354b4e96987f4a99f22fc27954cd8812528aa65c42b29252326464851ca99318bca63c4db2971531636f84f2a987) (ReplayFast.packedGroup 6 0x57e43ea978a85130a2448947d5adea5e3cbc886eb212e1f54bca83b9251d1f56bc787d52f214a3ebc6841d2dfa078c5db5097af22100437596f5084a10e420297950406425c1d68bb70c3a4a3abcac1e316f55e4e49492b0af23078c5ab578f83c62f12bc6c1e317155e2eafc978a82f705ec03281ccaf17078c5e156bda5125af2aa6c2391dc947363c28c88a12f4734aa69096af134f5c106803f1c995e1e15990f0aef710b4bbd578587e20c92bc1c73928b2463abc0c3f70fb15cd61fe975a890312043ba97348ef31ab43bc577f8f521702babc64b2ead5df613083f910295c3e3959752ac7758ec6848c130dda3472b1dd70f0dd258eab87d70f18210f4620783d0aef75d241da8b7aaef3189c66e5777881e0fb2bbac1bb03b95dce3448710aee3008400d80f4aedf0e5c1b1576d8c4a181c27c85a4aed71e2468c57698e0e5ca43f3573faed25cfc63a576987560e6464d576786220e1a7d6c42b0cb61984399970282033eb48b781011dd95d9632d86610e655d8e0108013019d5d8601080ceaebf0e5c190575d996a5d6e18082b0aeb30e4c65e57578c9a1cf2baac739231d5916b2282e719c15d4e26d852f0a455cae0a3972aa8b3516462f97518e3e314aa2cc72128b15d3e01d80ceae9b1094ba5c40708750ac63d382b0ae930eac1d88b98ae8f1b7c3ab5745808a0332ba1c1470f120c92ba0c6a30cd10af63bf82bcae7f0e7c63456cf88525b3ab4bc4251f290c5e18b82848db30b1436c4f91ab3a05d4b4b8f90aca35944498573d861e0fb2b9dc299008a57ea191c25122790af6100832285730af41e982b8ae73528495e55218c3a051ca905737807a0562b9ac64b0f315cce47c8cd6ae634e4414b5471809a51c2b97c84510f20c82b96c67f0f315cae9768324a9fb1874a7e5729853a0a64b93c045045d5c96b6d8808ae47108c7ca572188324a5aa54ccdd19ae326c2e6949f0f4e52a2144c86105115c7e007815aae3b009400b80ccae3710343ca86270fd95c663d392d6a60b11ac0ab93048a1b189428686010b495c5e0208508ae2b5bfc01f8342ae275c4c2e985cd19e15c4e5de85c917495c46202938aae1f1bd4683570d890a1352b85c6830cfe0d22992c06926495c262ec85632e0f117c98257058d0a1c4ab81c1fd03f60b32b80d13f20ea0a0c79856ff86865b8410854258f9e50929dcc2c127715bf638f853b12455bee2b185d90c4a117c2ce4185830a05fc01556f9ade601cc16554a1925218bca5056298f9a58a2b7bc043008a0d22b7ac2eb05f23042b79c2d105961aaca10531f8c4a4c7ab78c00f01e91b6605486d8addf1e0440756ed8d7a1d5ab75c7750d9e1e5ab74c5630b4a16842ec888cadcf15a4303528f8a764a3a71cd6e11c720d0ab72c929295d5b8e3d3951eadc30d0c346834690df107c06d872b0c5e14bc26d886eac0f0c24b03563d868a1a24b1e56df880252ba137c26f07d95b7601e815aadb718a438287ec86b7107c433835aadb30624b5656cd883e5b32158c41b25122204158832cadaf019404953c5808e4f1294dc721083e4a6ca9556d38c2e5b4a0f9c4e703e55b5620f872105755b4e0a185cd0b0d5b463128504aa7354e414256cf83120782942c42525095b36a5f8c0aad97109496456c9849e43a2b4bd69707115b1e30185ff0b3d5af6a5f8d12ad2b18bc66b491f8be6235c2c048978f4e247c44b54cf8a8e0b9c20f8721299d4be640492f8aa0f5a5483f95071d5d5a56b5e824504a24182a5cc62f297154e6100969482f305e4a9c433187ce0cc414c56c587660edc5cc56c385ea0b7c61a56c188364a82b5fceb921e208dc84456a788160cacb5356bd9cee08e474756bb8cb2197c39956898816081cb4456b987460edc5c556b7803208a2b5ac25304ae08f487c51d38f4e474ab59cefd04963a32b58d25d2c560762b57c4931db15ab61848384ad57151c279435986b20afab54c2191d1d5a9e14683ecabe357c414b56a583ba01b40ef56a38076024ab3cc41f2cf15a86b4f8d2b04aa34d2b4fcd291b8e09646e8568f883e5a3ab4ec79706895a6e6e38daf048234a2157c351055d5a6601d8094ad2f1abc037822cad2b04fc1a156938d421eb2b48c5db039551663958d12855f106c1aa82af28b14c2e032930aad1b5a343fb56798e5618bcb3c92990fed5a3eb3c9299297d5a363958cd6ad1722141b2568980760a5ab43c425086d5a16034941aad0701a4a105681a2ea45c43a09172acff3ae4b0e90f08e0710ac95642098e060822b3cc72b2cf159f630c84eb0fb159ee0078228acf3036c15e5677830e076ab3ac3f70fad59ce3d38be485630ac43f8567182ee072ab37c709053510fe382843eacdb1c2414c54bf8c5e52fab35c1bd03b959a60ff9638accf13b48cb56658f9e099c1f6435b86b60ada245c1730915598e0328096acc305bca844361894246c215ac88110ce08641cd82b485630f541588360acbf0c2c956563f81e658fab2ec21921d5547e3c285cd2a3d583699a94872c190ad6a7a83d50569596e1039390acb3077c0519624acaf1e5c1a3565582ca0d92b29c7970691594605b960b9182582ab27c3b5073e2e2ab26c6252c31592e22f8508ac1b186437a960cac9356cc0ee56478da60a62b22c2e305f6317ab21c2190736437a072c3e707ba0392b20c3e707ba)) (q (ReplayFast.packedGroup 6 0xe246f2835730655d060fc86832e8161769fa838eb0071f3c3e6844b30050b2635587cf0a2a1cf41648d20b0b71d4c3a38dd4b0b31d4c69858579bfa1eec6fa58559c1a1ebc70757498f9a1f2c19d9748b0a7129c70a58518f9e0fac1f286a923120b2c39e584f9c0e126c70a584d9b0207446a9584b894e380aba0c7cf0f9a112cba058498f9e18142ff8dff1be2112c3bc58438f7a386ac17c68f0f9a1f2cc214deb8f961ebcc178deb0b265ebac23c71f18856016c028058b08b13b49a858438b261e5ac20ce01092a34fac1fc3df07ca1f2c21b8802ad271f34b49583db07a37d42528e128b2f165c3cb583d895212bc6f9583b9bfe1edc6ee5839b07212642528df0b073380c2498df2b06f38743db8de0b05360a46f158358932384ac19cdd11b760fac1f282cd1c5a0aac6e88de507be0f9421b842f183d60c631d93aeb05f1edc3da8de2b05b1a9c39e582b8f9e1f340fc84490d1e19a2339c6730aea139c22a4ded8f821ed46f658298f6e389aaedc4e70cea576c2ad581f8812607a792c27f1e492cbec148b450dea2cbac14c6ed0dd62cc2000c48f09ce19d423f800126a157a601e95e8b04f10940ee572786765c9aa17c067007a50bac12c23521e156f60328094914f13b401a95bd114d573676090c9833239aa852d0a521b615d48644ec5ab9a2ec2742d8251d0a3b1411a8e9cb04b6094126824120d56096849823721f5117698b845cb04701a4116571f80365c7ac10c0c9053559262129648b03f1ff43f452918c3e175c94856758c3a18d49798902a6a74d4cb3a581d880e50cac0dc2f10861606620487fb087d605e318951790120f429cec261273a54aa037c06f2b754c9ea8b84ad09424522115c22b0452192c993420f841a083c007864b28412b5e02e8ad6afdf0fd4bf75661829a5982a5fc41f297d52d630f94b4a9831854a604327883a0c9aaaac41d2aa9190e2478642b02b107460f57d3849608cc88b4e819d025f4ac08d81101a9604e76684a51ddd166e1a2859b06856046010815ab01f095412982471d055fbe1ff97eeb01b081c0274171829605c2c05ceab046e4392bf4c6812fd160262ca96d0b00f1a2c23b58058b260d1ac01c6b10cd158862809620b0030e0c2dc46dd84a208dc88b426d84da1b72a8bd14f092a456a14fc29f08e13a66a8b8eef047e3a62bffceaf1d4e124c75457fd881a1fb2bfdc6f51ec95fe61f083d906895fde09b815aafeb08cc1248e96afcb07e4bf2565b88160a64b2d829cafe7541c1998dd11a525a861228daead3f5a84b4f56f7adee4e42bf8c3e7061258cabf7c40317e55f8e74097e2a6ff173cbf745658aca4dfabf7c5d115855fb625691e2afd71c1cb8d56a1ad42094c12b8de4af67113c33186590f5a16e2b5ad6b52f655fa60238474afcf113c33186590f5a1702bf2c1fd05315f8e89d8ead049a41f2bf0c6890e315f7e02c850882e315a40b857dd85c62f2abedd56b283604babecc27f04fa3d92bebc12d08de41943458348a7f71a149fd8718aa2f08f412b911ca68f1a0423a4369883a545c1b4429f809a0a7a198c40b0661393672693470226047472557d5ac521e5abe9d07d21ce08dc75656b5ad6a5f4c11f82551d215f4eb5a8e9b04763b0a740d7d31d3208cc74057d3849208f483357d1a16a16e2be7c0c700554dfe185937eaf9b194c3308718af971a249ae4171861605c2adfc64b2b7d163e0aa81570125162e2c7858aaccf599c8d9477d80861df2be4d20b245a128477154b7881652dabe3c68708dd58863439620af8b0f841ec834aaf8700f41a5404f82a2013aa0bc1bf0372505aa1ec06b2879584601f966286670cccb0857c183d62c02bdfc1c906720732bdec1b303b95eee31881ed0fd6079c56057b98d161e5a14fc40b008e012c14f57b787ce0f741a557b58b6e0772bd9d7b321be43a412c8e8eaf675ecc75782431d495ece122824122795ab60bb85e10b7501b6036806f2d595ea657582d715b15e86bd497a0ac734b1cb1c83ecaf6301ac09457a1af422f241758ae8af530bd4bd457af8cae192c3cb569d83f207fc33286532d395eb679c828320f95b862e896e0af57173c2e38cc2a9eb106ca7a56e18b8e2e5ab2bd6e12cad5ea616e82e915a15e9e1cf8abeaf4b0fcc1fb8ae2af470e9458057a185be0b5456a579f85aa098415b579d84060bb47dd579b85c20bb45e755498e420ffcaa453b7a6b21a7c9db5799aa564b3caab54fd8f0e53f2bbdc3012ef95dae38d91cd23255d661019094ae931a343cc51cda39a5dac64751cd8f0e47323bdd759191d0df61be877a9c9f5d24bbd8c749c9b4d1c72781111d55042e085811302323932085cf4902163afabcbc1e914915e560f48a4cade30044b78579183720772189c2130036193c189578f807e024a7decfcb1fe208e47de570f83d231d279dcf2b1c96091479d477b82721dec18956458c5e036cb8747d583d21f543f596f50faa5912a4ac3fb29295d4e9da9752a92b185ca4a578b87b25662b0dc2190746586ca7a47d58faa5cd6204939e8fab1f54b9a9783885656643f557358faa4aacbc587d52c8b30d4b229782aa035cd4a8056bd88625af4449578d83d2338abc5c2fb2f055bd62159598a98f18bc38f94c6a55707a46705299a5564d5a3ead74d0fa94a3eb6094a70f8d425e94c82b88fab) (q (ReplayFast.packedGroup 6 0x14437e8a5d14da134c2748d4904aa352c287843d0b4a360c6ac857b1509014648785132bce5f6c3e787cb0d121c641388d8f0cb201442748d4904aa095c11f8d4b1a3e351c21e86af1ab21ebc6ad4051921e144caf397db0f9e1f2c344871904e2363c338847900ee339c2698d65007e4d4410992f700a1363e6a98dd1022a001a6b2c6892bce00dc01a8d4330ce352428782551a950146289869700ee0f943e588ad11a211fc2aa855100a203dc318978f25922012428d7db121e163c3b4464589d229b22c7c5130d2e01dc3e783eb0f9a0f940fc86831b1e19a49c48a6d09ce13a4b15873f1aca618c11682a305a211ec2738017042601dc3e687cb115a22bc97b88510e5a19142c78e37244a1e5c9f78d828b1f139c2748d550f962a5c03b90d90f0a360ca1a8a851a6e047c2c758639ba60fac1f28dbd059a0aac4f6562b8f9e1f2c388943995221d2c6e94d8f8d06144c3e787cb0d4a363c38891c31bbb0fac1f282cd1bb9470e273874319fd37766de8dd30e960aac62a4d8f8d4a1a0c03b87cf07d61f341f281f90e7e1b046ff84e709d235946de8dd3059a0aac61e4d65abce618a487d7db0f9e1f2c6ee8df70d06243c6fc87110eca3802487cddd1bee37cc3e7890f0e7e1d0c9c68dfa921f37cca1c8dfb0a2650e46fd86971aca37746fb86831be65f6c03b87cf0f9a07e46ff91c309d6243c6a688b320f611fc6d9805100ae0184352962b1a5a363c08f81752f1d50e66b286df1bba37dc34187cf07d61f341ef81f90d3e19a400b8211053a37746fb868303f21f343e7869f0cd2005c10982110b2236ccbed83eb1b9208f4696811f2cb5470e6ee8df70d065f6c03b87cf0f9a07e46ff8dc923861a4434f86a51bf636cc3689438a3871f3c3e687cb0cd24e2454b8a910dc638043b18dfb0d2e1cb415182ab2b7636ca6ffccff19ce29b436086689acb37746fb8df300ee359428a91c3115e37fc6e451c380ba11f26ffc7cf10a2470c6fd869f0e661d8c7004ddd9b92095412b823f1bba34b46d9806910e237fac36c09730d70714267586980ba145485e4dff9bfa37fac33c7cf0f9a1f2c0fc95e70d12354c33486c10e2161963e787cb30ca1c42c22c035308961963b28e1eb0c71d946ae58618d4216e26c1c4e709d2360caf38d42b0bf34dc12b8dd2a91b523448148ff91fe37daae0c7cd0d5e570247fd0d9113e4d3cc2f86af11fd617e3e687ad06ee23fe47f8dbab09f0f940ee46498d1a1922287c0490a1d61363d786491c49612e71987af1c8960f66bc92251bad5bbeb77889e8c931f343e592250c915b1e6e2823d1bb54db6395872119dd1926b63879680ef1234324936d025a01dcc1dd83b093612546f9583b9a62123c69640778c9212349b6812d00ee60d6697984b1be14db69b6848d07d60f7c1f297db28ae60ac352869f0d9a13f4a6b82cd2cb15f6e30285ff0a0e579c28244fd8c0a17fc27e94570a0d13f61f583df09f94db69b6864900ee613c69a55e183a236029b6c0770c92348a71cc7eb2f762b2c0f28b189a474db469884a11c051926324806500ce348a702c3e507d60b2c3018e391c0a374271cc7391c7236dc6af8dbf0a2a1d2c1568c549c731ce471c8d691ada1d2c155851318a938e639c86031bea38b4702c6a10b8137d615486030a3631543a595e11c29348e1f281e08c9300fc03b848d0132348c22486510cb2084c24683df07d237d4c1c864927c635f67038df7091e3852691c48d007e02641ef83e91a463814c2f94709a47123401f80971a46008404c807707be0fa40fc8df5107207146be95291c7208326bec03f091a026403b860507d6025c6918df5038a20e49f383e5015e03a46f597db306a35f42478db51bbe08ec6e54d7d9a9a07446be58359b9a378411d8db69a4700fc24683e90c0607e40158d231c0b123401f809700ee0fac1ef8df528ae04b4a6b86cd1c0a60d4701849d1c2960d625784971c0d381670298351c4137d66fa983b1c0a123c709583b894612447014df59be237cc24b8df49bd70fac1ef820d04261a2414e4d23a7ce20e409e4077891a01dc6f58d23287a00fc0358099309a60f40e285ad3075613624680771bd6348ca1e803f00d60264ba0844b0f9e18141ef85ff07d2180c0fc868f28e24d7cc01877902aa617c2d0843d237212bcc268db8b0bf4fb4324584d848608fc6e68dc7095e07146e7543d807e01ac04c943d2e8237dca2b868f28e24d7c0968155019261326f5c0772e8237ac6fb9853ae8207e4347980330a336ecc19c23d1ba137ae03b84b3096a60ccc1598510f6e1ebc6f597491c35614622581f90bfe1f3c302868f0ef23872c19cdf51bfa16b46ff4dfd8f6e1ebc6ee97491bf938fe71f87af1c7942ce36887410ded348e0fc80771a5a1a3c22585ff0f9e18143bc8d3d2e8234d4698848d00b212bc69986958b260d5e3d78d3a80ef0d5c03b84a50d29215e693823f1a511a560fc98031b9a08fc6db4649907207141a3407786ae12a4256848d0d1a1a24325867108820d34859805100ea01dc0358d231a4e34cc69b8d3b1a421a54c288d390da20acc11085ad1a7908860fa877106ba192442b822086af5d0424698531a6a01ac859974130a634d4246806b007e026422587cf0c0a1f341f285ff07d207e4c0187790cd238c43548e15094638849f381c51b22) (ReplayFast.packedGroup 6 0x38422587cf0f9a07e469a8d390d5219a43468d3b02d71ebc3dd8d3d0b5a34ca070c0e11a52000c0708d2d09ce34d43a1871d0dbe5f6c1f583e502d61da4626858f059a5a7c03888712e920d5c69e40e180061d0c38e86df2fb601dc01f86430cda191c3b486f709ce229c67584c30b1e2a140708d510d1a1eec6ac458f8e3a0fac1f282d105223134156858e8def1d0c38e83eb07ca1bdc54282d1052208fc6d946f78dbe0fac1ef829d1a9a13ac1408c048c8f01dc00197db0dee1a343a1871d0dbe17fc3018dc90ed2375c2738ceb0986191c6e746f7807e000c3a1871d0dbe5f6c1f281f9300608446e4876925c2139c626872b19fd038600081f901c200fc1088271089607e42ff87cf0c0a1de4336806b0006139c8598907262e3e3c9a08d5b006e1ed4c268d43098620e2321c0030e861b7c6fb84e71ba237dc38e97db00ee17fc301876919d6130c71086430d1a38bc323c59d0aea3412321c0772fb633ac38e83e503f2600cb008dbb25c20aac62644558d221a7c35086a51c16383c6da86d10ee207d440742c984ae5a820b5c2a305560a4469340fda75a10f4c2a40e19bfa6122001c0011c065d0470a80030002380cba08e1508961f3c30285ff03f21a343bc9749306d001e3e787cb2fc1000e70d87af0f7638742d68e12800300040018e15000e386c6e6825704aa08fc6988de11b6e4eb49b740079b9a095c12a8d31087a3782001c0012fb61a0cc3286830002243cbed80770f9e0fac3e683e50bfe180c0fc8e170006386400386690d4a36dc0708d4f1b9a0b34155823d047634c46f08cef087a00b46b48e1b1afe169428d95e481c319d4c228009a042227a003c0172606000470b80031c321b4434b890f0cea5f6c221807707d60f7c2ff87cb0c060a740038de1005a5c9c6bf85a51c3615ec86c8aa5128a5bba003cdcd003e0fac1f28253047634c46db8cef05a256ea001c00100061d8c70f40038f9e4e32000c90f2fb601dc3e787cd03f2001c00186830d3e19a400b930300121ccc00b83eb07be1cfc3b1829d01c2139c6ed80011ae61644b638a851a7d03863b18e3a80131f3c3e5875f0e21000e487800309ce13a40048e2b2bce354a004c007121e000c27384e901c20024af387611ab90026487800309ce374cc2f8255047e379c6de93ad087a00243d78e3681c35f6c4288e2b05920142001c007121e5f6c23c8077000621440708e2b00a2374406c85910ea236ec675823b099e134c6f28065038a5e3c08f88ff1aa50386bed800310a2001c23c807707d60f7c02882c901620a74070803f25ba0842070d85f09a61d3467540518f9e0fac1f287330e721aac1654003800e01dc39f80510006579c6a980fd05923502001c0510e7e001c487847900ee11547158dd11aa600046b585911b7608f411d8d351bca019408f978f30d65842000c67500ba145408485550c862344467800302d64bdc9a788310002038432382d50ded115600380510e7e243cbed80770f9619c41648d210a2a61a468088ad115e4bdc46995ed08aa155401b81090f0a60f2690c58f1ac2095c12a8d211ac64eb421e8d710f5e35ba164c4790b220b240228d5f1b5e095c12a8d271aae36c26afc04508f2091411f82431a52371c6abc065023e61b4bc742c99a9208fc6a340fd8a2a61a445788d3020e1552028c007121e014416480fc9a971aac39e40fd8e7e03f403b8dd31ac219d4c228591113e40846d742c980a2243c39f80fd0162001cbed8077022a1dbc47f82571f1e095411f88a311a615542ad8631275e352c2c886ab0592358cb41803f077237aa6a5c0b107d60f7c14e83e51b7a349c140803f1bd64b240f38b5091ff38ac6b58675308a164444f90211b75014600387612fb61a2400380511b8a23fc122983291ff37146ed823f1a6a01dc11f823b1bca10f42878e2f3096360447f8e3081fb017428a80fd2851163e6b58d61047e357a028c7cd0b22571453685151ae5001e48797db0f9e1f2c028858f0e7e352c71a95e70d121c646ab82711baa045400385151ada359469c8d831c5a095411f8de91b7e10f49d68e3e9b071d947204d6588f2180c12b8253047a38b46f48dbf08b258b42e04d4b80a2243c03b867509ce352c69c805700664d4444f88a9269e20ac6b28dd50236094c11e80831bd236fc01684591b0a063c6c94d659a7238b434995c69a97243c27386df0b1e0144bed87690e7e01dc3e783eb0f9a0f7c0fc868326ee37fc28a8d6d053a33be01f8a85823e4e422c7c05108f2243cbed80770f9e1f3430181f910a238d4273858f1c5a1a0c6ea875114f633ac33486a10d4a36fc11e95e31a71163e48780512fb6214471a84e708f201dc35a874d19fe33ac28a84d31ada00fc2c7864b042201941f583df07ca375414e8255023e37a4bc8978e8b1f1ad423c80772fb633ac26986031baa095411f8de91b7e49749d685c080a3243cbed85130b1e01448e188511c561d1c67f97db121e11e42c7851300a201dc8e188511c561d1c67784d3099e13a46aa8a850c960fac1f28dd31bba09540348de7045a07141688ce7823e5a8a542c90f09d25f6c4288d550bfe180c6e982551bce143cb9385a51b0638dc2bd8d0e90a31f3c3e5977280a35f6c48784790b1e144c03b87cf0f9a17fc3e5860303f21cfc42895e70d121c64138876d1b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x26c032806929ae0b2c02886cd1b7637447038d6b1bea38b2017c00108a212fca1e402d800200b4017805b30a60004c158e070d4a372c11e8db480b700bc016805b01f903861ba956a80b70004a38802f03f21a3cc0186b500b500be0009471005e0cec0168d2f1a765d040b58d34805f00b4000868f03f200bc6979741059100be0168001005e614c6e582531bbd00be35a969e805b0004c15802d0d4a5a7c000868f0a1e51c419d80e10f9e11243e6802d270260ac35786a5005e069c9ba402f800e38ac7168d812bce06840178d52834f095c070c4790f9e000422487cd0d1e00b49c0982b0d5e1a9400394571a6e34a469a8d391a7a579cc2d85131a3e04540708709025a44b434a84d481c304ac59b402d800260ac01680e11a5261643a58d350d3e34e2070c02d034e1d4c3a5864900020384c1541a786ae00b439f8007000260aca3880771ba6214427281a700b637420d3cdaf0e7e1f2c34f8dd50a26376c9ef8631100100b60038001305601dc22a864306ae20c46e98dd11b5e579c34f8d491baa00bc289969b20f600b44578d7911a6069c2aa8dcf09ca19b2418c077000260ac22a86431062038634f80e090630d5c02b8007000260ac3488077047a36ec6de8dbf2bce144c1298d4708fe36c401788af005a234c6bb95d1034e13946dc866d898e04b2321c3eb07ca34a46938d350d3e0b3469c8513055630f43608c5488ab215c35a800100b651c21abc0070236043c6e995e71a910b266948d353006190a003c0070592115469a8d290c860b2400384551a6a0004a2b86df07d60f7c14e982b0d5e34f4b4f972706ad115600094570dbe0fac1ef829d0cda0004a38804d08920fa430181f908a91de62bc8d0e88ab019408f80a301264c84245877d02790b2600094570dbe0fac1ef829d000e60ac348807707ca1ad4ba0869f0d4a1154166877905924cf2407c5150a2635b23bccd2f1a5234e469386d10a260aaca23907a8d6717fcc1846499baa08f46df42c9819209160619624800f001c03c86df000260ac12298530c92135416446498c06618222ac7510e86374434f8dd4848b001c03c86df0d6a0914164c0010d1e18142ff8603025a0164285969f2e4e143c42942458d6a001c03c800128e21a3c0fc84d53006016a0c1c50f0b41016e03c83eb07ca5a7c12b97f2800f1b7c000982b28ae013422486050bfe180c0fc80030a16030c003805905920914000800328ae18142ff86df0a16030c00380590b26602494885db01920f9402d85b103b9016e000982b07d60f9402d82cd0306077a164c001305651c424485af0aca4c820c1c183091203d20c1d6232b5d016e000982b009a11240fc86b12b6656ba003c00128ae000c30285ff0dbe142c06180c930560134224860303f212ec003824500b61abc0c1405b87d60f9416696a501e9001e00080030976131ca2b86050bfe1b7c28580c330560134224860303f2001c02d82458d4e060ead985c080b70f9435985b103c1001e000982b0d1e11243e783eb0f9a0f9430193810d5e0b442e080732642060c1144003825a1764896400183f2000412298030cd6001cba0805b00f2000c03b82c91bee374401984e726a2046c454882b27ea135c2d78d9100a650fa164c1f900020914c01868d28a25d0402d807904ae375cb4f837726e5091602d80012e820b24c2840e1847a36ea003c00700025d0402d81f91ba2374c1228689300636ba003c0012e82112c02d97db0f9a07e412b823d1c5636ec42880070d621bf2000c00101c2381c02d80fd84ae372a070c05b000237c401980032fb601dc0fc868301fa382433a84e726a2228c48280e104e2115470586490e7e4d6222ac74328b903860008df1000603f470484e700b600cc03b867526a2227c34184410f9e1f340fc937d2606005c33486a508aa36d470682410676377a02dc0032fb6000403b87cf07d61f341ef81f900b61a0cba08df11a5e4ddc07080fd1c120a7427386491c1637fc677858e8c931f3c3e6869f0cd229ec3b18e1081fb0004ba097db10a21d9470840e18002016cba08dcb00065f6c39f875110a2382202dc00100b634bc0008e071b9603f4070458f8a32359a07ec0011c0e372c07e82551bbd03f600080fc81c308fc6da405b83f2016c070858f1a6e1a24c0188568c8708fc693458f8b1e112cbed87cd03f2192432187bb0f6a38dc7218851000e1ab437e464388961f3c30285ff03f2388c71286890f5e1de4713458f807e0f9426193e703b9038602d844b00065f6c03b87cf07d61f341f281f91c5637dcaf386891aa6600c3348dd109d236ec3548e2d059a0aac2428c3a80b7112c00197db0f9e1f342ff860303f203842c7805b1bee38b427386a90cd21a3471786431c4216742ba8e210bfe18ec3198d028c870f94407405b87ca016c6fd8643101f130c37bd18903bd190e0fc87cd0f9e112c35486690d1a615a02dc03f07ca0fa402d94510c8601ac26185ad01324f9c0e283888c8707e402d98030d1a190c71e85910cdb0f940ef464380b601ac32187bb1b9e09546f146438c0622acae1405b8006139c01f844b2fb601dc3e787cd03f2190c35486690d1a016c6e0866d0f7636e2336cdc100d617fc30184c3107235dc2d292b880b701ac11f82431bae371c3dd805b1b9d191e0e280988c8736fc11f8dd48b1f) (ReplayFast.packedGroup 6 0x196400f866314561eb4a1087a7074635ac87e955b043227d26b7cab10cb2194400f80170cc607141df83bd14221e64515942104261e1c6b687ad0f4e46441248f029adb4214837823d1d1135ae55886510cc628443cc878707324742552ca0d0bb62a740a396cb142129c622684490e1e03249784a4787ee54921fec3fd2576534a506cbfd14c2291c4188977027e194433184492f2a0efc5068a10948f04fcafc8a46941b051c54e85a3141a1e62523cbfd14c25e540e7809112ed2836224844f0c4e167a2c6c15f0b1a273a4a2c30907720d1a2c6c61f0c4e18942ff844d0b1a197c3288017004a28344a281d1148e035438c8f7f14e2079c4c286f5137529c655886f513a925165068017004a291c55280d503ce251478a4a0d94ea079c4ce49cf82be00a400b815b139e28345238621201e29c422590070cbe1964ba694cb1482144c39e902694e311247ff8017004a033c78a84e90226259a523ca47135e0794ba68a4c948f07b40f3974d132928364e78029002e056c0128a0d148e35ac4c28785137618a4538899c9ad7079c55286290f0a2ac2552c9d5002e009453a8a7181aa02ec78a4a4788923ffc32f86510c46188480787192046139c3c28a80941b11247ff865f0ca2269c0f38a9d0c461884807871914e2139c81149cf8cbe194400b8025141a0744523857b134e273c0f38a9d0c46188438c8aa514e203549f04a4783a2005c22480251eb203543108629036e079c52389a6941b28340a1974d132a07b44d78623148f1e144dd4a0d934e0794ba68a46928b02ec4c241b7953a050c4d7415fa56a0fa41ef80011ab6057c50681b7000236b42248e01089e36242d28944836f0f940db81dc941b0d2c0e1834482bf057c2b58029002e1124700857b02b636220afcd5b00020f7c1f48029002e35ac0af8a0d02b60d2a6b5c5d91acf359c2eb8d649acf112c7088449003e005c04c98409acb26640f38a6082bf00046d68029002e0c5418f815f1b11358e226844f1c8a181a6b0c1eb1295357e99586349063112c22488309abb1134224957e9ab7112cad197b29ab3188c3e592b49aaf355c28d85131f25355e88d85151f2d290652081e51341354632886590d8d35360008da51c56092c6e94d43abfa4f226a0cd4114f61bd44ec4d418dd21bac4e44d3d849608cc88e4d3b8f96200a697d15d20f20a0c79a4d2188464daa5fecd2f091a2ff45428d209a5f2ff425184a90922123432c865108961b2c9064d218896112469091d9095e4752690c49d092e479262ac28318a9347e28d8a9099df08ec88a4bfd891a1964328844b17fa33bc365921699df112c5fe844923ae12949054bfd891a196432886cb08922ff2675c27d1edd315627689c897fb2ff48f1849324592ff624c848f23dd2a1632c86510d9525162bd831f1419243e05b89c8920f10ac0ef49058c4256a247fc6590ca21b12454c4ad2d5d228e94494be90e31874a8c94e890af10ac0ee4851a97e2a2a418c09109a1203617092be8f871e14b3a47798c6e4ad2353c40508751a562258449089e168c3bf87c30f4216e2342c78514e119b629c852b12ce1744048899c8c93267429589a08c87190c53685431521190e295853714f51656224844b09a2007c00b809280ef144c03b4555a71203d227ec03b2c610dbe1b7940088ab192c32a871486af01a441a4355a64e5ffa164c6850fba4f0a12ac76905362ff2122c11f037201a498e42438b3e543c2d0416b849605aa0d3c12d0192515a0c1c09d086e1024400416b81fa093c89c40fda362091c8b34077891e20340f9405b8da64e5c38840518d761afc67b402d80724bd2003c623303d000601680071c260004c15947100b6378419d8e1b0f761ec4028405b8f721f04028ce1d0d423852016c02d000e014470a402d805a0004a3883df07d2131c0b4980480a300b40038de1308660bc000402d800e0004c159471067600b43579371000260ac01686a5000e3852016c007000260aca2b83eb07be0f940168e150d3e131c166812d0d9a13f4a6b8244805b00b400380011c3a51c419d87af1c3500b6000982b0d42001c6e68db7047e3852003c00128e2515c02683df07d200b4028800709924fb42ca812d068e071404c809b00ca03240934007800e0004c15805b00ee1abc017c02f1b5e090c6e34077800e016c6f680073052016e028802d00021a3c2ff8603087a060a028c02d000260ac347860326be4d8402886af0b710146000912d0d1e00b49b0935f000e1ad4a2b805130b650dc02d8dcb1b5e37546e782430a26371c687843d0a1e375c2bc8d7880b70004a2b80070d6a44b4028943730b61a3c016935f26c208fc0178db51b7236fc21e850f0a2637043bc8d7680a30004347802d26c24d7cc1586030d4e16e2017c23f04aa36c2003c02d000e0004347802f099638acaf38d5300a2143caf04051805a000401784cb1ba21324710982b00b63792017c02d005e001c000982b28e21a3ca2b804d00ee0f941f4812d00b2014407e8e091c0e372c6ef87090d3e1a843528e0b1c1e0e1c6da874b06aa32a207ec3eb07be03f40aa942f0132026c032806929ae381207ec3df07d2180c1a393ed30c237946e88e2100b708ec6dd86af0f7238c2028c00100b204b4016802f0d1e515c02683eb07be0f94301843d0a1e214c9fb81c50132)) (q (ReplayFast.packedGroup 6 0x4cd20afc15f1ac502f65588029017a5aec48287611a83188431f40bd9a8235e4b5d8ab100521ffc32f8659002e00946f480bd1b72035205ed6bb156200a43ff865f0ca202f4ba687189bd335046f48967004a005c06796bb156200a43ff8d5b013a39340e281e3133937a6b5d8ab1005235043ff865f0cb236e46f44deb849208cc1258e9a9bd32ac40148de90c3e35e46a0865f0ca2005c01280d50e3202f4b5d8ab100521ffc6ad86510cc602743b7909b0f2e39344c0894f12e202ec37a87851ef502f6b5d8ab100521ffc6ad86590ca204ac05e876e9bd35aec55880292aa635026dcd4f90e7935e6b5d8ab1005235043ff865f0cb210246bc4d41956200a46dc8d411aba177c6ad4db99a8236e26f3d2b507be0fac6f1c001052d37868319075047a39e26efd0df047244f26eec4e91ee936e6558802903d2356c0f285df129536c60128017019e26044b3865f0ca2253c38c8d9381765fea161c407058536460e280fc9b1f005c01280d49b0b3614536853d14b93616295853114b119b622584490b861344418866d0ba226822cbc5970685360e8f69215092a3bb26bfc405273d26560f381ed132935e6a51873c9aef4224869823f20e535c617582031e3935ae1088004956335040f581e7156257e44a54d418cbe1964a65873c956f0f741ba82ca9503197c32887130c42491c4eecd41156e27743768a809abb25840f18994956307ac0f689609557000414c4aa5889611248f6921509264902161cd21058640b254ec00107d60f7c14c4a8b8cbe194422684492e3a141c28486290e2529d61fb955694c3113422485050c8528ae22584491456562c2498a4d89423b2a515c44b08924754454920c82d7024409440fd82d603f2508c635297623ca4d7c6250b4910e61dc8438805326bc0148a4c93eb14b426d947a93ab0004a3b49af954a214622581772b465f9a3f3c1590b491a5620787070fcd0a363148d5c842b583ca3441b78a5a54fa014c21510a21a544fa828d0052198c32886590cbe2aac0db86c705c21aec7ef40298cc6194432c865f155627d4014801f002e05640df8213045a1b1c1709506842b2144146844b0052005c224821502b206fc0e18d7e842b085434a828d142206dc32c8651003e005c109822d135e27547f28fd304663f1a4eac6510cc61e643ce86270ff61c1cab8421590a21a541468214935f1124227877f0f0e1e245588d83153908563288017042a27544fa8a11036e1964014801f045a080c16a90611f7608640ac83bd145521464288ab12a8e198c32886590cbe2aac4d7869513ea0a3439a82e10e4228440db8029002e3f8c8a081590732607451549af90a22ac43e5869513ea0a340db865f0cb219440148017089a198c22789d5135e2aac16d87350e423f8c6c78160935f2144aa38ab090a30a34508861d0d2a27d497389292512214234ac695051a28440db89af15621e1c95e892f10f253e419489d4935f1a54a6649778e0e57fa34ac6950ca2005c146821314220fec0db8977156218743c392bd125e24cc43c881d065207544ea80b126cd25de50883af0ca2005c109865f0cb2198c3e584090ff62aac36386bb12ee40b4848820313a925de35d8a11036e00a400b83bd25ca05644ea8fc31fbe098c119836f1f9d1a563288017051a084c50881b70cbe196400f86631456508418083950f5a1e9ca7e8ab10ff62aac36386bb225243441199180851b1a5454e81b70cb200a400f801712ee29844d7815b0b9a0a341dc8a2b284225144fa82191f9a196400f9421036e10940ee85b11aee3f524a2c0ef28110a3653089af076e10140db8659003e0a3451594211f9608649c589f4851b06dc2248fe91af6101432880170cc60c242108945216e595c1a196ff05160a345388f111fe613b453a4a61880a50cc00f86592ab608b44fa83bf0cc628ac10c87ad07461e9c87e4977880a25dc0f189af077e5a1a34ac69512ee078cafc89ae8d2b1a54226844f14c236445584a61880a109421b83b914562a2c201861d036e527c49d884328612836400843a8d2b007c00b869514c202645fe81551b0a35aa34ac5d9288a112cbd941b79ae228340db86950d6a112c00f8017089202642ec84ce9ae31a546d886bf14c11a5609f8449141a06dc6b885a30efe26bc1db814114223614558948d0d2935c65068017003e35c46bc80989ae3112c2248d711aff2ff42688a609ae328344d781a11afe28344d783b71d86364c5308d350cb21944225801f002e11240a08a111ae229341dc8a2b28423a6c10c89f508460d541198e8306564ab41084d93889611242694d7f8ca219643658a0d1af317640db4d71941a2a960f289ae941b28346bf8a11154a07141dd8d791ae2364c2f08a609b63112c22486b509a5364e32c86510896112424686bf0d963bec8ff8495244135c632c86630f592a965528a4d076604fc6b886590ca2112c2248177038e024453086cb0d7e469c8cd848f236135fe552813f141a29342e18147153a0eac226844f1afe36463e58d8f8c4e181a6c2c449089e1e546c1c6270b4935fe55883150ca2198c224844f0f321e1c6bc93530c1218542d28a9c9af34a946bbc7a7145535ce3c28a469ae325dc55297949adf20243ea4d6b9ade2ac432880170cc635aca19905b080e28443cc821313aa1e1c1d797589ad7) (q (ReplayFast.packedGroup 6 0xa22a5c5030a961a1401481e7017a26d44d089ed0a6e0bb48b5454b889e1a14014844d0892606407e84010a060844944892929d21b7cb6894af03ce269a281c425017a196407782d126320b3c1ee8aaa8423079c4d094bf131103f60f389ba81a3165406880fd11fe140c51540fd81a2007c5fe86590ca2005c10886c90132140c0e280fd0009140e34280290a62152454840d1817a0344542876881a3152c2ca8bfd0d0a00a4321853101a21a1401481e7025626840dd982681a3113c06885028c871b7c22780d10c86140e28192b48c87152c2ca8bfd0b861a14014844f3032113422485070c1218b431a88f111e64a2494594e9152e52fc4a289fc8a9716543428029089e606400b844d0892009406685070a12189436f854b130225b44b8862d29d214c497993328a972ff43428029003e005c012854b0c86025478480f508465dd2321c44b089228ac3b28d828b2b1a14afc8d64889f1a14014844f1b0a113c32c86510d96197c32886430b2a1c52321c643089e02f42258449241e490c8f3923909261654aec91688cdb1d3c9d546438cda113c05e86df0cea19dc3218a2b17fa194400f8017042200146c880988cef1fec3b346758cda16544ee466d889e2a12321c9c714b21bb4532444f8ca2005c2278d6b0cda190c22780bd0cea19dc91d874113b21c7c4e5474184fe459a33bc6750c86113c05e867722d609fc3a789d88cef19d422584490cda134c321844f0e822764141827f1e6e455c9d88d1f1f3519d6336865f0ca2190c38a844f2472092c8b4466d8c863542333c28304fa45a2322c6ed29c9190e22786850052005c01280d50cce165433687fb0eca190c00b802501aa123441886450ba226744c28d931375191605e844923c648bc8b292310c8a3d82336c6670b2a113c00b86850052009406a86431062005c3288211000a009406a8f6b22de48dc13e85d11309199e33387fb002e113c3288211000a005c01280d51ed645bc13e890f129d199e00b802501aa113c24686670b2a13349bb80050cee197c32887190cda19d233bc01f002e024c32c844b0cc651541de87ad0b7d19d605e844923663d2489c91b5232e19dc453466d8cbe194438c84490cda091c79b8c55229519b612391688ccf113c6d88017004a035472646458cea229a160c2c106dd190e266812a889f1a14014844f12ce25b42a28a6c889f1a140148643089e16542668d8f0255165605e865f0ca21db43b487fb0e31113e3428029089e102432187fb273d113e32f86510e32112422584d1099e4ddc2468685005202f4227866d0b2a37a429589c90c8a144c8ac827f215119168ba827f2189165605e86590896007c92d91732432430c28989cb040608cc50495d7223d113e321873f0cce197c328866312ce37fc2a2896c81a31a14014865f0ca21f2c0688bfd0c8a1c644078963089e388c33695f90b29113e34280290c8a03445fe880f12c61f2c6a78de91bda19b422789c904fe373a4b1c65f0f96194438c8e171a9e37a46f88ded1391203e32f87cb0ca21c646c289c714d2296437a8e168c8b1a14014880f01a22ff41ef83e50bfe1f2c22684490a0a1b7c53089c714d22974200860f0fb224a494494bf13d2524c05e86850052203c0688bfd07ca0f7c2ff8449089a141453087cb14ba29a430786df138e10043ec8929251252fc4f483eb05a2191429c896294c3589c3b2843a901f17fc3e5865f0ca21c4cad48a6081b7107c39580db2971163e0008da11b3615d46d440d18b8617fc3e58685005202f4225844d0892034428286df0b1e3864701880f1ad2146c54b89cb0c5a183c20095eb0c69203e225858f1c061f2c32f86510bfe112422680d10a0a1c4c2838645023e60ec40746458892000400287cb0cbe19442ff844d0a0a1c4c1ef86590cc600942aa94a30eca37341258e148b1f1f2c32f86510bfe112422680d10a0a1c4c05e83eb07be0f9434280290cb2198c01286450a62163c407855503ba0b34555d25d086d203e224844d0bfe141c55585048b1f02f4407858e95570f7c1f28685086e10ec3b283e5089611240ef966b023e134c6b2464587be0f943428029086e079cb3589a081a302f422587cb0d0a00a432f8651002e11240128719155603446a78e091c6a37e470b8d550a2619126a7c017004a034400087cb089237a44b380051be631546a749678a5614e44b34aab8d0a00a4530865f0f96194438c80bd08962aac6f48ded139237c4227827f1b96144c6ea444f800217fc05e844b089a113c6d3851324c137c6000800504fe37326f6c001017a112c224852b000a38646f98e031b9a146c2768d691a9e047c1248d309bd32a5c53686f513952aae05e87690002369470b8dd31b0a13341248d3694c3197c3e586510e3217fc53089dd1c2d1a1605e865f0ca2112c6ad86850ffe1ff431b8aab0e2624144ee92b51c1238d470b851328712aae55580bd1ab61a1431b87ff0cb2009495a83e5307e609cb12925d25c12aae2038d5b0d0a18dc3fe87ff0cbe19446f380c90e221de4540c3eb15551a16ba6863f0c46187c32886630f2e02f422586210cbe005c22480250e3203543b589dd1502489c7bf9271240a49d428984e90d0a2a5a6dcc49909663b222c7c0bd0896382c2c78e029af360ecc1a49ed8e421c7c4f64d63800a5fd4c054ab1a59e) (ReplayFast.packedGroup 6 0x8846d2435784fe09f46aa40e1807200042c78da301c20d5c2a4c2491a690d5e1f583df00020a5c6d18549048b08cc6dd40e18072163c6fb8e1507ca038424784a31c0e38842d781dc81c300e4000858f1b46091428183e5046609246dd8d3506ae071404d81df03ba532c07043578002368c1248d35046636ec1ab8d8100d207ec6fb83eb07ca17fc3018e210b3e15dc5fc82ed04fa0b543288d53187e1d8432c82d08ca338843e785ff0f96180c38997052b6a38bc2ba8cf28b1f0914328858e8cb3005c01d83e90c06047c05194170129194600083eb0c0a0f7c1f285ff0f96092c11f8d95275a36ac3da8da10ca2141c14b81dd2b7e0dd4b58465180760f940ef927303b9163e12b8001049634922c6c001047e092c6ca4549802e00ec1f4860303f60d5c03492c127fa04f4a944245807200041228d9b049637da122c0390a9217fc3028505048a00041f583df053200e41f28da31c2a09fc273875117ea301424787690dee381a122c5ff0c0a141400083eb07be0a6412284a52ba90916000824b000a139c5fa82811a8a095c175823f1a4a2c7c6ca80690076091404c4549800236941258e2a84430a046a2403980724fd432840398a061f3c1f583e50a9200e435191890ec64d0a01cc6a30c0a17fc3018039289e20bc9f1859d0a0a08846e78dcd1ba637246eb84e7094615d46744221a89e20f41f583e5059a1964110858d0b1e384c2538d328b1f12ac2518d308b1b19d430185ff0b3a00046ca858f055630fa110c0010b1a369a01cc5ad0b5e1a8c00083eb07be513c41793e30d960a64335803908ba369c6ca8da51b56362c6cd8da905561a64368805f0882088222ec5ff0c0a14141f483e5071e08cc6db8dc31b7a36cc13f84e70f4e2f8201cc5ff0c0a14141f483e5071e00043e58daf1b9a374c6cb8dd51bb237246c68dd703ea1a6436884e7007211041ae8771196623a43c2845c8cb336cc11e8d2c8a93140c00083eb07be15242bc86590d9a1cfc3b1876505321a1436487790e8201de6d78dcd1ba6375403b8dc88ef3071400083df07ca0fa40b493ed27ee0d2c1c783c48e830f941f482331b6e370c6df8dbd0a2609fc5fb848f0f4e36cc5f193f7071d1b2600083eb07be0a641f282cd08861f2c6cb8da7000a36546d28dab0d2e144c0fa82ab0da22f3462b872d0f461bc442a46858002198c33a8d95047a349233ac2330492349a331c0011b5e365c11b8d288cb3152432c465fa6da611c61e45799b6a00046ce82331b951526b498379309d140e2bc8e330a92140c0008dad1bb608cc3288dc48cb3180c2dc46518c061164ae085c08af300046d6824b1bb5140e0008dad0a0638cc11c86508a07140c6c486591c8e00046d683df07ca17fc1f486030d464f8c722834b063e15e470085a50af61ec471485af0f4e61746334579802e36240008dad1c8a0c7c1f483df06961f3c3e685ff0c061a0408686691c5216842bc8a0a8cb30f94bda4651a7ea37122a4cdef000215246d6438787ca0fa41c385b10709165e00087cd07be1f2c1f4867f0b2e5cb2324d3f50f9a180c47b85b88a0700046d685031bde15261238dda8a07376c0008dad049208cc69f83571b89113620180bb0fb5112e1f383dd0685112649c8004851b005c06097ce84234d14731818d1cd5057e75e8ec309323afa07ec0170d125712068c7752ecd02f605e80d11ec2139c7aa40d189d613b48f140bda45e3dbc27491f0802f214400b402981de567200bc029002e03440f48d5c8053005c068896103ca252a012c42b291d007e2a48d5f2a55005e068844d017a03f40148d59002e196422686510d8a03f4014815f0cc6007c3cb802482bf0344401402582be188455280250a66084200fc0fd0052113400b80d11006007a108c52914f5007e6ad861f1ace4ad200bc211089a356c00b828d0a06007c3bc428d81a202f651b81e5133100960688a40803f112c2248d78802f192439f8017004a197c00f828d29c2035200fc0bd0c6203dc32c86510896007c33194cb0c7e187c3cb95a3139e4c249268f0524f248ac898849b217d197e0958649889a140e00f80170131113628186490422356c26680bd0eda356c3bc83e503be1fe46ad8637099a02f432f8651089a112408f87691bce21fc38c45038422140c0688d59100519261088d590896112426986490a07140c6ad46499ab6034400b80250ef20f7c401876502562a0448280d48b1b37541248d388a0702f406886510896198c2f18d590f2e29042c692792456144c9264211805203f64ca80d181fa1a14014862d01a103f6281867481a357e43a0867501a21a140148449042224ec4a0928b11961b2431a864914e20d3ca7d80fc8d93568c36448318806075233ac685005257e433a46438842190a407c62d2a551f4e7cf9787231d1d9e21192e08e831a1430880288e2b357ca9746c98896170cbd946498052079c3244677886e568c1e2467583ce3582321c3b9025d165648b8595048e092c11990f88b2b377c11a96c88a97107c9ce444f85da541a068c44b089203442a5844f01221784268444f889e2a2c3428029017a1124227971d0a121b7c22680d10f22152cc0c8659002e009421292a52c4a07742ca96331c9a0f74a2a84368b2b26044b887d312b1152e2a585951309152e2a58685005235842cac68503ce)))) (q (q (ReplayFast.packedGroup 6 0x7ec0fc8fbb1f7208fc7e14a7b840629c60fd81f91aed29b65078a0783ce262a501c405086a1c6404881c514061afc3208a0f0b9e496238cc405086a198432d86531316079c50794cb1a82281c4ef873d0e321cac938431b86362532534d0cf047e41ba18dc9530ca619940fc8799040627f486d43198632254c1d7831a8d8b424c89f827d1e9d0c6618c831b813a198432981fb03f2165432c909321f608cc89f431983f607e42ca809d0cc2196c32986650cb25cb4ae9865b0ca6005401381f902b20c6418d8a69131613340f386c51242283a18cc1f90346262c18c831d21ad29a60fc9013063606b44c54a659bc22976752823721bd0c6e7f9901f06363f12520ce5f046639822aac015004603dc0668a410aaa3cf408991688aab005401180f7019a1984329871314ba044c00a802301ee033478486610ca615543894a6194c243922aac6610cb6194c33280230aaa07ec87281f9000a07f4166875f14c308e48b34a5d81ee198432d865303f607f433280231e122974166855494bb1d847a24a41a58e10145208015004603dc06686610ca6044408e8a610e2629743af8f6303f608fc7964a5d823a07ec0888f2d03fa0b347b382ab03d627c2520c015004603dc0668a5d14822986088811d1ec9297633086530e265f3452cc6212aa5290632986650f32005401180f7019a3cf48c380b5130928de0fe81ff080e0fb2515ca130f0e2aca504ca0f0f0e2ab24fec97d0f0e254a4f6c70f081e5f924f4c42508124b1a4eec24904663a824ecc1471315275e0f381e5149106a60d481a5035606b473141a983523b040d18e64835306a40d08fee939f06a40ca903c9397101c00a81fd03f2008caf897e493930b5c4e3d4bf13774a049ab49b583ca294a4d8c1e512b9269e00e802303b6077421580f49343078c0f48990933b0bbc17d89d69333293c51e97650e3e14cc91d499586020e4ca90439d873a0e5c1c98990873b262c1ce8a00931328543758a12930b26fc3c389da9303262c3c389b692e326fc0a0898292db1d7c166496793621bac4db4963942a1e2455049618f0a282a4acc3012edd253e29694ec92971e9c5854945965e2b6457086e915c51f0e2e387c28a9f25142a78537158d25165668539177124e6318893924062ec249cc5370a862eaa48bc2d12e061aca487c019001e033a482c4252add20f600c800f107923fe27885f70afd23de048812a844f089c16748a7885603bc0ec40178856005a42ac2d726ad214605894c4907b122c07581da906f19fc97e47db8f1216023d1c569030216f2288c5110a2621cc49d87ee81fb098c07e478d84c64c1c07ec2cb258a03f414b45a18b4257242ce401783be005c0ee477d88b222ac267477986ea58723b8c4990aa24de485e47418146010c00b467b8f2a5ba4b8d402d8cf615dc01646d38da61aa418f472f808e588423b87018d161fb2053c6d5014e138a00bc01725251bf600b96488def005cb3446d1802e58e2364c0170ef9061600b81848917005c24546b3802e58fa072c01701c919b600b86fc8cd3005c3974649802e56ca0a9c01702a5165e00b878c8b1f005c3804579802e5692283c0172a51117600b938e863f005c334402b802e00aa12ad3130caa138a110c499217261a201cd2a91722078c588402f80720c7c01785970b1e15e418f845d07ca07743598220845b00ec939422180d208b49f393f700760fac1ef8001052e1ad430285ff0f96141cadf8d4d04420954c2d866c8b1f15e401c831f08ba192435a93f50b1e010403483e507d2026403481bb07111ace3e78d4a8c930c7c9fa8d228af315e42cbc31f0d6a00e4b4f457988ba0f94a6597750135152602084708713506c1c482288a07228c494445d8c9200e4017831e870f52242dd431f80720c7c1c380011b8e365c1268d28870f00041c38d2b048e34921c3c0010492094c6cc431f8a9200e4281800107be0f941f48437063e0d142cb86b2863f140c01c8549063e0f941ef843700020fac1c386d1037634ec3b2829927ce00ec1108bd103ca2d221c3c50300720f941ef84370d660f943e587cd0a065cb401c83df086e20141c3845d0d020104948847488bb140c1f2803907be10dc69d883d0af21a84352845c8af3140c01c831f07ca0f7c21b8d3b0eca17fc30285050ec620f41c387cb0f9a5cb430185a500020fac14c8c79100a0fa42bc8385071201a4add87a105a2177c9d8822116922f6c5eb8bd1076a547a2bcd6932d0611721c3c3e507be10dc69d81690cea0e1cb49883d08bb0fac3b1876500020f7c14c873f0af21b2422e8076863f1f343e583152e5a0c7c01e86d10382491441c831e8da30f941ef84370d650c7e000831f1b3236a418e8d74863f4da418d831f1af51a6633e8658844300041108d971a920a0c6e9407780ee372a33ac069107119663b287128a9300e40008da31bca091c6e840e18002365a01cc03901c2152432c4039807203846e84659800219466cb82391b5d15262a483e503be0f9441b837503b9152601c80e10a9200041f28dd11b9a365c6ea86511b96144c1288d29275a37640ee87a706ea328a328c3e5115607722c7d8391af915269fa8dd11b9a12646e5424584960912070c0e10a9201041f293fd03b9152601c858f0a92092c2c7c0011b46095c69243579be2385a110c00106ae) (q (ReplayFast.packedGroup 6 0x361c21492c692a726fc21689531306568c1ce498382da102c853969c92a7254c0b689bf1306261e3298015004e19943cc815925220c6c4ce4953937e10b44da89b682db0e444df842d0ca60054013866503ca07a4ad189b7131a251c30e84152996261c85383c302b61e5c4d1816d0f0a254c16b8a46937f177c32d8665254a05dc3d685bd135717ec31d492b84c21c8c49592b084431454110499d8c063fd20b6c1ff03f205b24c4c0b513892616bb282cc930718741fa81fd03fe07e4205834506861dfc09f87d712662074a59829692c307fc0fc89609303187c2f2863a92cf08cc125912692c30d0c0aa969c92a707944c148a383da283a3f3c1e912a91e464eb81ed13551c4e54388a313e11bae0fd81fd0856254a331c62d0fe91966130872106b5180e30189d91345180e0a1814114150ea61d4899d129a0bc44bc43a992ba293c17989c2873b0e744ff8a17075226322a5c1fb03f24224c1291468a031d7c84142a7a5120cb415387f4855b1c743e982ad05563e62163c2c7292d01de212807686af0c042a543198b1213fa03bc6530cca0c643e585ff07be181403b87990cb2198c21d802f0dd61c4c18d85010c06586453e83570a562a4a301c3190f960f7c21d86610d321942280c31900ee194c33287cb0f3219641ef843b0e261e1c18d802f0c0a17fc30181f90a021f9c4b08da48a035f3428087908fcf1e1c3e5831b005e18142ff87e712c31bd4b0c8a048fcf07ec6e9879b846636f2280d7cd0a0217642ce47138f9619840fc8da91bae09fc71b8699049638ba375c6530cca1f2c3cc81f9141e28241018da88cc70c641ef843b0cb201dc329866506321f2c3cc86050bfe19843ff802f0e261bac4ee8663156614141ab845f0ea20c6c6eb46eb8ca619943e587990bfe38dc3cd831a8cc7194c33287cb0f3207e43758a2b1b5209fc6eb465983f201dc329866506321f2c3cc89851b52375c0fd82331b8101de18c83df086e1f9c1dc83190cca196c3d686530d8e07ec0fc80770cb237141198dac8cb31f2c330865303f607f40fc87630cb20b343318da71b2a36ac15587a713c1198e0fd82331b8636f43d3827f138101de32d86530d961b1c3e5866103f607e46cb86631bb6519426287630cb201da3f3c3190ca307ec0fc86330ca23742319c1fb03f216341228da2863307f40ff831908120fb218cc6530cca0c6431987e712c24b1c202843513a21e644df865b0ca626044b386cb28ca13344fc864114da07e41018a7b1f8e431c99f90a292cf1b7c3b78967205205044c44981937e1b7c4c0831b13be1bac515876f13f3196c32986cb28ca13342d149dfa922277a4edc1eb0fa927463f397910c6525860fe81ff12c210141f649618fce07f40ff896107d926fe00a8027037e05624b0c4350ca607ec33281f90f3226148c991310466436a3f3c65b0ca610dc3f389d10d8e10144df89db12c227460fd81f90b2925860fd81fd03fe0274490876313a24af416689290c5a26f4944841f2a5e1fccabe89c08fcf18cc21b840507de0c640fd81fd0cca07e42ca809d2e5a284c4908763059a1f9c50a89f904060b541d790748fcf07e40fd85950cb6519432986cb0dbe005401186f50fce283c5028509019a024450347e783f207ec2ca865b0ca61b2c00a802312c2024406687870fcd284e0fc81fb0b2a27f632d86530d8d277e0f38aac93bb277455986ed14f9277637a86eb14ed258600a802702b2258450489ab076205047fa496183ce18b40fd81ff1302261c4818261083e24a4aaa9289131a55f43f947e78fce0a0c14090848fcf3ca413f8f408c670c6431989610fcd27160fd81f912c73cac72582371e39258620289c503f607e44c296bf04fe3a3411e90728fcf10ec319c31903fa07fc1f68015004618cc07b80cd1c9918ce21a84050dbe07ec33281f90b2a5cb40fc81fb0e32165432d8653002a008c36586c713fa24846b1812b141218cc06a85550fce0c6e18d89628fcf0054013862508be141430085e70fcd15560fd81f92fc50c6e3c3896086334b1c2aa8319063610d44b6c6610ca607ec0fc85950cb23a1218dc40503f607e404e831b077a28bc4df89dd2d7e07ec0fe823305da37ac12482d514263a744b689de93bb27fc32d81fb03fa19940fc89dd05da0b545098a8113bd28be04e83bd138a28bc4c24a91847e3a0a517c2030cb607ec0fe866503f21e1c51789dd05da0b5451589f915030b3454087ad0f4e3a2a540c1fb03f208f412b90690ebe41aa4eec1fb03f25afa4e2c6530cca1e640fd81f90e3335b44ee90ed046e3ad218dc31b0ca6027432d87190d9625c62ee86408e3307ec0fc87191bd6541a38cc4050ca619943cc8027002a05640fd81f9150235b44fe898102821c624a9c0ef05950c6e04e86650ca610143cc89c5080a25c418d871912a50c6e54881fb03f20c6a548c1e7130125c60fd81f9141e282418dc2031ad90c669638555080a196c3298015004e19940fc8319086a0c6c4b887990d96519426680910c82056438c89c50b4629ec4d58a090282080c7e34a7b83ce07e44d182032149280e0a0979c92e34b1c2028555063210d418d8a0314f625c24e2c9d103ce260a4b8c9db0ca607ec00a80270cca1e643c389c5012205644b88a8b9fa63f9411f901a938b271435f926a950b419c11f90c09503) (ReplayFast.packedGroup 6 0x19940fc87970e3226840f6802708221e1454c49a194a61e14521454b8a9628144f2435d83f607e44d3854b2a0e0d7404881bc86bb07e40fd89a70a96541c0dc81c50d7a0eec504835d20fa08e4873435d8d7a0eec0fc81fb134e152ca8381c5140e06e4504865b0cca0d743d689fe86bb196c33281f9047240ac1ae87ad134128260fd865b0cca43a48b89033140e0d74aa24a079436173c2e48a27214e28824d3c16d0d7a0eec4d34a0585aa033a4ffc1fb03f2541c87790e9038a1ed487349a7942e196c0fd86650f5a1e9c4d089a7230208e487749a7934207ec119824b225126860fd81f9210e434411f90708d7b1af40b6c0090cb601dc203816d001210cc4bc46ebac9a1804b8346bda54a0f022a5c2e9019d0e761248ea286e708f4746400980120e7403b43718476091c73a40098012033c17482eb05aa257437589e48013196c32981fb03fa07e4004854b13420f241e383351bb61af4b5f837328be1b2c26684c506e216fa4d0c00903f607e40df96be92e707ec0fc907921c608d489b402d83f643b411a914280133f9c0fd81f92d7e1af487890890cb6194c3659465091a1334262915522f2458c004802c929b183c2e7862b0a6228424a3c41f25391f9e3c38a0087535fe4bde8348837b07a4216865b0cca26844a68947075207b44b992a50ff2188c3f3863d134e0e7c3d681bd23a50bf60fe81f905fa01da49bc93713fe449411b8ef493ff094411c8e9c93f3294c37a8a3893ef0984b6a49f1938602ec51c49ed8c0a142a4f4c60f29be534a4f0c3b31ae5277e21589ba936f07ec0fc8de1136e29722d1d4570092168a4eed4513001276631487ec93af106494b82f7254527562ee863a8def081c37b49d180d200fc34689d4938b01149c849c18fba50b20f9c4e703e61d0c9f5450f8d1e143a4dfc1c5265926f619d822e936b0a6c4d8d4710a111e3621382630596088c3e5840f0f1a5cf4283478d881e1f2c2138263247e1e32333c6671e6d1cd620f8734856b106c15a49a183c626c233dc6270cf5113630d844c915312944544673894619ca408c0011021242e2eb890a8ceb133433a499d893261a24ccc67f278503961f180e4930b00049fc40a789f6029a4bec0011b4925460008da2855f0acc15747998836586a3c8c62f250d1cd616d9548856b0b7415a429faf8e0a7a328c3e12fe118ce00096a68667000419940e587d60392155c40f0e1e5352067c651019e05663cc82aa819f05643288791019e0f6420386332b321cd24a6c95d004e07b44b947358e6a2684375802712b9033ebf2870903fa07e414b80150046033c1ce86eb0c65228e3ff974c8f23056432887911332228c4a689f705f22542451cfad0c651e460fd81fd07b2101c4c2863393ca07b401389f082b3194431981590f220b84527479185ca1e44155802682b30b7432887990c66056439a8a532f165f9436f88a28f33103c3cc4969819259ba0acc65102b21904a7080270c66196c329863f0c3e1af43658a4314a6194c0fd866503f213343cb87850e310566319815910060aae0fe81ff055626ea0acc63312d2103c2058159100a009c5298a3d0a064af24b4c6332fca1e6436f8805004e294c451d4e912524a244ce4633880e5f94451974d0eca07ec0fe81ff03f218cc4da83ec9147101cbf286df114626644be94e912524a2416f94bf12d10ab61568fb3055244ba4bec9cb12fa0b9c55949bb8f965dda4a6c1fb0ece272cbb2465180ee270c32882dd129a1bac4de49998cc2194c0fe81f9052e57ccbf2498d8bd218ea3c8c1ed15511c4e2f486408d7b07ec53886bd21e208e48c146bd8466092c89542ab942627f4155879111460ea40fd81f92a0e02443898a4f14661af44cc4713838a0ea41c884130dd657f41fa81ed0e2610c23c8ca13114610a41e347358f22275c4c842ab9426228c1d4865b0ca6199436386eb08520aac3d683c71376196c0fd801d1bd602440dc81c5262616fa155c6610cb61cd40fc8233047e43344c682ab05ee27da4ddc6610cb61cd40fd81f920da41a44c6874905ba27da4dbc1fb03f2268e6f0823304923a42451c65b0ca607ec0fc88a30d8e268c4dac4330b29268e3e58979946e01da451c4090876228ca6684210cc2196c39a865303f619940fc87ad0d8e25e43d390dd226608e4936497993c22556390956491475334330865b0e6a10844fb8a2d043207ec897872b15190ea60f788a312ba0ea44bc89a308320fd40f7842b085225444aa839f13764a824d1c1ef114626c4acc8946933b52fc51e47138e26224a4a9c39306025e123ccc7072fc907be4a987992f2e03dc0f7958c92ef103c4bb498783f607e478e8f2b046a3cc2328c2f505d6270a1e1c33d07850ea600a8023130e19441d4498d949e1c844f249838bbe59c24a9c623279a254a3ccc7991305261e0fe81f913060ea42078296930707f40fc8409052e01da4a9c79901ee1f2c0fe81ff134e254c1f681d71e11254e07b802307b23eb4b1248a38f9627a23ccc0f7002a008c066865193da033a301c1bd078d10460138aac82b30564500439d8cb607f40ff8407084a5d341f6816dafca20bc32841599146009e4df816d02b2429c3298015004e19940fc815b2ca50c6e21496d882b3254c0b689bf085a194c00a80270cca1e640ac8411130e4a441ce831b0c06))) (q (ReplayFast.packedGroup 6 0x26ca375c04100d60252336c6b9096d19a61ad885e8ccf07a439f84e5085a199c0f2861b0cd2532c33684170ca61baa438c52d0a391baeabd899e8cd3186c27784190ca6296c3348a948ca7111c22286528cdb111c22289eb0832194e31786528cd31ba422084450a7e21c22fcc5dd13aa4ef4320458583ca26e2277c6690bf213bc22084470dd61e7c54a8a830c2a17bc72b87850b8617344978585133d19a637586688b0b236404885848cd317e4a6584ef0886111420c862f0cd227eca5f872b127a24fc4a188851036226c29380d903be076c214816514621e9c1cf836306ca0f3415484308cd318bc2fc94cb2b4618742a5893b297e527c4f1466792d618bc33345f98bba17e4334866c92cb119cad6466dabfa25fa2fcc5f90cd307a427745f98bf21e7c4b745f98c3a13bc22384451cae24a4445862f12d513be2fc890509de19a44bf879f12de23242e695f9129119a62fc879f0cda19a43178a830b9a57e44cf46698bf22414a0480d9299619b42e1929f0c821ffc4b284030cd1259622289648cdb17e4a65940901b2241422285dd12e24a7c3ff866d12cb27ec54a8a7f156a1cac4b0c41f12bb14b4a5c466d8f3e19b431788c9150519b620185f912e21ffc2ee929f120a19a63cf886f088e11144458669125219b2444d4bf0c5e2222437c61d0c2e2a8a2fcc5f90dd629522fcc4ef12be1e7c52286170882111c2fc89930bd202443c294ad125e23642c2c585027e1a660bb81c88bf31e7c52281430c2e110422385cd295a4d8c2bf45878c3a110422387850af913be3f386990b0e17e427787ff0c8217a4332c1e3137113be53f8ab50a8e13ba2fcc40310de2394320929f0ffe1994317895d0bf229aa4aec8c92bf217344d948e58b86232630e8441088e52b43c2936490df1e7c3f38a6f0bf22a7c3ff86410bd220f60f189a48fcf18844ea45878d32295451f862f0882111c222861d111622f42c38a3b0a5e1d022c3c61d0c4218ec3cf85c30b0e29122fcc441088a151c2fc478da95a291234cc9050d3228fa3a0c0b709e11a6648284470886111431793cf14a21c7c29d851d103624fc96688f90f42286447286170bba062434c44ef8882110c222874114aa28ec51f84ef14a11d062238443088a1bf43a08a7f14f218bc38f851d0c3a3bfa3a0c44108861114a0480d90c3602dc27888bd118a18bc28f44ef8c321ba438f862f09de4ed428e46fd8882111454a8a6b0bf22a3a375c62313a91b4e38f853b29711b2638f94b88ccf110c222896b12be25ec33386bdae421c7c46446b392361f1234cd3f1148919b63329557153d19a653784030cc9199e333866914f214ec4b246698a5e14b44bd466794d62a3c2a3896a8ccb111c222861511165b92330c0910391196e06c81288ca7222494b46498122048a2fcc6e910e117be22084470f0a18549b28e568b2f185c0a1857e8b0f110422384450f0a52942fc45838b0617bc2c3458f9a7a2a122bcc15303c1155613183db061e0a6496280450029152e222844710e5141e1cf83a507322dca245c6230fd91046bec866687bf010cbb0815a86bb05b40ee434587e6606a18fc60f297a54ba16cc26105b221ba17ec8a70cbd0a3607782ce83ff4a5c29d92d483fb07f40a08147174507f65ba814318f50026004878c83f700243a041f9801220f20f9c0090da5005e004801683df002414641bd80121bf20c2c0090d9105b6004818482b30024245415380121aca06ac0090cd9033e0048668819b002432440778012054a016c0090b2d00ae004858e804f00242bc40238012141a00ec009063d00560158009ab4600240b68023078d00260fd81f90b2a002432d86530d8e00543b1842b2e0500560fd81f90b2a002432d86530d8e1d9401181fd003a00541d983af076e262c0138990803b033c2a5827100ed00560118015003a26dc04980f703f607e42ca865b0ca61b2c26284cb091a002436387630eca41d489f9139228244d44b9851303e5009e94180768047008c1d9802d03f607e401385950cb6194cae989b6805b06f4011c1fb03f2009c2ca80090cc2194c01180cd005a01dc17e97e5019205643b28710805b00b4066802303f607e401385950012196c329866503fe0d0c1a281550f2e1b1c36587fb0ff202445218a490b8e17842aa40cd804607ec0fc80270b2a0024330865b0ca607f433283d907be25e4066840b081a270c34c86cb012226dc4b683a313f2285c20890b713421c62066c3d907be25e4016ca01004607ec0fc80270b2a196c32986cb01220ebc4db402383f607e401385950cb6194c011802d019a2572016c027004607ec0fc85950cb6194c01680cd93961b1a016c027004607bc016840b12c100b60f78a53004e008c13880cf03f607e42ca866514025cb43f383af005a4252011c015004601dc4e180cd12ba0bac05a8986804f002432d8653002a07f40fc802302da1af41ae882f0d964a0c01380cd01aa132c28486eb138625744f88a3905d63ccc79e84e71e6d1bae01381bc81ab1af40fc81fd0cb600241ae882f2506009c0b681bd002a008c06689c312ba0bac4c4402783f2196c32986bd06ba1b2c04881fd001220bc94189fd02da005401181290256035420880270f961034b6d92c7067a1bac0eb81c88dd70d7432d86530bc21b2a208c1550bce1baa013c65303f6) (q (ReplayFast.packedGroup 6 0xf1419992830dbe0a5c05880cb158a569ca9888bc92eb1e9c9cd952e92e71cac84b94be91fb07ac47e97bb03da566c06c95990826568c5808ae90f4e54bc1d18219127a24fc442886d29ea0f5415f872b16290e761ce907291fb568cafc842503ba059420381eb086e0e440f38abf15761e9ca97821911f90dbe1b788d5019e0b324b7c18f1fed04d601081351f6125b6067876a92bf3da47a9857b1e25255e2e487c98f121f2218bc86107e2105c13083172ef905162e6814492931c3437f801c8e2b18b438a4917883a4b4a47ed68b127923a62f4929e91cf0864b3c48e58806187437496512aad236e1cf8f9c91ab1f3491f407d80fa23a2464c07d2881231e03e88e6902701f440948bb81b242ea45cc6b90f8d222e37496aa91131c84374854705ce4cc43ac83cf07964a523f7c42b0e12102c131820911fa58a454e80cb019e597c48b47278e4e1fbc34d851c8bdf17bcb22486fa51653ea41ec5cd0f0a51fca5647db81b2059498c478d86123e423a0d56b045201cc98c45a38856241c0ee816f02a5165e05d90ca8b0f521cad3455581aa15522bfc72b0a5653222a5d4af259e54ba223c141065105160a287da888b0834a4185a288830364acd407d80fa1844223844503da07ac2a5895f2b62532c220893b13ce10a4a978889143d152e2128441ab3201f422384452b6224eca9781e72b46263a0e9c6c30edd01f603e81d3149611040f289ac888301f42c3807d03a6292c1fa841907661104449843103d20b74174897513e6274c221c42b114e03bc014826302e65bca220c07d03a6292c22384452512222ca9a86170f421e9c54d8a2903124fca0e9c57f00fa074c539861b0885074e03e8a890afe152c54d8441084a532c221940903ba5a944f9861d03a6039c0c080150e562abc0f7846b30321ce47ab457f80fa25d403e81e32bf226b22a5c07d2bf226b40a186170882111c2cb88d50b9a15fa221c07d08861114a0494cb01b22a244f9862f0e56152a2cbc07d088e11142cb430d8ace0c3237ec14107624aca2bec4250afa502235ec0cd03c119b613089468ccb12e40ed45ef903624fca5f45979116161e3178a888afb07ec0ee454b8a96231c2934521a66a0b5c94c44f18a6e18d2277d661097205640ec44b981d6039c00a44b781d6564a06dc21906c901f62778441088612e42eb80db0a42139403e98272b4612dc2d785b12e9a13c451189cd0f4e02ec8ef91cb1eb913c625c85210c36177c2e18441088e13c42be81430afe23542238445111618bc4648a948afb23244dc44f189e2188c31f45218a4201f625c85d700fa25bc2ef89490286036c2208443304e568c2d785b10302255c3d391df27064012290c4b90bbe175c2e18441088e111425b8d4114de266c30b81430afe23542908a6a896f12e42eb80db0ffe13c454f84ef14be170ca0494cb01b227bc541872b096d13c625c85d701b61ff443785c3088e1114464857d11aa222c3178a9480fb12e42ef85d70b86165c2f7866509e229bc4cd807d1172235c2c344f18cca17bc25c85df0bae170c33689a500fa22e445f8441088a02dc30d84f08cdb12e42e186130cda236c2c3c5870af919b62f78441088a23043a046658972177c27781e3132d17be27785970cca17bc52b46658b2e150429a8a6a8b2f12e42eb85970bbe20f22cbc4b90b8623242be84b90bbe199446d88bb01b612e42ef85c309de60640f184410886265c4d9854d0cd915f630b80db0972177c2e18441088e15fc2be81430efe001c4dc40db81b612e42eb8a450b2e239452a45978c4618fc2cb80db09de28d43fc8a510a6628fa2cbc0db147e036c25c85df1326175c52285c32b46286431780db0882111c22184450d7a077c06c851f118e235c2cb46bd88861114209842b13ce1e9c39594aa8bdf14bc52d45858ffe190225cd29f0b0a036c22384450bde12e451f8a510c5e540c4458a55214e24a43c644b98bde13bc32090a70ffa1ffc54f8ab5097223222f7d29f01b617bc51f873f253e13bc5358a5b0a7e1bf4329c6230ffa18f22f7c5ef0b0b18242c2863c8bdf1c7c3178443088a152c32988c70826149c06c81de8b0b036c2c287fd0c3628ea2c2c61d0c3629fa06dc0db0c4218ec35e85c30bbe16144bd45218c5e222a06dc6bd12e6036c53c85212a0629fc2f790a714dd1af635e896d0c460794a82899e8d7b1af44b9496d92e613bc4bc85ef12d925e639f842d100625cca4886bd150522de3c485828bdf17242f7452181b6177c4bc44b78886111429984b70a42231445b497b83ca429c4d2497389de036c52b929f0bbe25ca4bcc1e5133512de22084430d7214cc25b496d94ce2a5435ec5330c5e110c22286bc81b7429c06d496bab3605dc9f985630ccf16ec356834c81b725b433380db153e540c551861903d225bca6589ef1506222622384451111036e4b695fd12da18ec4b580db12da13bc2fd85ef114207a44bf496b81b625aa4b9c1e5132d036e06d866709de172453193cf14ce25cc9528e57143a24a4944949f14b5036e4b684ef14be036c4b7863b0bf6174c4d288a183f24f640bb88a10b75036e2778a5f088a150454180db13de174c2159599134925ce2e485cd132d12e62e48a6280fb1104221807d097125b62e185df0bae25ac0f289a492d7199c2c2c96b279e17bc2c2496b83ca) (ReplayFast.packedGroup 6 0x4cc45e81e7158a2d44acb8baa8c170b6c4a341338c5a119c4b784252d4a0774a04818101b212e40f3899708125a5c5d889390c22203c49f894110da232c4fb863516a2170cba680230c16173c5d68133173d265e4b7846703ce2eac5d994bf127a221449d95a3170a10940ee81652516109495e87a716ee101421b839101b51f0e10c979e8a8724a494494bf1755119e23387c312de265c2a195a3281203640f38b5f16ce1074a63499783ce2db2322c0811ced119e4b787c3150e079c316896f28120364306857f08ce22f4546864503d62b32233c62d12de502406c842503ba0604b52840909722ee449c880f127e250443688cb13ee18d45a985c32e9a008c4cb85cf174204ce2338132950f079ca0480d90c5a15fc5dc8bbb08065e62322c5430c89281e400974c8f8725bcb4b8a870f8625260f381eb15751f0e543896f03ce2dbc21281dd2b4650240c08b5f01b22d9c25c852b0c5a183438a87c32a5e170c4a48b69127e0234233881b140e13424f4c1eb157917162e289e8950f25bcb4b8a86951b07ac55c4a87950e25bc0f395a3281203642bf8a8c951f07ac5674587a66a1bd405d8586951b2d4c5dd8ab114792a1e4b7974d2b46079c45e896f080e1094b5281dd281210dc0c084b900460f144f5820705361d94095808d150e290a544c5cf0c69272e10c8f2a8a8b15144e54a878a7a14ac5d04a8584c25262541c3a101b522ce20f977a8c870624321407d916601f2540c0e7037929fe2e885c716a91b6e36d84e294fb1ba43768b5a929317442e78b628417008c4a4829d0536099c22e820b0039288e51185b894f71b043b646db8db60fb24b2c62712c926962e885cf0b8e2e8a29cc52d1349138629c84e08aff107c2bf4975883a25d2445c619111528563a88a148dfb0fec37e49f785b627da1aec42906b9266e207899a8dd712fc3754a7980ca339a51cd02d04c6108c2038a3892570b6c49545118c5e144253bca9d2c2529ce06c894694e3103c38387ec92df07b44b742d385a6332c2988cbe85a714f4169496f92de079c5c9852b172929be37497808ac315844394a6d84ca099c2714a6b85ae2d62533c261058d298e5b794eb16d9269639186ed1349298636f875494bf03340ee49c787ee271a42ac3f310a925be0f6896e8a430fdc2904a5da61e253a52dc02305390b1e1ff8301058d25bead1896e94af107c3958d5f0fe9269616d875892df079c31689a517262d845c08b950c1a1caca97871509b652e449f85c32dc2036440d85630a3a076c23c896f0b724b6406c8d57055245aa52ac2d91729294eb70863494a31c8466c4a4f873e2d7a4c4cb290dea2b6a270c989162509b6270826c949b0fec63c422384c6088a189c3132de527aeab589ea9497470492a436984320da2524c2512111290e521800493ff010423b49ebad9e5adc4f5496f85425f4239bc9ff0e6d1f4e12b824921a5063e7769055031e403a3d4c96f20810ab615687d286db1ea43d5836c8b3f167c2df4a45946e1b1a521d7d314c128fe3d7924c947b54bc5c349ff84ce591a188c42111a9040608089ff0236042472e422384460c441f6436ba74634841b58a3c938b098c20389c48fc71f8c37f947c947b108c13189bb147a1cc44004a3d8846098c203942507da1ccc3b08a9c8aab1c249d44311862208942aa4a3b8446348251cc333052d282e38f8b6686db0db4505419b8336414251bc4850d4216fa51ad757042528ce1f3813d08b928c68b28cef235d28be2fd85ba81f73e8c07d8f48945b159c1b34677884a57e433b4a2b878a10da367c64f0d9d28a614e876904ce60b24f5d6cf2cf61af22cfc5670f5916762b1859f144e0252099c6270ac656b42ce81330fba27aa2cfc041007a167a513c06700d653da511d0b50b75271697789c50531163e2c7907d21ce08e48b84a21ae760a7250fc041300d28760028a1d049e08d488b4a1da36208e487a4a1bade210940ee81bd01564ffa50cc64b2829285e9d58a1524721d249214a158e8a1d3c91d4a13a8f20a6a03dc07b2a0e37ac5488e749423394411f8e48941f3aac74b823f1dc91a2614e8689052d282eb32801c941312d42548eca940f11e428f4a05899e010426a41f588164a3202fc5fb2c0500360fa805f0019280635686a109a90a7e237868b053d147e31584db0a56147a333c1770cce4f624efc26313bd27fe8b78f9f02063ae24dac0cb136927f6020892c93f7010402581c893f357bc564814115f127ce9fa911493e35e9c56049ef876a5e8a4f5c29d0536012422e49e385c60bec5b649d38156138a283c9e30a0e274a4f3c5c71865279660f83991829278e28383b507562dc24e9cb81076231924e6c71f129d272ea218ac493872c5c58e94d315e926e62fd85bc936f171c2e88ac893670c241c749adab1622a452691d4934f10644d2c41f302915e62158578934309543034569804215a4a3e499faa5e325a4cdc7072589265e2e885c71769264e18789ba932310ac0ef81dd0302054a29cc5390a8a332a3ccc7a70f31263e10c835e8d2b3e5438387fb0d2a0f8c14c809d06765ca2359c7a70d65262e28194d2931314ac58a4987a97e2c524bfc5ef177125ee40794bf177125e6038801491fb08644b948bdab4623f4215959903be077407880cd03d618c471c902d080e098c0f38abf158e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x581449840dd81ba2e4c2798bb107ea532c5b28bab0f4a5c8206ec2fb01ba2b045cd8b950bde1c7c5b0890701b22a9420e81f1ab462e0206ec2fb040203dc0f8884d269e532c5b08b9b0e42107c5ca84db0a5a52fc552862f127e036406e881b122a14740c38a9d14c1061e0ef93bf03b60f8c0c3818114b50bee3b982fb10a2213c2158aae909f1064597884f0e3e0f4a428cb2f05ca105c390880d109e10a455f85ef170d213e0ef80d929920f4a406c39f2d82250c44d893f10da24f444287a71f3a0f3c1e696d511760d8a3edc1e9157d1dce07f94cb0ee62db41fa8bb909b61caca5f862f127a24fc4a188851036226cad18b8d0f4e0e7c9ab85f9174e14a429180d9055259540ed4773a996568c3b98b67149e0fd44eb477387ea1dcc3d2c94311360ecc7ce4773ae422a823b3c4db0e3e2572377c9150a5a2032371c1e9159114e60f48ace862f1dfca85421f959a2d64b068bb8840303fc10f8b9b04020bee0f48acc8403532c5ac8b6d04c22e6c20b836b07e62ec4762861b177252fc317872b1276250c4a3884310c2205444d80d903aa0a1417f8855277e04fc18b820107220d0c5be421f843e0bec5c984f383d22b1217dc21f05f62d3456086ed017213cc52a8b6089e7151c4838b9501b2136c317871f0c365d4c27942fb85f6241c59780d90832531c1e9c1e9158d0bee17d8ab918ce2d1a17dc2fb0dda1ce458f80d315521c8479f421fa996087c5c98b5116ca0fcc178841704c21c84ad18b8506b6224c1cf8344843f087ca658b610e42107c1b58b4d0dda2e542968922843f532c10f8a7d0dda188c5a38b53297e24fc48a927f0d7227545a7421fa996087c1f982f1163e105c3908539278e03640ef842901760f4a29cc26110d22184ab3421f968e0dac10f43d387e60bc458f954110c2225448983450a722af21b5c36b14d62e6a1b5c2e505b62d3210fcb59169a54f45a940ff975e03fc1e9842510ca2f1430c8889080e5d3421b821f15962ff45b58263176e136c29783111716527c49d88bf25164b9c5bd8a3910a229da188c263080e0dac18889c50ec21d9c06a421f884a101c21b83910c3210b44d480f7299607c45db8b6b109e136c317841f0e5652fc49d893d127e4a2c439888510da4b9ca7489030ee62dec36f86ef0dc62324a228a770f4a2e2c12f821f01b61f6c15f4889976e2d5c4328bc5175e568c5c58ab1293d21961e9969701fd1d761e587f687a738e43ae83d32b462e6416e8b6b04c610ac5434799827e52ca1e9c3d32b462014b5c83c7228d1d761e98bc5175e2d5c3ae94cb16d51d7637a8b990c320fdc3ec8c0512510f4e07f83d31c722e643ae8b6b04c610ac077802505960024398968302511d7616e875c854b18bca5f939905491d7620c83f52b46593c62a843087a738e4a658baf16ae2dac5db8b9905ae09841f994bf1276250c421886111364d5c1c883ab2d722dec20683090c3602ec161d53903a90a2620e879081ff2ebc5e183d3159603fc5e282f90eb903fe5d78a7505120f4c5db84db15962f0c2a387cb0bde1c7c5b595a317161074a5c80d9020a03fc9d182c31d5503e630c86e9111203e4a67475d8d76100c3ae43d3a9962f0c5d78bb70a5a2f0c5b58bb70c5e107c39187f5127e245440642a58f4e0e645fb830105490f2e49f886d127a22143cc428997862ebc5ab86ed10ca2b2c2a380b905e62edc38f96fd0eb20f4c1e5828890cb532c5ab8bc316d62ebc376861b07fe02ecaa0886511222aaa53acbf519de2ad41318b9917862ebc21580ef114e0b2c5db807308324a5c49d928b14ea161c09c89ba956b2e645e18b6b05ca202455a4cef97322f0c5d78b570dda0bc4a9e8bb69437286c32942d9959e2dbc16c8bba99cf1afc03f8e50996754343b64c79af8e3e343b74c678bde2d4a632d75b112531564498c05a51252fc5db4bfd8bde2eda5fbc3fb2aa92fd66b78aca97c70c241a54bd78f4e3e1217dc2f105f62ae25e8c40f0fda5c6cb944bcd881e1c3433f87ec973f479491684ab1dc92dc6989834d2f61264e131842713252cbe2968547158d2c7e5b0953d16cd2be626b86a309a12b861d793d4957b2e1c1cf8b94956b1ce4390918e949f293c5b04ab3a26a44e42748f30955f2d840f48aba955b2ab45b089e315752ab617282e715812aae0db8bb6955302dc05d8ab894171c845054aa589b62572551d82703122a86b608b86939b50245b380d90c5e27324b0c4db12c12a7e16193a2953b1adc35c941c92ff25fc5b64a7597862f1453a8b98953730bca5f8cca8873101421c4a9984d20052021c04330210af614c82bd0fd92a5e2059606931f106c4c7499784d2265a54ac40b04c6378c3814a9387aa0c824c7c3a1131d1d9e1128766950f03bcb7c88a68a8b0fcc1f88bd28267079c2a28133299607ac5624587a60e008c20792df01f915160f38a870a8a079c5438587026610ac0ef80d92b462a4c26d81eb157e2b3438f841d29712a4e0f38a8715252a3e26d86d3883a1b4a2c3c133150e22f40f38a8d0c6238e4b918a8f0b0e2a4e0f58ac6952311442684a87a99604ca105c6ab03b206040c3840f25be082a53dc0231335265e213938692df1cc453d493981d203b400a42238002088a3e1c3ad27a90dbe131931b0d1200041b7446788361f0a099c4670266079c5b2413388ce) (ReplayFast.packedGroup 6 0x1c8413082db0cd2213a432d4cb05e2568c64d8bef186a22cc49d973290a30bc466b8739186a2fbc16d871f1012463a427c3ff2ad120ee17688649043086462943d788820f5a40bc62f0cd91f6e3178bf68f4b179cb1b47918e425d421e6c3cd10410bc6a6582f08e4b18bc395928910ce56dc19642f185e2304462f872507e61e940f28bc285e30bc43c896f50f191e4617883f5179e105cad18be51816205c94b478d83ca2d5a3adc7952df51ca613592e285e3532c1784659881a4be2178d5a307ea0ecc178953711264a24394928905e21964b908cb48b331424285846b09be0052041c48d01050e3e2cc838e8e535c84629472585ca0b5c60846f387761e32371c2dd07951866333959a860b11e4293430381ba07dc207805b0e0e0c0a15ec877057a2052181c3152b320f8c14e8a210532031451a8768858721d407f42bd84be0af215ad497028e5cba0fbc1f72dea0372157c883110a205449e825f0fee1c7401241f783ee2f3cad182ae85632f3c157cc2907e610643d38c530c5e54d494082fa854b005403b896483ef568c0fb8be507ea0e7c16e82ae83ef568c15282c3073e0b5c05d826107ea1e9c42a8893112a2204158835b10c207dc18283030e521c9486586f3119220ec15a93e501b50b0e634840d0176098416b83f50c36105c1d38391196a52fc49d884310c20b0c40a43a790aa224c173d28905b352fc65a42c385fe0b0a152d5a305b22f941c9830107e2105c158889326ae0a94605421f97ca0e4c18083f1056221d410f42d9ab460fc41d5885511264a24a5f975c855f4d5c44992892d99016e02d8ccf1a0e0374157844318960fd49528caf19fa205cb9042af9a0e5bd420c8c0305e20fcc62582610e424a94657835b11260b9c67e97210c5e24fc4a3886d055e0ada02dc0dd05b2016c6708ce308065a54bcc96f51869016e06e96f505b2037402d8d1d18be0fdc16e83a70f21165e21791ce80b70b6440385970c321ba4537892925125c8462982e50dc6016c8c545978fb6318216cc0dd0b2e214416c8c352d2a338417087210d7654ac49f8915109e1d6a428cce117de1bb4176885100525a5466b8c9b0a5a1c7c48b485197de338461a872110a12196101908290a3338417688092ac24edc8c7484f8a5a335a2cbc0dd109e214416c859690a30fd44288c5e8f231e449ab485185ba1e92427c59705b20ecc17b84192b460fd44eb843111264a2465a96c118a521361e596c0902f4a0446d4597adea165c60882e9102d0e9e1c8839b074e32ec646878d88521e3240bcc1118be0fcc3d24597adea4a941d985968fe303643b347db8e721b8a3d2c419254a32ec1cf96bc8f23224c94494bf1a25165e1fa841905ce224c944972118a6225443088932512106439087f12ce61bb42cb4773948a1b32371c72105ca463a2fac3fb2e85161e1fd94950f125caa1fec3a707f915c60428014868b14b4a8a42e7868a10c41728bce85b3229c21580ef02de05cc2c342c781fe4bb4a4a42bd881e0af207fc14701fd0a260a581510029087e6068be501ff1e244a940f981762fba06ec0ff01ba0804ad180f90ffe52441448b85175a2eac10f94b117650a2607c88a301a61ffca4895a31552087c16382890ffe3d1408e8f6a85132aa4564878505125bac7c142c795522eec5678b8f16b62f0430d841d05b2528c202815d16fe051ca4a82c71e1e211c13a960a85132f5c55f421fa8121f2cb918623143503e6a0480d92b4603e45d88ac5170a10745d5890527962ecc20188170f222d4436f89c516ca0b9c47e40f9920a568ca0480d9051217d407c8571171a2ee410f949f138a21bc49d45718dd253a405b88e5125224c42b88b8681f303e44bf45f5a8120364ad18bbb178e2a3c5c74289959a2b1c55f8acf165e1ba4201828881f303e45318b5f016e24a44988571883a1e9c94488c10fe617d4445454387325402100c0dd01fe08043ff8539813a140e21295a31cfe10ea100c0dd01fe08048538bbf07a724145e394cb16da2ee428194ac8403037407f94092996241406c8a0b04022d945d58bb3083e18bc3fa892b12762d44421928b0a710806a65940901b2241410083d3080618bcaab8b6712524a245514539a9d21b7c481877f080618743c292e7175a2ddc9488799042913d63fe863e87a7080420195572f3224a446289cc8403282c5dd896116dd07c62b881d481bb080406e80ff279e2e7420190a7172e52bc4949289172a527c0f8420181ba03fc10090a709ea1b8c72b89292512568c3ed949f07a513d69e785388403037407f820109ea429c5d644f5a79e2ecca658b650a86395a279c26105ae5652100c0ff214e03fc06e82012b461dcc1fb94cb09e62da45da84f5171113cead187732996395c494928909e62d9ca4f8b5e89e7395c49a889b12524a241fb94bf157a13ca3b9d4cb29c22dbc1fa8bbb2b462e3c27ac39f297e250c44d84f385ba4d5a100c0dd01fe4f3c1fa94cb04022d1c5b7861b01761bd4a748929126224cc94488c1103a0754ad190a716be293c5b487a7293a1e142fa95510aee13d2100d3cf040213cc3b994bf12764a2c72b90a716a91dce281933489e7105c1fa8b5b0c5e1caca5f826105ae251c49f894301b221b444d81df056e215421482af171d08065a9820117750bee17483b30861080637a93350176)) (q (ReplayFast.packedGroup 6 0x4be004802d00b6062c40496c52fd6099c01383c70e0e396c103820b081e056c99d801b045207741f1829d043240bc0ca81db023e3a42013c00900b6062c016840f0f960c2421496072cca099415880270402081c4de816d025e1abc1c24201801210a4016840f0612599402d818b0562009c3c987cb2c0e0994bf58707053603140b682010606507c1b689b286071a94355876884030c2419e815b025e08041c242b18f96103cb03826508520c24bf5870714e217ec158820702da07840758a3306720e241c242b1853652dc06282b0858f099c10c820a85634cec0ee426783ca30d2105c1e51935080600d941a81db03b417b82dd18bd03b661a82e119c100260168009081e19da004c0ed005a00240168263004a03bc215820b059500264cd8977008a002413180ef08560c4c4ef40edab4603b461a820118ea326c1fd802d0e0e0c0420d805b072e1e9c66b862f0e561fdc49d8877057a17d4bbc420180b6062c727880901da338461a87210e720f248e740ed83ca016e016840f00b61c1c07680c9001625a4a6b9819258a0f8c133834f04025fac013833b00b21b04a1b8a290e3a1aac3549235056202442f084d485632e645db8b6b17161b8ca5f420180b600b407689690e0e0d3c026822f001503b6016805b081e1a54016805b040203b4383840f056203140c242b185360a7410383e304ca05640ee40ed805a080422182b080130024076899314f50ac6016805b0e0e0ac416b826507c60f9c100840f2cc213bc163800f00450ac6ad1973f056230d463a8c9b19ba1e9c18094f52af217d2158c02d00b60804ad18707081e0b1c05882b1183631a464282dd0e560f2ca5f42c7853a0f8cacc42b1860632bc1638d0280b7016c1b182b0874f0cec0c14363805a1c3c064829b001651a4173c43d02550b5e3138bd08563016cafc8200843f0b841e5405b805a545c02d41f78bea207c4ab4185ab3605c425c40f982b217ec0ee81db07c203ac25c8185027900b60fb818b05ce00b420680f92db61dfc382971b3032568cb5c94a903ca07de01680f9043e07dc5ab421f805a0b9c07c9819043e07dc5cc421f805a0b9c20680f92db61e3c3c9877f07e61064158821f05ae05dc0b8959b01ce03ac25c8289011607241d982e90b861c2c44b843085af03bc21588a7019e04a4ad5808b02b10ac620c83f32b46532c5c596b916d6098416b8855176e1c9444941f782e2566c25c808b018e04aa07cc2e72d2e03e45f781e501f2300c01682e704020abc0fb8bee855f1fecaa140f985ce5a5c15782e7005a0ac466787cb2b46326c20e87a707fe0d8c07c813f02863374313971b0ac619ec37c860713a6049a1b1c84125125a543f942b1855e00b42068201043e326c3d3841d2d2a1fcc49f886d2dea30d466b872b08cd0abe0f2802d081a08040fb821f0eae0e7c15796f518950abe20c83f304c20b5c42a88930e4a33f210fc3092b3a05d425b83bb01ce0a24b8a81c6805b0b9cb4b82af17b219240c582e717de0ac40168c0d028e568ca65821f179d0ac65f781f718050abe17396970c920e9c15782e7005a31d4324818b03ee3202157c2e72d2e568cb9f82b119360c041fc841d2d2a1e9c3c88c35114e059415783628f231e9cb4a841d0f2100b62ed8563005a18623c8c8b312765a323c6c7af210d0536187814d2a110e9e17396970c92568c1d3878d2dea306a3c6cc7518d210541f9973f04c20b5c42a88930e4a32121d3d5a32e7e19241fc82b119ba326c3c4814706020c9443a95992996104c61a826106590ac632495a3074e5bd415843a7ab465cfc3ae83a685630ac461a4757993607dc657464985ce5a5c324878d17dd19263ab864918e91d5e3ab8b992b46326c1738791299630d23c8c7a7083a0504180839707f20984459832d1106210443a836301f21bf40b28ccf0efe07741ec96da8eaf568c0f287568ebb0fe463288548eaf532c3ed470b9852272465a464983ca2dea2ccc1ef0b310bc621484b7109e076207cc0f90c360752173c2e718220bc432494cb18bd192616a8cbb083a1e9c689862f0e561d72178c2f105ce3384a2282e705e23384afc82e7182232341788ce108122f0c1d895a319760f143d383012716317ca7a88b311050f0e350882e82434f5c0a4812085cf0f0cafc94cb0786192421284090f9603dc39c879110a22134314843708760e44bcd86bb22fa219417389d90f260cbc36383ed0caa585ca0442e78dbe1c2c3ab87a705ce2442432cc53185218bc47c950b127e1dfc48a97472ff9213642887910e725e6c4378865109a4612437d79b25d1213643786ed179e21345f2486f98962134657486588aa4f7242fc52d2e311c2e366848d09ca1c2ca01882f28de573c351916d231a43bc8b0871f27bd21461e194450c91213e0bf81ef024d1f6e5b58b8b176e1f2613087da8cd317343e44659a6b2420a324d5a3078610942048a2a87af0364a0443c385e22fbc1e1818b00b618a41eb885101de00a445386591936335c0b9816f0dbe23e438f81ef127e192417689152dda33121ebd4cb05e231d45f783c307fe30d416d8261083e1c849528c9b06020f5a1e1d4cb05e2219463a840d2b46326c20e8bef186a0b6c130872119ae1ce433483ff199e1c94314885f0cb21b7caa081d12d7220243f491cf0786409a334cbef07fe) (q (ReplayFast.packedGroup 6 0x24a2cfd6810b3e1d143a492508b3f496c3a792528ae3167c2dd45558b8614c40f589b68a63158c982443d811615c2183c62b0a62295a150c2a1144504c64638131060d0fbe13082d525b50e16051801486c7032447b814e85cf04ac100c12700ca02620b1c93b297d036e0f680db0402058c17395f918290b9eb6586f3183e54bc4a088cb0c220c4c2f08c3106c630b20b1c0db03da08040b181eb15c9058eb6581628403036c0f682e707de15540998201080a10943188a0d084a18c41c281e716da2d9c5a3853705da1aec96b97190f42190c5af42e781b60b9c21e855583ce2d7221ec1332d2e51140f38b6716de2d7c307952f080624ec4a0854b10864a2c4658b69120653a41b1877f0dbe0db45b143ef81b62522173c0db03da08060f38b6082c707ac57440db82c657e4099816301b610f41f78201080e109421b974d0c620324400855500160b9cc1042018c5a502406c85a5297e1cac49f894110da17c429b89f7040217445a445f183ce2df22d2cc8717aa1c84130860a82c7036c0f683ef18ee18c439c8c711012058a1f7c5a52bf20fba2d2c43d07de036c0f68611083e18b42d28c710fea2504465836318de13be04881772b4617841e081cc87df13bc06d83ef0b4f101c33b43ef887a13bc21280db0266568ca0481dd2d4a039c0c080cd03de04acb0e8041078a0fbc28483d78eca0f5a1f7c133084a10ec1f7969728120774b5280e7030203340f7812b0082142436f86110b4e52fc395893b127e4a2c43687d917b6119c63645a783ce2de22d2c72b18e113be06d81ed03ce2dca21ec1eb087a036c0f695f915e910f606d836487b75bc4ade43d78b2a0524b5a436583ce27a2181c3a32a25081e0b28a8281b707b406d83032d960d92027c0c5040e013a1e5c72b14a10d963798171062606142e185e1001e022c30883a705a60d921d3c1ef02550d963168a570e2a325a181c0db03da5b2c45e81eb15aa107c58a872b297e24fc436959b01b25e849e342019196230c2f8863482770e94a9640db860618440f6836501b6079c09d872b297e24fc4a0886d11960e9c09995a304022e042338b4c874f18ac3188b9b101214dc4778a52827704ccb4b8425297e2504465893f10da1cac3158631070a04ec29b8b5908ce0e26ad18b8c827718d409d8a7f2812098416a8a728277170c3ca813a870b002c38783a73041036e1b2830303da079c30880db173a100ca5f893b1282210c94588cb295a1f643eb8b970dbe1dfc1b18b9102660db6312964d08be592c30087990b490d8e3158531151109be39c816281b704cc2028425297e10dc1c89445127a22141378b8f0f4e036c0b281dc84df1caca5f894312764a2c49f886d06da51144a088cb083e1014315861108061f643eb86df0efe0e1413785310c6a170c09dc13b06c50e1620183890432119c1c294d70192097c9aa8126871352b45c44385a95e2d52137c405084a511420f820104de5bec5a7426f84c2223c17f826f2c9a119c5c1426f8c0a09ba1b6c425080a18c4506436583da0d940f38b952d2e2ee4390880f05c20f2cad18b8686cb04cc18181ed03ce2e543088425080a2eec2019445086e28f45c38391127624f42a587a704324a2c4428bb506ca1f6431281650dbe4c642b280eb0b310d8ea0485a709710c0e0f6836302660c0c315861103d652fc4a088cb03ce5eecc0c854f0c6a26dc3ad937e860704cc315861103d652fc49d89412516232c0f38acf1582100c3ec87d7084a1b7c3bf94ad15920db4181863486db14c456196592c950d8e0f581e7158d053e06487092fbe25a209dc565029e04ec4294347885a0ed455e404f853e013a1a1c52b0c690cc62e183128403102c38494d7025e0f8c1004313830a05440c2817701160722185c40d0f2a5c944774303adf64dfa16cc0c90e1226c44b442c7abd24f4a133ca11047a095c797405b82da016a0f0c3db26b505b60b68a09173d05b625184af09623b3a07ecee52f92127476c405bb0263b8a016c04b08e500960468087002900260128629005a002c38780c905560a6c1f383e3001204bc1a0850b0c0205b2013c0c90e1e0a6ca38834e804b00b420787cb0012009c131802501de10acb1480fd0596597c062802300e615e2013c00900b600b42078027084a5a5c21b94450722099c0f087952e3618cc1a583e70cf60a5a0f0c74128b21ce40f0818b1fa206840d28e9f224217ac04682b195025022133c02d081e009c212843707220024a22805b2d2e1f2ca2f833904ca099c0ab81bc84cf516439c818b2e3e08a413381e120da092474f803d03790786a2c81e11042107431787f5127a206410c8c5f18b21aec3d385cd0f8d099ea2c873921d6078441082191896317c35d885e84170f5c4a341e1985232bc65d82d9196a1c84377893e82db26ec0b68265019905b609e84b903c104be0629614804f002401388ef00b6062cb6295a3078e0b1c87f82a12aee08a4b0e80730b82003c76397f70f51009e02d818b005a002440487072fd6009c1e3812f0fbe0cc40b68207244a00240168331081e082c1f1829d017e0334aba8664841700b44dd820184ca297a0b6c02d0012016c0c5840f0f960a6414d834314da0314bfb8606825f016c016818b0012202401383c70e0e103c72d8207025e0d1c1f083e706160a7425c80bf0d79) (ReplayFast.packedGroup 6 0x77413b836484470f2c1f94153855e0c2a065c26308162a5437b82968187109c131840725de0fb406580c3061e054c51d801481ab098c21388d5019e098c21388d525c2089411180d505310fce61b871f18610e5698a8768869f2eec5ad94bf2b4624ec4598b8e86870f1404e430bae960f8c20842d3ab3e4f8a137c3f9040609ba15ac1e7121909be18083950569058e16a821920c105665b08b732ef62d320a6c70f069d04ce075931900ce04a2074c133003f01dc221801e81af0d0c95e40c18fe2566a00fd5f900ee0fcc03b801f012204ac064812901b201dc05f80c5016207b400f80912b4605640608841108e210c94488c5118223cc54d899f01ae147c47685c308f22a42060c3fb0c2252540ea857f027e053200fc077088657e4060801f01d201dc1f9801f018207b4616880f12764a2c95e826f02c503a60f68cc6803f01dc22195f90182173c316861100ee07b41f980e904de2534618801f19b103a603b85cf07e607b431680e90f0e0b4cb3a40e98b9e18b430880e903da14f4ad18c9d003e307a060c077088657e4060807707e60c5416c81ed02c7184431682d3185a330452b81732f55030603b8443018207b403b83f3062a0b64afc81732b3618b416980d90b0d030631880770182110c0b140c186c6030416c416380ee0fcc0f686112d2e18b4169830b2f5618d447888f32512235c54d8163028e15522c3c5870afe171406d457f986633542bf8ccc8b0f336c61c857f19a5155622988b6854f107c153453d8a7a18342e787148a97192c32693c082f30eec0bc45378c4a1662295c3b10cd10eae1d5875c8a4b1cfc55644f18c2a548a06bc60d01ad0fbe20d83ee82db170c0b644ef934a5c4a270c0db1835110618a80da88731f2c3f14411881e5da21ffc62f0e4d0c2e2ed896a83ff1c7c0ff40e98c2207b41378077088630bc3168cd12a5625044658ccb01d205cc185426f83da0ffc6728cdb00ee110c318880704dd0ffec0b807687e7110c06d4357882200121a1d2cf101d0c9e19397ad05023c92193d0c319d645ca183c3f90406552a142ca9305090a9645f88d711fd05362f381c8824748e48f284ed1ec503a631584f081af18ac1a14077abf207ac03b830707e601dc074830701ae18440ab8a4d02ee4fcc3d085db0ac616ec23c862d2b360364acc96f50826048c3f9893b127e4a2c40d87d913121494395851f15d5035e074814d00ef03a4183959b00ee176c2b181770b761894333807101ea117cb1a40778bb6158c0bb85bb0856035c333807101e201da0a6c17727e6176c2b185bb0f96189c2d983272d9e0534333807101560a92193c17727e6176c2b185bb0c4e1f2c2d986ad0f5a197427180ab2b3501de03b9706860f03a40b9d59b01d6039c03b817284ef05940b7417382ee176c330896a82df0e64180897482472ce4579857f166103a6074812303da57e40b1cccd2b365bd406c8c330afe3352091c0e90c2207b4afc96f50872568c4d3816f0246058c295827717d5048e21c816f02e62fac0918bc882e7269ca4b88412512198c0b98277992e299c61841738e56279a0b7cccb192a2fa43e48c2e82c718b431a816f11e630bc0b18bc882df18d452b88f319962fac0b1c843292d048e220857e81d3184409180e902c657e40f681eb02ae270c56a8af52fde24a4ad196f51602269c5428ae882c707b40f5815730322b5457a96f515d2261c49d88b32b465f02091c0e92bf207b40f5815715aa2bd458d862d07fe568cb7a8b0106ae2ba2074d5f9024603a40f6816f2b4607b406d827719aa05cc0b1427781b607b4316815704ee152c4c58bea84ef0c1c06d416f81b630e461994d3125e21e40a3878b06522f22074c12303da568c0b7862d01b60fec0ab82772b320f64b6d877f060e2f7407483992eb61aca183c261060e2fdc64b4307a97e24ec45984ef0b8e0c1c64942778c5a036c1fd8157183e2f246198301028e56641ec96db0efe2794193858704ee2fda0b7d5a30c5a036c0b7959b2b32036420983cb0fea24ec49f8941108605cc43688cb292a02c42708bf117d623dc29b933317cd138645989f7193905ce5f688b3193105be1fd8c1f179230cc6188c37134e0c0429b871f11f224ec49f8843102a2454a4a827b04e61d620abc61102ad048e37188a701de05cc0b7812282af055c2aa84e12f75155618a94cb01b5153e6638cc111f2324a091c1ef0245152e0f68bf289c30c5421cd6f501b50fce0f684e085f70fcc17d4157862a036ca65870b0a9e079c18a80db02662644b8883910c625c8c21c862d0a9614c40ab846b0c4a170c980877f03d6537455f454b951a07ac1ff8abf1592152c567454f862a1c2c06d95a3132204cc0f385550a9e1c540f58abe8e4b1e9c3e3470b862a556c06d46f9a59e52b2377cab1293910e621183b90dde10e2379c41d0ecd1946328963c8b8f171c64c46efae22201234ad4510d2a50820bcc30902f2265c14446e3914e05cc0b7802901de10ac04585d08617171c66640e98b8e2fb2060d819061502be13480e909be030405746bda8a25a0c34ac6af0b7d19ee93e87328c935bec19e97088c87126c90b46338bf6546a314ca792e2d183e21596f903b1182e30587d32d65182e8c18a491d7117c601f97c283a725bc01581d312d9174654c96f2844f1cc411345a580d2)))) (q (q (ReplayFast.packedGroup 6 0x79462480dd0bbe0c4c07f8c1692db2634152496bab46532c61181e501ba177c0b983131892265460b48478e6600243a748458f0a18549a943cd8f4e10743c2813b2a3e0f3448d4285908e21144318879050925a61eb86068323414c8d88191201525960df94608cf74c4433d4945928a5564432874f0dda225a4b0cfe103423ac24aec7850e65255e45b860d2b2e231a410c8210d65254e203966c929b0c040a0975e92970ecc1d195a3109d1dbe34086870edd252644483f50c5e54d449d89432516226c21882dd117a098c3f7860f2cb61b7c38394e90cc5251e062980c92830e8c427492b8c3a150a491d7af27c5245e3168219109d244e50a8a170e961d4c9314911a0d208f474148ff87ee547246fc0c90e1214223c7c4cb008211d2337c4a711fd14f65d387f90ead147e254866f11be17520f8c78f03e2324428f890518ed147e3c781e516fa07c4abd8c9083e307c45be878f2b4631ac64390a70c5e536c64541f183e22bf4afc853c83e307c428f8c8a83e31854afc8c7707ee1e3c9528c6b2996307420d959b0bbe0364643929f0c5e1cac64194bf09b624eca5c8843251621ccb3e81f11205007e00f94589043007c41040ed803e03b2004c01f0011037600f80dc8ee3007c3b8490d803e252a110c01f0441014600f805091ff007caed48f5803e5cfa479c01f239923c600f963a91df007cb6148ed803e5ae2472c01f15ad235600f93de9197007c51248c7803e2d5a461c01f161522f600f8af09177007c5e748b7803e2daa459c01f18c1154e00f85529147007c5534897803e2d02448c01f1a39222e00f8d089113007c58c486f803e33f2432c01f1659175600f85d48ab7007c2ad4559803e156242fc01f1851215600f8c6890a7007c6574851803e329a427c01f1935213600f8cbc903f007c678480f803e2cea406c01f1a051fde00f8bbc8feb007c65b47f1803e33723f1c01f18b11f7e00f8d188fb7007c5cc47d9803e338a3eac01f199d1f4e00f8cc48f9f007c67047cd803e2f623d4c01f19011e6600f8afa8f2b007c5bd4793803e32223c8c01f18e91e3e00f8c8c8ef7007c647475d803e2e2a3adc01f17851d6600f8bc48eaf007c5d2474f803e2b7a3a2c01f17c91cce00f8c128e63007c6054727803e300a38ac01f17dd1c2e00f8c108def007c6064557803e155a2a8c01f0aa11b8e00f8d148d8b007c68646b3803e32d2334c01f1669199e00f8aca8cc7007c5a14661803e312a31ac01f18bd18c600f8c528c5b007c61a462b803e341a30bc01f1a2d184600f8cba8c1b007c5db45cf803e32122e3c01f19f1171600f8cf68b67007c6764599803e2c922c3c01f18f915fe00f8c408aab007c5fd453d83d231da28fc01f214e3232220c0b719a510468088fcd04723f021f9d1bd047243da1accaff13f240a2182c0a3023e5d3a152c01f03ca03720a7c01f029e2fcc67183f30bbe2e742eb8cdf0b86532cad18c39193e269c13083a50286185cbf782a5127624f449f8843102a20fc43681d50162049c09580d900f2336c0d8872b06b10a96a658c39297e336a0a7c01f19c60fcc2ef8b9d2b46327c1d294cb134e30e42eb8cdf0c2e050c2e1830519921044672814f19a6336c2298529297e1cac26d893b2972560415244118f4e1ae494743f3803e0c146648ce3253e334c2208cdf08a6172420883f28883007c9ed8ce2860b007c18289d519c50b4607282d0860b007c66d8ce30c42334c26d85fb299630e42ee95a30c5e1caca5f893f10361104acd96ad01b20c12220c01f19b630e4a5f893d1032338c3108cd309b618bc304893b10e61cac64f87a70c3e337c5ce81430b9a04ec2b7844125b21b3c80a91f300964e82220c7a323ee4e0c80c43f3a3c60fcc83281d1201110462948cda87e7478c8e58f6087af1f343e7801c87a30b8416e8b1a87970f64a3143c5803e07a461a4365803e07a464d434f803e5c3a18fc01f2f190c3e00f92aa85b31b1413f82811e3d0ad679581d11f910896a658c4682db05b452591c1238a1ee4934416d8efe23d48e092570f7e471a02dc05b02da08945cf84a723dd089625997ec8417007c5f7820318e907b600f8bef05d62c620f5c01f2d8630d464d88e719ad079e00f877a82df330461685ef197d05660ac913d0f7e45c20acc7bd0f7644ea0abc01f2ed5009e405802681d30b9440640db87325d6a06bc01f1add01de00f820317c9009e00f87d51631007e0f681572996007c06d844102ae03a4013807705b204ccad19409304e039c0c080cd03de04ac020961d0a120f141eb809c80ef007c03b81e7061d009e0ab801f004e007c0f380db00ee2d8406b82b482af007c03b81e703d622f4ad18157157e0c7c1b24077803e01dca65801f00ee03a40b781e70882036c0ac82d930320d3c5b74159803e079c06d83fb088201dc074816f173a2d8420f8b952b4652fc5c0893b060220540ac825f081e535a0b7c01f00ee532c00f8077044a009ead1802703ce082c0b78b8c8417079c505820b02df036c0b78165304d082e3168b5f1696098416d820a804f110407486312e9a009c400422583ce007c03b844101d218c45ce8b611012107c4bd83d12b4624ec0ac8b8080ef5eec21281e703d622f4ad18157044a2afa00fc077003e22f2187d5a3063e2e02185d5a3192d09de3fd8152844b) (ReplayFast.packedGroup 6 0x3a45d345fda7da002a210c421135a22a46dc45f3a33a46cc2748f4e8a9f1ba44fa94ea8a4718544f0443b852201bc26a4421935a1084253848f1db91086767849b23b1105e2fe863e879f17f431d43b1937254121d6c5cd0799089611280dd0c560f3c68583ad1962100c1d287a72a3e429c68243ad875a3344210943b07610f3e1d68cd1120a18aa1d8c1f1075a334431583cf0ffa342c3c3822501ba0ec40a0861d2a22568c65843cf83e20eb4668822501ba18ac0a089051a160f3c1a994cb0c7e33fc39c8c4d0c3e1cac682815d0f161c6c81243cf844a078c06e43ad854a089631585df044a15521aac00911210d4e44b8353168a0d544828b1a86ab0f3c44b83532af62d121a9c3ad06a62c6c20b8b3d1cae24a4944843b159a4a941aa8b0c88770d4c9a54417912e52d41e7c1e515990eb61a987d110050d4e1a981f10f0e57e456683b102821874ad1951116190d4e1a98b3d2bf22b34c138165288a17341e68b0c86ab527c59b4353a14e225a190c5df0ca5060e4008183156e10ea17ec4250577200435342b98fb207943ac421f900e087a155d6f50e71087e076918e836314cc29f8cca81d3568c29180c10362105c1558177043e03a45c1421f83ca06c615581650a4607dc060841f043e10a40ef8cc101b217cc291842903be03640fb8cc1254a2e440608721083e4a7c2e1802f252e24ec49e893f10ee20fc43689f717ce0b8415c82bb04be0f3c1ea8a9718de0eb40a08321046e06c210fc52303ee324c06087210e7e087c2a742ab8cbe0d5429181db01b20774214841301820d4c3b397210c5e250c94d889b079e10c4155839f19410aae29180c103ba104c214865f06a60d540ed83e30e7e0bf499c81f71a820aac401435381d2328a155c0d92e4218bc4b9894309e64a6c44d83cf086240d4155835317bd197e1aa852303b603640ee841307c61cfc17e81f70182330431787670cda32fc32f8be686ab148c0ed80d903ba104c1f181f701821cfc172835519821d9c65f865f9a820aac40145f38ece32fa2aac9ab0c31148e29194cb0afd149e0f287d28a4700242e3873f0a4616cca5f893b25164ac450385548a471f4c17280090e7e201c39082a32ea9112620b80e886ab0b9416d8be683ef532c39f85270e721b3406081f712a90d0e353834283ef532c21295a313d6502407381bd304e060439f85270e721b3407580c101ee07dc272929f03de16bc09593f7007e0d5439186bb05c245f21aac73f0d9a1aec1708a4321d2453c8ad848f11a907de293802f214e532c39f87390d9a50240738905304e03040fb86370b5e4ffc27186d50c9a244c23785f30d7245ec1aa8a170a7e14cc48980e7037a57e453c803f0a464f44224828317fd17ce39f87390d9a197c97441f7abf2037407381bd03021cfc39c86cd01d603642f98a79285e00fc0fb87171382101c50986892f6e19da0fbc73f0e720a6c2cf85d30cbe07da2f9c73f0256008c2f941f78e7e1c5c2cf85cd19d207dc5fc45278a4e532c39f87390f3e502406c8905018257e44ea85dd0c4203742f9c7170be6107c3b394bf127624fc945886d13ee3004a568c068be717cc2e6872124b648c43a891748bef011c09545f398121cd46884527a812039cc1385270b0306040124527a81203acc13812b0302008a291c407025e19da0fbc6ed05b64612060d0a70b02532c45c940901b2246c0fb80c101ba148c293871f0c5e568c6118a5d29591606a6588b92812036448d81f70182037429185272b46309a293c5270de63122293c62f29b5148e06081f701ba246ca658c510b9a149a0fbc0c1299607dc29185f30b02050c5b345f383ee148c06094cb0286568c5af458183ee246c37c88f883ef4a7c31088b929961cfc39c982718a21c7cad189d50b62309c61f87a703ed148e94f85c312360304a65852316ce149ea568785125e568c40c813b1849148e48d80c12996148ca5689292b464a2447c8b5e8a471c7c48d84030c2a4a7c2e188b928120364c138165295a1e14494892f1266231441f88d9103a1604b6981d50bee17cc29185270a6625b41d2883d0362015c953496d8c42532cad189d51841246e45c890528120364c1381650182532c39f8c5d16de315c0a187390e3e1734ad18c2b074a1bcc47c87a7189e24f4310929f107e20644ea85b10b5e06c43e38c45094248a245cc8b92996246c8538c329237030445c81e52996429c5b448b98182532c45c95a312da03745af8621253e27542e18b630d720e7c3d387c712364a2447c8b6692db079445cd5a30182532c5b0873f183e25b40ed80d918621bcc47c8c2f127a4a7c40c85f90b8630b41d287a7117125b6a658c1f01822d840b2896d029e269c4b785c3079b0e941e6496fa9964a7c617814f29d624a49449297186125b6a658c1f0e7e188c3d3863b0bba16c46168c310e72088c0fb4225abf217e2060c0c10c4254120fbc5332491030606094cb2bf2566c1128c2e81834a94a6580c1184a14b426d95f92b36269c06c86c88183532c4b680c12bf230c42ef831318320e4c180952118ae188c4c68c3d0d7207da060c41d018125b6a65817318a2532c0b992a5184e10742ef959b253e03643b38c4892d7177c189422581b2532c20c82252e421c7c49d887712d6313c3e5862312da30ec29994b909b2568c3038c230ac6)) (q (ReplayFast.packedGroup 6 0x536c49d880f10864a2c0ea94e901621b7c10a874f01760a0c140836d0b32026c32241ed8e060cacb8841e783ce568c46141e7840e007c3d3841d0fe624ec49e893f2516206448a95f90cd2199c1d2871f0f4e0c0c35d94e70ba617343bf8599101e5bec43294eb0a5a198c3aa84090c4e54ea0abc8890736275c3344153a97e19a20a4c7ff0e2503b62f381f0817318742a740b78f4e213a028c01f00a2013c07680b701ba60640f487da816f03b4027801f04de02dc13b804f01ee007c076826f016e02e412f899b12ee243cbb18045272210ac2e840b9803e013c076826f02a623d407b80b70e0e052414d899b017251c411583c1227e44d4276821e829323d4383840f121e5d8c0a48977053208a4132974f078229920a4c8f50e0e51c4022828b045e084c16b864f0c9605843d683c11fae451489a91430af6079a05cc3c11e6102de0a980f72d2e07b405c80d3016e055c6b8814926fa083c79d40b98f5202e43e6407780ee21520a9c2af01ee0d9414687070f4e054c151c2632cb6183a146c0f701a602dc07b81ed06ca5bd4acd83c52ad6272a137c01f01da013cc0c821d86ca1e9c0f496f503d5079e3d387f482af07a438a415383d207aa05bc0f7016d03b602780510eb257e418f404f81da054c40280ed02a6198c0288759003e055cb7a817311661b8c31787d92b360c4c0c280d90bc2022c279873306c6013a0abc0ed02a61f64331884d00a21d643bd81e707e20c04b7a88b302e61f7c37185f50c5e055c153887482a703b402895f90eb103b6028801f0012199c07687fb02a6002433382af00121d3cc0c886508121fec461879907f202ec101826f101e189cab887e90dbe1dfcaa5887b10c6560cb9188bc81db0024461801f1112105448682072a6a250c44d80ed05f61d3a076c0091112230c48683f5129610541039535127621dc38380ed0f320c0407f82bd0c4e203a076c0091112230c486894b082a2524334405180a203b4004818b1c71081e3178668815b02b41f641ed85ea07b205bc0b701761c9a0c1c0eb2ced03b6028818b0571014600f80510ff603b4426841d0f4e1b8c31787f3127a2214a659827040e22ca076c18b05da198a028d735109a062c6bf877b084a0bb4ba686630e664e7c37183dd0f922a1c459401f803e01449d3835280a3568c308801f0eb601441cb830106aa0504a7e4051803e1d6c32181f100a20d4c00482fc80a34e9c00fd5f9061e5bd431a801f080207c200fc2ab003e00240c195a30c220efc40580ed00a2587c31a4051ab4618440c183bf0f9e10541aa840300120e4400f82ab01da10c444992890c3a547436f8a470f061e043bf82e30c2e202c45182a308861c2c47886e50f4a01443669267225608744648909293e1cb2076c28d01d90b8ead1861103060efc3e7841506aa18741c88d732dea03b200fc0092dea0b8c40381832b4618443d393e92a1a007c93d440186aa568c495861085c700240c195a3077e2004b0e822b119a182a143c401040a1bc4143418383065bd431a41838546007c0c182e305461ce400486890f9e201c2cb46898012557a171c35305c657e43e74183abf21a24151818300120c3a344c2a3003d0c3e18783528c8707943e745c587ce4ee207ec0fd0c8617143448eda8e534c3498945e78f0e1e2468d42cb85961ca416743af875e0edc3ca4445a2f61d0c8be43738c460022163c2c72d7e08cc1b9420d841a4f5c01f812a871f0b64b80434f8ec21c5a142c427071d02e61a781e909ca09c407b80d3129602e410581ed0c360a140a387f1107611140a4937d0bce339c3e9483b81ee02e4138820b03da13940698f1c850b0fe414281d4817702d405d88648e7713a439d8f8e8fab00d427484a7021e4d4439dc73b0ab51e4e0f28ae88f1705040f8470188de5f1c3804767ad32521239acb2716060f3459143598e3605741ac47238e3605744fc8aff1fe91c868cb91a3092a3afa1bec5d712160df4a7b466d8832107c316451f8f4e21421cec1430f250bb60f1875885b7078c3ae42c7873a43c215dc5770a3d097e477888905ba22f210fc7d50cc2590c42940ef8e7e035a014c02900121cfca65801f01dd060e403975482433cd40e88fda81df1ce410f40298012060c014884d083a1cfc21282bb0ef60c041fd86e311f224ec40a825f0e3e2a1c39c88b30e821c82014c00903061cfc21282bb0ef61c8c39986e30c5e1c7c16d88b301de229c0148121058e280c3ac42db85da1cfc151866d0e720364090883a83071cfc0c18739003e1cd4004880105da463a0c1c2db084a002439f81828e6b1cd43b382dba9960b6a3b3c73f0012109439188bb030703bc0c188a68e6b0a8cad182da8e470024503472185c2597216dc73f0fa22004ba6873f0e72007c16d8731117652fc49d928b29d2492c3a8918e85b70b6c9588929251252fc47c885e85b70b6cad186b285b7532c16d435b8d8a1e2c2e742db8c62098416d84030e7e007c1ad97928df305741e48ff08cbf197c1e346dd8d8e2be436646d5a0763afc0ce91ae8d13190c24c8eee8cef001436e954d1d2d190e07e85c5095e125c76e45c5896612c432140fd81fa5f2425a849f2419104607485c487e710440d281a307e6423a208c411035a3ef232fc40b17c50c261a58309078d18ae85389d508e90d8624d83608c2b) (q (ReplayFast.packedGroup 6 0x26440ee846309a217742d880c38186013a09dc03b132101fe215813b00fe1884aa9820f078d097e697825f1e4209fc7ad425f84fa0a04856422f945a00aa107d66b0c7501fea65804f120e1234137807f069a1ab410795f90187097c061407f80fe083ea659783009d01fe137873f00a2532c027813b091a10ac10792c900fe097c35f899103ba030c36785b1265214c42778eee841f0e44afc87d1091a083c312848d0fa2083c027822f0b86097caa8878703c61e52137c13b091a532c2159791013509a62b189ae84bf013c3d382da845f158ca7b85b909021682107c4ef0bd61c6c0ae88f303da405a09dc13b0856566410f8a592e220eba09dc13b091a05d6a65842b2b32026a09dc90701e612340ba820f03fe462498a813b0ed9083ea65804f1c9a03c4215804714bd05d6310863f120e03cc246873f299604ec98a81ff02ea013c0288e4d0fa2201481693c482eb123448380f302764c543b2802f01e21884aa9863b02ea10ac3f789b514bd05d60ff8175091a10ac0ee94cb2dea26442d580471c9a083a09dc0f3091a10ac09d91890e521da41ee870503ba10dc2d7929f1009057e3e880508277057c1b0813b2345087e1db83b307462e020ffc1ff0e41083e235805906ce0b6455c820783ca2b520ffd5891d76126c8ca41fd93de27c207dc0fb02120454785416f881a05ba0bad1391d4a126c89b416f8ff210fa040c081007103f626a80fd0071055e2f98f4709ce3d22077c4d3084200e2054c04f00da02a43e8805105b6107417c86bb03fe078c30640a980da511471c406d881a1f2c07783bb0852581cace8175015201b42e280f481df1f4402896cb01de013a0a3c453007104fe0558978827712cc24d91a681d3174c01c4073883a04ea01cc0e9028e1f4c0398b110072177cb7a929f02dd01cead1807301ee051c07487d303fa4f3c8538cc9198652b44949289293e3302074c0e92bf21d5c0f18599299615fcad185b3084a07740b280730a3e527c49e8885150503a621281dd02ca502406c95a300e657e4482813f0c42296494f8157005e170c9ff84d901d2081c5d38ac30da62e82103c1e30e6903a621281dd02ca568c03995f901d2083c30a413f920a10940ee81652b4601ccafc80dd03c6429c09f85c30e6a03a4103820f99e60f3467d4207884a57e4ad187ff068504fe2c290a72bf2037448295a300e604fc07494cb19e633ec62181430f0a173420d813a827f429cafc80dd03c6241421281dd02ca568c09f8734828f081c10792a500e655ec0a3420f83ca081c216803901ba03a46a0853d028e087a103c207041d08ae21680d6840f081c10fd5a300e5081e0048147828e081c107c1e90b31081e0a3842d00720fd40f48b27040e26045914207a95e24a49448206828f0e7c0a394cb041e079410f83010c3a54842a18c3f02e62d8a10fc3f129962ea4622898101b60b0c67a4147828e07943ab41478b8e0e7c10f858702e6207c0a384f0843f1e9c1cf81730b8e207c10ac3311089083e3d3839f03ca083c5ba8c7f130231ec42285c30aa9083e4b587a7073e03745d4929f0b8621142eb8ba2840f527c590413b874a1e9c09d954f123a17b448f41fd998e03a458841f18bf618e20a3c587028e207a0f6c1ed0f2a051c3fb41ed82820e720f3c0590b3507660b283ac80e701cca658c2103b252fc65141d983b2324c0f38cab10a224ec9458e57194a26040f28b8283cf01cc42880e9279e32a20ecc85103b2241465541d990a2079c49087ff0c82076465084252aa65d34b3586a70c3e2f7ca7181fd0899079e03980e919510766039885103ee29646544073960601cc64981e32bf22e0a0abc5d7253d01ce0f48b02800305dc1ba8073000250820aac5cd162d02be4d585b8800302bc22c83752e1a1ac435786ab01fa06042dc85fb02aa055ca0489ab000212e4095800908220314063958682af26ac0f1875682ab18ec2938756815f0dd44ee8779037205540dc856324ba192c3bc88ab08b228143be80cd0b4a02bc23b4155a996026a0a9c5cd165504fe59185cd1585030e0618117023245b2061ceb7023a3baa05dd4ff0795013ead18001918602ec000888907ea243410395351c72250c44d80c3009e236cb7a88bc81872224103890d2a6a24ec94592bd1cae1e64407815502ee5a4205dd5a300020f0444488c3082a0fd44a5890d040e055ca9a835300a224ec4a1928b113653a421882fb0dbe097c3a787ef05450006212800101764b2c3a740bb81761e64061861d25ce1e1c497887906520504afc8666818700040f395470cc5000605d879903ce10947ca86630c3a4b9c3c38929125e4a2443c813f0e9e101cba5820702a6527445e88c304c60dbc188895305260004061413f827e0c1c461413f877a111c33340bba88a04fc202938b03ce1cfc02782071186527449d928b29d21b7c201861d0fae1dfca56880f1286107409f80bb080a07641a594b705fe0fa43a78563111e4cd413c827b04ea2194bb68f1c83b353a436f84030c3a1f5c3bf94ad101e02ec2128001066607b4134874f28ae4cd443297450a1904fe21288bd083e054c49e893f110a21b49428391077e0ee433388c3121a086454194f502ca0f540ec80d90cd21cac15f40bba50a081c09f81e70e7e0efc1dc8339067a199c461890d009e10743f9861d0806) (ReplayFast.packedGroup 6 0xd8c1a191f48447486c8ee82b92421083e30f8242827b47f415c9254822307140dc8091013f027c01140bba30a0a0c79f409f93560e1c188400d837e07140dc8023027a077421581db254a0974b31800d013e0bdc0f483530f3e540c16e80ba81c7528472b40bb95ce2bb457794b115e5027e071800d03d206fc0e281b90046076c09e825d2cc60774215841301762b94088879f013d02ee12e81b90046076c0df81c5027a598c95281dd0826076c06c83c102221e7c05d4111841e18ea05dc0bb0a462c2447e8b3281772c3c47e8b38813f2bcc2918aee801b06fc0e281b9004604f40ee842b03b60194071825d2cc603d404f88e927224a94b0e83e307b20a1c1e5829701760cec006822302b60b94574400d91d21cfc3cf95030e2644b43b08765001a0ab41fb8111060e2ba458a878503a21cac81243f792be047416d8ae9162a1e143958f80855b30cc16f8b16801b0ab47958f391e2e3c3c0068f32855b07447ee8fdf1fb2044c181428784ba06e401181db037e071409e966311d24e4495281dd08560f641f097a104461e7ca8183c1050e0d2c9bb935d2aba152a143d6eb0621088e0ee842b2672088c7f181d11e7d09760df81c50372008c09e81dd08565bc40ed40e3a54a038a09ec1dd07c2076c04584b9135604f205dc3e307b202ea011d5a30045086e8ad9111046642aa011d5f9004507ae4b38a68826301b4851824b22a502de8639123046645da042c58f14860ca415c806da20e453c119909e80470f040b880b7009e0214036843d0046039c093406d816e013ca6580b7009e02441c880792c3a01b442787150c5a245c16a831f04b6216443383ef08ce036438e8009100a0ab2036c1b9016e013c048808507820e4403c8419055e07ac098806c83d7002445d88b30a4618743f188ff0aca1b7c37a85370cc104c600482af04321064b3f880b0e7e01441fb84311132217418f825a80db0c5400488cb109a1d1442f83f70a46098418f84310a421fd444988951132214c2b28861251621740f78287120653a412e825b0f020a0c372821b065a04c478b402780da009a05bd5f901ee110c22280b703d511160dc8856888707a40274441891a154a21fc48d0ba910e6246855a886f12342ac4421891a4bd220ac48d26a11046246941c880f123423f4401891a11ea1fcc48d08f90fc62468550807312ac01c43e9895a00e21eac4a900710f462a08038879b14d401c43c58a6600e21dcc52900710ec62e48038875f153401c439d894e00e21cdc4a500710e56258803886eb128401c436f893e00e21b6c49d00710d9e24d803886cb126401c4363892e00e21b0c49500710d76249803886ab124401c4343891e00e2198c4b500710cae2598038865312bc01c431f8d7e00e2188c5df07610c3e36f8944860f110416d4187830e5ea2151c4c705450c0e252873a85f70fec4a642ef806619ba176c18b0f850b9616f83d085c722e401442db829e2c720b7c16f015101b6004806c85b31a043c741f783ee00a2060c0c100510b5e9e78008858706340d1903a857f1a0401642b9894600e2157c2e905ba22ea0cdc19b0da90aae2e5803882bf2024402873f02bd0a8e06e85e51f190a6636d860685271da40eb835284eb04a4027419da07e46f40ce8ec283af244c50b81d7088908069d0862a83af285c3a3874d230907060fd81a8836303bc8c4876c830f0bbcbee415b85ea0be416f8c36829b073c0d480dc800f075c0034137804612e4093400786e6002427a800906e618ec00494e10bba04dc00394cb0e71004e009801b013104de00494e10d99001e0a6800929c2001c2ee803901ba04dc0c394cb02b603020c3c1e50361056e91d916705ca088a09bc00700121774010c6b90071001e0a68007026e00241b9840f0f9618fc3ee818701d6047c14d829d007e0ae422e400780120dcc31d8373081e1fb43f482ab029a04dc003803d0382056cbfb8020800f00242ee82990012103c1b982ab026e05343f6870d13fe001ca7095050072037413a8293040200fcbdb968884eb0edc3c583c904ea1be214cc009026e5384145414d826e0024afe85fd02990a4e149865f069102ae0558126835f28dcac7419f8dba016a0cdc19f035e066a09bc13706e60abc02d8bcd0012538414c86a30d8d0a6615781370012538426882a2826f04dc09442118d621a9407741ff83fe00e20ebc00906e6541209bc0090bae04da09cc6cd01dd04de157814d00120dcc20787cb120a039c075812b0c7e008c062835d057204e41f081d7026e1fb437f8568838f071c06e8507042104de1b9840f0f961f7414c868d057e181c3bb81370f3a0cec0e380dd043e084215fc60109c604f41a08f7c827326ec09c81dc85730f8c53692b6855f0aac0958373081e032439742aba14e0022010c02108710a9e329800880b7016c26b8038854700e4366805a851b14fc01c428b899a1b3213dc4eb2ccd09de75981a11fc509d67f684a51fd109be2d780ee833f3b8c0cf8e6e81530024054420f86e6188c054413b85d6078c46340c388b60e5203fc07f007204ecb7a848729965a8c107826f0186121431085dd0f4613f426b857908c213e42da896884df083ca6596f500fe00e409d84872d461304a65826f14b2030a137d4cb253e38e2107c13b08565ed209dc07f0072532c215813b2b32))))) (q (q (q (ReplayFast.packedGroup 6 0x10400280ff20fa0184a3687bb211222c484288e1087e1f043da856b20ea421c7919807110e42042728fbb0e9a1dc42b685730a21043607f907d03920434262907f0f76421484487b5210e1f0483a90770b6e40ac0c98fbb067a0b24006806b01c20cdc4b29405054e10cc9e194cb0c9a0664b9b80dd304204d20c9c1930575043683b8005039203fc83e9079099e0c1c17290830a26100445692f7021a42143d88673210e42241e19080821b41e407f81c9099e0c1c00282e52106144c20088b111c222bc46990770cfe0c7483a800d021a1cfc3a193232112420432b86550fba1c44b9686490f2d043600281c907e210dc274810d12010c7633f81c901fe41f40d687b9087e421c844856b0eea51cc3cb87f902490b9683c80ff0392133c1839077000a41f4a01908105ca42143df87b10ce641d4843889f275a4d3c830806308210b9607f81c905ca133a183c0ff20fa1a6c34b869d210e420c83093ad20ea1efc84282e5a9024222171c577032610fa16bc0a3132203d210ac1a51f75072607f907d039241e41b1800483931ecc07f907d0d461ab483f87b5210d02be47d9506806303fc83e836f015e015c0c5800503920e0c83082410d3a41d42088215116a3eec4158031052b046404141c980f203fc0e681c9042b02bc10a907701fe41f40258887210a0a543dd907f0d020802160c7c120e90a56057821520ee015c03c818b052a41d4159d08908f203fc83e800501fa1a0415688b111c210fc3df856b024a4212156c41107f21a5c34e8515210641847c587631b3d0a5684480af042a41dc02b818b052a421415682b3001223cc1dd83bf02bd0ace027811900090ab607f907d0ad6119421f88dd269e104434986970d3a41fc84190610ec6573a14ac0ff20fa1a2c092856b087e23749a784110d261a5c83f9481210504963ba812525f902be02b818b01fe41f4843908d116222d43dc87b111c220ac83a9085087e15ac00280af04b3096413ac119009d096607b800901061c6c018833d1f7502be07f8479015d085623c807901fe2a42092c0a90f3903fe10a85dd01fd043653c8f1c8207509c84185130ee103fe10a80ff20f2130c73b8005021a41fc070950704b241d40928f8b020609d2092d451052200142c882c1284e007c3b68769086a1f9440240ff824a043423c80ef20fe41dc00282ad1f160a5407b80ff284e088214ac107009d03fe092810d08f203bc83b800520fe0ab47c5805d254e3c744ce88af11a6145410a80e101ee002411084410e7e1d3427280ff211242041a78a19052a2a7c39b42ad842a1784086907f0d2629e478e8f8f254e227c031934f20c210042c885132105049610a84c9097641e4086907f0bb20ab4092810d0b22541a092ce77000a3e2c081804f044204943a6962121010ab610a84c91cee12ec83c8057021a41fc3498411115e234c2ec8005284e420c00f85130ed210dcb10810f1e39085610a810d20fe39dc1958004842b043483f800507360d9483b907927da16b43c69084821b0ab483c82151cee13340868005068641dc2eb82d8821b085473b84cd055a41e4002834320ee0acc14582e502190ace10a8e77099a0ab483c8005068641dc9f6908502d23eec16c82b320ea0d2418e85db0f290ace10a8e77099a0ab483c82b320ee0d0c00242b383160014086c2151cee519c8308041099a0ab483c810d01321a7c0329083059e3e2c48c82b30c61085600282151e3a043c156907906ce131c83b84e905ae0b8c9ac86c721061a4428995df26f21102171c2ad20f20d9c10a8f1d098e41dc16b866b0cfa1f54840874325ba420a10ac2ad20f20d9c10a85e30bd20b5c263907702320b8c0ca81a1205650447dd42e380660d9c02b808301ba209441384e525ee234c20a84410cd6144c32c421585ae0ab483c8367098e41dc019805700f2007c08c804f025208541718083104a208c97b934f080e14b42898415274a420a16bc2ad20f20d9c263907702320b5a171c6970d3a420c2c8906085af1cfc17782d721021a5c28042d78e7e0d9c17790810ebe420c289843726f2577a156c4c1289239dc002839d289e41da10ace77025204ac0d081951f7607ec81540ff8012202c84440e383ca0374071898103ca037495281e901fe2c145958e5712524a24a4f8b2881ff079406e896b01c703fcad1885310de0854071880c842b079406e81e902e6013a07fc0db1116001c22140db81b607a456c40db854a1c9ca658bcb042a2f4c2a292a517c2036c43a80ff214e300210ac3070e4e0ab4112839f0f4e0b5c4c08c07042a3002156c2ad03ca03744a1889b05c60e7c183d2a517c10b8e21683f51f3a0b8a156d72117fd090e77c923d06ce487a109c72b102d07ae15c8ec0838b1774a8141b9863e1f1a0d7c02900a104c63f194bf0d8902de1d989408113001c401402391a60fc2006c023001a027c0a48089011e0efc0df81b9077a07140c581af06420ab412e869501da1c6c18886cf0ee6084c0f580b7151604c415d917e835f027c048808f001a06e401183bd038a1cfc12183070c821b3c3fe87e704ba06bc3d6865d25be1c440eb430783720c440114243a8a6090a04fc1c50372027a17bc02106a50b960068023038a1612156c61f04ba56b2143c61f2b59097625f8243935616ea111c223048647ac1aa92328487) (ReplayFast.packedGroup 6 0x3b2c1b791d485cb0b9401c836124150b9676c83551dc50b2616491e685c73aac1b091568593483c1b08ee681b7036c5f442c1a2a20d0c8af421b84360d0c1b38ed08437476c1ce8ede80db01b41a1821a8427192c109801926250af618483c885670acc76391bb06ce0cac8d6944f23910ade15e82b7073a0e6c76142bda32e3afc1f491b0856f3aec195919a85673b1c8d0839d23750ab6829839d208d0a9e0a391e4853b3bc41b39218852b0a541a183671dad0a56770839d23c10a461cd83e91dd10a1e91c839d1de909ee1cd83e91dcd09d63ee945a84b351444ee85ba815b02b43034241ae160d24bd786ca844f312410c8cac842b016c0b3814c82af17cc13d81568427193423484e283f70f141468cca83db4964195923683d307a48fc9237073a3bca0f4c1e923da0e5476b41e9857200e477641c987b248d20e2c6a316e10706b8586ca8373472c2a4812a810b016ca458084835b047c0e0419f834606940c6903c806300c48a69165073a3ab20c9c2af0c5a0b5438a416d8012013a0add4bf1286226c1d99356827f057c8a3412581d206e208ed1b1232e0d748d140738b9a01ca07dc125023a002407d412583da007c3ae87f70f2a0fec180878907320c9443a928911f2183208ec11d0eba04943ac411d803e078c08e41359dda0d8490a41258fee1e1430e879503da54ca08ec029009d046e179960882330e6415e40c983a2401a044c08906a64d341c4801f120a2f1c8538bbf295a24a4944949f1771022600f8089214e2efa044c08907a6007a044c0dd01122d64064811881132e6ca658b6d07ea022420c8261177252fc3958213127624fc4a180d9102a21b444d81df056e4d5c214835117190466a658b6d003e03746a08089024e03645dc82130231022600f80dd1a82532c5b6808906d504660448b58821b14941a989e3173504161ec946a81ff144c28a8fa481f7078c02740e182361d4417740d58cba503cb144033ab4600ca031c40b04120352019c0530fd6018c02980e101ee177407f8033038a0414985821f01f65a8c0338a2700d616fc08e85712dd628dc8db4105806603fc07085dd00c6014c07b821f020a024cbc780412b225a0c08e8005046643d2082c06500ce089c0358570806703842ee806300a603dc019815b04c6041408680932d465e3c5028297264a501c1ec82cc821b00cc0ad826300ca183a082c26328a2121c24296a32f1e0a5c14d83d926224b8207fc053078d018e02980e10bba03fc1e38063023a066c0d481fb1c9903fe07085dd00a64a7c06e40e181fe038402983c7022e047475f410386324d1a07fc053043d038607b8053013502bebd7816c80c7047408281171cb1014e02985df00a6018c94f9503015e4a94b7a80f72b3205dcafc959b07b20f8c1f296f12ee201941828055001a025cbd083110e260a74b75876503d20b7c6188c2f0a5e46da057c0af0bbe014a057c0af00c6014c95296f501ee4a7c07087ff2f420f04205959902ee566c1f197bf2de25cc2070c0530e2618f42fd8618815f014c041c5df25d5018eb7a95f902b501869c98f4a80af3d447b887c11eed015630f856329ee04fc3034053adea57e4477403385ea0be41758bf0806300c41ca8039229500c675382b91d55000607f907d000239dc01183950009008e01880011cee03fc83e81ab004500c60008e7701fe41f4029805500ae40ac8309079006241d422c907f0f6a0182018c0011cee015c83c8053205603fc83e87b900c1008e0008e7701fe41f4031907f0046421c3dc87b120ea42140708031006641dc25e845f000a41e484688b510560962019c03109ca018c83f80ff20fa008c84387b1210a19fc0008e7708a200cc00280af01ee020c41388d308721cfc0cf40af81c2013c00081191ced00c607080011cee0374002827500c641fc0008e77006241e425e9077000a02bc815803301c203fc83e8023210e1ec484287b920ea03dc00480831052238421f82e30ad653447dd40e180c641fc01180e120f212f483b80050206037418880af800239dc01980ff20fa008c84387b920ea06d47dd8577015d040e031907f097a1a8c31080ff211220bc1e7850481c3000473b80310fce0372011c06320fe1a840008e7701fe41f4070802320ea1efc12090852112418433f877528e6007408684bd28a20a44081837f06f603943fc9425216e266419f8286821b018c83f80ff20fa008c83a90890f7e4214a3980052902420c1d980011cee41e409280310566144c3ff8b94804742240008e77021a41e401880dd09ca018c83f81250d0251bc002873f0ec60ab484188af0a26008a092c00101fe1342086c06320fe000473b80ff20fa12f483b810d210a508c2ba88a511c210fa086c06320fe12f4a398103021a071441b410da8e6187cad681c5067a2662081c06320fe19fc0008e77097a41dc019800501fe41f4092856b015f10fc471882b0529018e00080ff20fa1ad43e087b520ea421c05780ff0d6a000407e40618b6e421a000c00101fe41f410a806103920434265907f01fe41f43dd87b5210a221c8434061800203fc83e81ad20e900060e4810d099641fc07f907d0582018481581c9021a12fc83c84cb20fe001407f907d001a000406e906109ca018c08187bb210a1ed484383791e1901860e4810d097e41e4265907f0d26)) (q (ReplayFast.packedGroup 6 0x193432a87690d9606f42be80c7069603743bf8797120617644998e81103a0694418408b8012009c027808b023e5022045c027009e002405b802501f6109435392850052007cb6584052b460c74099812701ce03e404587651486044436883ed28be01fc046832f010a0ee42f5826901ad04462c6824512a103ee013804f064a0b54398408b81f2009c027812701ce02dc0128009084a5b2c20295a3063a04cc0d7811101ba022ca7489291102035c07d86d107da023417f8119304e0ee40b28325131e1aca08cd5b9223103ee3cd897c81af035c437408b81f6022a088c6290da217fc4f6408b804e013cad181af01ae022a07dc0f9004e013c09380e701b2002421296cb080a568c18e8133035e532c27286f501ba022c3a288bb09b61e9c20d862f04321caca5c812509d602346a386d081f3009c0278029003e049c07380092996585c36c864d0caa1b5c3b486cb011a06f206bc027009e532c19b83210cc102de013804f00124a1421294cb066602dc093812b2c2e19349ae40b7804e013ca6595e72c5e504c17c402580121094013804f0d4e5b2cad1831d0052007c09994cb0002609ca048181097201fc012812b2a0e358c1d3857d0eca03744b080b509ce0bbc19b96a90cc102d687082371d4d022e39886f510dd0096013804f0052007c25c807f01ce568c004831d0266047c012803d056a08e4ab193150ec6048404580b51fba074479b40b58a260b02045c027009e568ca658820801302d4013804f2996022c0c980b7041a00040b98009041502dead18027009e532c05a81f90452035c08880b681af009c02795a3025604a40b884b9008a057c163408b816a009c02780d7030a022c03f894681af02d4013804f299619b4ad181af0c3a23d40b9959907b20f8c07c80d706761384a6087e281af0b7406b835b148d03e6013804f2b4606bc42780f929861e4206bc2dd138d02dead1815f016e02d4013804f062617840c2808b056502d6ad183c711da009c02794cb016a079445b82dd027d02d6ad183c711da009c0278029003e532c48b80d702be32cc05a40d7ab46009c02794cb122e23b41e388cd016b057c87f40a9a68e01fe02085f680a31d143c386fc804f01440f195f9004d014610e87ea804f009c39f95a30eba0144306807f2e721e5203fc07f0c1a009cad1875d01ba1fbc45b821905be5a3a03fc7eb084a009cad1873f00a21d7406e88c7016a02a409d81dd12ae01fc4c883090f4e14c42d88f4281531e5430680272b461cfc02897390eb9009e0f180a9004e0c54ad180fb01ba18941fd875d0c1a276c00f841d11f224ec06b88c710020c0406e870f0231035e0f180a90c1a568c3ae801f11f224fc48a80270602107406b83fb1276205494588770e3e0374958811b0eb21b7c13c840913b21dfcaa540a9abf2035a013c22b03c603dc1a780a9004e1f6a054c34f01521f4417e40a9869e08ac05487d903c65b2c3ac434f84561e440f195f90f290cf60d589ce824b0edc09287f281f303e458b8cd500a64a9464c96f518661e9c47340f999aa1fc49528c99299630cc19e88e9131a23dc0488ccd0c120dcc0948cdf01ce18bc2a186ef18e62fb406280f8867b1fc42ef85550fe101863dd8060851b0a3417a8352864f0cc41948eaa855f3abc8b3839522e10a6691e91eb07aa48ca142c395057239ec1198e9284e30c9c05e80da840f0e541b182b91d91061e8d382d9232904d63b482850e79038e14a813481bf013c05c83530ffe53cc05c8353009e1ffc21294910d4e0d6205cc0550166013cc1381652bf2568c06e8b07075a429c59940b38806555c4988915118224a446292890dd2186c26d852d0e3e18bc05c83ff297e253ca8a87550a3a02cc1ae805d01be51d4208405580aa568c5824055830e2bdc07180dd072e0c0402a8b130282013c48294fd1661061e02a8b13009e511458280e301ba2414598982702ca0eb48538b2a81c70154afc8b1280ab038c57b804f2b462c141c982071662079406e95992b3605dc2ef96f5030e0f641f183e52de25dc402a94c31655081ead18b0501c62bdc1038aeb2dea0a92071c04f03ca03749528b0501c6177cb7a9503069e2baa071cb3103ca03749528b05073e038c1388187adea061c1574207809e11241d5835329c22b620ecc1d915aa0cf41038ab905322b7402792a52dea2b6c5698ad1089252fc1a9893b0ff24a2c72b8ae2869f11241a9420783b2081a19ec04f067a524456e433d83b22b5419e8ae32f4a52bc49492892b462b4ca4f8ada867b076456a833d29e2013a0ecc1d915c61094204956d009d076614c8add2b4657e4c138ad303b22ae219ec1e515710cee42f830109c10cdead18852864b532c3184321a97e24fc436872b08ce1c9a18ed4cb0e81049649e881902490bc617882b907aa459a178d14b0652453a0bfc429096e0bc40ee80e702fe00941d3421dab46087218cc349143e053214cd0a7009d02b605682988613231c3fb875d0c1a5284b6f42c98f2a080c46342af96522cc44e38aea8437086c1644009a99619b415780f700121f3437b83fd108d0026a6580090406173c270877b138e4a9447a4307a3f6377491c42f98ed2075c00f42f5875e0f44112428389da0a0c06d42f3a32e46bc01c8ebe85c70b8c8a54135826a47b2175c0e907622b22172c2e523c6) (q (ReplayFast.packedGroup 6 0x70a0e7c1cf06c60ae48ec41cf839e479200cc0110032025a0f5d1b107aa46ba0e7c3552419070e111836d07aa475200fc141048a05040f581c3098a121c00f82890d31007e0a0811b03d6070c26281cf003e1a620e7c1c30d4607ac36180a50282046c3b1826d003a13140e781cd2b4616dca28830d068200920f5c1c30d461b2c0e1814103d60034035970b012255ca0f5c1c32b46050434094510d0600c60188d63050a3a020e1c14104c205dc2dd41bf8276083c00889a0836b0f141e6835282c30354961415982b20154112853b199505660ac83530a5a2c520acc5470a5e336209ec299027a0ca41cd91f482a3526c30340b585e602d41ce81ea816b3aec1ca9198815f442c11e8ed6814b050408d81a101ae035405781a100a202d405280d50282046c130805b012206fc0d982730b763c8c356806b03b608c4182815100aa46dc0ac8161036a13a49c98f4d0f763d2a0dac17321e608fc8cd41738f7e1ef48f7416180ae13a48fe91f50f82467a0acd1b7156605649c984e922a5054602991b702b24dea0a5c1b3037e0504048803d1322076c1d4977102c102d605a80bf801a07ea05ac1410d3102be3b28a19105d02960258fbe803f0eec0e1826104b206d42dd848705120ce40a58151077e06fc1398a01040a1b3c100805b105e007c6b180a51c9a0a6c02a85792f42008c4b184e90169029606980a52505024604880bf02e6044406b822b001a2dc435680ae82e7512405f414f85e245c2063c00716e102fe05f8205001a024411581110372035c111814f02e6031a0a7d1a5235e0d0c8cc40c78372053c063811a829f45648b283432299031e111842f018e053a111c22323c6475c1b291ee8447088c905835d2459088e1a1839b242d031e49280c7048e08ec1118985221e0d0c5184223800a0d0c85440c7a3c6475c8f9851319aa1e14123823b0446427488297af13a102fe102800d012202fc063836306da0d5411581b923ca452c0b9842f07620e8cad18c9880134bec004425d84ba00220a4c1490011083e10780088107020c004429785460022147c7e700110a369ca800883e307c4004427986fa0022139c31100110806100800884d325c40044265882e0022130c9ab0011096e1e78008848b350c0044239a9de0022115c981001108a64828008843b29640044219aa060022106c5f90011082e2458008840b4a7c004420393aa00220fdc983001107e6485800883ab350400441bda7b600220d7d291001106ae97f8008834b554c00441a1aa0a00220c9d491001106169e4800882e7249c0044171924200220b6c79f001105ae43f800882c7175c004415f8bca00220a0c5df001104fe2ee80088277187c00441318bd20022097c7f9001104963ff800882431ff4004411b8c82002208cc63f0011044631d800881f718e400440f98c6e002206bc623001103563108008818f002405f929f001a02444c0863b0c46031c15c81b90f7e1ee411192132b465baa063c009037247548a48329085e476449380c707720ec466640c787623352060c1fb044a0ee466c40bf80124a7c0068091017e26048d181b90572465205fc009253e02441b183550012003404889810372465a042c0850111001e22a8007143102de35193f5069a0b3a042c08503ee0304ad1821f078e0b8489c408b8012429c31089d510fe142c03f9526810b002406e862113aa0f140fb8b950182568c2248b8680ef0024310869f0cf501468538008809f00cc55c82e9158100a6822904b06ba414a013c2f5051a0152012c0270002009453240279346094c1b84025846a0934747401fa4ee05aa004c009084a5664013804f003e009410695a3035e187420194cb0052217c19d84e1117622dc1018141083a000417d887510fa0cb440e8273106100a600484252b32009c027801f004a0834ad1831d083e01dc01482c902c6231a014c07704320024a0480d9004e013c00f8025041a568c18e83a100a20c043e682d502c608141f78027009e00a40049409304e060425c807f2b460c7487090e500ee0e840d7861d080621a4435884310b6021418187d504b502160ea8f2b0342047c7474051804e013c004982702ca009400f95a3035e100c1af888310ee205413080510f9901de013804f003e009410695a3299601dc42f800105aa1d12012c01f0b4e002200fc027009e0024045802504ca007c09781bc803f00941f583e7011600242128027009e1a9c014801f2d961014ad1831d02661d94384828f14da04ac05b807f0be20234042858b0bd502de012808b001209940de4025811600242128027009e1a9c94284052b460c74014801f02660ccc53b8297004a1d9406280bf02221b42045c027009e532c045812b018e50ac05b40c781aa02dead18027009e002418e808b016e00949428685084a517cb65812b0252039c09984050da2031c06e80f91d0203ec6b180d70772609c0b285d9004e013c05b95a300120c740459285084a101434283ed065e1c64095812901ce04cc36880c701ae5b2c06e82ff0162009407d81af0c3a532c08c883102861fd43f187a70c5e0da208cc027009e568c0d794cb02da21044259289126a04c499a895c81f306940d58a4081ab009c0278029003e022c09480e700121014a6584250256035405880b72d96568c18e81af0c3a05b41f396170db2) (ReplayFast.packedGroup 6 0x1ad49fa8936815702ac1958331245e0cac0b1805904a20012055c32b23cd029e053836507363fe2053d00306863ff204fc3c915c21be47f683651fd502460609166811f488c1958ee080c30ed41d28c968073049408d40078072001c02880608073001c0958111027603548e540078186001c047809100b5001e04f805b000e023c01c91651f5648b408f91890236081491880030e9202f201cc05b000e023c05580a7023e046c1028038814f3ebc1cd8fa68073000c11880bc800f03ac01c821701b2030c04f86a9059e031c05380ab0552023c088820500a2035c00397af0b3e04f462d878518c503ae061865b0f66027a05ec0bd0449031e0618039014e459411f922c814f0364094808f01230244053403981b2031c0758039025a0ae41948363220e5124880412d8072440c1ea8355222e51248864039825a440c01c8e96825b0ae41ca8e9281d704a404893852659031e06389f3018e03ac1cd812d27ea4472096c0d9018e512409440eb818e4fd488240c7813e030e04786cc8157053c1cd914c811f030c12d811b0eca0a3406380dd01d202ac0e2808e818f098445040c38222046c02d809f00d6035400180c28157096c146811b024a09840c59449015608aca6c81268157062c01d838d0b75029e0748084814b41241a19054800700bc09680f90006029405393fe814b000c09685af0156000c0969349014a24b409c40ab800604b407c802f0022526c9ff40a5800604b407c802f0eca02940b193ff2f8e03bc05393490022526a052c0030b5e04b2001c003014a0372001c0c70156049409680f90eca000c0be80ef031600bca6581db01d6568c05380e72dce005401f956b078e16520c3d14b229e0d948a4417d805e029c419417b82f6402a0bcc365208d031e0558765000604b401780f9018d057e7378e6d073639c20a8cef905223b52063c18b03b60774215807107b603ba001c0ab024a04b441680032f8e27f40af859303ba031c21497c5038d031e9dd81dc8183455c1ae914a815704b4055814101b902ae366818b025a02ac06380f9005e026c07797c7125a162400881508157031c09680f9005e05e40b980ef014e5b9c0b181412dba076c096814101ba058c4e080f9005e029cb738173018e05e4077806501560054c13803f018205f415e83c90fca102c38b40c1825a609c0a080dd03ca0302055c173018e04b40bc80ef00ca05040088098814f029c055949a818f031c017812d01f201c60ed81dd00e210aca0c8832825b04b40c381250242286436681b30f66016a0d9c187024a1b340e54187830e1b3405281b3025a026c02d41cb825a027a0c3c1b3025a1d940c3809f08f2070e02b809a837f078c02a41b3825a06cc3b2812f030e024406e809f00d601441308b7127ea5224adf85bd01220604ad196dd026e0f1c01f83f2836704b4003817316e2027a096c12d0d0e22344fe81b3030e06fc090843514261c5a0dfc9fd030e5f1c09d818504c209d20c3c765030d06cea2589fd029906460f18792830f016c02897c682fb0644161817ba0020d747fd417980fe24b20b9c7650d9900b60b9802f0ac604ec303821308e600b400781be82e73e34237854908e2192cafb80fc8297051c15591e2817f04ec2ce409f839e088a04bc2e5040e023e172808f1d9a0d0c76d408f85ca0d9c1ce91d68033027c0a0809100325bd4acd817b01e90186102854880af0504048818b001a05f411d80a504b60a3404b86b5017e015c00c839b2ae60f54ba781c303d6072c80485b70401015e02b81410d6a133c08880d70bfe046c028800d237246dc2db871b25fa072c346818702f2287202bc1410222035c12d80a5051a0984028800d01221aec02b80550606139c047814101224a949ec959b2dd60b5ca054057811e1ad40a0809102264a949ec959b2dd60b5c0308056824757e410640bf812e08ec0be80bf0282023c12d80a5051a0034048959b05ae048c0b98113029505ce8cb87c123c5052e02a80bd0f82055a091cf470f823d5205fc31f012f05f405f809723b2048c84f800d2336050408880d70bfe046c028814b0b6e072c0b991fd0e36061c0bc8235220d05e60a0800d03961af40bc9684829705048f7800d0296466a091c14123de00348cd81230b6e052e3dc91fe82470504006919b039648940b991fc812f050411d82610122052c01f9449012e048c2dc414ba8920504130817d001a16e42dd919521320e0c11a9100817f050411d817d04c2096405f84c52d59048eafd8683003e0524a3740bf811e050412d80a5051a01440068091099e121405f814b3046568c0fd959b244a0b5c0d9812309ce0c1a0d9c055044e044c9169117036648f2113cf2f1eda3ddc0d9c575044d052e04785a2817f02fc0d982732b46050408880d700a25bac0a542598282098430c423b801a05040bd959a84030aec0e887b71ee5061e19f87e082fb0144020817d0d1e08020bec141012208ec16c817d215642a41028a1f0f7642ba0bec141012208ec228800d02fa46940c38205143e1eec8d5417d85b20504048823b008209640be809700d209b20bec25905b20504048823b04ba09840be89dd04db08d488842598f820504048823b05b2485c1028a1f0f7a486a11dc04100d612fc04b42318ea61d44928422b853609c2107c5bf0d4215c20e7c1cf0652)))) (q (q (ReplayFast.packedGroup 6 0xb3c99286a5084e0b4202dc0d514f214240d9805382e60462026c0d50cfa142453c804d00d20b3c02989250231014e3618076809b00ec0d980988063033c03b401d81aa007493e86fb0d8d006e06a84dd24fa579c0b54015851e00c400a804d00364fd4043817b2d690136035803f0131005600d8015006205049fa817b0b2900c600a85af304d005600a801b08f2001c0e1805a80371a8c3658683002a1a8c1a6944927ea00c40a086cd043a0094b6783c6802b513c0a993f501aa00540038685106613e4095401582a64fd4342801509ee22340c2801b263e016200dd3f502a61a1406a95070cee01ec6f58267022a0d4c0068083286e20cc027813101023a0a00ac15327ea00543b481d700a64fd40a996b5009a01644de850f035d00569fa81532d6a1a14354845b231201d472a80150c9a11a434795070cee01ec0848353001a1dbc09283c707921cf409a88490b5a013c0ec817105d2055200ac45b001e006c9fa81530d0a11d400a931e830b1a1c0f94131826205c41948257141d04c609882ae82e33a64098917082a701ac0a9407b8cee541c6f587531221014ea83835300f6014a0a9c4bf0082026604380988003054cc078001049a093c757415382a639e400082572121054e0a98ec304963a920a9c2490645025e268809682630c9c756832b22c9044e8968318810f0504afc800d030a035c0d04019803257e400681310489015e0a08057047211e4517406180c207540a980610332021c66a8171001a140a043c1990316054c0898087027e067c1c883a502e20c2a0cfc143010e170c030800d18f2067c66d8d0102e2051c7ff815d066a4e7a0cfc1430f0a52b441e892f11b2160c1cd91bb249a5344807419983ca044a0c5c06101ae04620a9c0610325044e0068061020f075406e4087823601860438125001a018406e8b9501aa01440888bb50b861e1472b892f1032568c1a3952d170d0186043812503ca0144ad1840319aa325c03096e2810f04bc092800d1776079466d4043833240ec19e90c90332067c7da803d0086021c08381131f0e3c6403282d6810f09840cc819f1f6a010c02881c7067a062c0a985bb03820f7c2748f18808701440e3833d219203a40c580f7010e098410185bb289217fc24284bf033e06647da9031207640e481f815d0ea60c0c78c804324de08fc81741c7851e03a20e0d0c90dd6066481c41bb8a9202fe0b180be805b016c01680fc83671334102413d85360e3c09e41a59bd63a0a0c3c00d051e03720b7c5191f410526289851b1f45020e092876c803f0b4c0b78922801b09640988261001a020cb56847900ad00361478051026200340bb8273254a007c367805b13f611da00fc149003e0f02091c12301ba061c11481c0830f06cc0f181bb030e0d4c0d281c183ca05620ddc05503c606ce06e81238246009a0d2c54701722ce20c3c52d0a5e0d4a0bed21524460e6c8f041798052063405341619dae0cac900412d832e0ada08ed05507364162014c029025a047482140a5814a413a096c39b0686413208ec1790051027e0178832802b137426f801d09120052048c13f007101b608e806d23460cac8d3406d86ea0d9c8d8404b831201b49fb85af011e16ac017806d02c6012c23881610199012e07c85af028200bc048810300da4fdc0b1805927fe061c025860328120694726829b05260d4c0ec9265089d012e025812d013e08a40b88e4d02f9061e27b97c682fb1c6c57f82f70485027e10f809f021627e2096c04b00b25f5c1a4844b08da13dc0fa812d043e042c1c781d8825b08a421284052fa9024603681630121040e03693f702c604ac048c5ab239600bc27f406d84de05f40dd838d285e00fc0c380dd299616bc04880a70346040caee8a43025a01b41cd83652131061e0dd85af030e0874ad18138830f06ec1c685af02fa532ca1780a7007e02140d181032bba290c18f806c82f7568c1e340a7814e05ea0bed32f04dd057e0af82ad07d20cac822414f878e087c159408f82fa023c0a783671df905f6920921506ea3bb20a7c365011d047675f8ebd06ca3b0a081c103023904ee8f08365240104e61e3821f02760472060c0c105c5024609c8090829b13ac14080da827b055c06d413b878e087c0814139830e0d0c1cd915a825b092c036410382060d0c1cd91a6821f19d435281c080ff01fc23a4103a3360d948ca40c384a6091c73d40c181820d0c1ce8ea881833a9c1b39148815704fc36640a98152030405580c3241e0dbc91740c3818202ac1ca829c8153030c055821b02063e3406a9347008e142c302804b00b20304054812d06ce3d6c08780ea825b3d940e8900c8207040c060836706de058c9174103818202ac907839502c60a72075c29b04be0762054c0a9025601fc2c484ff266d0306055821b01863b7c7738363053a05a469b80eb0182011c08140eb8156086c0618edf1dce0d8c14e80c782c63e32061c0ab01863b7c77383651de9030e061832b06ce4872061d23906ea483a060ce5303a239a205ec2bf0299014e044805306a502ae05e80ab04f60a1a05ec6a308ae0d340ed40ab815602f49fa80c1224a08f48bd40c181824c540078051268d03069fa80ab017a47ec88480c10d0608dc85040c18d461b2a05ec0ab1da2513c77a40ab81563b4405e8ef106523b9a05ec16300b2) (q (ReplayFast.packedGroup 6 0x7400880e30022001c3668125003a021cad1817b043e07fa008c1c5000f001c025801d010e007c0028011010a0374092801316e204e400d85672efd004e0088087002a0372008c007003e001407c802f0096007400980110051004e003800501f200bc009801180d616a404c93130c0e004432b801b04a9004e0c68007010e004c0b1801d2dba029a00fc0070096058c00e808702be04a40779189003e02140ca812d031a0094114831f1dca399c7578ef729a21d2c0a880ed288a0ce4a2881a4804b0074003804b02be021c042817b0259007e00e80ef02524624095800703621da407c800309f6027a00ec007003a058c0dc401d809a01fc327801a802f142409e400f80c2003c8d181492369003e07f816f2351001608d813f001216bc00b80050686021c2d8800f003a4cb4889401d801216bc0028017068611440be8679216208cc8b1400f801216bc00b8451000a0d0c0be803b003e003c7af4017800a00242d78017003a04ea00bc01d001216bc0028025002e03dc8f091551f52017428a80370aae233c9a785b109061a6c90440378e7e1d2c9689206804b00141dc806105150016002801d23d9001600485af0012019c00291bb0c8e20d401d900f03a23daa002c009242a0d749208679000a091c8b7401783260024116808704ca022c06e85b1002e0e6c1a192231ebe003c0d1801f2676401a00bc193001208b4132808b0a923d64004806703a2014a007c45102361334004800f0686019c41a80c8801f46b41a191a08013003c00480370082462401e8087001201041328007023e022c06e803700d6009400b86cd031a20e47ff900f07364072020c009006e01ac093803b013100f6a24876c806f021c0048017032600dc0838007010e063401e9006806f064c0038087004a002400b81d501ba06340cb8037014e00f6b8f8838806f001c366804100ca014c1a1900f007a00da029c8391ffd0106093803b00c200dc1a185151f5100de0c98007010e403c8dd971f0c8d0096004801d832607542a4400f8012026c02b8009806e003c35a808f00120094776839b1dae1ad404785ad1e0e4c4ca06801c804b0fa419591ed0b5a493c3d795f52499002600786b5011e00dc01786ad004a0fa419591ed249e002451f40258d6a023c356802f1dda3c1c1cd8ed7001200763d78f048013192c32b85932b3e1e5c23780d7001213dc419400f806e003c7768efd003a1a8c00a80c7052900760078efd03aa3bb400e8ee1069a003c77e86cd004a1d7c7808eed00823972012c00f1dfa0754776801d1dc2014c76b80a909ce00948c4810102520152012c00f1dfa1dac366401d88f2014c14a40158cae006a007c037005e0094920805f02d2063c14b8069001e195c00a400f801e23ac0c9822f003a1702034c6812651017e01b814101c61a8c04080dd0036193c3654025804a017c071839d27ea02bc8aa405f83aa014a020c51900c100961ce8161011e064c02c90d327ea009201bc1e9006e010402f9241072a3bf202fc33106523bb2020c1e9006e07b47794037832603ec06a8f8c804b08dc8954017a0aa005c8248269004a00dc827836306ce415c739814100b500de0128269002e4124007d315001e064c9a3402584d2005c824905906560d941948e73209e415c9f685ad20ba1ebc82f401780be005c01284cd03e213142dd402580d2017c15c804120ad005e01b8025002d00de82c8f1b00e240da012d0590ea640da00bc11d20b2009402f8017060a01d200bc02500be4164338811d09ca10e446892f7082a00dc7db9059002e01d67c48221209e130c08d40178076047c03280a3002e03d2012c11d004a03dc08e805f0236130c0918061209e14541828f8880e31d4c08a830280d3046c02f845100d20474a2480a480d340dc07b84c3099a413c82c88e50ea63e24181811f1e35017e73982690739014e0c98f8c8083050404d40318b5e01c2015c0df161d009609f81aa803f0e4401f803d02820274081821f15c2043c0e4941e803b5fa4319401b840a04fc00ac01d0036021c00a804b304e568c10f83c700d90076055821d0156007400d8015003e249434f944d01c5007e055801d0056513435086a502c605a400f80410036021c01283c7057a06240f0402b8156007403080410036021c00a80c100a6084401580a900be00c41e3837708b21702029c0c11ac6014c1b3839d047a4402029c0531cfa08cc74a40538a260d0c769403183fe00c40618247000a0d0c73e40418156010400d80d5003a02a43b2811880831b7c00a80ab0d06058c00e805926521424146805f008a137c06685c0803b131c00e40318492094c00280e12115006e06a80870036080c04d401b810e005406a8111003604fc042816300261b34b6e804b0cca01040bc401b810e03540188015043a006c00995a3030602640f780410a12014c09c401b843a0354088817f099a1324b0e83c711be165400d935d2f96192c9e0401d8d821b0c00e403180f601d403b8041010e00c4147809905ce020c03481a70b29020e0208013000e02644df893902c6503408296dd00b20af203dc087051e026a03ad4cb084601dc0208015010e026c2d280932dae132403a8067059616fa03bc015010e00c40ba813f099d01d609281d2806300c402dc4cb05b2026c026c163000d00c6026803100b6) (ReplayFast.packedGroup 6 0x1e9c00e4023800a000406b813f01f60034005801b01ba01440aa840d00aa2c5c3098b150c5e0d4c38f84db259a24ec49e893f117e21cc40c881b0aba001c23c85b90046082c3bf83b70f89008e00080050016015430983530e3e1b7c4e095cb068a15bc92f401f800a0004006800b00aa007c1a9401b800a006a00fc0b3162900360068005085a006e0a08244801b0a94005c2050016058c0a0813f2b4607940028001085a07f41a98ac7157e5c84a53800c8017568c0054019800257e44fc80012bf22bfc38d815d2035002e0058001000a57e41a98019157e2c1c38f828f0042004404d801b01024b7c77b401981aa080ca048229304e0004002802f083a059406c95f901aa0d4c0288019003e136430393ff04c100660008018803f001400081b50d91006659c8019158d0036002800106a600843d382eb0f8d002e002800101aa0d4c580828f003e08e458a88f90c5e24fc436817710ae076c0068ae901b20e444fb880315aa008418b800a803f00140008b01051e2b040288b1705560d4c58a88f9127a2064002800116020d4c0fe80210e4900661d68b32802f0014401401581ae1c02009c16329ed00360a0800c80230014366400f8002004a006c01903990016002800d002d0016016800d02f6000400a812f001e2274483801f02da008c0068187076e0094069805510ae1c8c002815702ce04fc0894005800a0f74007889d10ae10ac3b08010800b0004097801f02da00340c38023076e1c8c00a800f113a241c01280d300aa215c002864f0c9600a40ab876127f61942014d45702ce5ee41a44005800204bc00f816d001a061c01183b70e460054007889d120e009442b8005001e00a413582c52b0900a6007842b2c52033c008c01105990096000800f01e210ac0068263004a1c8c104840b019658a43cb96f6804b003c00683c700c60f22008c01f027e0624a2880108047007c0f18186802b0a3c00f40118002001400f800d255e03f2002c02d001e10ac3b180052b465144970800d003e087c1e384c509820a3c4c881870352012401840058002007c36186c107ae0184007800d004a00b43b18765000a0f1c1e488490052005400880390066008c01d96d700b618a401b91691e6e0a0c8a540378a5e036c01b825e8077018400f802d0ec61d9400680050792003c36186c107ae0f1c4248029002a00940088e4d007300040ec80eb06ae00de289803700723de413f8f2680730a0413e90d4806f02ec01140118002003453c93c5012d001600f813f000200b43b2800f004a03cc006820501ba0044002978f006d0016012800f01e60814008800d01ba00140168765012e204401bc29b076e00c2008c001001a29e4bb18011012d00160168763001e10ac00f86c30d824b84166801501ca0014102803180021d94069838f00620762002c00f001a2b8410f80d1000900c63b2800d0216016c09e402d823600a609f801e804b241c007401f8002007c006809b004a081401640258002007c08d8261001a026c0078763016e025cc30944c803f00040128163001a026c007842b03ba568c02583c7043e07fc7c697e901aa042c00f8118804b003c2d78856801f00340078017824a14e2007c001002e003c006820501ba06fc0c885ef00c1005e000800f001a078c09f802f01ba026c06a801b2b4600c43278657078e087c365806c801f003c09f8001002e086401281e5002d009616d81bd162e050c3c28073003b568c580400f8002005c006809b005e00740978025001e058c07c81dd2b4600c41f083d9078e087c0ff81e70e45003e01280290002003404d80372d9e0f1c10f800f016900de000800d013601bc01b8039043e083ca2780b480730e2c18d87ab05da513405a40378002003404d83c7079210a44d987ab289a0d3404b4029804a568c000800d01360f1c10f819d033603a41958ec0804b000400f800d013606241e3821f004a02d2007c763289e003a012c00d040a06f405e8214803f0004097800d0136058c2d7804b2b4606041e3821f03fe1c8c9c1805904810076000800d013600240c4814e802f00040068ac115760fd416e815b00c1004e3b380948023011c1c2400789b621c2002d7f92c820b32000c01d2996001400087390122001a000c007000204fc008812b003e0314002801303ee502400b80d7010e0374a65800702da568c01c843b1d0208946b185cd1a1e32e468d8c0f0a2e1bba00fc2b100090046002940901ce609c2c0800680030014a0480e7304e001c2c08133304e021c06e94cb025615f413b801300225774add8000802704aca0480e7304e01140664011802208f4124906c80233a1c1198e9e800b004404380dd2b460014009801f067a087cae64013800a091439f81db03ba568c08d8017010e0374003816d01ee023408f821f078e010c0098f4b004a3efc3b29199060646f2012cf4b22760f2c0a691be800b568c12280170bf6021c06e94cb000e05b40c081830542007c10f802500f20234b6e84b9026e049c0ef93bf01620f84b8a97890b2a51240024025825206b4095401f810e0f1a00ec0d5002f080c0034015a6ee515c04b4013800e023404391af2766010c028933a802304fc0034005800a04943b1808707922b840074007800e1b340088005024a1d9400e80872b46060c0bd821f013200fc01d80168023))) (q (ReplayFast.packedGroup 4 0x14000800d02c6002c1a980210012000c36680050002002c013800700aa0d4c91c86e9061e2cfc00982a6801300340b180090b620014000835300421b340008007001649b400c87a7288a00aa006c001000a001c00595f901ba0d4c00680e90d9a008492c400d800a0004003800b2bf20d4c001800d002a02a405f80b9167d00560008005001601541a986e900a22cfa006c001000a002c0018027000e57e406e805506a615ac006830f0042052c009c00700163e3414f8018801b00040058055028e001cafc80dd055602a40dd91f0800f000400580550c360014000800b00aa0d4c0068b150e3e18bc00e893f1036253c003805d08f224f440c88851276235c00d80dd002a007c16d87cb01ae2bd44ad80230dda1b9c3708ad5081e009458b856304f207e400987a102ca02b4209838112b22c02012c1450a56157c54e86b700f9008e0028001001601541a9800d162a1c7c317801d127e206c4a7800700ba245449d88bf09b605644ad8345036e1d5401a80a106ba19c454e88ad25ee204c2b08420803b0014000800d06a64a5c47c84132b422c0200ac0050002003458a800b00aa0d4c00a80b305b500560028001001600340288b17162a0d4c38f8159081a00740008005001601541a98021028e00548f292d123d10076000800d0046) (q (ReplayFast.packedGroup 2 0x3c7724013802604fc0088013027e012cc134013801257e410280dc800b0014044400180020014086400d8002013a001c3af0005002e00282448013078c0014007822e000e0028001000e000c09080091672002c02a83532812036437995a3161d00260008005000e002c05c83528007046c09f80070452) (ReplayFast.packedGroup 1 0x4009800a80030504000800901b9000614780130016004c004801102820014010800301ba490400b916700020034003889d0e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36129 : (runProg 6 (evenMask 217) (s36129,get4 s36129 0) p36129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3311 u124 124) u127 127),(R Z7257 u104 104),(R u1 Z3 1)⟩,⟨Z883,Z4426,(R Z7758 u64 64),Z883⟩,⟨(R u29 Z1509 29),Z5474,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R Z6568 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3572,(R Z7507 u88 88),(R u20 Z161 20)⟩,⟨Z1111,Z4616,Z1111,Z1111⟩,⟨(R Z1789 u43 43),Z5620,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2551 113),Z6799,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z359,Z3774,Z7588,Z359⟩,⟨(R u29 Z1255 29),Z4838,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z5794 u103 103),Z1969,Z1969⟩,⟨Z2772,(R Z6880 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4044,(R Z7676 u88 88),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1405,Z4991,Z1405,Z1405⟩,⟨Z2159,Z6212,Z2159,Z2159⟩,⟨(R u60 Z2947 60),Z7031,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,Z7285,(R u65 Z28 65)⟩,⟨Z962,Z4486,Z7785,Z962⟩,⟨(R u93 Z1580 93),Z5522,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6632,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3633,Z7526,(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),Z4666,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1828,Z5663,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6815,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3861,Z7614,(R (R Z400 u80 80) u88 88)⟩,⟨Z1328,(R Z4860 u103 103),Z1328,Z1328⟩,⟨Z2000,Z5960,Z2000,Z2000⟩,⟨(R u63 Z2796 63),Z6950,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4092 u103 103),(R Z7696 u64 64),(R u16 Z576 16)⟩,⟨(R u20 Z1421 20),(R Z5013 u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2185,Z6376,Z2185,Z2185⟩,⟨Z2999,Z7119,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z7352 u64 64),(R u65 Z65 65)⟩,⟨(R u20 Z997 20),(R Z4524 u103 103),(R (R Z7807 u64 64) u104 104),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5546,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z6700 u64 64),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z277,Z3675,Z7546,Z277⟩,⟨Z1186,Z4740,Z1186,Z1186⟩,⟨Z1852,(R Z5709 u103 103),Z1852,Z1852⟩,⟨Z2660,Z6832,Z2660,Z2660⟩⟩,⟨⟨(R u14 Z471 14),Z3885,(R Z7639 u88 88),(R u14 Z471 14)⟩,⟨Z1353,Z4894,Z1353,Z1353⟩,⟨Z2043,Z6032,Z2043,Z2043⟩,⟨Z2841,(R Z6979 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z606,Z4322,Z7715,Z606⟩,⟨(R (R Z1461 u84 84) u124 124),Z5040,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6440,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u60 Z3072 60),Z7208,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,(R Z7489 u88 88),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z4572,Z7830,(R u29 Z1044 29)⟩,⟨Z1750,Z5579,Z1750,Z1750⟩,⟨(R u113 Z2517 113),Z6751,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z323,Z3729,(R Z7568 u88 88),Z323⟩,⟨(R u20 Z1208 20),Z4809,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z1917 109),Z5743,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2737,(R Z6855 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R Z510 u78 78),Z4008,(R Z7658 u88 88),(R Z510 u78 78)⟩,⟨Z1382,Z4968,Z1382,Z1382⟩,⟨(R u45 Z2090 45),(R Z6124 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2868,(R Z7009 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4374,(R Z7740 u64 64),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1489 93),Z5445,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u107 Z2277 107),(R Z6504 u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3197,(R Z7233 u88 88),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3315 u124 124) u127 127),(R Z7265 u104 104),(R u1 Z12 1)⟩,⟨Z927,(R Z4440 u103 103),(R Z7768 u64 64),Z927⟩,⟨(R u93 Z1530 93),(R Z5481 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3591,(R (R Z7511 u64 64) u88 88),Z176⟩,⟨Z1119,(R Z4631 u103 103),Z1119,Z1119⟩,⟨(R u107 Z1811 107),Z5633,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u113 Z2555 113),Z6803,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z363,Z3820,Z7592,Z363⟩,⟨(R u93 Z1281 93),Z4842,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1973 u104 104),Z5809,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2776,(R Z6889 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4068,(R Z7680 u88 88),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1409,Z4995,Z1409,Z1409⟩,⟨Z2164,(R Z6232 u64 64),Z2164,Z2164⟩,⟨(R u60 Z2962 60),(R Z7067 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3355,(R Z7291 u64 64),(R u65 Z32 65)⟩,⟨(R Z983 u84 84),Z4495,Z7792,(R Z983 u84 84)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5527,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2363 109),(R Z6652 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7532,(R u65 Z232 65)⟩,⟨Z1154,Z4694,Z1154,Z1154⟩,⟨Z1832,Z5668,Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R Z6820 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3873,Z7621,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1333,(R Z4868 u103 103),Z1333,Z1333⟩,⟨Z2031,(R Z5984 u88 88),Z2031,Z2031⟩,⟨(R u63 Z2805 63),Z6956,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u16 Z582 16),Z4101,Z7701,(R u16 Z582 16)⟩,⟨Z1425,Z5019,Z1425,Z1425⟩,⟨(R u107 Z2217 107),Z6392,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u107 Z3041 107),(R Z7136 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z7361 u64 64),(R u65 Z69 65)⟩,⟨(R u20 Z1001 20),Z4534,(R Z7813 u104 104),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5552,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6718,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z3684,(R Z7551 u64 64),Z289⟩,⟨Z1193,Z4744,Z1193,Z1193⟩,⟨Z1859,Z5715,Z1859,Z1859⟩,⟨(R Z2677 u84 84),Z6839,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z483,Z3975,(R Z7643 u88 88),Z483⟩,⟨Z1357,Z4953,Z1357,Z1357⟩,⟨Z2047,(R Z6056 u88 88),Z2047,Z2047⟩,⟨Z2847,(R Z6984 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R Z613 u80 80),Z4336,(R Z7722 u64 64),(R Z613 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5420,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),(R Z6456 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7215 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,Z7495,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4584,Z7840,(R u93 Z1082 93)⟩,⟨Z1755,Z5593,Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6759,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z329,Z3737,(R Z7572 u88 88),Z329⟩,⟨(R u20 Z1212 20),Z4815,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1937,Z5754,Z1937,Z1937⟩,⟨Z2748,(R Z6860 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),(R Z4018 u103 103),(R (R Z7662 u88 88) u104 104),(R (R Z534 u15 15) u43 43)⟩,⟨Z1386,Z4972,Z1386,Z1386⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z6140 u104 104),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7013 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4384,(R Z7744 u104 104),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1495 93),Z5455,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2286,Z6520,Z2286,Z2286⟩,⟨Z3207,Z7238,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z7272,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z4452,(R Z7773 u104 104),(R Z932 u84 84)⟩,⟨(R Z1552 u78 78),Z5499,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6600 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z185,Z3613,Z7516,Z185⟩,⟨Z1138,(R Z4636 u103 103),Z1138,Z1138⟩,⟨Z1820,Z5648,Z1820,Z1820⟩,⟨Z2575,Z6807,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z367 16),Z3826,Z7599,(R u16 Z367 16)⟩,⟨(R u93 Z1293 93),Z4849,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1978,(R Z5821 u103 103),Z1978,Z1978⟩,⟨Z2781,Z6906,Z2781,Z2781⟩⟩,⟨⟨Z568,Z4078,(R Z7685 u88 88),Z568⟩,⟨Z1413,Z5002,Z1413,Z1413⟩,⟨Z2175,Z6272,Z2175,Z2175⟩,⟨Z2989,(R Z7095 u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3382,(R Z7332 u88 88),(R u1 Z37 1)⟩,⟨Z988,Z4507,(R Z7799 u104 104),Z988⟩,⟨(R Z1628 u64 64),(R Z5534 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2435,Z6668,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3647,(R Z7538 u64 64),Z247⟩,⟨Z1161,Z4704,Z1161,Z1161⟩,⟨Z1836,Z5676,Z1836,Z1836⟩,⟨(R u113 Z2617 113),(R Z6824 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3877,(R Z7631 u64 64),(R u1 Z420 1)⟩,⟨Z1342,Z4874,Z1342,Z1342⟩,⟨Z2035,(R Z6000 u104 104),Z2035,Z2035⟩,⟨Z2820,(R Z6971 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z589,Z4106,(R Z7706 u104 104),Z589⟩,⟨(R u60 Z1429 60),Z5025,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2225 107),Z6408,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u60 Z3055 60),Z7165,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R Z7370 u104 104),Z88⟩,⟨(R u20 Z1005 20),Z4539,Z7818,(R u20 Z1005 20)⟩,⟨Z1712,(R Z5559 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z6725,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3690,Z7555,Z296⟩,⟨(R Z1198 u88 88),Z4799,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1866 u104 104),Z5721,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2682 49),Z6843,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,Z3994,(R Z7648 u88 88),Z499⟩,⟨Z1362,Z4957,Z1362,Z1362⟩,⟨Z2051,Z6076,Z2051,Z2051⟩,⟨Z2856,Z6989,Z2856,Z2856⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4350,Z7730,(R u16 (R u14 Z682 14) 16)⟩,⟨(R u29 Z1473 29),Z5432,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2261 60),(R Z6472 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3158,Z7223,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,Z7499,(R u65 Z127 65)⟩,⟨Z1095,Z4596,(R Z7845 u64 64),Z1095⟩,⟨Z1760,(R Z5600 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2525 49),Z6773,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R (R Z7577 u64 64) u88 88),(R u79 Z340 79)⟩,⟨Z1216,Z4821,Z1216,Z1216⟩,⟨Z1946,Z5769,Z1946,Z1946⟩,⟨Z2752,Z6864,Z2752,Z2752⟩⟩,⟨⟨(R u107 Z542 107),Z4024,(R Z7667 u88 88),(R u107 Z542 107)⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨Z2146,Z6164,Z2146,Z2146⟩,⟨(R u49 Z2895 49),Z7019,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4402,Z7749,(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1501 29),Z5460,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7242,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,Z7276,(R u65 Z24 65)⟩,⟨(R u20 Z941 20),Z4471,Z7777,(R u20 Z941 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5513 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2337 45),(R Z6616 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3617,Z7522,(R Z191 u84 84)⟩,⟨(R Z1143 u88 88),Z4654,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1824,Z5656,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6811,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3854,(R Z7607 u104 104),(R u16 Z371 16)⟩,⟨Z1321,Z4854,Z1321,Z1321⟩,⟨Z1987,Z5845,Z1987,Z1987⟩,⟨Z2785,Z6921,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z572 16),Z4084,Z7690,(R u16 Z572 16)⟩,⟨(R u60 Z1417 60),Z5007,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2181,Z6360,Z2181,Z2181⟩,⟨(R Z2994 u124 124),(R Z7106 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3422,Z7343,(R u1 Z45 1)⟩,⟨(R u20 Z993 20),Z4518,(R Z7803 u104 104),(R u20 Z993 20)⟩,⟨(R Z1655 u80 80),Z5540,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6684,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z263,Z3653,(R Z7542 u104 104),Z263⟩,⟨Z1171,Z4736,Z1171,Z1171⟩,⟨Z1840,Z5689,Z1840,Z1840⟩,⟨(R u60 Z2645 60),(R (R Z6828 u64 64) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R (R Z7635 u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1347,(R Z4881 u103 103),Z1347,Z1347⟩,⟨Z2039,Z6016,Z2039,Z2039⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6975 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z599,Z4115,(R Z7710 u104 104),Z599⟩,⟨Z1440,(R Z5032 u103 103),Z1440,Z1440⟩,⟨(R (R u107 Z2236 107) u111 111),Z6424,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨(R u60 Z3062 60),Z7202,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3508,(R Z7387 u64 64),(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),Z4556,(R Z7822 u64 64),(R u20 Z1009 20)⟩,⟨Z1735,Z5567,Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R Z6740 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3710,Z7559,Z300⟩,⟨Z1204,Z4804,Z1204,Z1204⟩,⟨Z1871,(R Z5728 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z6848 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4004,(R Z7653 u88 88),(R Z506 u78 78)⟩,⟨Z1374,Z4962,Z1374,Z1374⟩,⟨Z2055,Z6092,Z2055,Z2055⟩,⟨(R Z2864 u64 64),(R Z7000 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4356,Z7735,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1484 93),Z5438,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2270 107),(R Z6488 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7228 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7503 u88 88),Z141⟩,⟨Z1102,Z4607,(R Z7850 u64 64),Z1102⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6795,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3765,Z7582,(R u16 Z355 16)⟩,⟨(R u20 Z1220 20),Z4831,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨Z2762,Z6871,Z2762,Z2762⟩⟩,⟨⟨Z546,Z4034,(R (R Z7672 u64 64) u88 88),Z546⟩,⟨Z1396,(R Z4983 u103 103),Z1396,Z1396⟩,⟨Z2152,(R Z6188 u88 88),Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z7027,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R Z7753 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5466,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6552,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3304,Z7248,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3312 u124 124) u127 127),Z7259,(R u1 Z4 1)⟩,⟨(R u20 Z894 20),Z4430,Z7761,(R u20 Z894 20)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5476,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2323 109),(R Z6572 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z163,Z3574,(R Z7508 u88 88),Z163⟩,⟨Z1114,(R Z4623 u103 103),Z1114,Z1114⟩,⟨(R Z1791 u43 43),Z5621,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2552 113),Z6800,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z3811,(R Z7589 u104 104),Z360⟩,⟨(R u29 Z1266 29),Z4839,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1970,Z5797,Z1970,Z1970⟩,⟨Z2773,Z6881,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z554 107),Z4062,(R (R Z7677 u64 64) u88 88),(R u107 Z554 107)⟩,⟨Z1406,Z4992,Z1406,Z1406⟩,⟨Z2160,Z6216,Z2160,Z2160⟩,⟨(R u60 Z2957 60),(R Z7035 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R Z7286 u64 64),(R u65 Z29 65)⟩,⟨Z979,Z4487,(R Z7786 u64 64),Z979⟩,⟨(R u93 Z1581 93),Z5523,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6636,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7528,(R u65 Z221 65)⟩,⟨Z1148,Z4667,Z1148,Z1148⟩,⟨Z1829,(R Z5664 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2604 113),(R Z6817 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3864,Z7615,(R (R Z401 u80 80) u104 104)⟩,⟨Z1329,Z4861,Z1329,Z1329⟩,⟨Z2001,Z5968,Z2001,Z2001⟩,⟨Z2797,(R Z6951 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z577 16),Z4094,(R Z7697 u104 104),(R u16 Z577 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5014,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2186,Z6380,Z2186,Z2186⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7120 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7353,(R u65 Z66 65)⟩,⟨(R u20 Z998 20),Z4526,(R Z7808 u104 104),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5547,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6704,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z283,Z3677,Z7547,Z283⟩,⟨Z1187,Z4741,Z1187,Z1187⟩,⟨Z1853,Z5710,Z1853,Z1853⟩,⟨Z2666,Z6833,Z2666,Z2666⟩⟩,⟨⟨(R u14 Z472 14),Z3886,(R Z7640 u88 88),(R u14 Z472 14)⟩,⟨Z1354,Z4896,Z1354,Z1354⟩,⟨Z2044,Z6036,Z2044,Z2044⟩,⟨Z2843,(R Z6980 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z607,Z4326,Z7716,Z607⟩,⟨(R Z1462 u124 124),Z5047,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),Z7209,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,Z7490,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4575,Z7833,(R u93 Z1070 93)⟩,⟨Z1751,Z5582,Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6753,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z324 u15 15),Z3732,(R Z7569 u88 88),(R Z324 u15 15)⟩,⟨Z1209,Z4811,Z1209,Z1209⟩,⟨(R Z1920 u103 103),Z5745,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R Z6856 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R Z511 u78 78),Z4012,(R (R Z7659 u64 64) u88 88),(R Z511 u78 78)⟩,⟨Z1383,Z4969,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6128,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2871,(R Z7010 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4375,(R Z7741 u104 104),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1490 93),(R Z5446 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2279,Z6508,Z2279,Z2279⟩,⟨Z3198,(R Z7234 u88 88),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3316 u124 124),(R Z7266 u104 104),(R u1 Z15 1)⟩,⟨Z928,Z4442,(R Z7769 u104 104),Z928⟩,⟨(R u93 Z1531 93),(R Z5483 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3594,Z7512,Z178⟩,⟨Z1127,(R Z4632 u103 103),Z1127,Z1127⟩,⟨(R Z1814 u103 103),Z5634,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6804,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3821,(R Z7596 u64 64),(R u16 Z364 16)⟩,⟨(R u93 Z1286 93),Z4844,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1974 u104 104),Z5812,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2777,Z6890,Z2777,Z2777⟩⟩,⟨⟨Z565,Z4070,(R (R Z7681 u64 64) u88 88),Z565⟩,⟨Z1410,Z4997,Z1410,Z1410⟩,⟨Z2165,Z6240,Z2165,Z2165⟩,⟨Z2965,(R Z7083 u88 88),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R Z7308 u88 88),(R u65 Z34 65)⟩,⟨(R Z984 u84 84),Z4496,(R Z7795 u64 64),(R Z984 u84 84)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5530,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2384 45),Z6656,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,Z7533,(R u65 Z233 65)⟩,⟨Z1155,Z4696,Z1155,Z1155⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3874,(R Z7622 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z4869,Z1335,Z1335⟩,⟨Z2032,Z5988,Z2032,Z2032⟩,⟨(R u63 Z2807 63),(R Z6959 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u16 Z583 16),Z4102,Z7702,(R u16 Z583 16)⟩,⟨(R u60 Z1426 60),(R Z5021 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2219 107),Z6396,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u107 Z3045 107),(R Z7145 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R Z7362 u104 104),(R u65 Z70 65)⟩,⟨(R u20 Z1002 20),Z4535,(R (R Z7814 u64 64) u104 104),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5554,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6719 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3686,Z7552,Z292⟩,⟨(R Z1195 u88 88),Z4746,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1860,(R Z5717 u103 103),Z1860,Z1860⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6840 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z488,Z3976,(R (R Z7644 u88 88) u104 104),Z488⟩,⟨Z1358,Z4954,Z1358,Z1358⟩,⟨Z2048,Z6060,Z2048,Z2048⟩,⟨Z2850,Z6985,Z2850,Z2850⟩⟩,⟨⟨(R Z614 u80 80),(R Z4340 u103 103),Z7725,(R Z614 u80 80)⟩,⟨(R u29 Z1468 29),Z5422,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2257,(R Z6460 u88 88),Z2257,Z2257⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7216,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,Z7496,(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R Z4591 u103 103),(R Z7841 u64 64),(R u93 Z1083 93)⟩,⟨Z1756,Z5594,Z1756,Z1756⟩,⟨Z2522,Z6768,Z2522,Z2522⟩⟩,⟨⟨(R u79 Z331 79),Z3738,(R Z7574 u88 88),(R u79 Z331 79)⟩,⟨(R u20 Z1213 20),Z4817,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1940,Z5757,Z1940,Z1940⟩,⟨Z2749,(R Z6861 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z536 u43 43),(R Z4019 u103 103),(R (R Z7663 u88 88) u104 104),(R Z536 u43 43)⟩,⟨Z1388,Z4974,Z1388,Z1388⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7015 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4391 u103 103),(R Z7745 u104 104),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1497 93),(R Z5456 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2294 u124 124),Z6524,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3208,Z7239,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z7273,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z4454,(R Z7774 u104 104),(R Z933 u84 84)⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R Z6604 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3614,Z7517,(R Z188 u84 84)⟩,⟨Z1140,(R Z4642 u103 103),Z1140,Z1140⟩,⟨Z1821,Z5653,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6808,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3827,(R Z7604 u64 64),(R u16 Z368 16)⟩,⟨Z1304,Z4850,Z1304,Z1304⟩,⟨Z1983,(R Z5828 u103 103),Z1983,Z1983⟩,⟨Z2782,(R Z6909 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z569,Z4079,(R (R Z7686 u64 64) u88 88),Z569⟩,⟨Z1414,Z5003,Z1414,Z1414⟩,⟨Z2176,Z6280,Z2176,Z2176⟩,⟨Z2990,(R Z7099 u104 104),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,(R Z7337 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z990 20),Z4514,(R Z7800 u104 104),(R u20 Z990 20)⟩,⟨Z1639,Z5535,Z1639,Z1639⟩,⟨(R u16 Z2453 16),(R Z6672 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u14 Z256 14),Z3649,(R Z7539 u104 104),(R u14 Z256 14)⟩,⟨Z1167,Z4714,Z1167,Z1167⟩,⟨Z1837,Z5678,Z1837,Z1837⟩,⟨Z2626,(R Z6825 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R Z7632 u64 64),(R u65 Z434 65)⟩,⟨Z1344,(R Z4876 u103 103),Z1344,Z1344⟩,⟨Z2036,Z6004,Z2036,Z2036⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6972 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z593,Z4107,(R Z7707 u104 104),Z593⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5027,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u107 Z2229 107),Z6412,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3056 60),(R Z7169 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R Z7371 u104 104),(R u1 Z90 1)⟩,⟨(R u20 Z1006 20),Z4546,Z7819,(R u20 Z1006 20)⟩,⟨Z1723,(R Z5561 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6726,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3691,(R Z7556 u64 64),(R Z297 u78 78)⟩,⟨(R Z1199 u88 88),Z4801,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1867 u104 104),Z5723,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2708 113),Z6844,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z3998,(R Z7649 u88 88),Z500⟩,⟨Z1368,(R Z4958 u103 103),Z1368,Z1368⟩,⟨Z2052,Z6080,Z2052,Z2052⟩,⟨Z2859,(R Z6993 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4351,(R Z7732 u64 64),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u29 Z1474 29),Z5434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2262 60),(R Z6476 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7224,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R Z7500 u64 64),(R u65 Z128 65)⟩,⟨Z1098,Z4603,Z7846,Z1098⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R Z6778 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3759,Z7578,(R u79 Z343 79)⟩,⟨Z1217,Z4824,Z1217,Z1217⟩,⟨Z1948,Z5770,Z1948,Z1948⟩,⟨Z2753,(R Z6868 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z543 79),Z4030,(R Z7668 u88 88),(R u79 Z543 79)⟩,⟨Z1393,Z4980,Z1393,Z1393⟩,⟨Z2149,(R Z6168 u64 64),Z2149,Z2149⟩,⟨(R u49 Z2901 49),Z7020,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4403,Z7750,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),(R Z6540 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7243,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,Z7280,(R u65 Z25 65)⟩,⟨(R u20 Z943 20),Z4474,Z7779,(R u20 Z943 20)⟩,⟨(R u29 Z1564 29),Z5516,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6620 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3619,(R Z7523 u104 104),(R Z192 u84 84)⟩,⟨(R Z1144 u88 88),Z4655,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6812,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z372,Z3858,(R Z7608 u104 104),Z372⟩,⟨Z1322,Z4855,Z1322,Z1322⟩,⟨Z1996,Z5848,Z1996,Z1996⟩,⟨Z2786,(R Z6931 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z573,Z4087,Z7691,Z573⟩,⟨(R u20 Z1418 20),Z5008,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2182,Z6364,Z2182,Z2182⟩,⟨(R Z2995 u124 124),(R (R Z7110 u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3424,(R Z7345 u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z994 20),Z4519,(R Z7804 u104 104),(R u20 Z994 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5542,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z6688 u64 64),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R u14 Z267 14),Z3656,(R Z7543 u104 104),(R u14 Z267 14)⟩,⟨Z1172,Z4737,Z1172,Z1172⟩,⟨Z1846,Z5698,Z1846,Z1846⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6829,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R Z7636 u88 88),(R u65 Z447 65)⟩,⟨Z1348,Z4884,Z1348,Z1348⟩,⟨Z2040,Z6020,Z2040,Z2040⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6976 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z600,Z4116,(R (R Z7711 u64 64) u104 104),Z600⟩,⟨Z1442,(R Z5034 u103 103),Z1442,Z1442⟩,⟨(R (R u107 Z2237 107) u111 111),Z6428,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R u60 Z3066 60),(R Z7203 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,Z7390,(R u1 Z100 1)⟩,⟨(R u20 Z1014 20),(R Z4559 u103 103),Z7823,(R u20 Z1014 20)⟩,⟨Z1736,Z5568,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6742,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z310,Z3712,(R Z7565 u64 64),Z310⟩,⟨Z1205,(R Z4805 u103 103),Z1205,Z1205⟩,⟨(R u45 Z1873 45),(R Z5730 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),Z6849,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4005,(R Z7654 u88 88),(R Z507 u78 78)⟩,⟨Z1375,Z4964,Z1375,Z1375⟩,⟨Z2056,Z6096,Z2056,Z2056⟩,⟨(R Z2865 u64 64),Z7004,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4362,Z7736,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2272 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3183 u61 61),(R Z7229 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3568,(R (R Z7504 u88 88) u104 104),(R u20 Z158 20)⟩,⟨Z1105,Z4608,(R Z7851 u64 64),Z1105⟩,⟨(R Z1786 u43 43),Z5610,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u49 Z2532 49),Z6796,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3767,Z7583,Z356⟩,⟨Z1221,Z4833,Z1221,Z1221⟩,⟨Z1960,Z5784,Z1960,Z1960⟩,⟨Z2763,Z6872,Z2763,Z2763⟩⟩,⟨⟨(R u107 Z547 107),Z4035,(R Z7673 u88 88),(R u107 Z547 107)⟩,⟨Z1401,Z4986,Z1401,Z1401⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7028,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4415,Z7754,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5468,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3305,(R Z7249 u104 104),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3313 u124 124) u127 127),Z7263,(R u1 Z5 1)⟩,⟨(R u20 Z896 20),Z4434,(R Z7762 u64 64),(R u20 Z896 20)⟩,⟨(R u93 Z1527 93),Z5477,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z6576,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z172,Z3575,(R Z7509 u88 88),Z172⟩,⟨Z1116,(R Z4624 u103 103),Z1116,Z1116⟩,⟨(R u107 Z1799 107),(R Z5627 u103 103),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3813,Z7590,(R u16 Z361 16)⟩,⟨(R u29 Z1267 29),Z4840,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1971 u104 104),Z5798,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2774,(R Z6882 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z555 79),Z4064,(R Z7678 u88 88),(R u79 Z555 79)⟩,⟨Z1407,Z4993,Z1407,Z1407⟩,⟨Z2161,Z6220,Z2161,Z2161⟩,⟨(R u60 Z2958 60),(R Z7036 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,Z7287,(R u65 Z30 65)⟩,⟨Z980,Z4493,Z7789,Z980⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5524 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2360 109),Z6644,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R Z7530 u64 64),(R u65 Z226 65)⟩,⟨Z1149,Z4668,Z1149,Z1149⟩,⟨Z1830,Z5665,Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z6818 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3866,Z7618,(R (R Z402 u88 88) u104 104)⟩,⟨Z1330,Z4863,Z1330,Z1330⟩,⟨Z2002,Z5976,Z2002,Z2002⟩,⟨(R u63 Z2802 63),Z6952,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u16 Z578 16),Z4095,Z7698,(R u16 Z578 16)⟩,⟨(R u60 Z1423 60),Z5016,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2187,Z6384,Z2187,Z2187⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7124,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R Z7354 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z999 20),Z4527,(R Z7810 u104 104),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5549,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6708 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3680,Z7548,Z285⟩,⟨Z1190,Z4742,Z1190,Z1190⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R Z2675 u124 124),Z6834,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z475,Z3946,(R Z7641 u88 88),Z475⟩,⟨Z1355,Z4899,Z1355,Z1355⟩,⟨Z2045,Z6048,Z2045,Z2045⟩,⟨Z2844,(R (R Z6981 u64 64) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z611,Z4330,Z7720,Z611⟩,⟨(R (R Z1463 u84 84) u124 124),Z5049,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2253,(R Z6448 u64 64),Z2253,Z2253⟩,⟨(R (R u60 Z3075 60) u64 64),Z7210,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3533,(R Z7493 u104 104),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4576,Z7835,(R u93 Z1076 93)⟩,⟨Z1752,Z5587,Z1752,Z1752⟩,⟨(R u113 Z2519 113),Z6757,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z325 u15 15),Z3733,(R (R Z7570 u88 88) u104 104),(R Z325 u15 15)⟩,⟨Z1210,Z4813,Z1210,Z1210⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨Z2743,(R Z6857 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z512,Z4015,(R (R Z7660 u88 88) u104 104),Z512⟩,⟨Z1384,Z4970,Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z6132,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R Z7011 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4378,(R Z7742 u104 104),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2281,Z6512,Z2281,Z2281⟩,⟨Z3199,(R Z7235 u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R Z7267 u104 104),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),Z4444,(R Z7770 u104 104),(R Z930 u84 84)⟩,⟨(R u93 Z1533 93),Z5489,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6592,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z180,Z3595,(R Z7514 u104 104),Z180⟩,⟨Z1128,(R Z4634 u103 103),Z1128,Z1128⟩,⟨Z1818,Z5643,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z6805 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z3823,(R Z7597 u104 104),Z365⟩,⟨(R u93 Z1287 93),Z4845,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R Z5818 u103 103),Z1975,Z1975⟩,⟨Z2778,(R Z6893 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z566 16),Z4074,(R Z7683 u88 88),(R u16 Z566 16)⟩,⟨Z1411,Z4998,Z1411,Z1411⟩,⟨Z2166,(R Z6248 u88 88),Z2166,Z2166⟩,⟨Z2978,(R Z7087 u104 104),Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z7312 u104 104),Z35⟩,⟨(R Z985 u84 84),Z4498,(R Z7797 u104 104),(R Z985 u84 84)⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6660,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3644,Z7534,(R u65 Z239 65)⟩,⟨Z1158,Z4702,Z1158,Z1158⟩,⟨Z1834,Z5673,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z6822 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z3875,Z7625,Z406⟩,⟨Z1336,Z4871,Z1336,Z1336⟩,⟨Z2033,Z5992,Z2033,Z2033⟩,⟨Z2810,(R Z6963 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z584 16),Z4103,(R Z7704 u64 64),(R u16 Z584 16)⟩,⟨(R u20 Z1427 20),Z5022,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u107 Z2223 107),(R Z6400 u64 64),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7151 u64 64) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,Z7364,(R u65 Z71 65)⟩,⟨(R u20 Z1003 20),Z4536,(R (R Z7816 u64 64) u104 104),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5555,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6720,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3688,Z7553,(R Z294 u78 78)⟩,⟨(R Z1196 u88 88),Z4747,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1864,Z5718,Z1864,Z1864⟩,⟨(R (R Z2679 u84 84) u124 124),Z6841,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z489,Z3990,(R Z7645 u88 88),Z489⟩,⟨Z1359,Z4955,Z1359,Z1359⟩,⟨Z2049,Z6064,Z2049,Z2049⟩,⟨Z2852,Z6986,Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),Z4343,(R Z7726 u64 64),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5423 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2258 60),(R (R Z6464 u88 88) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7220,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,Z7497,(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),(R Z4592 u103 103),(R Z7842 u64 64),(R u93 Z1088 93)⟩,⟨Z1757,Z5596,Z1757,Z1757⟩,⟨(R u49 Z2523 49),Z6769,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z332,Z3739,(R Z7575 u88 88),Z332⟩,⟨(R u20 Z1214 20),(R Z4818 u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1943,(R Z5763 u103 103),Z1943,Z1943⟩,⟨Z2750,(R (R Z6862 u64 64) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z537 u15 15) u43 43),(R Z4020 u103 103),(R (R Z7665 u88 88) u104 104),(R (R Z537 u15 15) u43 43)⟩,⟨Z1390,Z4975,Z1390,Z1390⟩,⟨Z2140,Z6156,Z2140,Z2140⟩,⟨(R (R Z2891 u88 88) u104 104),Z7016,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4392 u103 103),(R (R Z7747 u64 64) u104 104),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5457,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2297 45),Z6528,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,(R Z7240 u104 104),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,Z7274,(R u65 Z22 65)⟩,⟨Z934,Z4462,(R (R Z7775 u64 64) u104 104),Z934⟩,⟨(R u29 Z1554 29),Z5510,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),(R Z6608 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z189,Z3615,Z7519,Z189⟩,⟨Z1141,(R Z4643 u103 103),Z1141,Z1141⟩,⟨Z1822,Z5654,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z369,Z3829,(R Z7605 u104 104),Z369⟩,⟨Z1307,(R Z4851 u103 103),Z1307,Z1307⟩,⟨Z1984,(R Z5830 u103 103),Z1984,Z1984⟩,⟨Z2783,(R Z6916 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z570 16),Z4080,Z7688,(R u16 Z570 16)⟩,⟨(R u20 Z1415 20),(R Z5004 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨Z2991,Z7101,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R Z7339 u88 88),(R u1 Z42 1)⟩,⟨(R u20 Z991 20),Z4515,(R Z7801 u104 104),(R u20 Z991 20)⟩,⟨Z1645,Z5537,Z1645,Z1645⟩,⟨(R Z2456 u64 64),Z6676,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z3651,(R Z7540 u104 104),(R u14 Z261 14)⟩,⟨Z1169,Z4715,Z1169,Z1169⟩,⟨Z1838,(R Z5682 u103 103),Z1838,Z1838⟩,⟨Z2628,(R Z6826 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7633 u88 88),(R u65 Z440 65)⟩,⟨Z1345,(R Z4878 u103 103),Z1345,Z1345⟩,⟨Z2037,Z6008,Z2037,Z2037⟩,⟨(R Z2835 u127 127),(R Z6973 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z594,Z4108,(R Z7708 u104 104),Z594⟩,⟨(R u60 Z1432 60),(R Z5029 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2230 107),Z6416,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 Z3060 60),Z7177,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R (R Z7376 u64 64) u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z1007 20),Z4547,Z7820,(R u20 Z1007 20)⟩,⟨Z1733,(R Z5562 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6735,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3707,Z7557,(R Z298 u78 78)⟩,⟨(R u20 Z1202 20),Z4802,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1869 u104 104),(R Z5725 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2713 113),Z6845,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z4002,(R (R Z7651 u64 64) u88 88),Z501⟩,⟨Z1369,Z4959,Z1369,Z1369⟩,⟨Z2053,Z6084,Z2053,Z2053⟩,⟨(R Z2861 u64 64),Z6994,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4352,(R Z7733 u104 104),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1477 29),(R Z5435 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2264 u43 43),(R Z6480 u88 88),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7225,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R Z7501 u88 88),(R u65 Z129 65)⟩,⟨Z1099,Z4604,(R Z7847 u64 64),Z1099⟩,⟨Z1762,Z5603,Z1762,Z1762⟩,⟨(R u49 Z2528 49),Z6793,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3762,(R Z7580 u104 104),(R Z349 u103 103)⟩,⟨(R u20 Z1218 20),Z4827,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1949,Z5772,Z1949,Z1949⟩,⟨Z2754,Z6869,Z2754,Z2754⟩⟩,⟨⟨(R u79 Z544 79),Z4031,(R Z7669 u88 88),(R u79 Z544 79)⟩,⟨Z1394,Z4981,Z1394,Z1394⟩,⟨Z2150,Z6180,Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z7022,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4404,Z7751,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5464,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2303 45),Z6544,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7245,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R Z7282 u64 64),(R u65 Z26 65)⟩,⟨(R u20 Z945 20),Z4475,Z7782,(R u20 Z945 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5517,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6624 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3620,Z7524,(R Z193 u84 84)⟩,⟨(R Z1145 u88 88),Z4656,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1826,Z5659,Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6813,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3859,Z7612,(R u16 Z373 16)⟩,⟨Z1323,Z4857,Z1323,Z1323⟩,⟨Z1998,Z5864,Z1998,Z1998⟩,⟨Z2787,(R Z6947 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z574,Z4088,Z7692,Z574⟩,⟨Z1419,Z5010,Z1419,Z1419⟩,⟨Z2183,Z6368,Z2183,Z2183⟩,⟨(R Z2996 u124 124),(R Z7112 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,Z7346,(R u65 Z63 65)⟩,⟨(R u20 Z995 20),(R Z4522 u103 103),(R Z7805 u104 104),(R u20 Z995 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5543 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6692,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z270,Z3671,(R Z7544 u104 104),Z270⟩,⟨Z1173,Z4738,Z1173,Z1173⟩,⟨Z1847,Z5700,Z1847,Z1847⟩,⟨(R u20 Z2647 20),Z6830,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z455 u77 77),Z3883,(R Z7637 u88 88),(R Z455 u77 77)⟩,⟨Z1349,Z4885,Z1349,Z1349⟩,⟨Z2041,Z6024,Z2041,Z2041⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6977 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z601,Z4314,Z7712,Z601⟩,⟨Z1445,Z5037,Z1445,Z1445⟩,⟨(R (R u107 Z2238 107) u111 111),Z6432,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨(R u60 Z3067 60),Z7204,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,(R Z7396 u64 64),(R u1 Z101 1)⟩,⟨(R u20 Z1015 20),(R Z4560 u103 103),Z7825,(R u20 Z1015 20)⟩,⟨Z1737,Z5570,Z1737,Z1737⟩,⟨(R u113 Z2515 113),(R Z6747 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z319,Z3725,(R Z7566 u64 64),Z319⟩,⟨(R u20 Z1206 20),Z4806,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z1905 109),Z5733,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6850,Z2731,Z2731⟩⟩,⟨⟨(R Z508 u78 78),Z4006,(R Z7655 u88 88),(R Z508 u78 78)⟩,⟨Z1380,Z4966,Z1380,Z1380⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨(R Z2866 u64 64),Z7007,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4364,Z7738,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1486 93),Z5443,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u107 Z2273 107),Z6496,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3195,(R (R Z7230 u88 88) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z159,Z3569,(R Z7505 u88 88),Z159⟩,⟨Z1107,Z4614,Z1107,Z1107⟩,⟨(R Z1787 u43 43),Z5612,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u113 Z2549 113),Z6797,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3771,Z7586,Z357⟩,⟨Z1225,Z4834,Z1225,Z1225⟩,⟨Z1967,(R Z5791 u103 103),Z1967,Z1967⟩,⟨Z2764,(R Z6873 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z548 107),Z4042,(R Z7674 u88 88),(R u107 Z548 107)⟩,⟨Z1402,Z4987,Z1402,Z1402⟩,⟨Z2157,Z6196,Z2157,Z2157⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4416,Z7756,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5469,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3306,Z7251,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3314 u127 127),(R Z7264 u64 64),(R u1 Z8 1)⟩,⟨Z926,(R Z4438 u103 103),(R Z7765 u64 64),Z926⟩,⟨(R u93 Z1528 93),Z5479,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6580,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩⟩,⟨⟨Z174,Z3589,(R Z7510 u88 88),Z174⟩,⟨Z1117,(R Z4630 u103 103),Z1117,Z1117⟩,⟨(R u107 Z1800 107),(R Z5628 u103 103),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u113 Z2554 113),Z6802,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3816,Z7591,(R u16 Z362 16)⟩,⟨Z1278,(R Z4841 u103 103),Z1278,Z1278⟩,⟨(R Z1972 u104 104),Z5807,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2775,(R Z6883 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4066,(R Z7679 u88 88),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1408,(R Z4994 u103 103),Z1408,Z1408⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,⟨(R u60 Z2959 60),Z7057,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R Z7289 u64 64),(R u65 Z31 65)⟩,⟨Z981,Z4494,(R Z7790 u64 64),Z981⟩,⟨(R u93 Z1590 93),Z5525,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z6648,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R Z7531 u104 104),(R u65 Z227 65)⟩,⟨Z1152,Z4693,Z1152,Z1152⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R Z6819 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3868,Z7620,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1332,Z4866,Z1332,Z1332⟩,⟨Z2003,Z5980,Z2003,Z2003⟩,⟨(R u63 Z2804 63),Z6955,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z580,Z4096,Z7699,Z580⟩,⟨(R u20 Z1424 20),Z5017,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2188,Z6388,Z2188,Z2188⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7130,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7356,(R u65 Z68 65)⟩,⟨(R u20 Z1000 20),Z4528,(R (R Z7811 u64 64) u104 104),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6712 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z286,Z3682,Z7549,Z286⟩,⟨Z1192,(R Z4743 u103 103),Z1192,Z1192⟩,⟨Z1858,Z5713,Z1858,Z1858⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6838 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u14 Z478 14),Z3974,(R (R Z7642 u64 64) u88 88),(R u14 Z478 14)⟩,⟨Z1356,Z4952,Z1356,Z1356⟩,⟨Z2046,Z6052,Z2046,Z2046⟩,⟨Z2846,Z6982,Z2846,Z2846⟩⟩,⟨⟨(R Z612 u80 80),Z4332,Z7721,(R Z612 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5052,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),(R Z6452 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7212,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z7494,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4583,(R Z7839 u64 64),(R u93 Z1077 93)⟩,⟨Z1753,Z5591,Z1753,Z1753⟩,⟨(R u113 Z2520 113),Z6758,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,(R Z7571 u88 88),(R u79 Z328 79)⟩,⟨Z1211,Z4814,Z1211,Z1211⟩,⟨Z1936,(R Z5753 u103 103),Z1936,Z1936⟩,⟨Z2746,(R Z6858 u104 104),Z2746,Z2746⟩⟩,⟨⟨(R Z533 u15 15),Z4016,(R (R Z7661 u88 88) u104 104),(R Z533 u15 15)⟩,⟨Z1385,(R Z4971 u103 103),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6136,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R Z2887 u104 104),(R Z7012 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4379,(R Z7743 u104 104),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 Z1493 93),Z5454,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2283,Z6516,Z2283,Z2283⟩,⟨Z3206,(R (R Z7237 u64 64) u88 88),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R (R Z7271 u64 64) u104 104),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),Z4450,(R Z7771 u104 104),(R Z931 u84 84)⟩,⟨(R u93 Z1535 93),Z5490,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z6596,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z182,Z3596,Z7515,Z182⟩,⟨Z1131,(R Z4635 u103 103),Z1131,Z1131⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R Z6806 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3824,Z7598,Z366⟩,⟨(R u93 Z1292 93),Z4847,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1976 u104 104),(R Z5819 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2780,(R Z6905 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z567,Z4075,(R (R Z7684 u64 64) u88 88),Z567⟩,⟨Z1412,Z5000,Z1412,Z1412⟩,⟨Z2174,Z6256,Z2174,Z2174⟩,⟨Z2979,Z7091,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z7321,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),Z4506,(R Z7798 u104 104),(R Z986 u84 84)⟩,⟨(R u16 Z1623 16),Z5533,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6664,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R Z244 u77 77),Z3645,Z7536,(R Z244 u77 77)⟩,⟨Z1160,Z4703,Z1160,Z1160⟩,⟨Z1835,Z5675,Z1835,Z1835⟩,⟨(R u113 Z2616 113),(R Z6823 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R Z7629 u64 64),(R u1 Z408 1)⟩,⟨Z1337,Z4872,Z1337,Z1337⟩,⟨Z2034,Z5996,Z2034,Z2034⟩,⟨Z2817,Z6965,Z2817,Z2817⟩⟩,⟨⟨Z585,Z4104,(R Z7705 u104 104),Z585⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5024,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u107 Z2224 107),(R Z6404 u88 88),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u60 Z3054 60),Z7152,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z87,Z3470,(R Z7369 u64 64),Z87⟩,⟨(R u20 Z1004 20),Z4538,(R (R Z7817 u64 64) u104 104),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5557,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6723 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3689,Z7554,(R Z295 u78 78)⟩,⟨(R Z1197 u88 88),Z4749,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1865 u104 104),Z5720,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6842,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z495,Z3992,(R Z7646 u88 88),Z495⟩,⟨Z1360,Z4956,Z1360,Z1360⟩,⟨Z2050,(R Z6072 u104 104),Z2050,Z2050⟩,⟨Z2853,Z6987,Z2853,Z2853⟩⟩,⟨⟨(R Z617 u80 80),Z4344,(R Z7729 u64 64),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),Z5426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),(R Z6468 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7221,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,Z7498,(R u65 Z126 65)⟩,⟨Z1091,Z4595,Z7844,Z1091⟩,⟨Z1759,Z5598,Z1759,Z1759⟩,⟨(R u49 Z2524 49),(R Z6771 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3756,(R Z7576 u88 88),(R u79 Z334 79)⟩,⟨Z1215,Z4819,Z1215,Z1215⟩,⟨Z1945,(R Z5764 u103 103),Z1945,Z1945⟩,⟨Z2751,Z6863,Z2751,Z2751⟩⟩,⟨⟨(R u79 Z539 79),Z4023,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u79 Z539 79)⟩,⟨Z1391,Z4977,Z1391,Z1391⟩,⟨Z2144,Z6160,Z2144,Z2144⟩,⟨(R (R Z2892 u88 88) u104 104),Z7017,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z797 16),Z4395,Z7748,(R u16 Z797 16)⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,⟨(R u45 Z2298 45),(R Z6532 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7241,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3331,Z7275,(R u65 Z23 65)⟩,⟨Z936,Z4470,Z7776,Z936⟩,⟨(R u29 Z1555 29),Z5512,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6612 u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3616,(R Z7521 u64 64),(R Z190 u84 84)⟩,⟨(R Z1142 u88 88),(R Z4644 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1823,(R Z5655 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2587 49),(R Z6810 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3830,(R Z7606 u104 104),(R u16 Z370 16)⟩,⟨Z1315,Z4852,Z1315,Z1315⟩,⟨Z1985,Z5843,Z1985,Z1985⟩,⟨Z2784,(R Z6920 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u16 Z571 16),Z4083,(R Z7689 u104 104),(R u16 Z571 16)⟩,⟨Z1416,Z5005,Z1416,Z1416⟩,⟨Z2178,(R Z6356 u88 88),Z2178,Z2178⟩,⟨(R Z2993 u124 124),Z7103,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R (R Z7342 u64 64) u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z992 20),Z4516,(R (R Z7802 u64 64) u104 104),(R u20 Z992 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5538,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2473,Z6680,Z2473,Z2473⟩⟩,⟨⟨(R u14 Z262 14),Z3652,(R Z7541 u104 104),(R u14 Z262 14)⟩,⟨Z1170,Z4716,Z1170,Z1170⟩,⟨Z1839,Z5688,Z1839,Z1839⟩,⟨(R u60 Z2633 60),(R Z6827 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R Z7634 u88 88),(R u65 Z441 65)⟩,⟨Z1346,(R Z4879 u103 103),Z1346,Z1346⟩,⟨Z2038,Z6012,Z2038,Z2038⟩,⟨(R Z2836 u103 103),(R (R Z6974 u88 88) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z595,Z4114,(R Z7709 u104 104),Z595⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5031 u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u107 Z2235 107),(R Z6420 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3061 60),(R Z7187 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R Z7382 u64 64),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),Z4555,Z7821,(R u20 Z1008 20)⟩,⟨Z1734,(R Z5564 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2512 113),(R Z6736 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3708,Z7558,(R Z299 u78 78)⟩,⟨Z1203,Z4803,Z1203,Z1203⟩,⟨(R Z1870 u104 104),(R Z5727 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6847 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,Z4003,(R (R Z7652 u88 88) u104 104),Z505⟩,⟨Z1370,Z4961,Z1370,Z1370⟩,⟨Z2054,Z6088,Z2054,Z2054⟩,⟨(R Z2862 u64 64),Z6997,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u79 Z767 79),Z4354,Z7734,(R u79 Z767 79)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5436,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u107 Z2269 107),(R Z6484 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7227 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R Z7502 u88 88),(R u65 Z130 65)⟩,⟨Z1101,Z4606,(R Z7848 u64 64),Z1101⟩,⟨Z1763,Z5604,Z1763,Z1763⟩,⟨(R u49 Z2529 49),(R Z6794 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z353,Z3763,Z7581,Z353⟩,⟨(R u20 Z1219 20),Z4829,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1956,Z5779,Z1956,Z1956⟩,⟨Z2757,Z6870,Z2757,Z2757⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4032,(R Z7670 u88 88),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1395,Z4982,Z1395,Z1395⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z7024,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4406,Z7752,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5465 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z6548,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7247 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z7284,(R u65 Z27 65)⟩,⟨Z954,(R Z4483 u103 103),Z7784,Z954⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5521,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2356 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3632,Z7525,Z194⟩,⟨Z1146,Z4659,Z1146,Z1146⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6814,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3860,Z7613,Z380⟩,⟨Z1327,Z4859,Z1327,Z1327⟩,⟨Z1999,Z5956,Z1999,Z1999⟩,⟨(R u63 Z2795 63),Z6948,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z575,(R Z4091 u103 103),Z7694,Z575⟩,⟨(R u60 Z1420 60),Z5012,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2184,(R Z6372 u104 104),Z2184,Z2184⟩,⟨(R Z2998 u124 124),(R (R Z7117 u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,Z7347,(R u65 Z64 65)⟩,⟨(R u20 Z996 20),(R Z4523 u103 103),(R Z7806 u104 104),(R u20 Z996 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5544,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z6696,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z276,Z3672,(R (R Z7545 u64 64) u104 104),Z276⟩,⟨Z1174,Z4739,Z1174,Z1174⟩,⟨Z1848,Z5708,Z1848,Z1848⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6831 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z459,Z3884,(R Z7638 u88 88),Z459⟩,⟨Z1352,Z4887,Z1352,Z1352⟩,⟨Z2042,(R Z6028 u64 64),Z2042,Z2042⟩,⟨Z2840,(R Z6978 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z605,Z4318,Z7713,Z605⟩,⟨Z1451,Z5038,Z1451,Z1451⟩,⟨(R (R u107 Z2240 107) u111 111),Z6436,(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,⟨(R u60 Z3068 60),(R Z7207 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,(R Z7397 u64 64),(R u1 Z102 1)⟩,⟨Z1042,Z4563,Z7827,Z1042⟩,⟨Z1749,Z5577,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6750,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3726,(R Z7567 u88 88),(R Z321 u15 15)⟩,⟨(R u20 Z1207 20),Z4808,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z1906 109),Z5736,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6851,Z2734,Z2734⟩⟩,⟨⟨Z509,Z4007,(R Z7656 u88 88),Z509⟩,⟨Z1381,Z4967,Z1381,Z1381⟩,⟨(R u45 Z2089 45),Z6120,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2867,(R Z7008 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4370,Z7739,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1488 93),Z5444,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u107 Z2275 107),Z6500,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3196,(R Z7232 u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3570,(R Z7506 u88 88),(R u20 Z160 20)⟩,⟨Z1108,Z4615,Z1108,Z1108⟩,⟨Z1788,Z5615,Z1788,Z1788⟩,⟨(R u113 Z2550 113),(R Z6798 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3773,(R Z7587 u64 64),(R u16 Z358 16)⟩,⟨Z1254,Z4836,Z1254,Z1254⟩,⟨Z1968,(R Z5792 u103 103),Z1968,Z1968⟩,⟨Z2769,Z6876,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z550 79),Z4043,(R Z7675 u88 88),(R u79 Z550 79)⟩,⟨Z1404,Z4989,Z1404,Z1404⟩,⟨Z2158,(R Z6204 u104 104),Z2158,Z2158⟩,⟨Z2946,(R Z7030 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4422,Z7757,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5473 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3310,(R Z7256 u64 64),Z3310,Z3310⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36129 ok36129)
