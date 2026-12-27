import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s38612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 9003074032256896827400) (lf 57349)) (node (lf 19059408916) (lf 918828892922937388) (lf 1153051260267364422) (lf 19059408916)) (node (lf 140750441922748) (lf 7822203200455068467230) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510338127) (lf 698140415546802196) (lf 6510338127) (lf 6510338127))) (node (node (lf 13356032135) (lf 3162439) (lf 7969885230639977381902) (lf 13356032135)) (node (lf 26940786647049) (lf 954875276826345539) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125705) (lf 8265096200508301541416) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074085041038983332) (lf 16510050422) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3449251) (lf 13288128560) (lf 112711552835717)) (node (lf 61026049777679) (lf 8264898028930557345808) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 9298122879135705120814) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 1071957876786708536) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268876947) (lf 900803493190197272) (lf 1153040262869221412) (lf 10268876947)) (node (lf 3825541145) (lf 9297915701458217795608) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 828747552714588168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7047159865) (lf 7231763262812585050120) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1335435) (lf 3490079) (lf 107761535320076) (lf 1335435)) (node (lf 1351843) (lf 900827139535339566) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 7822338308443889827870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818520) (lf 1044920335634071572) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 79791760605869320014209028) (lf 3342675) (lf 129752305074196) (lf 79791760605869320014209028)) (node (lf 128105521160359) (lf 117660831105102) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 7822284272944942678060) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863536647) (lf 3539327) (lf 108864805060676) (lf 43433863536647)) (node (lf 26941189365801) (lf 7895990169053459496976) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308436063486509076) (lf 1135012667535769664) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248936169) (lf 1130538759554515012) (lf 17248936169) (lf 17248936169))) (node (node (lf 10256777031044682629126) (lf 756694358199435294) (lf 1153052357631524902) (lf 10256777031044682629126)) (node (lf 1548459) (lf 7379562404179991855128) (lf 1548459) (lf 1548459)) (node (lf 6510288981) (lf 698136016963354636) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513899808129212) (lf 91268592222216) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 78582687194285503361908741) (lf 3457325) (lf 8560172032700990390284) (lf 78582687194285503361908741)) (node (lf 15369347237) (lf 900827140743299136) (lf 15369347237) (lf 15369347237)) (node (lf 47834057990151) (lf 7527046293573482151976) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 129752439291926) (lf 6198790635083801870468)) (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 14832738501) (lf 963864884029276204) (lf 14832738501) (lf 14832738501)) (node (lf 7449960491) (lf 1130533259983028262) (lf 7449960491) (lf 7449960491))) (node (node (lf 783713206178758790) (lf 783705504496336912) (lf 134154915053656) (lf 783713206178758790)) (node (lf 12685090965) (lf 7822338300747308433424) (lf 12685090965) (lf 12685090965)) (node (lf 8117540287063797563540) (lf 9298113886230101524552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1126035163149394130) (lf 1044953871208480856) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 48929945346069) (lf 963857187447791646) (lf 140753461166128) (lf 48929945346069)) (node (lf 1024061) (lf 954846689524039704) (lf 1024061) (lf 1024061)) (node (lf 123709622395033) (lf 1130522263121756172) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227907) (lf 1153011673687425032) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 108861181181966) (lf 4764803079)) (node (lf 127004935774343) (lf 1135012670153392192) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166964745) (lf 7822284270745919422504) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 2056240) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3178861) (lf 108862657576996) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 7084261372214724771856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101173961) (lf 7527172397661583638574) (lf 15101173961) (lf 15101173961)) (node (lf 13429720636300764741676) (lf 129752774836272) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1204243) (lf 963849490866397200) (lf 7305658340891777351716) (lf 1204243)) (node (lf 16577454265) (lf 7084261376612771282968) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038939215052822) (lf 1135024762163740750) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974935) (lf 140754334580840) (lf 974935) (lf 974935))) (node (node (lf 119309428007063) (lf 92364211552291) (lf 8707836088069808390212) (lf 119309428007063)) (node (lf 12953575583) (lf 7895963155152276619294) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 738675560569667598) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3490073) (lf 6789041407241773760524) (lf 548871)) (node (lf 1288081174635470870) (lf 107213927071788) (lf 8707908156658962727000) (lf 1288081174635470870)) (node (lf 565315) (lf 7379562407478526738462) (lf 565315) (lf 565315)) (node (lf 778327) (lf 738675560972320788) (lf 778327) (lf 778327))) (node (node (lf 40133852209159) (lf 3342663) (lf 8781623034677966864398) (lf 40133852209159)) (node (lf 57727112224777) (lf 963882483530252364) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495625) (lf 9298167911833444024360) (lf 13490495625) (lf 13490495625)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891648401546) (lf 3391869) (lf 15972810800) (lf 918828891648401546)) (node (lf 91277957943850287122137102) (lf 7379472327789397770256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929188018558074372242) (lf 7822320312737077985344) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449960527) (lf 140754334187576) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108257235077) (lf 918841536568459288) (lf 828753594659766310) (lf 117108257235077)) (node (lf 1515673) (lf 774702704026288152) (lf 1515673) (lf 1515673)) (node (lf 9076798001593970114710) (lf 891797947497889800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 81372987424776) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 129751768203276) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 954870335063883822) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111747322053) (lf 954849988058923038) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821471) (lf 1071941933398343700) (lf 17248821471) (lf 17248821471))) (node (node (lf 92919001325703) (lf 3408215) (lf 7231952420594004721684) (lf 92919001325703)) (node (lf 128104447385737) (lf 963886874261880899) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 7527172396562072010796) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 91269867372582) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 123158389325859) (lf 130855037943876) (lf 87420906365067)) (node (lf 26941189333009) (lf 7527136352371890192400) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319301) (lf 8265105220901695832128) (lf 134704470319301) (lf 134704470319301)) (node (lf 1941737) (lf 1130522267014070342) (lf 1941737) (lf 1941737))) (node (node (lf 118208171548823) (lf 864780749256523806) (lf 891820483057057840) (lf 118208171548823)) (node (lf 1564827) (lf 7896071238244798824472) (lf 1564827) (lf 1564827)) (node (lf 6510288969) (lf 1130485979237498892) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 108860778528776) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 8560262104693537964044) (lf 13221568645)) (node (lf 1368103) (lf 105558351306816) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8264916056523206393896) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399558) (lf 3539297) (lf 7969822184643240591382) (lf 7379454317793767399558)) (node (lf 15771984011) (lf 6420151563962208682000) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 8265096202707324796972) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 1130538757541249062) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 878307490117713936) (lf 130857453863016) (lf 26939175854089)) (node (lf 16443187349) (lf 954842291477528592) (lf 16443187349) (lf 16443187349)) (node (lf 9003002018649834291348) (lf 963882476215320652) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566549) (lf 1130534362850115672) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 1008913529518686238) (lf 1153030368606601272) (lf 31337759285257)) (node (lf 1548461) (lf 7896161310237346398232) (lf 1548461) (lf 1548461)) (node (lf 1008925627905540248) (lf 1130533258238197772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326211) (lf 7969741112153366380552) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 130851414065166) (lf 2617434119)) (node (lf 1384489) (lf 109964249645128) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 7527172394363048755240) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 16845930564) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140957189) (lf 3309933) (lf 135250937036836) (lf 1140957189)) (node (lf 130303739076749) (lf 7822131135164449013776) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173905) (lf 9298059828740921819182) (lf 15101173905) (lf 15101173905)) (node (lf 15906726093) (lf 138005084799024) (lf 15906726093) (lf 15906726093))) (node (node (lf 3422740499) (lf 1008885487811190800) (lf 1153012775078117412) (lf 3422740499)) (node (lf 16577454247) (lf 7822131139562495524888) (lf 16577454247) (lf 16577454247)) (node (lf 119311441748119) (lf 1130480481410842632) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 1130537662727225452) (lf 16577880279) (lf 16577880279))) (node (node (lf 119309428007049) (lf 1008898681950502947) (lf 8707908145663846449220) (lf 119309428007049)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1130504671069667342) (lf 2056395) (lf 2056395)) (node (lf 3293453) (lf 1153029265873731592) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 81373255860236) (lf 1204357)) (node (lf 999886538786652302) (lf 963864884029186092) (lf 8781713147352444665944) (lf 999886538786652302)) (node (lf 1614019) (lf 7896071241543333707806) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 137998641790996) (lf 778271) (lf 778271))) (node (node (lf 40133852274697) (lf 3391821) (lf 7969669061156398088212) (lf 40133852274697)) (node (lf 57728185999369) (lf 1135019264605519907) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638143177) (lf 783720898397323308) (lf 15638143177) (lf 15638143177)) (node (lf 7449927719) (lf 882795697320525860) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226315) (lf 3506557) (lf 107764488110136) (lf 25839664226315)) (node (lf 131403384971407) (lf 7895981161854204739600) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 918839882334961728) (lf 64327135158293) (lf 64327135158293)) (node (lf 7449731119) (lf 1130522266879852612) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 954870333587488792) (lf 1153022670817132582) (lf 1237015)) (node (lf 12953526441) (lf 9297933715856727310360) (lf 12953526441) (lf 12953526441)) (node (lf 5973401685) (lf 1130531058946473992) (lf 5973401685) (lf 5973401685)) (node (lf 208915598770236) (lf 82472499068936) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 7305649320498383061004) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1008901980485435427) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7822338331541218279556) (lf 7896161313535881281566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942040) (lf 140754333892628) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92918464454789) (lf 3391835) (lf 90170020102166) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 1135023662652096579) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495254455082893380) (lf 8265042159511796252716) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 13282128667113555558440) (lf 1130511269750145062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938927759) (lf 711647910458277904) (lf 118760544075846) (lf 96217938927759)) (node (lf 35737416605713) (lf 8265006115321614434320) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 7822338331533634011208) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990771) (lf 1130533262130511942) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 972886377069330480) (lf 10671546515)) (node (lf 2056347) (lf 7822320290746845429784) (lf 2056347) (lf 2056347)) (node (lf 123709622509781) (lf 747682759690207244) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050817) (lf 134149546344456) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 1153040261258608652) (lf 11074183301)) (node (lf 10847144907794660253730) (lf 963875879145439267) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1035937878814244998) (lf 783718699374067752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 3260771) (lf 8707836062781040951318) (lf 5033271307)) (node (lf 59926672416811) (lf 684626313432203280) (lf 59926672416811) (lf 59926672416811)) (node (lf 43435743043599) (lf 9298167914032467279916) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 107762541953072) (lf 1941613) (lf 1941613))) (node (node (lf 1225005488064806924) (lf 918813493921341456) (lf 135255768875116) (lf 1225005488064806924)) (node (lf 16443023509) (lf 8265096187314162008080) (lf 16443023509) (lf 16443023509)) (node (lf 65426915254295) (lf 8265096220299510841420) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662549) (lf 1062977065811017832) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573011789929414664) (lf 878296496611885096) (lf 1153055657374416952) (lf 10330573011789929414664)) (node (lf 4362592303) (lf 9298167903037351002136) (lf 4362592303) (lf 4362592303)) (node (lf 190221820510282) (lf 1130537656284774412) (lf 190221820510282) (lf 190221820510282)) (node (lf 3449251) (lf 828737101985349640) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 1153012773601722382) (lf 10134560903)) (node (lf 57727112241189) (lf 963880284506996808) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512069) (lf 8265042157312772997160) (lf 13490512069) (lf 13490512069)) (node (lf 15638241477) (lf 16846094424) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020005381) (lf 3244399) (lf 107763280150566) (lf 3020005381)) (node (lf 1062952877763674252) (lf 6346436645261274316816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843345) (lf 9298077843139431333934) (lf 1843345) (lf 1843345)) (node (lf 130307900154029) (lf 882806692436803640) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 945840594210685075) (lf 734173610880778264) (lf 1044925280483147812) (lf 945840594210685075)) (node (lf 135252682408102) (lf 6346436649659320827928) (lf 135252682408102) (lf 135252682408102)) (node (lf 135804250415303) (lf 10402988040) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913369) (lf 140754334629998) (lf 7986913369) (lf 7986913369))) (node (node (lf 7969822186296669536392) (lf 1134999476013858856) (lf 8560262136579375169606) (lf 7969822186296669536392)) (node (lf 1441187619047702584) (lf 7822194193255813709854) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 972862741193359374) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 1153030365385375752) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 90169349013516) (lf 1204359)) (node (lf 303139) (lf 1135014320024813612) (lf 1153051262549065832) (lf 303139)) (node (lf 1613893) (lf 7822320294045380313118) (lf 1613893) (lf 1613893)) (node (lf 123160269340830) (lf 1130511268542185492) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 107762072190996) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 116553870327843) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 9297942734051098345516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 972867689868099620) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 3408255) (lf 129754720993336) (lf 43433863553039)) (node (lf 1071952929991475342) (lf 7379481334988652527632) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 9298077853035035983936) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 1130533261996294212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 1134990677302861848) (lf 8707836071577133973542) (lf 47830836387863)) (node (lf 516157) (lf 783709903281045528) (lf 516157) (lf 516157)) (node (lf 53332287348761) (lf 1130534357481406472) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224653501) (lf 7969669054559328321544) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 891789696731316236) (lf 4630618117)) (node (lf 11342749829) (lf 1135002774548742190) (lf 11342749829) (lf 11342749829)) (node (lf 1630279) (lf 9298167906335885885470) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 747682760361295894) (lf 1892581) (lf 1892581))) (node (node (lf 92919001391241) (lf 3539291) (lf 107762206408726) (lf 92919001391241)) (node (lf 1400875) (lf 1135024764781297750) (lf 1400875) (lf 1400875)) (node (lf 1495254455082844172) (lf 7896125292435443646508) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1049465172316979368) (lf 1130522264866586662) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 711647915559436422) (lf 774708755769425936) (lf 135253218738246) (lf 711647915559436422)) (node (lf 11215908654132681342992) (lf 7822320286348798918672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134705007206597) (lf 1008916274136858696) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896947) (lf 1130537660177088582) (lf 7986896947) (lf 7986896947))) (node (node (lf 7895918115861830975622) (lf 107212987547678) (lf 1044953867785797680) (lf 7895918115861830975622)) (node (lf 532541) (lf 918817892102406168) (lf 532541) (lf 532541)) (node (lf 119311441666201) (lf 1130504670935449612) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 7305649318299359805448) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3277107) (lf 91268994875406) (lf 1105927)) (node (lf 11745435815) (lf 1008911880586788928) (lf 11745435815) (lf 11745435815)) (node (lf 48933166964805) (lf 9297942731852075089960) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 16845668388) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3211625) (lf 91270471270436) (lf 13624254603)) (node (lf 59926672416781) (lf 9297843639466133225488) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197523471) (lf 7822284274044454305838) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792429613) (lf 118757658394672) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956877) (lf 107212048023568) (lf 135256305746036) (lf 9731956877)) (node (lf 134152767963284) (lf 9298167898639304491024) (lf 134152767963284) (lf 134152767963284)) (node (lf 65426780905495) (lf 963886874261880910) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 1099005862830047336) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84122774184073) (lf 878307491728326696) (lf 8707755023276515573828) (lf 84122774184073)) (node (lf 516143) (lf 7379454321087469649950) (lf 516143) (lf 516143)) (node (lf 1810587) (lf 698139315632504846) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 140746615554056) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 140747018207246) (lf 11208351879)) (node (lf 31338833174537) (lf 112155421147171) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564270279) (lf 8265060171711282511912) (lf 14564270279) (lf 14564270279)) (node (lf 15906676901) (lf 16846258284) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 3482023) (lf 135251071254566) (lf 95117487743115)) (node (lf 26941189349391) (lf 7527028265980833103888) (lf 26941189349391) (lf 26941189349391)) (node (lf 7718215763) (lf 1135002771931119662) (lf 7718215763) (lf 7718215763)) (node (lf 16980484301) (lf 1130522266074546232) (lf 16980484301) (lf 16980484301))) (node (node (lf 1677893637) (lf 783709901133471768) (lf 8560181053094384680996) (lf 1677893637)) (node (lf 1515577) (lf 7527028270378879615000) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 747682759421771784) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 76974940848136) (lf 7986683961) (lf 7986683961))) (node (node (lf 1269907) (lf 878307491996762156) (lf 1153040265150922822) (lf 1269907)) (node (lf 141300197744825) (lf 7084333437505344225310) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980353229) (lf 1062934733740933134) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 1153040260990173192) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 1153051256106614792) (lf 90117)) (node (lf 19059408908) (lf 918841537910636588) (lf 9076870049835984470086) (lf 19059408908)) (node (lf 140750441922744) (lf 7895990176750040891422) (lf 140750441922744) (lf 140750441922744)) (node (lf 794719) (lf 1130485979774369812) (lf 794719) (lf 794719))) (node (node (lf 1122313) (lf 3211591) (lf 8560181040999756775438) (lf 1122313)) (node (lf 57727649128485) (lf 954875284275494988) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 9298113868637915480104) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 16846340214) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3187075) (lf 14496235568) (lf 774698310208405636)) (node (lf 91276186993368266130636814) (lf 9297915697060171284496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 9298167915131978907694) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 1130534360702631992) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 900827138058944536) (lf 8707908128071660404772) (lf 117108257235091)) (node (lf 1405158271937216536) (lf 6420241640352802766872) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 9076798002144061571222) (lf 1130504670667014152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338057388088) (lf 7969633025762309292040) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1597579) (lf 3522847) (lf 108861046964236) (lf 1597579)) (node (lf 1368227) (lf 918829986596020270) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 7896125284738862252062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 23623114846) (lf 1130531059751780372) (lf 23623114846) (lf 23623114846))) (node (node (lf 84122371432583) (lf 3375445) (lf 134150351650836) (lf 84122371432583)) (node (lf 128104447402121) (lf 123151745400867) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 7896071249239915102252) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863667727) (lf 107214061027363) (lf 118760409858116) (lf 43433863667727)) (node (lf 35737416622125) (lf 8264925050528321617936) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 7896161332227578953792) (lf 119311307530437) (lf 119311307530437)) (node (lf 1958121) (lf 140750642962500) (lf 1958121) (lf 1958121))) (node (node (lf 10268893331) (lf 774708756708950046) (lf 1153055656166457382) (lf 10268893331)) (node (lf 1548443) (lf 7527136356769936703512) (lf 1548443) (lf 1548443)) (node (lf 53332287332377) (lf 698139315498287116) (lf 53332287332377) (lf 53332287332377)) (node (lf 9335178535360133824700) (lf 9127198728) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 7969885229540465754124) (lf 9463472261)) (node (lf 125905692565637) (lf 918839888039215168) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 774711500119310376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 891797948437413910) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 135249997512726) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 5829855753602429288464) (lf 15772000427) (lf 15772000427)) (node (lf 15906480325) (lf 1008900880974069804) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 1071947981182058534) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 878297594512916496) (lf 135254426697816) (lf 1187857)) (node (lf 16443220153) (lf 7896125277042280857616) (lf 16443220153) (lf 16443220153)) (node (lf 9003002018649834406036) (lf 8265105225299742343240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1130531064315183192) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 963877533244899358) (lf 140753863868464) (lf 31337759301641)) (node (lf 1581245) (lf 963853888912998424) (lf 1581245) (lf 1581245)) (node (lf 1008925627905638600) (lf 1044920335097200652) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3260675) (lf 6789149491433807593480) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 118756785979406) (lf 1543626759)) (node (lf 11745419399) (lf 1135014321366990912) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 7896071247040891846696) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 12349300792) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140957195) (lf 3195245) (lf 118758262374436) (lf 1140957195)) (node (lf 95119232770189) (lf 7379409277394614468624) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679561) (lf 900815588220796974) (lf 1679561) (lf 1679561)) (node (lf 13429788191944845393964) (lf 138004547862576) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 12416508055) (lf 7379409281792660979736) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038389123694614) (lf 1135030259721961550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 1071986464089030764) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094446217) (lf 92369916117032) (lf 8781623064364780814404) (lf 101715094446217)) (node (lf 1564847) (lf 8264898036627138740254) (lf 1564847) (lf 1564847)) (node (lf 1728715) (lf 747682759824424974) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 7969876220142187741192) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 7969633027961332547596) (lf 77978150488493595035746308)) (node (lf 1288081174635470862) (lf 954857689941966892) (lf 8781695132953935151192) (lf 1288081174635470862)) (node (lf 581699) (lf 7527136360068471586846) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 747682760227078164) (lf 6376054815) (lf 6376054815))) (node (node (lf 13745036271621) (lf 3457353) (lf 1153052356020912142) (lf 13745036271621)) (node (lf 31339370061833) (lf 1008918473160097827) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668906181) (lf 7084333445201925619756) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 90170355744804) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3416479) (lf 16375513136) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 7527046280379342618640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 7896107289032050409536) (lf 1744981) (lf 1744981)) (node (lf 7449960495) (lf 891820488761327684) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295441557) (lf 107212584894488) (lf 1044926379994775590) (lf 14295441557)) (node (lf 12953526441) (lf 7822194189957278826520) (lf 12953526441) (lf 12953526441)) (node (lf 1777753) (lf 1130512367248523272) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 6789068426640514777096) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3309861) (lf 134149814779916) (lf 1089541)) (node (lf 10773348923201055662114) (lf 963865983540641827) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111478853765) (lf 963857187447881758) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305049) (lf 1130534358286712852) (lf 15101305049) (lf 15101305049))) (node (node (lf 110511187370119) (lf 3424599) (lf 7969822183543728963604) (lf 110511187370119)) (node (lf 128105521160329) (lf 963886881576763476) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 900814488709169196) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 137999849750566) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387275) (lf 684626312694005776) (lf 134153572876356) (lf 96216999387275)) (node (lf 35737416622097) (lf 864770298527350800) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 9298122889031309770816) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105581) (lf 1044943975603830854) (lf 2105581) (lf 2105581))) (node (node (lf 10268893319) (lf 864777994370547742) (lf 972885277557686320) (lf 10268893319)) (node (lf 2056383) (lf 8265006119719660945432) (lf 2056383) (lf 2056383)) (node (lf 53332287234073) (lf 10403020812) (lf 53332287234073) (lf 53332287234073)) (node (lf 210014103650366) (lf 118756383326216) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 8707836057283482812428) (lf 10000375941)) (node (lf 56628003282983) (lf 107215269249088) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044231) (lf 9297933724652820332584) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399556) (lf 3162467) (lf 8560181045397803286550) (lf 7379454317793767399556)) (node (lf 8633859947400709554314) (lf 7084234350616960499728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 9298113870836938735660) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 140754334040102) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 900809545336029200) (lf 134155988795496) (lf 26939175837705)) (node (lf 12684927125) (lf 963849490866487312) (lf 12684927125) (lf 12684927125)) (node (lf 1761367) (lf 1008918473160114252) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 1130537661385048152) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 48929945329673) (lf 1134996726899245086) (lf 8560262128882793775160) (lf 48929945329673)) (node (lf 2072765) (lf 8265096191712208519192) (lf 2072765) (lf 2072765)) (node (lf 1008925627771322520) (lf 1071941932861472780) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3350935) (lf 8560036922513145774088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 135249460641806) (lf 4764917767)) (node (lf 26940786663461) (lf 954873077803057219) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745161) (lf 900812289685913640) (lf 57730333745161) (lf 57730333745161)) (node (lf 6778560549) (lf 13288824902) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020038157) (lf 3342701) (lf 17181212708) (lf 3020038157)) (node (lf 846771849111306380) (lf 7895918111459421437968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679505) (lf 918829986730311726) (lf 1679505) (lf 1679505)) (node (lf 15906726061) (lf 138005219033136) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570224147) (lf 1008913528579162128) (lf 828752495148138532) (lf 5570224147)) (node (lf 16577454231) (lf 7895918115857467949080) (lf 16577454231) (lf 16577454231)) (node (lf 122610110881991) (lf 698136016694919176) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 140754334613612) (lf 16577781975) (lf 16577781975))) (node (node (lf 828746454143238280) (lf 1008898686447255592) (lf 1153049061109858372) (lf 828746454143238280)) (node (lf 35738356228145) (lf 7379472335485979164702) (lf 35738356228145) (lf 35738356228145)) (node (lf 1663131) (lf 882790748645785614) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 7969885227341442498568) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 6789068428839538032652) (lf 1335429)) (node (lf 999903581552459926) (lf 1008900885470511148) (lf 1153051261475323992) (lf 999903581552459926)) (node (lf 1630403) (lf 8265006123018195828766) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 828747553519894548) (lf 15101321431) (lf 15101321431))) (node (node (lf 40134926016521) (lf 3457357) (lf 91269397528596) (lf 40134926016521)) (node (lf 89464347826477860678582308) (lf 1135019267223158860) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14564270217) (lf 7822203208151649861676) (lf 14564270217) (lf 14564270217)) (node (lf 7986798663) (lf 1130511269615927332) (lf 7986798663) (lf 7986798663))) (node (node (lf 43431850270727) (lf 3539325) (lf 108863999754296) (lf 43431850270727)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 7822338327135587500096) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503516619794991923246) (lf 1044942876092203076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 17044108140563) (lf 963853888912908312) (lf 7969876236634862157862) (lf 17044108140563)) (node (lf 12953526425) (lf 7084333434206809341976) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603545) (lf 1062934733338279944) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436585663037500) (lf 6124994647185017716744) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 7969732107153134878732) (lf 4630585349)) (node (lf 11611218085) (lf 1008901984982138926) (lf 11611218085) (lf 11611218085)) (node (lf 8412634141899923931268) (lf 8265096195010743402526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 10403102742) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3440987) (lf 91269531746326) (lf 110510650499205)) (node (lf 8560118005452542083208) (lf 1135023667417153620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1495237412451287052) (lf 9298059827641410191404) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15638257833) (lf 891803996086911014) (lf 15638257833) (lf 15638257833))) (node (node (lf 96217938911371) (lf 756694357259911184) (lf 127556637229126) (lf 96217938911371)) (node (lf 35737416572945) (lf 9298023783451228373008) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704738771141) (lf 8265060189303468556360) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 1071965573368102982) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 918821190502998046) (lf 1044943972181000240) (lf 14429642899)) (node (lf 1126004373065121946) (lf 7896107267041817853976) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 119311441764553) (lf 1130494775330652172) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304224555201) (lf 135249057988616) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221666949) (lf 3309873) (lf 9003056020057410568204) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 963875884313002048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 7822203205952626606120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 1098963531296833558) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3309923) (lf 9002983967960930648086) (lf 5033287691)) (node (lf 59926403964941) (lf 7822104113566684741648) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 7379562416274619760686) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792478797) (lf 138001863180336) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1225005488064806920) (lf 918841536031588368) (lf 17181802604) (lf 1225005488064806920)) (node (lf 103366442385556) (lf 9298113855443775946768) (lf 103366442385556) (lf 103366442385556)) (node (lf 65426781003847) (lf 8265105227498765598796) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549861) (lf 1130533264412213352) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330573028832560988180) (lf 783718705078321192) (lf 1153056756886061112) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 6346436652957855711262) (lf 4362592287) (lf 4362592287)) (node (lf 1827037) (lf 1107970729880502284) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 891787497708060680) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 882783596853985294) (lf 11208302727)) (node (lf 31339370061863) (lf 1008916274136809507) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502125765) (lf 9298059825442386935848) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 15570526312) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489029) (lf 3285391) (lf 108862791794726) (lf 5167489029)) (node (lf 8707709974640019669132) (lf 6420223621556246741008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123158994157712) (lf 954858784151945262) (lf 123158994157712) (lf 123158994157712)) (node (lf 16980484325) (lf 1130511270958104632) (lf 16980484325) (lf 16980484325))) (node (node (lf 1220629) (lf 756694357796782104) (lf 140748494602276) (lf 1220629)) (node (lf 135252682408086) (lf 6420223625954293252120) (lf 135252682408086) (lf 135252682408086)) (node (lf 119311441649815) (lf 16845438984) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913337) (lf 1130538762775740532) (lf 7986913337) (lf 7986913337))) (node (node (lf 972878684850667656) (lf 783720904101576748) (lf 8707836089169320017990) (lf 972878684850667656)) (node (lf 1441187619047702576) (lf 7895981169550786134046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16980386013) (lf 1130522263255973902) (lf 16980386013) (lf 16980386013)) (node (lf 3522833) (lf 8560262102494514708488) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 91268860657676) (lf 1335431)) (node (lf 319523) (lf 864786790262095907) (lf 1153055660595642472) (lf 319523)) (node (lf 46734412161093) (lf 8265042151815214858270) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 891797948303196180) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 108861583835156) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 116553870327875) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 7379562415175108132908) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 1130522264732368932) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 3441023) (lf 130854232637496) (lf 25840603750411)) (node (lf 1071961176664260750) (lf 7527055287578597376016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308436063486623812) (lf 954868679756595264) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16040960233) (lf 1071964473856475204) (lf 16040960233) (lf 16040960233))) (node (node (lf 47830433718279) (lf 1134996726496591896) (lf 1153040263003439142) (lf 47830433718279)) (node (lf 516139) (lf 7895990173451506008088) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 1130537656016338952) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131228) (lf 8559964864919107715080) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 972854491231944716) (lf 2483200005)) (node (lf 15369314469) (lf 1135014320159031342) (lf 15369314469) (lf 15369314469)) (node (lf 47834058006599) (lf 6420241649148895789096) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 85222217875478) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3318163) (lf 108861718052886) (lf 110511187435657)) (node (lf 3154485291) (lf 1135024762163740739) (lf 3154485291) (lf 3154485291)) (node (lf 13758980293) (lf 8265060173910305767468) (lf 13758980293) (lf 13758980293)) (node (lf 7449976939) (lf 1044926383417786406) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 774698305241579536) (lf 17181491270) (lf 783705509597364358)) (node (lf 11215908654132547092496) (lf 7896107262643771342864) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510330671253) (lf 1135017065582280776) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 1107994370387132486) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 954852741804097566) (lf 1062968266563715120) (lf 1253401)) (node (lf 8389140541) (lf 7896125281440327368728) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 882790748511567884) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 7969732104954111623176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3309875) (lf 9529851918) (lf 1006706695)) (node (lf 127005338443943) (lf 1008911876090257472) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 7379562412976084877352) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 11141341222) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3228009) (lf 11006246948) (lf 11476787339)) (node (lf 59926403915789) (lf 6198817656675055681552) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339946054) (lf 7896071250339426730030) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792233005) (lf 138003205521456) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956873) (lf 954842291477438480) (lf 17181884534) (lf 9731956873)) (node (lf 134153036398740) (lf 6198817661073102192664) (lf 134153036398740) (lf 134153036398740)) (node (lf 103367511432038939215151174) (lf 1008922871206674510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1130537662458789992) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 900827139132686376) (lf 9076689904751377694788) (lf 119307280507029)) (node (lf 516127) (lf 7527028273677414498334) (lf 516127) (lf 516127)) (node (lf 1827027) (lf 698140415144149006) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 7969822176946659196936) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 7305793436785970806798) (lf 13355835527)) (node (lf 57728185999399) (lf 112155421147203) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012103) (lf 9298077839840896450600) (lf 15638012103) (lf 15638012103)) (node (lf 16443547845) (lf 15973179502) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3178869) (lf 17181229094) (lf 112711552835723)) (node (lf 26941189316623) (lf 756683907470262288) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 7896161322331974303790) (lf 5839151123) (lf 5839151123)) (node (lf 16980484269) (lf 1044936279022436408) (lf 16980484269) (lf 16980484269))) (node (node (lf 5704458261) (lf 864774695634100248) (lf 8707755005684329529380) (lf 5704458261)) (node (lf 35737953443865) (lf 756688305516773400) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804653068487) (lf 1130494775062216712) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597337) (lf 7969624018563054534664) (lf 7852597337) (lf 7852597337))) (node (node (lf 1269899) (lf 900814488306475052) (lf 8707908146763358076998) (lf 1269899)) (node (lf 106115624304824) (lf 7379481342685233922078) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135030266232471756) (lf 1071941932995690510) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293461) (lf 8707908112678497615880) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 78074720927756) (lf 155653)) (node (lf 156134677839884) (lf 94563234840611) (lf 9076897071433748742214) (lf 156134677839884)) (node (lf 140750441906360) (lf 8264925058224903012382) (lf 140750441906360) (lf 140750441906360)) (node (lf 6510338079) (lf 10403086356) (lf 6510338079) (lf 6510338079))) (node (node (lf 13745036271623) (lf 3227975) (lf 8560262105793049591822) (lf 13745036271623)) (node (lf 31338833158153) (lf 963882481382768716) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270277) (lf 8265105207707556298792) (lf 14564270277) (lf 14564270277)) (node (lf 7449944167) (lf 2097307) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 3219847) (lf 15570108464) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 6420241635954756255760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 7527172407557188288576) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1130537659237564472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408787) (lf 918823944382414872) (lf 1153049058962374692) (lf 14295408787)) (node (lf 1581241) (lf 7084324427007554584600) (lf 1581241) (lf 1581241)) (node (lf 9076770979996205891734) (lf 882790748243132424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693417238545760312) (lf 8559928836122088685576) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1335443) (lf 3178789) (lf 118756651761676) (lf 1335443)) (node (lf 1400995) (lf 918841538044854318) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 8265060166213724373022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 23623114840) (lf 1062934734143586324) (lf 23623114840) (lf 23623114840))) (node (node (lf 92918464454791) (lf 3424597) (lf 135249863294996) (lf 92918464454791)) (node (lf 101716168319113) (lf 123151745400899) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053954476615417994) (lf 8265006130714777223212) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 1107975678689460260) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 109964249595939) (lf 127556503011396) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 9297942718657935556624) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771155) (lf 8265096213702441074752) (lf 134704738771155) (lf 134704738771155)) (node (lf 2105583) (lf 140754334285892) (lf 2105583) (lf 2105583))) (node (node (lf 118207768879251) (lf 878296495940796446) (lf 1044936275599491120) (lf 118207768879251)) (node (lf 2056381) (lf 864774696573861912) (lf 2056381) (lf 2056381)) (node (lf 5973385289) (lf 1130484879725854732) (lf 5973385289) (lf 5973385289)) (node (lf 210014640652382) (lf 101164197019656) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 8560181039900245147660) (lf 10000343173)) (node (lf 15369281669) (lf 918841539252813888) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 7822194198753371848744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 972862741730230294) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7305658333195195957270) (lf 7379454313395251101828)) (node (lf 11745452171) (lf 6198790635077291409424) (lf 11745452171) (lf 11745452171)) (node (lf 13758931085) (lf 1135001672419491884) (lf 13758931085) (lf 13758931085)) (node (lf 15906726091) (lf 1130534359494672422) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 17181638744) (lf 9346855575561)) (node (lf 12416491669) (lf 8265060158517142978576) (lf 12416491669) (lf 12416491669)) (node (lf 9002984002601856041108) (lf 9298167929425630068808) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566579) (lf 1130533263338471512) (lf 8389566579) (lf 8389566579))) (node (node (lf 48929945346057) (lf 1008895937332641822) (lf 140753998102576) (lf 48929945346057)) (node (lf 12953559213) (lf 1008889885857792024) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627905638552) (lf 1130531059214909452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 7231871349203642138632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 127552879132686) (lf 2617368583)) (node (lf 15503581351) (lf 918844280247222339) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745221) (lf 8265006128515753967656) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 16845832248) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020005387) (lf 3244397) (lf 127554355527716) (lf 3020005387)) (node (lf 130303739125925) (lf 7526983229984559317008) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758963857) (lf 7822320302841473335342) (lf 13758963857) (lf 13758963857)) (node (lf 13429788191944442740780) (lf 130852286480432) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 3422724115) (lf 1008885487810928656) (lf 8560036937906308562980) (lf 3422724115)) (node (lf 16577405095) (lf 7526983234382605828120) (lf 16577405095) (lf 16577405095)) (node (lf 119311441748167) (lf 9298167937122211463254) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 1130534364192292972) (lf 7986896983) (lf 7986896983))) (node (node (lf 119307280490633) (lf 954870334661230632) (lf 9076770969544670511172) (lf 119307280490633)) (node (lf 1564831) (lf 9297915704756752678942) (lf 1564831) (lf 1564831)) (node (lf 2056403) (lf 1130494775464869902) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 8560172030501967134728) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 8559928838321111941132) (lf 1106053)) (node (lf 122606218043535) (lf 963864884028997667) (lf 9076843038133824847960) (lf 122606218043535)) (node (lf 614467) (lf 864777995108745246) (lf 614467) (lf 614467)) (node (lf 778319) (lf 1130494775867523092) (lf 778319) (lf 778319))) (node (node (lf 40133852209157) (lf 3244363) (lf 82473304375316) (lf 40133852209157)) (node (lf 57728186064937) (lf 1008918477656555596) (lf 57728186064937) (lf 57728186064937)) (node (lf 119310502109321) (lf 7379481350381815316524) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891648401540) (lf 3441021) (lf 16509747248) (lf 918828891648401540)) (node (lf 96218744414351) (lf 774698305979777040) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 8265042170506912530496) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449927759) (lf 1130512371275055172) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408773) (lf 954852741401444376) (lf 140748628820006) (lf 14295408773)) (node (lf 12953526425) (lf 7895981166252251250712) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348821) (lf 1130522262853320712) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 7969660047360073564168) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3326245) (lf 135249326424076) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 963865983540813870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 1008893184392675358) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821469) (lf 1130537656821645332) (lf 17248821469) (lf 17248821469))) (node (node (lf 110512261111943) (lf 3490135) (lf 8707691946493453205524) (lf 110512261111943)) (node (lf 828755251310133384) (lf 1008922877850550356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710733) (lf 7822320301741961707564) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 1130504672680280102) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 878285499884830736) (lf 135253084520516) (lf 87420906365063)) (node (lf 35737416605737) (lf 7822284257551779889168) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 9298167925027583557696) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105577) (lf 1130531063107223622) (lf 2105577) (lf 2105577))) (node (node (lf 118207768879239) (lf 878307491057238046) (lf 1044942872669356080) (lf 118207768879239)) (node (lf 1400987) (lf 9298023787849274884120) (lf 1400987) (lf 1400987)) (node (lf 6510288921) (lf 16845471756) (lf 6510288921) (lf 6510288921)) (node (lf 1720439936224313406) (lf 127552476479496) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 8781623033578455236620) (lf 11074117765)) (node (lf 56627600613383) (lf 954868685058244672) (lf 56627600613383) (lf 56627600613383)) (node (lf 1035945575462789314) (lf 7084333443002902364200) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3195235) (lf 9002902903167637831702) (lf 1138699)) (node (lf 1417261) (lf 7379382255796850196496) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 8265105209906579554348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 101165472088112) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035244958226898321416) (lf 900799095143686160) (lf 135255500439656) (lf 10035244958226898321416)) (node (lf 16443220133) (lf 1008885487811280912) (lf 16443220133) (lf 16443220133)) (node (lf 65426915254343) (lf 1135019264605536332) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 1130538760896692312) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48932092846101) (lf 1135014319085289502) (lf 1153040264211398712) (lf 48932092846101)) (node (lf 16980091053) (lf 8265105198911463276568) (lf 16980091053) (lf 16980091053)) (node (lf 778323) (lf 1130534357749841932) (lf 778323) (lf 778323)) (node (lf 3416479) (lf 8707610875103090622472) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 17181032462) (lf 4765048839)) (node (lf 31338833174565) (lf 954873085252239432) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123534344) (lf 7822320299542938452008) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906709733) (lf 16845946950) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167521805) (lf 3162479) (lf 11140464678) (lf 5167521805)) (node (lf 1062952877763674276) (lf 8264852992934283558928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1843401) (lf 7896125293534955274286) (lf 1843401) (lf 1843401)) (node (lf 139104127639757) (lf 17181138992) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 891802890870849572) (lf 10134659219)) (node (lf 16577257623) (lf 8264852997332330070040) (lf 16577257623) (lf 16577257623)) (node (lf 135804653084887) (lf 1130481580922486792) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805928259798) (lf 1130537662861443182) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 972861642219094152) (lf 1008898681950724136) (lf 1153051260133146692) (lf 972861642219094152)) (node (lf 11806208975238779568176) (lf 7527046288075924013086) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9224371956932425629850) (lf 891797947900542990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375377) (lf 8560181037701221892104) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7231790286609372577804) (lf 1597573)) (node (lf 999903581552459918) (lf 1008913530458210348) (lf 1153052360986968152) (lf 999903581552459918)) (node (lf 1663171) (lf 9298023791147809767454) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130504671472320532) (lf 15101321375) (lf 15101321375))) (node (node (lf 40134926082057) (lf 3490125) (lf 9932505108) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 1135019264605519939) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638012041) (lf 7895990184446622285868) (lf 15638012041) (lf 15638012041)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3359103) (lf 118759604551736) (lf 25840603766799)) (node (lf 855780147877691534) (lf 9297933711458680799248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 7896125303430559924288) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 1130531062973005892) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830433718291) (lf 1008889885857701912) (lf 8560181054193896308774) (lf 47830433718291)) (node (lf 12416524441) (lf 7379481339386699038744) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348809) (lf 1130533257969762312) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719085) (lf 6789077433839769534472) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 7969741114352389636108) (lf 1409392645)) (node (lf 95119098552453) (lf 1008901980485607470) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 9298113863140357341214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 16845553686) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3473755) (lf 10066722838) (lf 92919001325701)) (node (lf 1044936279962468488) (lf 1008923970718318659) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1495254455082893324) (lf 918828887218683948) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 15638241449) (lf 1130512369261789222) (lf 15638241449) (lf 15638241449))) (node (node (lf 96217938911367) (lf 878294295977984016) (lf 129755660517446) (lf 96217938911367)) (node (lf 11215908654132681343016) (lf 7527172381168909221904) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311307415701) (lf 9298077857433082495048) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852679251) (lf 1130534361642156102) (lf 7852679251) (lf 7852679251))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 1062958370958917680) (lf 10671546503)) (node (lf 1548349) (lf 8265042148516679974936) (lf 1548349) (lf 1548349)) (node (lf 119311441764505) (lf 85221546786828) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248821441) (lf 17180983304) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3326257) (lf 81373390077966) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 963875879145463872) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575395639430) (lf 7895990182247599030312) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 1130537656955863062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3342691) (lf 9076843001849941131286) (lf 9597722763)) (node (lf 26941055082509) (lf 7895891089861657165840) (lf 26941055082509) (lf 26941055082509)) (node (lf 61029271330887) (lf 7527136368864564609070) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792478765) (lf 108862053597232) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225005488064790536) (lf 79170071978000) (lf 135255903092846) (lf 1225005488064790536)) (node (lf 134153036562596) (lf 8265105194513416765456) (lf 134153036562596) (lf 134153036562596)) (node (lf 65426781003799) (lf 9298122895628379537484) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549845) (lf 1071984265065775208) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330573028832560988168) (lf 878297596123529256) (lf 7969885260326791331908) (lf 10330573028832560988168)) (node (lf 532543) (lf 6420223629252828135454) (lf 532543) (lf 532543)) (node (lf 1810643) (lf 1130538755796418572) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 972852292208689160) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 972855590743572494) (lf 13355786375)) (node (lf 26940786663433) (lf 1008916280780783688) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 918826688195428392) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 16846225512) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3309935) (lf 127554489745446) (lf 5167751181)) (node (lf 1062952877763625100) (lf 7084306408210998558736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 963865983540903982) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 891813891691561016) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677893651) (lf 774708756306296856) (lf 8560118002699601379364) (lf 1677893651)) (node (lf 135252279607446) (lf 7084306412609045069848) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804250415255) (lf 738675560167014408) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 140754334679156) (lf 7986815065) (lf 7986815065))) (node (node (lf 972878684850651272) (lf 878297596391964716) (lf 9002983994349209714758) (lf 972878684850651272)) (node (lf 1441187619047669808) (lf 8264916051025648255006) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 1044920335231418382) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 8707836055084459556872) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 9395634188) (lf 1597575)) (node (lf 352291) (lf 864786796906020910) (lf 1153056760107286632) (lf 352291)) (node (lf 42336097181701) (lf 9298059819944828796958) (lf 42336097181701) (lf 42336097181701)) (node (lf 193520556818520) (lf 972862741596012564) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 118757188632596) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 117653516173347) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291179273090748661770) (lf 7527136367765052981292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 1044925283906158628) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3473791) (lf 135252279214136) (lf 43432789794827)) (node (lf 1071961176664227982) (lf 783705505234534416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544182333624451366932) (lf 963875879145553984) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17248936173) (lf 1130534361507938372) (lf 17248936173) (lf 17248936173))) (node (node (lf 10256524826167014998022) (lf 1134990677303123992) (lf 8707908129171172032550) (lf 10256524826167014998022)) (node (lf 1414164371881738282) (lf 8264925054926368129048) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 48934106505241) (lf 1130538755527983112) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345131196) (lf 8707538817509052563464) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 7305793435686459179020) (lf 4630683653)) (node (lf 125905424130181) (lf 900825489529700416) (lf 125905424130181) (lf 125905424130181)) (node (lf 43435608825863) (lf 7084324435803647606824) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990885) (lf 1130504671606538262) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3375457) (lf 118757322850326) (lf 110512261177481)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980237) (lf 9298077842039919706156) (lf 13758980237) (lf 13758980237)) (node (lf 7315742763) (lf 1130531060959739942) (lf 7315742763) (lf 7315742763))) (node (node (lf 783713206245908618) (lf 878296495001272336) (lf 127557845188696) (lf 783713206245908618)) (node (lf 1378164161560985618) (lf 8265042144118633463824) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 134704470204565) (lf 7896161336625625464904) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 1130538759688732742) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 954849988058832926) (lf 140751984590896) (lf 13745439023113)) (node (lf 499757) (lf 8265060162915189489688) (lf 499757) (lf 499757)) (node (lf 123709622493337) (lf 891797947766325260) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 8560027915313891016712) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3326259) (lf 101164599672846) (lf 1543577607)) (node (lf 11342766215) (lf 1008913531800387648) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 7527136365566029725736) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 16845684774) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3309929) (lf 101166076067876) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 6346391609265000529936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322848423038629232654) (lf 8265006131814288850990) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429788191944845590604) (lf 127553751547952) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9731940489) (lf 954870333050617872) (lf 747687701318516772) (lf 9731940489)) (node (lf 12819308711) (lf 6346391613663047041048) (lf 12819308711) (lf 12819308711)) (node (lf 103366625961301253300994070) (lf 1135023662652096590) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974963) (lf 1108013062084804712) (lf 974963) (lf 974963))) (node (node (lf 101715094462601) (lf 918826688061136936) (lf 1153030369411907652) (lf 101715094462601)) (node (lf 1581247) (lf 756691604051656734) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 10403037198) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 8560117987306438590472) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 7969876223440722624526) (lf 11208417415)) (node (lf 57727112241161) (lf 112163272900684) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 963862685006020648) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 16846274670) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3252619) (lf 12348489776) (lf 95117487743109)) (node (lf 61026184060967) (lf 7822176171160722800656) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438002440724053245970) (lf 8265096203806836424750) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15906480301) (lf 1130531062167699512) (lf 15906480301) (lf 15906480301))) (node (node (lf 5704425477) (lf 864780748853870616) (lf 8560262117887677497380) (lf 5704425477)) (node (lf 4362543145) (lf 7895963151853741735960) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 85221278351368) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 8707493781512778776584) (lf 7852597305) (lf 7852597305))) (node (node (lf 156134677839884) (lf 900827139401121836) (lf 9076843028238220197958) (lf 156134677839884)) (node (lf 1153027620231151800) (lf 7527055295275178770462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826911) (lf 1130534357884059662) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 9076842994153359736840) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 639588116121894924) (lf 90119)) (node (lf 1302559) (lf 94568939372588) (lf 1153056757825585222) (lf 1302559)) (node (lf 1597507) (lf 9297942726354516951070) (lf 1597507) (lf 1597507)) (node (lf 6376054863) (lf 16845537300) (lf 6376054863) (lf 6376054863))) (node (node (lf 22541666164743) (lf 3293511) (lf 8707836058382994440206) (lf 22541666164743)) (node (lf 57728185999397) (lf 963882476215304259) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012101) (lf 9298122875837170237480) (lf 15638012101) (lf 15638012101)) (node (lf 7986815079) (lf 2097403) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 15838576688) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 7084324422609508073488) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 900825483825446976) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1130538758749208632) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 918817891968114712) (lf 1153055656032239652) (lf 10268876933)) (node (lf 1515689) (lf 7527046284777389129752) (lf 1515689) (lf 1515689)) (node (lf 9076798002144061472918) (lf 1130511267736879112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 5534689829625983565832) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3195173) (lf 127552744914956) (lf 1597587)) (node (lf 1351717) (lf 954858784151855150) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9298077834343338311710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321433) (lf 1130533258775068692) (lf 15101321433) (lf 15101321433))) (node (node (lf 110510650499207) (lf 3359063) (lf 140747420860436) (lf 110510650499207)) (node (lf 128105521160357) (lf 138549404860494) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 9298023798844391161900) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 140754334023716) (lf 16577781959) (lf 16577781959))) (node (node (lf 81605370723237347941498886) (lf 112163272884259) (lf 129755526299716) (lf 81605370723237347941498886)) (node (lf 35737416622121) (lf 7379562399781945344016) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307530389) (lf 9298113881832055013440) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248919785) (lf 972886381565771846) (lf 17248919785) (lf 17248919785))) (node (node (lf 10671562903) (lf 878297595452440606) (lf 140749836845104) (lf 10671562903)) (node (lf 1564843) (lf 7822284261949826400280) (lf 1564843) (lf 1564843)) (node (lf 5973385241) (lf 698140415009931276) (lf 5973385241) (lf 5973385241)) (node (lf 210014640652350) (lf 107761266884616) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8707754992490189996044) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 105558351282211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 7895981175048344272936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 1130522263792844822) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 140747555078166) (lf 7379454317793297612932)) (node (lf 15772016811) (lf 6346364587667236257808) (lf 15772016811) (lf 15772016811)) (node (lf 15906480269) (lf 7896161321232462676012) (lf 15906480269) (lf 15906480269)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 864770297789153296) (lf 129757942218856) (lf 26939175854093)) (node (lf 16443187365) (lf 9298077826646756917264) (lf 16443187365) (lf 16443187365)) (node (lf 9003002017000365523092) (lf 954875276826361932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566565) (lf 1071975468972752984) (lf 8389566565) (lf 8389566565))) (node (node (lf 48932092846103) (lf 1008893184392585246) (lf 1153029269094957112) (lf 48932092846103)) (node (lf 16980123837) (lf 1134990677303214104) (lf 16980123837) (lf 16980123837)) (node (lf 977398781112287384) (lf 1062934733606715404) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3318163) (lf 7305658325498614562824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 129751902421006) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 918844288233209928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 9298023796645367906344) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 13154607172) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167489035) (lf 3260781) (lf 129753378816036) (lf 5167489035)) (node (lf 130304812884133) (lf 711647911196475408) (lf 130304812884133) (lf 130304812884133)) (node (lf 1843405) (lf 8265042160611307880494) (lf 1843405) (lf 1843405)) (node (lf 16980484331) (lf 138004682096688) (lf 16980484331) (lf 16980484331))) (node (node (lf 5570207763) (lf 1008895936393117712) (lf 8707610890496253411364) (lf 5570207763)) (node (lf 16577405079) (lf 711652309242986520) (lf 16577405079) (lf 16577405079)) (node (lf 135804250415315) (lf 698134917183275016) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798679) (lf 1099008061853302892) (lf 7986798679) (lf 7986798679))) (node (node (lf 119309428007061) (lf 963862690173468712) (lf 1153040265016705092) (lf 119309428007061)) (node (lf 12819226783) (lf 6420241643651337650206) (lf 12819226783) (lf 12819226783)) (node (lf 1728667) (lf 85221681004558) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 8707745983091911983112) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1152999579327774732) (lf 1138821)) (node (lf 855771350710796430) (lf 963864889196724268) (lf 1153049062452035672) (lf 855771350710796430)) (node (lf 680003) (lf 7822284265248361283614) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 85222083657748) (lf 6375989279) (lf 6375989279))) (node (node (lf 22541666230281) (lf 3293515) (lf 6789077440436839301140) (lf 22541666230281)) (node (lf 57727649128457) (lf 1008918479804039244) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 7527055302971760164908) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 1130504672546062372) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3473789) (lf 2097200) (lf 1171471)) (node (lf 131403384971431) (lf 7822194185559232315408) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 9298059838636526469184) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 972885282054144068) (lf 7449927727) (lf 7449927727))) (node (node (lf 954846693886673028) (lf 954846689523949592) (lf 8560118003799113007142) (lf 954846693886673028)) (node (lf 12416524441) (lf 8264916047727113371672) (lf 12416524441) (lf 12416524441)) (node (lf 48934106603593) (lf 1044920334828765192) (lf 48934106603593) (lf 48934106603593)) (node (lf 208915598835772) (lf 8707529810309797806088) (lf 208915598835772) (lf 208915598835772)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 17181016076) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 963877534318641198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172896167502018) (lf 1134993975838097438) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821465) (lf 1130538756333289492) (lf 17248821465) (lf 17248821465))) (node (node (lf 84122371432581) (lf 3359067) (lf 8707836061681529323540) (lf 84122371432581)) (node (lf 1044936279962468516) (lf 1135023665269669972) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 7896107278036934131756) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047028777) (lf 882796796832153638) (lf 7047028777) (lf 7047028777))) (node (node (lf 96216999387271) (lf 734173610343907344) (lf 17181474884) (lf 96216999387271)) (node (lf 26941055115281) (lf 7896071233846752313360) (lf 26941055115281) (lf 26941055115281)) (node (lf 134705007239381) (lf 918844280381472840) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753462198504) (lf 1062958374113345606) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14429659287) (lf 900806791725080606) (lf 140750642249776) (lf 14429659287)) (node (lf 2056363) (lf 900803493592891416) (lf 2056363) (lf 2056363)) (node (lf 5973286937) (lf 738675560435449868) (lf 5973286937) (lf 5973286937)) (node (lf 17249050849) (lf 129751499767816) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 9002983962463372509196) (lf 13221601413)) (node (lf 10846892702916925472774) (lf 954870336271843392) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 963880284776317062) (lf 7379481348182792060968) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3228003) (lf 8560262110191096102934) (lf 1006739467)) (node (lf 26941055131661) (lf 7526956208386795044880) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 9298122878036193493036) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 138001057775664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224988445433233416) (lf 900827137522073616) (lf 17181769832) (lf 1224988445433233416)) (node (lf 16443220117) (lf 1134986279256702992) (lf 16443220117) (lf 16443220117)) (node (lf 48934106488855) (lf 7896161338824648720460) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549875) (lf 140754334449752) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846089) (lf 774711505823563816) (lf 1153049060304551992) (lf 48932092846089)) (node (lf 1564735) (lf 9298122867041077215256) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 1098963530625744908) (lf 680011) (lf 680011)) (node (lf 3424517) (lf 1153012773199069192) (lf 3424517) (lf 3424517)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 7969741115451901263886) (lf 9597689991)) (node (lf 22542605918217) (lf 963880277192015939) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 7896107275837910876200) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443580645) (lf 14496784472) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3211631) (lf 101166210285606) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 9297870661063897497616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1646737) (lf 8265060175009817395246) (lf 1646737) (lf 1646737)) (node (lf 139104127639725) (lf 17181925424) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161207443) (lf 1134986279256612880) (lf 972867685371478052) (lf 14161207443)) (node (lf 104465954029718) (lf 9297870665461944008728) (lf 104465954029718) (lf 104465954029718)) (node (lf 122610110881943) (lf 1130484879457419272) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913385) (lf 1130538762373087342) (lf 7986913385) (lf 7986913385))) (node (node (lf 972878684850667668) (lf 1008913530189774888) (lf 1153055658179723332) (lf 972878684850667668)) (node (lf 11806208975238779568176) (lf 774706002561171486) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305045) (lf 1130512367651176462) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 9076689871766028861448) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 82472767504396) (lf 1138823)) (node (lf 8191210140077751713934) (lf 1135001675037114412) (lf 9076897081329353392216) (lf 8191210140077751713934)) (node (lf 1728707) (lf 900806792127774750) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 882790749048438804) (lf 14967038111) (lf 14967038111))) (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 101165002326036) (lf 79790579942186610048679940)) (node (lf 89464347826477860678565896) (lf 1135019269370642508) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906121) (lf 8264925065921484406828) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663))) (node (node (lf 43432789811215) (lf 3383707) (lf 127555697705016) (lf 43432789811215)) (node (lf 1071961176664260774) (lf 7084333429808762830864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 8265060184905422045248) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 1062957274601717828) (lf 16040911023) (lf 16040911023))) (node (node (lf 17044108140551) (lf 1008913529116033048) (lf 8560262118987189125158) (lf 17044108140551)) (node (lf 106115288604825) (lf 7527055291976643887128) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288983) (lf 1071941932593037320) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719069) (lf 7305586267904576503816) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 828739301008605196) (lf 2483134469)) (node (lf 125905692598437) (lf 1008913530592428078) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 9298122870339612098590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 738675561106538518) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3490139) (lf 101165136543766) (lf 110511187370117)) (node (lf 1044936279962452104) (lf 1008923977362178134) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124496039062568972) (lf 7822338316140471222316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638012073) (lf 972868789379727398) (lf 15638012073) (lf 15638012073))) (node (node (lf 6420178585566483398790) (lf 774698303698001936) (lf 134153707094086) (lf 6420178585566483398790)) (node (lf 11215841098488869093392) (lf 900799095546380304) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134704738771093) (lf 963880277192065096) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 1098987171132375110) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429708439) (lf 86866653634590) (lf 140750776483888) (lf 14429708439)) (node (lf 4362575917) (lf 9298059816646293913624) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509721) (lf 828747552983023628) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 6125057697579801018376) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 7231862348606289805445) (lf 3195187) (lf 90169483231246) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 963877535526600768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 8264925063722461151272) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 11007123492) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3178857) (lf 9076897045045469675542) (lf 11476770955)) (node (lf 59926672416805) (lf 8264825971336519286800) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232104501263) (lf 864786791201767470) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792429645) (lf 138001997414448) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 79724190736521) (lf 89619861979152) (lf 17181818990) (lf 79724190736521)) (node (lf 134153036562580) (lf 9298122862643030704144) (lf 134153036562580) (lf 134153036562580)) (node (lf 65427317907527) (lf 9298167931624653324364) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547861) (lf 1130534363923857512) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560971784) (lf 864783498371137576) (lf 8560181070686570725444) (lf 10330573028832560971784)) (node (lf 4228243487) (lf 7084306415907579953182) (lf 4228243487) (lf 4228243487)) (node (lf 2056413) (lf 140747891376140) (lf 2056413) (lf 2056413)) (node (lf 3547567) (lf 1044909887320358920) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 1062927584633159694) (lf 10134610055)) (node (lf 57727649128487) (lf 1135017070347386952) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 7896125290236420390952) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 15838961772) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 130853024677926) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7379454313390888255504) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1008901980485697582) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 1130512370469748792) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704425491) (lf 878296495538143256) (lf 7969876235535350530084) (lf 5704425491)) (node (lf 135252682260630) (lf 7379454317788934766616) (lf 135252682260630) (lf 135252682260630)) (node (lf 135804116164807) (lf 1130493675550572552) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 140754334695542) (lf 7986815033) (lf 7986815033))) (node (node (lf 1302683) (lf 864785697394393132) (lf 9076770970644182138950) (lf 1302683)) (node (lf 1441187618913452080) (lf 9297933719155262193694) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16980353237) (lf 1130531059349127182) (lf 16980353237) (lf 16980353237)) (node (lf 3195157) (lf 9076770936559321677832) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 101164465455116) (lf 1204363)) (node (lf 417827) (lf 878307492130979886) (lf 1153056760912593012) (lf 417827)) (node (lf 97926681115943860034904130) (lf 918821190637289502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818520) (lf 1130522263658627092) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 79791760605869320014209030) (lf 3277139) (lf 127553281785876) (lf 79791760605869320014209030)) (node (lf 101716168335497) (lf 117653516173379) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 864785691690139692) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750407) (lf 3506559) (lf 17181376568) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 7822203192758487072784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486623764) (lf 1008911876090347584) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1958125) (lf 1130537660042870852) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 1135014318682636312) (lf 1153049059096592422) (lf 10256777027746147745798)) (node (lf 1564861) (lf 9297942723055982067736) (lf 1564861) (lf 1564861)) (node (lf 5973401625) (lf 140754333794312) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345000124) (lf 90169080578056) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 7969876222341210996748) (lf 4630814725)) (node (lf 11611185285) (lf 900825483422752832) (lf 11611185285) (lf 11611185285)) (node (lf 47833655336967) (lf 7379472340983537303592) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876163) (lf 882790749182656534) (lf 1876163) (lf 1876163))) (node (node (lf 110512261243017) (lf 3408225) (lf 127553416003606) (lf 110512261243017)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 954857684640317484) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 1062940781927301158) (lf 7449960523) (lf 7449960523))) (node (node (lf 783713206245908614) (lf 783715955024183312) (lf 129756868477016) (lf 783713206245908614)) (node (lf 12685090981) (lf 9298059812248247402512) (lf 12685090981) (lf 12685090981)) (node (lf 9003002018649834406084) (lf 8265096218100487585864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 140754334302278) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301653) (lf 954870333990141982) (lf 140753058463792) (lf 31337759301653)) (node (lf 8389107757) (lf 9298077831044803428376) (lf 8389107757) (lf 8389107757)) (node (lf 119311307448473) (lf 972862741059141644) (lf 119311307448473) (lf 119311307448473)) (node (lf 3219847) (lf 8707601867903835865096) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 107761669537806) (lf 2617319431)) (node (lf 15503532199) (lf 1135012667535654947) (lf 15503532199) (lf 15503532199)) (node (lf 57730333745223) (lf 864783492666884136) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 1269808) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 107763145932836) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 6420178585559972954128) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879339945998) (lf 9298023799943902789678) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788191944845590572) (lf 138004279394352) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 79724123619464) (lf 963849490866135056) (lf 6789149506826970382372) (lf 79724123619464)) (node (lf 12819308695) (lf 6420178589958019465240) (lf 12819308695) (lf 12819308695)) (node (lf 103367511432038939215151126) (lf 1008923970718318670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 1130538761970434152) (lf 974951) (lf 974951))) (node (node (lf 119307280507017) (lf 918841537642201128) (lf 8560262135479863541828) (lf 119307280507017)) (node (lf 12953575599) (lf 7822176178857304195102) (lf 12953575599) (lf 12953575599)) (node (lf 2056415) (lf 16845488142) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 1153022668803866632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 8560172033800502018062) (lf 13355901063)) (node (lf 31339370061861) (lf 954875282128011340) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906183) (lf 1008898681950814248) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 16846323828) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3424633) (lf 13153894448) (lf 112711552868493)) (node (lf 61026184060943) (lf 7895963147455695224848) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 8265105211006091182126) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 1130533261190987832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981044251920580612) (lf 878307490654584856) (lf 8707836070477622345764) (lf 10182981044251920580612)) (node (lf 4362543129) (lf 8264898033328603856920) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061571270) (lf 137997836484616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852466233) (lf 78074452492296) (lf 7852466233) (lf 7852466233))) (node (node (lf 19059081228) (lf 918828887084204067) (lf 1153049061244076102) (lf 19059081228)) (node (lf 1153027620231151800) (lf 783713201815928862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338135) (lf 140747891392526) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 1153049057083326472) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p38612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e6e443939304a54e660259300a72f102c349854d0889220644081c312061f6404e5395a546220a9c9c8bb106d15be2b785690bd94e4698b88d6a71f0bf412945878812199c28984248b0b16142ed8586a57b020495e538d8b6a13fc2c1538b8e7619ec32a53898a2a109298dc67b0a664c6a929c41124a54e1e349855908894e1646e809d0fbf22ec3ef538383be01c406353818d4e01d4229537f8086055c9ac537d8cde1ae2983c219260d4dee10d9374824b049441987eb91fa1faa9bcc00d03714dde10d827904a64ccc04e53758d1601a412a444d882611329b9c835100723cc40153718556125c064536f80f611429b6c7a9247208229b5c1a90c2e160a9b4c57108994d9e9b39097039644529b3c1c9039e42729b2d36526ce43941429116a6cf0a2414890dca6cb3eb47d282871f3d4d8e1e9860525e9243e07792f90db60b84487884191f221029b0c2bb060d4d7e1b68367055d14ae29585eca6bb0354081436186c20eca829c3e306dd237e43388dea09f414c827877d2091414e3c0877f20a508b610c803705b608b29adc0d5026d4d6606a8106a6af05b406a8028a6ab1e1c3db535387be4ae2432c39d10e621929a8c2ed05ea0b04082534f8eda0db42c0534d86ce16029a5c0d502094d260fd8104a68f14043a0534581aa04e29a1c225058200a2991c06126454d061ef83faa67f006c32a533d8d2e110e2058442a677102c0368444a6730e8c1d682eaa66f088c3528654a66b0954999d24f0fb14cc60b785690a114cbe1d185eca65b0a7c352807304cd4cae04d8827904e4ca648287da90a323f442853278d62094c992d24f11ad2136481884ca647102c221809b2643220448187d8a63f1dbc73f531d8a362434452c90111494c6e208848d009210d298cc6550f121cfc2f6490984324a6c11848ff87a20fba3e6c9090f9a22fc31047d18fa223fa211c4090845405601b803f20294c5e4818880a62b4c5498b90f504d6439298bc28304ee436298ad0db220a09c48765313843208b2988c07101854c3e562837f15e94c263c49308a61b3a0473787751ce54c2e3f38828a6131cf42f653078cbe00ec1175305857e036c09b53038eaa1e7a980c16d031d4bfe24d84b2821b06a430b821682130424007810ca4ab0f9492a52f5a5ea188297ec3d70246082a972c3d125c94bee3b087a4a5f30efc36d8790a5ef188c97ac3f325e72314463886e842707dc109481d8abe1e8694e881c880b188428b8200880717e43d040cb880a0e7c20140c98196003406447bf80a610c23dec00b0f7e1ef2978c6c90949115603f8454a5df188c976c7ab25d7245445e48079202201a22ac4130afa1a9c22a52e98ce210ba971c06102964b8c88052e78cbe08b2971c14b00ba42d40a5805f00b24b8a416c41310594b8e20990ed0d564b8a3fdc5370b891f1e3e387fa8a7315c422945298a5214e42f652e587760fca42fc8f310bd113e209844ea5c74b4c9658455220a11e42be91030eea4432970c4110442015401452df89fe17b296ec47525a14b6e15f82ea8fef24143fb48ed920623b26fecdfd1bf617b296cd2d511b14b5e33f8055086521f645d887ca5ab2414413444f8ae611e422752d388f64b4634e92ca905b15cc23c84528f971f2c41647fd8f961ff206fc1fb01bd4b3e06e8138a59b104c22752cb88261142964c6a3258f1aac18b52bd88264af23ebc8230c461f5c46452c587420c6a95dc6050c1e330a40cd2bb10314b0e383831aa5830c341d952bf89ba49363e9881e9137493444d52bd8d56114295dc917117906260c1818900514ae615f831aa56f17d42a052b588261152959c4130d561152958c8790fcf23f43f352af878e100244bc917112d21ee0bf887b0ff323cc3fc48e591fa2392956c73b0eb14aae37c86fd19a14aa62f992a787964a963c387a0a547241443b40098012000433186e10846239447e8878914f245c45352a1901e22fa3e9c7d3113520fe485883ea53f490c45f48ad918e22b294ec7d111554a6e43e88bb10554a662fc84cca52f21dc48288d8a52b07dc0fd8138a5270afc18b52918faa2442947c2030f224a3607086d124fd4a2e3d49289922a241a943c3c507f54a161cb83faa5070e4c91a5281844a0eca93dd27b07e149fe15f82f0a4fb06bc0f6527ba45e1eaa93cc787079a1c0c3d152778ee21dbc89e527580de03140078138a4e749641f852718fa61fc40a8526f90d6203e485880ea4db49641f7526b846649a61e482eaa4cf0eec1db8cb2a4cb105420b85eca4c713dc2af5261820208fc179525f84021e3c0b987430a85497615f925b87920eca92cd24310d5495e0c581f4a4ab07dc0d38212a4a719ec21a5251904a493e481882e827f045482d413d827a005c09f48cb92420fbc438c7d710e1212e3eb884a8f771eec4658636a49b23e448e524b8f560c1c48e884791f2211a924c6110f55211648b8844a48f05b4014421583ee0852922c4ff0a85490e4858908a483082c91fc869247b245c40c523b841648e648f8821918e208248ac917122948de1c8923587860fea919c3c905d948c61f9922f922a245c434522d87a20ee4191922b87e603ac40ac86f04061f563ea8814a453203c48587ee87ef180431143f587ee0e641fa522787720802912c60507a60822911c0bf03e9488636783ad0bd9) (ReplayFast.packedGroup 6 0x50d613993a2a563198c067803905b203dc9588422a86717cc3cd53fd80d24ff2a18c3490a7d50be431880ca85b16b42cb8ad4a857129c20f48b98d8622e2a14c18502e1501639d9404a84f199c2124bd996ee31bc0cc8bd8a84b197447c47eb85f6094a093c7eb024d508e02494218ce210caa0dc69b0d71505614690daa817036408253c98d364f228b5c2a300e603128afc69b274945768ae917522be09dc8b547eb8fd61f029cad39508894fd641185d0a797185410852538a7a494a9e1c0752599242e03a890aa73f128406f4e979d2a3a5c2f6539b9006002a9c9c3e306ed4e2e9a7865d007a236495184249767165c2d68bb2a70f1a24221537780ca0bec3458252a69f19743585335a7264e8a993c67708654c0e1f18370a5f71ed406552e787ca45c630a8214a2bb45748b8827322c9457613d828d22b948863528266922f1fe4005490f8d56114a485c69d08a524160e093c28a77499429d49038d524d3a480c05f26ed23f613c933491f31a2c99348f38cb2502a46ac68f2735234e03693ca91a30efc48748cf8f164882463c4112835231602d93f49177017c9cf48b988224e2a45bc40b270d22d610c92e691631e1c98148af8c124bea115c219045508c610c823084530864114422f843208ba20fc409083d10862048420884f102421342578436095a127c21b049d1116205844484a7086c129425184360942223c40b088d21ce2329414904721cc411481790e6205a405c87310151fce43987f290bb231c42e4895918e2312433c8c71129202646388088f9f219c3e747c990ce1f2242ac86710a91f8643387e090af22ec42b47c591761f12443c8bb110d1fa645d87e8912723e4449488b91f2222a41dc8f910751fc647c87f080832404020485b9216216a1cec90b07392246485889090c7245c431485991e621623e1c8f30f85127647e849c857b23f415e483d920a20f23f2c9050fc91ee648187b88c6f235431b48a191a618da44fc8d10c6d223e46786368ba322e42e8488d916a1742431c8af0ba1217645b85d090b722c42e844fd914213f242cc89f09f91276446849c90af223c24e439d90c60e7219ec85b067920f642b833c8f9f217419e47c390b20cf215ec83d057901063e7804080171f0c00547c18f82002a3dcc7b900151f163e2800a8f931f24005541f8d4611329e9c06727a54dc60f49370a74701b49d1538188264e029d7c461275d4dbe209936ea65b088c99653478f124d1a116c66504594cc620b9330a67b01b499e501580764052086c1f702194bc620a92f088071e1c20152fd8c1e4bf2983c287260d1efe20887bea50f0f7c943444f80fe113a974c41125d120b603f882c82e307e40b847418f121d02165c2250595099e1118266894b105425242478442091a218c411086110de20884368d9f1e2c367479f8f0e1e7a3cec7870f391e6e3c3879a88a7104c2294509882e1422108c1f70421085e0fb8216841f07dc10747a38f0e1e8aa0ec3c10f1d10ce2088432885f1044217457d8d4e15f296bc41125ad49e62fc9278a83713142195419874e0dc217ac0290c8e099a177c2ef07420bd29bac47725954dce034821b27d24dcc9ba538988ca4e22a0bc6a72595505601e9388a64f09dc993541380ea504635192caa81f120420985712701132633b84c8a81b0f8c92e483990ce20e2a05c28d0d614ff613d93fca81317542bf54078ca619243b654058d421db2993c21b05fa4c9a992d3250d614bbe30192eea807003c09d54018f7a220a9b4c6a726d14e26204865d27114ffe93783eca71f102c9c7453ba61217b40b785088a5714ec29544258812109212ac21b04a94ff610d868b04a94fee1e583b2a737086c9e9830127354fe60a2809aa7ef00bc0e5809ca71f153c22248b384364e3a455c5d11156240445953f58d164e7a9f9c65d0d0a1ac29f8c14b01354fbe354876c91bf1f8446f86b0a7db237c3f053eb90ee02729f4c1630382067a9edc1e327b54ece99980968af715ec9d945278a4e17b22bec41300fe15f422948cd8e2618dc477890511994f9e2fa8542a7cb1a74228c41300ea11429f1c6bb0e25238e48288e291e323f447853e185b2198c25793bca7bf20bc19b53dd83ca4f6e02280c691ef1c4c41c886711ed4e8633893a0a7b30b6425780f6a74314d49d04861922e21841ce53d787920d6a9cfc21b04ea4e7a9eac6bb0dbd4f2e2a793caa7a71a3c26c8442a797102c9e553d187960d4a9e5c2790d2e4f2c9d153cf83ca011406153cd88261a7424184508a93076406345458a8a17542a44435882210d29e5d3930889213609387eb110920be426882ea7931ae431e876ca78f0f741b753c58d3e0a8c050c48f01414f0e01e851502c610940cf93c190ea1ffe48187fe8993104402784c8a77f0d041d953bd8d761b829ddc0d5028604ea9dcc163033d4ede323864900514ed617b813aa7274e4c44344c9899610ca25fc4c9097e17b29d9c5770bd914e6209869b08fe14e29d8c1af03e54ebe030939686d30da41d953ad920a233431b40a18ce21ae204fc09f000202829d5c409006610929d0c41127414ea6407881aa6530b1c1d94877a65221da9d3c0330b0d1a5610d869504a94e9639d876ca743014c9d053a384361a5c12a53a1891610d299ac21b03864cd404f539f85f6094a9cec2f70281)) (q (ReplayFast.packedGroup 6 0x4a52af7c1fb03f24b846dd802b008e01446b38da308d24e2c358851911ba373c3ef95ef03920d1c6db55ef83f607dc04f9503028604e46d055ed882636f422d93d313fa3684af5c4ef252922c62fb83cb11615376355808129b957a607a8202abcf096437ac38f05691ba637486f50ca9579620b84130b01578e9398790abc308941118314abbf180c42d55dd89fe16cc2a046f3858a0c6a373c6f30dce1952aedc74f0ea61952ae8c2bb02325742aecc3e50c2e06dc10955d787ca069c10755d58c2e06a410855d38c2e06a410955d1864a492e1ec87112495573e1f281b5041d573637c84ccab971c8418b55c9ab724a8431055c78c025716adc95c3a542188aae0c1172b791fce3f988c8ab7f178c2ee8582ab7b082caddc8190c4156e61de80eb040556de12c8318ab671b14252451f89ee164c28f5183876e0c8cad951679f7e460c13e9166863b0e3c12e82ac86330c741d38318ab6b1f3497c55b385760b82abdc60b2af556c61f1825928320c5aad7c8710ba1563e3b0958eab5b48bc3d455ab908a0c0aad4c3c70f665432ad3c3c7254956961e387b3080143161e190c4a4930f6c92455a38cf2091a425c3071096137aaaac1732aa956861ef9282ab3f1cfc284559d87860ffa961c10f258521264108848aa4b17bca92559b84b20c5aaccc7b10195565e2d0861cab2b0e4c06555938b42147aac8c6db0f2512d624d84b4ab1f13dc2c8855eab1b098c829558b8dee1bac32a558987aa55863049560ab0f1d0ca0e55858ec2560e1ea87a8a8870f74a215581922654daabfc7070d5a1cba1c5c38b07f555f630589152af70f6cab0528b8c160f6c3b0928b2a6d558e1e69562aaef03f4abb557984660d4aabbc0f9005155d611982acaae719dc21a526da4da1e3aab8c75b03220dd2ab7c25d06dd55b61f7956ba4b21e42258d51b0961558e2f99562aad3140c0b8556784c604bc18a556582ba0bc2ab1c7af2a8d55863b087a8aabf0f043688790aabb08ccaad879505d9556e1198354aab30f14a96555789fe1602aaac74306ad554e30985b70c61554624d84deaa9f0f043c8554d83160d5aaa5c0790051552605482b6aa8f1bec9525521854a5482aa2c6fd01fe0bc2926d24d09bd550e30a9254aa4f0f9ca9355418b2e1892a9fc3db24761ea2a9ec6a7089954ee38887aa91371eac44d84deaa731d243c755378e925072a9ad2890f1d54ce3e8891aaa6313dc3d6952f90ba247aa96c3df080154ae29285ecaa5310ec2b055258c265492a91d5230965549e0989170aa4b16c4318484b90962272a91c8931025548602380c6915b22b448f551f8d4e1142a8ec75b0f51546e4338910aa33203c402551787ba48d61c29234aa2b0644a89c75b06e5544612c8314aa1f01fc966550d87ba43161c683fe9f2f1fc440f4f93a18a3e5c036806b1f253e5e8628fc700d23e5a862c05d00be0184862532180be118434b809d26421112a85c66b291154265688ac902462b0aa83c6732a0b011c123490b8906242aa81c05b0292025aa80d4490fb1491e03b9246a9ff1a5c12953fba7f61d62a7ed48902964caaa7dc7df013d53e6018814b2656535aa7bc09d25c6027aa7ac68b29e7197c35854f180f6504243bc02f27ee21dc9c454278a32509aa77c67f090a231aa23c079288d53b6345805b29d71f64a74d24f04a9539e017846728d153960268246a9c721a41f954c78cfe531aa70c827045d513e335944ea9bf185c10a54dd8cfe0154a3154dba81a099aa6cc04f0861535e32f9488a9ab19fc02a8436a9a70f7494154d18d12118c01894cf8cbe5312365c6cb05955336019809ca997197c342946d29114fe6016805b27f153262b98473121d531e02a8434a98b237c04d54c38ad615942f654c1839e027aa5fc471118d52f632e94b4a97714d43df54b98ce2121c46354b780aa5192929c05324a5231e02788c6a96b109421184f7296712d4449888ca8cb0a74a3248b38d2222caa58c08125b952be34888baa95b01fc96854ab8cd6108aa4cc69d2931528e348802d028a528aa54c669045d529e24f86cea537145494d47f98ff220d2a52c67109161ae2a51c3012943026ca4fd33304a5527634f949b8ce61ae2a4cc47b26dd11fe34e847f0d71525e34f86b8a92b01f4a3254938d56099aa48c05b27a64c8404c548f80e6031aa46c15b2806030a988c1df2621522e94b86b0a76b01bc0ab80d52769522601b82d52625521e01e822ea90b01a412a54838ae64f0aa40c3e306e551fe2e98582a8fb18e4965547b879249faa3cc18b248951de0d28170a8eb068c9a1547384ee0bec627547180e20774063546f8ce6091aa36d2d528d7236435853758d564dd2a34c5150849519e1418465253719ac989929b0849519634f867328c7099ca068246a8c32cec566819915c5517e1918ac6a8bb0e9c178545b8092122406254598cfe091aa00c163019e00d4a00545780e207740605401881650049c7545580ea120c06253cd80ea4f32a29c049091e0312a28c37906e9513e01f822ea89b1a2c13e8252a897017c13e93f6a893493c9d153b58d2e01b492793b504a5511e1899220a88b0f941b945278a62149a9c7c06b271d510e1c683faa8830f741fe543f8c4250f642d88be909b019c9e982ff109950ee3548266a8730b1c32a543782e200a229ec53d086d) (q (ReplayFast.packedGroup 6 0x208c43f8029099a104c4e88a0105b257ec6e58dbb1b7a36c4afc831705fa370c15486b71ace11745104a01882617642f584cd075a0ea46e38f631e2e3cbc50083171d7e0bf407a8a2494031a3c01c826905360a746c98f5102961174030960c93a339dc1d183ad05e217642f581fb03f2227497084cd044200a443f822709560ea4afd83171e45227625583a3075a0bc40fc83a903f6274444e8d7d140237e418d8317044600a474f8ee12bda370c3968dd69dc310442578e669d3f35f46e38e9f01da03cc49e96071ea2056caff82811b2537e66be81f903f607dcafb8ee11e463d8c74f82fd05fe00dc75f8df9044604dc01481430c8e581c1338f5104d257fa791d5f703f607dc0a081f903f628ec11180290822583a770d5f703f607dc6e58e2585fe05046d04d7d9afa57d46e3489d93a212ac1d183ad05e217ac0fc83a90bb207ec26684110052088c18b8a07147657dc6be889d1b8d35f616a82d91d3d28ee51d82ff05f63b0a51dc5eb0bc217642f38de314130bf46fe4a0783f607dc0a049d189560e8c1d682f10bd607e41d485d903f607dc7708db51dca3a2c4e882db099a10440148223062e3aa4afb83010282379a255c3a3075a0bc42f581f90bb207ec0fb84ab1dc236d443f8e8b05b6274426684110052088c32489a31d522824134939d045a3b54412869700da493c12982f70282281c0918de69413088c75489cf04e21c8c76e49d19d160b6c0fc81fb140212bc76884110052088c3208ea9086612242438d7d056209bc4e7487f9b6a3b841d183ad05e217ac0fc85d903f608849708823005213347688269082612bc33180391daa280c075895313a2299c21180bd10fe35f43f0960493a3116c22e8edd055235f244ecdb11b4236bc17d82d72bed208e0fc81fb113912ae25583a3075a0bc479181f903f6208c16b82d91b5e0884014863f048e09a416c84131b7a07ec0fc82d71b5e4b846dd85d90bd613346d883ad0752282418a8da113a20bec36d8a24941301b434b89f51ace00cc22e89a493a336c41d683a30752176418a8da105f61c949528a3a934b07ec0fb8141252a0bdc0a194a0904712ac1d183ad05e23c8c2f581f90bb207ec71284cd2c16208c4fa82691af2227612382210c7e00a2411c3a3075a0bc479184ab1c4a17642f584cd2c162804087870703f20ea40fd81f713ea58541108029141226944e8860f093648dc26f89f9113a0f4c411820aac2b07e40fd96150052584c4e85615939e584e39182b0ac230f4c1f84a0183f207ec5008a030051582e1d681f9075207ec0fb83152bee583c0148a071346582c500560f83ee282450189a52c17048c6f584af1b4135e6b05826b050235e2b05ce8904ea35d2b04d609050609dc74456099d3a09ac75d4e2587460eb41788f232c123894141826b0e463aeab04c1fb03f24b8472b4e2583f607e42088029139e07dc4d18a0725c20ea439182b113ea5784afb8725024637fa4fac15b252912ae1d183ad05e23c8c0fc81fb1b8e3afc25580290442192474f82d504d6273c7128f17273a3cbc4fa883125aa535cb04539da59611dc23a82b09c4b0e8c1d682f11d7e088474f826b1b8e0b544e786490bd6176420c950b099a2094500924f01da24e44fa8f2f25964b4c05e82b093eb07ec0fb869700da27d2255c3a3075a0bc47918ebf1b8e1c1c0fd81f70822104c78b8f2f00721a5c03684ab1d3e0b54335826b2626389441244ab9d7e104c797806d0d2e104478b80390c7e07ec0fb824704d212ac7a882a91b26052c22e809b0fb2389692789f58fd6094c9ce8df8895709a475f84131e5e01b434b84111e2e00e41d683a908b61974712960b10fa221c21284230886111425584f70c0e216c44c84df021e0bec18a80f513e9582e036869703f607dc41b937704a637e417b8f6782b604da712c4111e2e104c797845b0d5a09a475f806d0072364c15a814b068a0d1c04d8e251ece1f6c95194269e4717ac0fc85d903f6088c0148411082618fc2668f231b8e3c5c79780392c163a7c123826905360a746c98f51029611a403086892c1b1974a62560b88223c5c01c82d5140603b4b0396098e463d42affc4111e2e19ac16a803908263cbc4e882a31b261174aff5607927a104c79784111e2e116c14188b513fa274441580bd0fbe364cb02c06101353c8e2ec85eb0822133420995fb05ae19945018f231b7636f401f87231b861a2422d960385065806a3688b49e4712bc79155ff80c253f2791c4110e4a3c8aafdc63f08261044afd82d9140612bc0768e911e1624f4123829b053a361478984632bfb13bc4fe55fb83f236ec6de8daf0cc6091c134829905360a746db8d671b8600cc23480610d121ac446c88dd25461f7c212809d0a1606ec0e4818f1b4557b61d183ad05e2371c6da81f903f6372cafc82232bda00a413482830c7e091c6d755f99b96371c32c83a3075a0bc46da81f9075207ec6d8831705fa57dc16b8daf04424b840148dbb082636f4036845b11f157de0fc81fb13ea27cc01455ed8d0a19640fc81fb044600a420884131b7636f422d86b111ae4c5caf995ed2beb0b5c6d755f3844607e40fd95f304d20a3c6b38047005218fc12355f383f607e49708dbb0d0a088caf78029082618fc6de824708b64f4c14d86b11b42359c46e803300c21f7c04d95f18286) (ReplayFast.packedGroup 6 0x9d434b8253134a20c422e92d51e2608b402a8e9c919f018432c828f08c61a24a62400980c2102c0a5802b019e233c0048f1300aa014c74e8e2104320a04116882510561ee43ef8175012d00260a5845d0011233e32c828f08c61a2446f93f890ab00ac42a814b05b23cac14788cf0fb620c4427833705ee23a40298e1b140e37b49bb95031d6606f40e48e4306c63bd2474c5eb0bb2133478584af08d22c2c2778ca8919f19642f581f90bc217642f381fb25464b541168e9725c23c2c2578469084521560a585eb0bb21a8c965845708e211e426688552bd6233a42ac14b05b2002442a8f1305ee0a3c19b93f90fbe214a467c2d91bd612bc2778b0a90ab052c02d80091e26215414782fb289a4ccc9fc485580b63c4c7578f0f0cb20a3c13394fd1d220a643c08ef08e6320ac3ef94f68a7307ec0fb8313028111fe3918006801312bc95840078956004c00a83ad0bd617841d485d90bce233c29c8317000e0024140828f0516215423f8ea31eaa1cc478048558bce36bc6e18db70e6319cc34f83651b1d11fe2ec85eb095617842f388cf075a0ea429c8317000e09a40048281051e0a2c6ba84cd063600ac009801507460bc40a587311ce611fc25794991e1511fe16c85e10bce2c2c42a8e911de23c2c339836306ca4acc23f858290ab0b640fb8bed0cc64f8447488eb0fd221f442a8a01084d1cc63988f130cc64f84257845d13ff23a443e84228e631a3c20582d90d761a7c6c08e8d1de219cc33193e1095e195447089ff0e621eea6c0c69f0bce0d8c1b28d810ce6363e32a83470e8136062f084390bce16247488e371d4a12bc2ac8cb89aeb004c00a85e700aa3a746e98e8c8013001c13483ad075214e418b85d90bc217ac2f388cf0956004c00a80091aea1064512828304fe363c6c08dd38d3e19c41b286550e82121c9be4d758012359c16c83a3075a0bc425583a90a720c6c73d802b0bd617640fd81f7099a361433193e1095e23a44758bed0fd221f442a84270272280608782f7028603dc19c8cb501a20f4c1dc860f0416206c407885b0a1e0802004c3ad075214e418d815b03f607dc1d683a90a7204e418d4007875a0ea429c831b05ee12ac1d182f103f607dc0038009005628046ba8d670092011c6dd8d7d1b5e198c19b93131b2f4b544274d7585b20cdc42788e325aa4f841168a25944a01540248d74944b36140238e90940317ac2ec8dcb1b2e0b6402484cd1e3612bc62080b11615001e1d683a90a720c5c18d82f7095600ac0038d7d14021994989882910a20cdc1d683a92be20c6a003c3ad075214e418b831b09560e8c17885eb03f217640fd81f725c213340038009828604e2003c05103f607e497082f70056001c0048a251ba60b6419b884f10a6238c3ef93e1012e385c0de81c91c4b38fc1b18ef09ba736ec22e8e24944b07ec0fc92e101361f6c3ec87dd25464c5c428833705b236ec6d1866329ce509c6df8dcf2be6370c14e869f09224df2004cdcb1e360b6425782591881001e0fd81f925c2001c5128dd3013e1f6c3ee92a30fca21440048dcb27b23c6a004c05d00c2002419b82d91b76368c6de866329ce1aac4168dbe9ba7017403081fb03f24b840fb81bb1ba600240dc8e9f06c6386c0e48ef49d3f017400483631d3e15cc0e481cf1c39002635d8da7001238fa74fc6bb1b6e3bc4004c2d9095e00226e9c05d1c52393c0e483631e01289603084571c4a374c5128f329c4b115c5128dbc9ba70b6419b884f11c64f847858a258d564dba500c02b0bd617842ec85e71afa36bc751814b14020cdc427885311c61f7c9f08e9100a6382443f94f7012e115c0308a2490ff07240de8e8d06c638da29cc87f0a72395a6bcc6052b7928969b78e9694031a0c355869f1d2a3a74030865908c6531229cca0110fe14e41348d7905020a0c133869f1b1d14e629c887f1cf635f4116882910a2364c0fd81f70282377229cca01095621fc73d8d7d0bb217842f585e7119e00ac6d78d670cca0a049898825249e289429c8db100be22ca29cc6bb1b5e1994015828126264b5446c882b0fbe20943ff8219002600547128dc30d3e0a846db8e9f1b76102429c87bb0e621ad432a45398d1a1a3c6e98dbd0a7252646df8da1039e540a74fc3a300a60d4a712c6850d62115c234846308d636ec6de8dbf00a653244878da31b4e152c6fcc05d1b8f06f49dc4a2587460eb417881fb03ee389461d4a019b5617642f584ab009213341d183ad05e221fc73d8d7d03f607dc5008a25045a20a4472885127c2364c7b38dea9b270bfc0a38336944b01240fd81f71d2212bc6478c4105fe02c409b8de0940301245008a251d2128061348049050609ac50084af1e2627447574c3f82ea1f1243fc87f1cf5274634f826690ff17642f581fb03f24b8426684ab00a2011c01583a3075a0bc435d823913a236ec6b38da30cc621fc6d882670d061a7c6e1828f2bdd21fe13a887e93a30b644e88a25895e280664787111969274616c8d850296274475782670d561a7c7858f1308c60a3c61f84ef15e1274617e8275187520be17e869100be0cdc4178252913b15c41b9487f83f607dc17e869100be094c4188833106e4a8c47887df29ce1c4c6df81411b421364a818dbd037a113c6d344ab87460eb417885eb03f20ea42ec81fb09562274110822725c2)))) (q (q (ReplayFast.packedGroup 6 0x379c0408ea900b2026473b8e572946208c7724e5788ae11a46b38ed09aeb001c1d4807b075a020418a94e7010602644118a3b2711359e26192d6904757bc73b40999cee09a439488232be235d46e98007010209a439488231aea374c0038e572be201e403e83ad0bc20ea42f38099051e3cac7248df51df6359c1b2831b1eaa16247ae82ff1d193bee79584d91d9b1c7c7aa40998e52208caf882691aea374c003807900fa3b546f3809909b23a6638f8ee49aeb35d476e82891d1535d614782811d39208e4118d709acf1b0c39482690bce57c472b836301320a3c1408e9d0cf2374c003801d266e0d1c1b2874081331ca472b82692bee38ec76a8edd1aea0a243448e8b0886374c44494e71b6a1f8401680991ace06f47074e579cae0a441478ecc9caf3bec76e4dd3809a374a704c1af03dd374e33c82e9048d208e7048e5b00e6374c1348e5f000e208c72b4e099ba6398c1398e5e9ba7374c0f48e0906ca1ca49864e53898e4d22705c157000d38267058dd304d257cc70480bb016e38de0fd8e99000d382633681dd07523822705cdd303ba09a405580732be60ea43368e09a8360dda6e9c269075a0ea42ec85e71ba6382c037807300ea01c418a8e391c76376c721827704d60bec7248e370e36541c1a283471c9e38247008e530a8e136471f851919e5382e6e9826903f207dc0038043018e208c7058e3303720d9cb044e0b9c160d8c71b8e3b05063922411c2e9104558262f085e70906125c2bf4dd39ba650060068043000d3a669a486fd02053a362ac8cf49c17582476e8e8d1d51382624786fd2845374e6e9815d000e01cc39495f29ba728040c882690bc217642f380c90182115c249849508fa016403780730b02374c2a08e0b1c1219e412382e91d323c4c7108f2b2c4a3d0274cc21b0d1609dc6f38db51db23b54a008e0e9c13179c2ec85410bc206442c08e092c4e58a4b128e9904e23d02b14cf2b04e23a52b13ce9104e23c4a704ce2104e23822705c5e70bb215042f081910b023adc7598eaf1c1658962a7851503822f22b11c04f098a4d22b10c3ad074607ec0828109009a0bb2b0fc45d088558760258102ac370574b0cc0430189585e0fc81fb04460204014532b8cd600fc9959312ac2b09bc04d560f868a150ab06d24f049d582e2e085b7089923a647492caac0f18441055605828604f2affc65904fa1ac2afdd2fd2bf348fc1f855f79dba118c76a4f0f88d211ac78754938102524aafac84110d939162ce81991c8957ce72f8e7304ee396aaf8d5f11d520a3c75d55f184ea09f476e55ef8e3a3a1278bcf171b8557b675f8d979b2e0cda9f6d3ed11e557ae5e9812318854f7e17e93df1165245e48b817e91a711844695321838a153c99054e7800e397c6d58147029637740378d70a9a3539ca68845b08ca3c9aa73cf0b1e26117c78754d1a9a23caa003c00729af1cac7424a018cee01242448a0091bf237c73354d188b23d02a62c689269d51b675f865f28d9208e0238822a943370c16a8e9ca76f4edc6dd4e579cae09fc73154318bd617842ec85e71b7a0b5474b54119bea0bec75d53d99d120bec6f04b35966a03d458453b995f203d457853b785aa3a42398c7310451387670e81cf1c254ece04d933311654e7602f93b311654e260af8af29df70a2c77d530b9b623b0c7598ee11bc54b8601680331b753d8e98580f69e7749444594daf806200b46d74d898502542a6c2c45728223614235846908c63d8a6c2cd8908b6361279bc14b005a0a3c2f585e10bb2179c74b8f0b1e663c9c16a94d70cee28942618053085e20a44158e1b0a6621443ef8f37066e00243b782fd1c863cec1b68eb2a58f03d45824141875a0ea40fd81f702824b1c9b752b3a7e64f4c6f54dc79c52371c72752b19e8e4fcc7874f6780b601746f8882d1bb53d8e78780b31e153d466c08e3e9e5f0d8c15b4f239e163c047484f179b5e36f4780c06129a13bc603688f89dc3033c0a3884d89b2213275fc28329ad3a9603084449d3f1b0c99b4e8d84e23a2a6e9c1f90bb2179ca18818e9b1f19dc5004d8183f207dc2b981b89afb08fc1754d7580be017475483631c75359e14882891d9a0d147454a258cee1214500c4c3086526960308285134927d613c89a5839e0272474c1f903f64eda42ac6710916525a398c827012d12ae398822c800f001c72f447f961203b46544007800e39da059c4792821002602e81bd012d001e25583a3075a0bc42f585d90bce001c004847f10aa23a40248045099a150450080b313ea2894787849508fa3c4c4d28f0a93eb0b642578cb7161635d40a389f51bb128062f385d9009201142a085eb099a11fc16c8d67095e32dc6ba8e1d1402504470d4d758a2a39ba6b3c0491ccd269633282830d12117c4d24a07819e051c07b4a018bd6176420c8459099a32a24d2d46d045923a60048d7090ab0e8c1d682f10956001c0048d7108fe012473385d90bd6012426682d9095e124ca088ca910aa237e735845b1ce52156023804511be1a6442a937c91bf0e8c1ad4855808a011c1d182ab06a511fe0158d670092011c0228dbb1afa36bc6d1847f0e46370a23fc663050622d441592d510fa23649c48dbf092650446de845b0d121ac2004cdab000e12ac01583a3075a0bc40a5847f10aa018400488cf1bea281c17b83131d76) (ReplayFast.packedGroup 6 0xc2099617009a012c32e80991cee23f43ff93f30e3e38a23ffc0990006104cb0b84d70096013432e88fd1b461f6c3ec92a30ffe21cc41180810826585c026804b01060eb41d48da70636524c15b83630d563d9c040841927e64ac46e384790a96243a6d3c10f1b41368e20996170096013432e88fd0d56020404d809f00b6072c7b385391b434fcc6c0c5eb0bc217642f388c51bf923f600688d911ba4b543ef809b013e01740dd887f1c020d8c6c08e1c90ff08bc43f48b99d22385c32f8f1b0d0a1ac446c88dd25aa1f7c98380091c49213632e868b0d611f767488e171ba60d1415a40039046135c73b800302861f7476a8ee500c2394c015868901c2026473b804f009a3b4474584c702120b3445a882510564c5c43e884c8fbb050c73b85eb0bc217642f381490fba22e46fe8e53001a4a5245cc689013239dc45c84c726920424015804f009a0b34748865f2c0122e6344806101c2026401993f311b2235c9519317109b110c22284d5099e52f23eec0991cee3ccc2638e532c460424015804d1e160b3474a93f325b222d2001c4d7013222e411188fd00061f747998685109a4fcc32e88d911ba4a8c3ef84250136027c285805d0376390c1b18ef503924e6470d484d813239dc0fc81fb1e16104402780291b420164a6747dd81c2026473b81fb00c21a24991809b0fb61f643ef92a325aa4c5c46e84450fba368c4268f1b1b4e132c45a82cd02152136303865d109a108a6d1c60701c2013c0268f1b1d461974a55884d893652d23eec0991cee13649f98f010fba013c0268f228fbb131c0fd8da302b20412001c223013239dc0fc81fb0056000c01980311b4e36844268da300f200a42088f2305d21f726d0c5eb0bc217642f381fb1d2e36847854da783f63c6c6d08ea29b4707ec6f58da11bc123f645c84d7013239dc0fd88fd1d1a00ac6d148fd80f223160ac92949173135c04c83ad07520c5c45c805f118a3b5477288d511fa379a6d1c03300623b447458da189960ba408548fd83ee056409e48c59172135c73d805f013239dc0fd88b327be20dc16687df013600ac3ee48b989ae026473b81fb1d663c0474482e9009a1f76263810a89af026473b800729ce003402c88c509ae01e403b88230fba22e447e8db11d6638e4016868901361f643ef931711ba4e3c77d8a251d6d23f604c800709ae01e44118e77118a1f7445c807700b2539c3458da1005a00bc6da8dbd1b4e372c6d18ef111fa196c6db83491b9d3686003805901321a2ca7394eb013522e6003805929ce3b746e18ebb1eaa00b49d947dd800e003479b87dd1e823caa3eec4631b41135e46288b909ae3cac76a800700b20034a7388231b7a37b404c8e771e663684a5187dd2615368622b84691ace3c2a3eec2ff1cee19e404c93f90fba1f7c42888dd066e4fcc1668f0b048e289414c8f270f023bd226bce77118a001c02c800d29ce02646d784630d1237fc03e84d7005a026c99187d90fbe4c5c46e8dbb1bb64e3c6f88da11bf628949594da180fa376c3838da09b77001c03e8e7709b2368438f8e4e9b431a2473b938f1b4236ec38f8f469b77003473b8a250e3e3c6a6d0c68901324d3a26bc68908c6026473b8da11b4e395c3ed87d925464c5c2218445271e134426b8dbf144a4b84a5e8dba9bff118c0038059013239dc6ff802d1b4236c446a871f1b9537fe003846300b2539c04c8e770bd617842ec85e701361f649278e991bce378c4598dfd0e3a37fa74cc463000e0164a73809901361f6498b924f1cee4f4c74c809908c639dc9bb871f26153b362538e498cba108a6fac697117536be73b8edd1bea370c003800d1e823b8476648b9918a001c02c94e7013239dc1d683a91b5e3cdc04d87db25aa392445c8e9d84c60c52724cf2b1daa50c445a8e949173001c78b94e700b202646d78e77118a3cdc04d87d9262e22e44118f01276d22e600380830562098403e94e700b202646d78e77118a3cdc04d87d9262e1f6c96a801b1dba3a746e18df51c92542ca7e8ee1116e3c4c3348f551eba22e47ac4f37800e0034afb8f4108ae3cac6de846908d61c7c79b4f179b5e4ce44628007001a539c04c8e7703ee208c7468f171e8250c46f695eb18753d06231846108ba3d045128f129e2f0264a7388c51b5e208c2f585e10106001c02c85d90bce026c3ec931727123c5c9db8e969e2f539c6d78e8d2672001c02c94e703ee3c5ca7c82d52bd637d29dbcde127a63a8a746d5f71daa379c76e8ee50d0a136499148c58106001c04088c505620ea403d83ad062a016400680991cee1c7c6c78e8d1d763a247548db1276e3aba6c7c4711b1d3a3600380591d1a3b947aa8ea31b963c6c9dbc46929f13a366d79339000e0164a738e21106e1f7c04d8e8d060230ec98693b708d25282986cedd08d23b42710c6911166094c6bac3011bcd2316003807b010201fc02c94e70106026473b8d75056a1c7c71f88c51dca3b447548de71dba36d423494a2918b026471088c51bf637d46f194251bd5231672b87d90fbe493c46e8efb118a52bc7aa4efb9d763b0c9f98eae9c7f11c46b34e21813239dc22b8d6725c23a3471084691d5e38fc1a288c51c2e20dc3ef80089c434b847248ebb28223882746cdf508d237aa710d60d0fb20d140048e209caf4fe46d54d759aea3b746da800700f6)) (q (ReplayFast.packedGroup 6 0xfc2780c3c904660d6a77dc2c51b453bd638a872e9dcb0afc919486781de0b82421c86710853b7605f8a3a9db30f241208ed5857e0bb238ac7150e2e1952768c28129f938062fc8e0091fb116c47e4ec384ea4e7275dc68b2bfd3ade1dd95e29d671804ae049f580be27d24d2c461134912ae01b84aa9d5f0a0ca7c487788ca21da754c03f28cd3a8e14e949491d302044744e9f80c2587a18ec0a906393a6630695d0801300bc0044e978bf2573274ac6112a7d3a4601694f69d1b0f24aad4e8b88d6512a744c03b045139be14194ca9cb70a247804e57807a51a25d9c5a917651fae03287ea90b3103c42c44fd881e13f219ec21f06791f3e10f87ce8f87087c3e1483d843e20f215ec21d05791276206849c90af103442b4e53877a57a26f5c6111bd5393e1e0820290ff01d443f4e45807e52aa721c06d29fd38ee23393a69c7300f4a134e37877e5642714c07f2991389613b93769c43104c9b448b780d622da70ec4d90d1e0bfc9f1453d8cf614f270dc4132c2d385e02a94589c1f0aa4a834e0b891e508a487c081121d38063c384c309764cbc9524dff87b648f448a86111bd608243ad81910b0537f69ff95e89bf718542de86309be30fc493795e89bdb18444838913247a2454438820b24920bfc9724deb87b61ea26f3c3c1101e490c10095552839378e0bd8de1878208026edc3cb03161d541ab4dd984b2414a6e7c60907aa1d84ad68dbc8aef1a9c2bb84529b97180c3104dc39b8619546e3c78924b9370e12d8717252536fe2ff86209b7b0dfc1fa481d903a08226ddc20b1f2e054a48bc0cf006a245a6dbc60b033208226dac10f041536c63d892ae9b5f18846d3d2eb0f51368e1f195109b43126c2e84d8f834e0f941b74d85862e0c6c06a954a9b030f241aa4c51877654e25ffc6fd05e12f663818402963b03b41014a3b84660ada33ac6751d3d23f6019865d0d1223f404e87db0fb24a8c98b84250b223a9247ec689006619742d3859f272a1092474c6ab256a185c1f282129177017ca26487f88fa586a3eed2d5289d14f6029853c89af122402480c68167123c9f240ad83f207ec05940a7a64a094a052c65d08ca23e2001c0031ae202b4052806f1c15029673b87dd014a029c03a8a010751029ea0080a68753399c73784591cd5029605694010fba026473b80a5014f2ffc00340a5875a17841d485e703ee01d4053807300e2029405183150b02313c5ec88ba815b39dca008e3709ae50043ee80991cee17842f3807500e602b4055806f00e2160443f83a9075a0c540fb8af3158a2b6c57f8199117728ec71d44d78fba39dc2f085e711d2001ca73807500e2160426b88bb1daa38ec76c88fd0a9e2cea45dc0990fba23a400394e7075201cc1d6806f062a22ec26b80750bc2179c03885811cee07dc47e8a3b15ee02a4a304a3b9c720bec6ed48fd9402534245dc0750bc2179c038858103ee2c645798b2115be02a47228ac889af23a400380750bc2179c3ee80710b020ea403983ad00de0c54a7380991cee1c6c26b8a3b11fa0aa457944d7875201cc1d6806f062a01d476a8ea909ae22ea47ec00700ea01bc1d48073075a0c54a738a3b18a22c645908b1d087650c2474ce772802394a3eec8fd0fba01d4240940111d135d606180c503d20aba3eec0031ae250046c08d750fba39dc1d683a914022ffc43f800700e601bc18a8d8f1b0a397a6c7c06f1bb9361603988df1cb651cc17d80a5163136063ee8e7291ab01b446a4d75892623f2628d4e7075a0e8c5828af305520baa5ffc15d1ca523f60018d70918b00fc335931291773b540368ee503ee01bc0388de71c4238ec26c8301106e2ffc62888870152111c0cc8b9891731bf4082487f8286394ca73400380061f7673b87271d0914e600e933e89af1a3c34b8ec2828319aca4340038106026473b84d70006115c264930d1ce6118c2348f0f098e3c2c29c800d0056012c0268d851c2e3a440a0865f1bd6016c0a487dd29c2025a3ffd2d5045d1f760dd81bd1ea114e620980991cee07ecb0b8e5302163abc0ac82cd05d21a2c6f58e91117600c492888b4816708840268028800739cc26b80831cee000c20980b3005600cc018802f2c2e21fc3ee40b39cee1c7c26b8003016614e420980990ffe585c027804b009a3b4445c814302924a546f547ff89ae000c0598539013239dc43f8eaf118a017c7688deb02921ffc04d487f8cee52fa3ffced114761ffa29cce77098e02640068059010201ec9a481431b1e026c75794ed1bd502ce00184d7013239dc0fd8419016614e4006805900f6131c38f8e530216050c16682e901364cac74593d90ffd14e673b871f0166197420c80030826135c0418099075a0ea418b85391d523b9402f887f0096013470782b110ee3b6423c81411aea313a43fce77098e02640fc81fb1ca600a4085814304420b349958e8a8a73231451d853900b61ffc411c14901351ffe3ec87df249e2374a268efa8a73378c6c0805f11f102ce001841309ae0204b0b804b0ffe050c72f814901664a546ec40b38166050c2099617009a1aac040865d013205246c08da10d0a236446e938b25aa1f7c28a887f013a4a547b340b38826585c026804b010214e44118143013239dc26380b302120b3447e805b029221dc76c48fd9bc24a6c6f848239c1e05246ec47ff89ae) (q (ReplayFast.packedGroup 6 0x376412c81a706e253e43ad8dea93d70f2c1f9886b101e50941a983e310d248f437c85f90f461d4c3a78787048e385c00a804d1d2e17ac1d9936905720994a518d8f1e2d1b9637183b907aa0fcc43595cd0dc60ee41ea83f32c3e0f2c2fc86f90f461d3c37285f910d6203c434923d07961e1ca1294f706a64caca7c81a71b1e0f9412f829b06e607c43b685670ada07dc9cc46e58dc60ee4b0f83d507e621ac40783cb0df217e43d187532bee50941a9824706fa011c0268fd1206e138c04980eb19611b8eb0f83cb07aa1b8c19986e506f20e547cb82bf0df60ee417683f1068e21ac93c880f25c11b96371961f0f0e08ec3728f552bd51b9637d83cb0f0e050c37295e91f2e0afca3d82ed009a4c32372c6fb06560f2c93c86e5046658a417683532aba040407d82250586060451b95db00521accaa446e5a4f21d4c3a786fb06660f547cb89ef13d60afca3d87150772529c07082032bb6203448a9561190a06bc13290528dc70e2437181872c3e0f2c3c381430df61b9415f82ed28f60d4493c930da6925032372d61f0df61b8c0b983d52c6a587c37186fb02e60f2c3c3930d2c661b940fb81a71b1e0f941b9822307661aa416194db003a01e4aed82170ba61e8a986d61f07961e1c1ea92790e9e1d4caf8948707720fcc434923d261958d6b1480e1077251340fe563387ea21ac40792268dc75184b0f83cb06a608cc1ab87530e9e1e1caf886e28dcb0df41ea8c5717c631e41dc960d26551b8e0a192b329d518ce37286330dc54c361be930cac63203cb17c3b9040558b63068cf6ac57062c1ac54a381d620fe435880f107e5094a5182dc8f5b1d6c38387acac5308cc177561f84760ee41ea961f19a2589e198922aac4b0e24704561f8f6e08ec742961f2ab6340ab0fc3b907aa0cac1f98869247a24549959561187235940d4961f0eb60e24a22561f8f5218346b1555d857e0f2caae5617a89a2c72b06d3a916395826075901cac0308e41a955ff84720d62ae6c80f2b9957deadc8c48abe709646c755f183ee069c6c783e507660dcc35482c30a72099aaf7cd6310d248f47b355eb82860cac7cb935b1a060f2420195e9879608cc37d95e3a6a257460c38352ab9b0ee458e95b91975100e37c8402a90f050ca4355c187722c72a9dc60d2a7508ee1c4823aab5b1edc887551d87a63d9aa76c2c50765532e7958920a5774af42c24f1797ea4aec78b423ba99608ec1dd83d507c653b41f98331271209646ec83711b1e06443ad8bf50c224db2a76c3e310d221ac91e8915101e53b4a7c86112a2b37aca8a8208a9db21ac4078869122a0f8c0d3951d29d956ae2ea85e30999564621d9100aaf356dc18b82c50271532e11d94cb06660f541e483bb2af208cc12c8dd906a60764156557987c60afcaa58919103655e45f192c3a4924b0cb03557987c6069ca8e8c7ea9970f54a6554619cc25182a8ec3730c1a5472aadce87281955563c892911c9d552e921880f1c9e1e44a9fc0e10da251eaa88c9110faa2c72a30ce5f28191e9e1e48de6847754449ad83bb07aa0fcc435880f29ee0f549ad83bb07e621a491e932b10d6203ca7c935b07760f541f98869122a0f946c781a70492088c1b9875b0d521ea43d385fd0c121c1c10b810f00f251841338ccd0ed208eaa88c3bb07aa533c1f98f9729fa3a34a57c1730e8652baa83c78b05860ecaa65c3c90776532c1f9532b8c224caa99fc3bb267e0fcaa7fc06f018953f61e49578a8d321ac1f94f1b87920ecc1a9823f268508ee9ad83bb07a25184972886910d6211440792431bce3c6c18182010f1e1e441d08cbb02e61d0c36894a706b208eca345271a4e2207a931c58f24c553e6adc8bf4a9ef56e464b54edab72330aa75c13d20b5533e1e494cb9bce21aaa64c3d7041552f60fc925ca96b0f04a57d4a104014fe609a93f8a9574be4a8d8f36a947089c1a954a1a52250728c1d183292b210440942b386da0acaa43c13d25664172a39c23f269551a69ec8655057628daa33cde7103551861e892e5057656ac43454598eb20d5aa27c75906b13b7635b8edca89b49bc1f9544ba47e0fca7a0c6b71e8150e61ac8e170a8950c65c7837f203d3c5e5fa8f171985509e1be837f16fd3cde36d8f36a84b05cc100542386fe2e72a08c04b031d50061d083ad26d14ffe1d08354a7f304cc01453e5830200a29f1c37b21f94f665098a150ca92026404886ea73b4e7440d53d3877e56e49488790a76f126c68f53b390d64e7640795b8a7330ecc9bb85eca72b1d0c1ad4f5983163d629c4c333066231229bbc49f09420b2a9b4d28128720eca9adc32b0662325a99fc86b2673490c6284f1787a63c5a997c3312b7249bc1fa48d186622342982d30526b649aa995c11504154c9658e8d50a6472394414530d98ae31fc97e8be2a6170ecc94082c30ca94ace9598cf7022e3012970cb1d18f14b6612082eea567045408c8c2ca563084c10a807702754abe0278436a5374b541154f9786660cac62b4f67822e183c1054f5d847e0bba7acc4290b7e15127aace8528193d4619592e49e8f0dfc88f4f4184b202fc15a4f3781de12d2433c6db10cd3cce16194a69e5721c41f84f27a83a05cc3a185449e470f4c1054f1b901e2c7278bc117041523461dd92f911a2244c1cd887107e53c4e1f283b29e1f0b0c3674f0b86fe) (ReplayFast.packedGroup 6 0x58a41a982ed020206041d382c326864aac13095daa64b1b7c0a1839504660f24af14d7daa32075a36fc6df02da1e1c6be86d1000650326bec6df057e35f40b683e30f811b7e0b686fb0dbd4a1eaf88baa8dbf0fe47cb94611afa0de40b683c9250e1b7c93c87a30bee0fd4435880f26491b7e1fc8f971afa441c0b6878d07920b340a183490e9e1d4c1a3909521b600ec3328231104a20a492788e5220e436c33282ed05860bbc16686330dbe129c31a86bb26a2442400a8043266e3e8c876826f00be0952943d4611afa0fe40b683c9028631945d5808f1f4657c493c87a31a2e17dc0768d25203a05ecb208043250e4252af8c3490eaa42540bd8d24a8c30e246be489b8c1a226a992c3b9264a080458e817b1779509e1dc925b82f608026bec3f902da1e1c0a1925b2bee57c46be940d28c2398c6b8828b284e31926bec2bf1afa587e0378073062957c6afb925b07f205b43c3823b14ba2964af855f787c6496aaf8d5f725c306acac6525b87f23e5c92d92e121fa08eca13525b87f23e5c87e925b29d7509c63283811755496e1fc8f9707ca050c11d8cdd18260454a754f979f2e31941948cdc8f831e1c1e4925b05da17641a387a28dc73f648c6826f22e50fe61fc8db102d9147e0bd851e87f31f040b683a707f21bec1e486e30f3954461e49399847e587a9b6c015004e063a982c3e107fd4a1e00c818e9b770f243a987010f391f06acc816c8f2718441ed837106de1d6c0c8936c861303b40ff416d82da0f8c184435d87822c72184c16d1b760d741e4816d061208cc1d382ed1d1a1d0c9cc87c10f2657c2184cdbb04924e643e08cdd02da0f3c632832907ca304c9958309103d3a9e08c8d1e9b8f1d8474a4dbba7321f0466e8dbb2c9a0e1c6324dbb82da0f941e4939902da1f046dd8233055e0e9c17682ad19ba050c6098dc7022a416c82c82fd0e3641a26ddccdd079e319419490fd21da09e41f28c13022a18446dd47c187ba05b215ec2bd0f81371e037930482db3a9c6e39399250e296452e816d057e050c1c4838704c62eac6be8c650f6e5444afb565189ee2072753d2872732371c52c8a5d02da098c13282592bee59446329355048251d47534dc7a7324a1c0b68dc72b9a304a6e3d399250e297452c816d252607dc6e356539ffe0a0c7e05287870a4a1a6bec3c92c8235f2b28d5f70f121e2c32a55cd87b65732b27cfcf1fb209dc7ff554b8782552a6becd7d01814a1e943816cac9b0ca4ad65649812216bc0ea416da732592466e816d06525934887416da7325924632838702d95936b2487b6a72b0f049ca555587825552b25c08f1ae159261c2816c917322e41755647842601dc10a4b7fa1da3e8c86d9095220609bc0e58b7eac8b43b482d83012211590602180c0ac7f35fc6c1828d1b2151d61e4963e9aff35fc76782911dbd3c6e3ac83548ff71acc32a416da7320f240a183fb14ba296466e92ab25c208cc12e825f1d1a0d4ca3a82b70cde1fec6099305022a3dfc6ee905b1bbe052ca8383b3200a1954025873b268605b41b947fb9d1a08cc15b866f07920d4c9cc83fb14b229740fb95d91e36541c69487fb175619542cf873b0ec2450aa3ad39925c20f24955825d07f633740a182a328ea304c982811520ca41743bb8e94a8eb08cc1e483531d1a4e641fd8a5d2bb234a478d8bab0ff6167c3db91449e3707dc0c092550bbe3c6a970d2ab07920fec66e8a5d028631941948e611cbe0ecc97083730d52099c03c95cf20b6045460952e1a1fa01f4133869f220a0a1c14890db1f4608fca3a92e0a5570f241fd8cdd14b22974b208233055a0abc1b8836f1d1a0d4c34d92ab00e21cec3378045005219540fd9506ac87010c061564187920fec52e814318ca0ca473090fd1cbe43b413c836f1f4601c497081a31e3558fe120866f06a93a9e7848f61050e3a9ab1ec3b30bd2037ab1dc6a900f2099aac0c3c10402205cac05639ac720a1413c90d8ac733e841368f9eac6f58dc13d82791f5958de87a82911f4158d61ec9560aa23023c6cf52e1879201c497080c08f270f0436886fd0f26544468b52e1847e4b82b19c7a91bce2462184cd1f108e0c22b0fc04305d557de0a1940d297a07ec00194e700521b440809620abe34e64a8b8d2c9e370f241d98f1b030e4d0aae6c2bf062a4a4c08787072b9a581aaf5c3e107f5371e76c8dc70e2941d681d8fd5028a41d2ae6d239249155be0da956eaabb0dfc87e539987d24e62aa4c3e724b93b6637b8ed886131c4418454af836e0dcaa51c19106ed0c2608c8308a73356b41999399290e3224ad6823b2732521c1dd83d52a9621aca1383f0a90f0f8c15f83c904660e1c12c82ed25261c6c157539986560f247cb8d0304660e1c1dd8355295e0d4a9cac201283a4d260b99394a61b045c3078dbaa5c301141a952ab82da0d4a931c3b907e540de1dd878e9fa31edc88f4f17a6aa3a1a4f5cbf52656325a372c2bf07961bec3d186e3868e0bb211dd61f04761b8c372833126b64e241ca83b913d632ec58e880d114e0f8c7a08dd904b2376c6588191035e0dc46648ccd0eb6182493149eb872a284c50a83cb0bf24aac3d1874f0ea61c541f18dd904b256dc0d38371021e2fd43ad8e948dcb0e24371961f0dca27ac1dc83d507e6573443549eb87720f8c1ea83f310d6203c434891513d6))))) (q (q (q (ReplayFast.packedGroup 6 0x58f4ad64113aa2e05b4089943117ea304ca7cc3312b5950c60208d3f87c634fa089d51700820f8c0b6963d28622fd460994f9077e044aa18d6091d4e50c2a8dc08f2c7a546ab04cca507760f4c1f98ea710d134fe12c879297972f2c2d785a71a7d2f2e5e585a51769546e7d18143260a582225cc4b92a364be2b2cc14302124d6c80f565580824d061e19340aca319cc3378358ac9b383c1ac564197560cc45c7563da7125804652563b8e0e043c18c52b78b6613fc21492b6ac5b00a49fc82c52c7906d60da958cac030cbc63255eb848a0d6203ec07d063157a61128223062d55e612c9578abc3098cac68077063148ee92483db0c2248eaacec1392bc155be1a98a37048d545612d8318a6531e2c99454f789fe16cc2fa84290a7d53960da81b10051508e11c93fe903b1e241d946df858a040c0259600808353941e5816d00820e1436f881d203a4d6c2af86f9068e1d5488390db05b6597240ec041070a050c0b6838729ca0e241e586df02124c142af8fa3250e20749169422a9cb05b402086df070a56b2a57c5cb22054b7e2fa92dea92b3eb47d082711f3d5096006813aa84759645ce535b81d603b465d46cb81b61b2a982d6410086005c081481d971e023c62446df8dbe0e4440e48ad915a156a915c5070bd9413e1db83f2a01b2a345478028a01328dca7283529f87545c3db4ea78c220f6c91e89152a2928de1a9867d06ad28ce1f28370946321844f5c7cf0c6d212e1ec81190e22183424d884a8b9f173c28d481da6b6207466e48498c16164cb2847c9877e54e2181c1151d2908be1ed8f66832b01140c74041832a08bc02087c902da20741e5855f284a0c0a2afc5f90abd2076195832519491f260ca816d19ba08ec9ad942321f9157e37c87a286d3247c4108db683af24546f5419580820f2c11787b10f3a1b440ca81d7077a03ac19282bb05c356e4a4a82e083af0654117804107961ec43ce86d1080605b41ec81d710364c144f541d782da32ec0768891096a330a0cac22f00820f2c3d8879d0da2100c0b68c9719de03acadc8813112612d467b4185836e0dba0a6c0bf0d6e0ad2020c041029a48b4020814d02da4d6c1e883b9010a5934434414d82da48aa089c80f10d602161ea83f2808305b40208d2d19ba32941e080eb029901064248041078608bc0b6808519a23f0c19282bb1d4d021602083c3045e0f0404280eb064a0aecadc881310820b741138354810b01041e1822f010a0d5a045c381011e075a042c3c102e60804406891502da0f64b1d4041878608bc0b68d03192e53dc5ce83bf01d620344098811102e245445388411116244c40e83e12b3a57a49e9953925f21d1c3a286d10daa0d54113804105ba0e6cb1694ae808333f41178357030a0d540288173044e33bc2fa81f7100e28dc519816d02861b7cab780290942010467b808526ba036c26683b30a6a1cb48278db8810b18340668a351462537c67f859f0ec222bc3868637022606440e8855f0116021427d87c8822707dc10b837306de177c1b4946501ae40243be900c808328dc5198029019a201c51a8a31021e052467b811329be33fc2cf88af03ae074438684d90efa065431b88a108da1f2443e841f008152beab087a919fe1d6ca5754678c2e085a424c22f02da21246968cdd194a0efcadc80eb064a0aec40988171082244c16e822706b2062ca9b8d2490930f0c42495eb045e0f64a338325284b0aeca12563790c250c640695b8a84b03ac753c3bd06aa0d5c1139637284921261e1822f02da340ca7b8817122654dcaa68cfc8607050c0b68109194a32ec11d80ed286108be1818755109205b4b2a965d1d4e08bcb2a8325022a046468f965f2bb22f146e78d5eacbf2db4a7c926f1b793a9e07583bd04760536adc8ea7029959760b69655194a332411d83b926b60f445c783f324de496ab2accdd2457325c1dc935b07aa48aa181c8490e8605b4b2e95e92caa08be07583bd2b7205361ec82bb064a203440988450fe221041838303029a0b8416e870f00be09bc3328031045e53a4412565582da1d0c42495e92cba0464b2a565d994a334464b83b926b60f44b2dc3f324b34964a0e5659811e315ab2bc17b2b0107561c081d4ab3b0f84ace5655a942358ab26c9152c7754ec66155f7a56658d2424d599078657ac42452b38faa247a424c3c30e8657dc1ec92b307ba519c19282bb294230e43c9932b04922122a50d4a12b71519e0b68cd128ce27aab1bd49505b957de3a1816d2bd157c61f09282a3170a1c8c555e99a065284a7b4fcbac760dca40ec16d1039212642483029f8703ac6684fb79f863edc1438fcaabc717942eb8540903b30141ed881caa330f6491e932aa82358dc7d290ef04fa445a40ecc0529ee203491e92b32c0d1b7e36f83250652312236fcc57065e325a130c37f132d054608c815082db05b437d81430dbe09840b6927904660f24780881d2c5109860b686fb0dbe0e1c13053258772205640a83f084c305b436f9325028609843aa8233079258a41a982ed0202504411282c3004e0064aed86b3056e518627180c2a66f49bc1f8532582861b7c955c38704660f24b148353103b012c9a842618dbe05b40a1839504c249e4af4426182da1bec36f823307924c9476a826087f3182c40e426187f208ec52c8a5d0dbe0e54119816d0792) (ReplayFast.packedGroup 6 0x1d449a356c39c2e15041a8853eaa5714bca9556c1ad825b0c199832919a55b0e593832716315b0657b8c4f0656316a985c3c926155afe11182acad7b203c72956bb8cee10ba957c677255d5ae61cf835aa7cb01149f280c6ab77068c1b752418292051c7bc5175ac42001a5e4c5ad1791459603a80470189458e30295bb04113f261e992409793165c2d08bc89f7b011ca7f433f867e0eca7dbcfbd052209ec7db4fbd9f7a3f2413682851f6d3f268c7826f1fb93ef68ba916504f23ef27ddd6b91f7609c41448fc89f773eec13e9162ad7345f47f9826f232d5ade1e4805306b559eeb4d967aad6b114c322c6450a115ace0d485b90b015ac603b807906dd2f4e1988bd2ad5f09b486d56ad96360c8c58556ab8b522c62b3ec32519b52bd6b3e8af4ad5315cc2e1446d8d5e11b287bc2ff05f643dab53c8950c455a962cb8c86ad4716842d48b38acf72fa45fc832515c12bd6b51967b15ea30f2b51cc8b189a0cbc58b567dad0659f2b50c6450c721d6278dc2211e3530d62d08c34acb70eecb2d569f864e2c0ab4ed69f2d3a0cac1998bd4ad3f2b7c570832715b55a765fc832917ad3c6e32986411e3549ce62883bb24e55a6eb4d8be706562b72b4dc32306622b7a8b7d03b05b645bab4cc60507a65a5e31188190415041e06a8043020d5a565eb8be9065e2b82b46c5ad2d195a4e1eb8d78ad230f44972904f17ed5a3e2d485a11a112bd6190832515e930862d08c20ad1b16845d3568b8b2e2e32adec60507a656f2b44c3570e76516651b9458ad0f0cac1998b72ad0b2254312567dacfa2c141968af2ad070cc4195833318751e0e2d68782ad030edc1dd8b14acff0cac1988b82acfb0c8c1938af0acf70ca41908b068477245491e82bf07c608eab3cce5324de413ab3bc3d511965582b3ac4f50b1159561e0880f2486393c3c880e12ca9209e04e8827262559ce80e8fa3028a416ab38c043269550960079424acdf003c0068138acdb0e5411c80b50559554630681192aa159ae2fb853eacd3068c6ec5533aa661e0ab33c27d2319599630484f71b42347a995c3d92655598e1f18ea6acbf0c048c6565d87761e4298cc6a726315546388955086d30f6c1b4956097b30f345ec560dac1a3d9aacec02100365672914c3cd076505469148150acb308dc17747fb8d6a1fea09bc021003604dab2ac6d105dd590612c963d87c65732b16c71f05dd587612c83e3252549ee1ea927aac2f11f40615609803e004408255ff803e0412af0d23d122a08eaabcc3dd071553e6195910ea9db0caca6fc3b92c2d5186aec8d28a8634a441ae54058442088c157535f80860412942c3e125094d6e1f09305878a10023cbc79710d14b0e43492c1922a5582947c411082a53e474b52878d3a19528afc3e529bd3f2e1f08db08d970e3c6ec431186221b2a0e8c09103a136d6aeb81a71f96363a5bfc707115d1e5e91e8a128f2719cc17746df8782203c921928e84770f6c961420d8e9252820dac021002604120b6c417082214fa089c04d00960d4a020c04102260f2c0b695d1047606d41bc83872c7a083480e935b2c12157c1dc83f50eaa21ac40780eb2c3908360b68041022657440da83872c7a08ec1f183cb0f0e050c08494f9260a157c3aa874f0ea60d241a3820d03ee57649b485c504ca2dfa106c1b502260f2c0a1816d0212157c3a9874f070e08ec98294f900825744b1e837907c61e1c9438e5f1f460fd494093692bfe21a438a826507a6184491e8db5063106d6089823b00820f8c1e5878702da050c36f820d0abe1d3c3a987971bb20964a73837125021e4caec81b522be4d7c15a823928c11e4e12c83e30f261c54af095788f2f044c11d80412ba205b4b1e965e841b050c0b68041022608ec96086df2ba20f8c1e5878726b659646d594eb25024ca41d98dd904b20b1480e83712c8250c4aec81b5036212941068355047258b41308a5c841b1e1c3aa8797280a14ec10695b6a8630dfcb2e46dfaba20f8c1e587870212157c3aa874f0ea653b4a1886df001a4fec94a8da2a9db53ac73194eca58305b408983cb08064d6c0a196328477010408995d107c60f2c3c3816d04760e2465295b9101a3a9c60981f72bae4b046c75633821240bab0ecb8f24b63322b04c0eb1949581e0eb8868aba30f7c6d850c587be1ec486254eda9da574216fc3b705bd57ce1ca95f2abff2db40478be28f271e4c4e455ef86ae01441aa55d1ac3a4022aaec0450559546e18d831700f24d12a7cc023002a040aa18c6df020607ec1d95423847257429f1c61107b6082250ac3cb0eaa17dc3d14a1387b6581a089ca13022605b4b044a13870a044a1f6c5f5099a178c2a3411382265954696823b17a205b466883312ab9044eb2a8a1329f2595450994a10e8656e440689150082044c68f860d14b229741f683e702da546c12c8dd906e206c43ad87a50e0e56dc18b942327f1284e1f6816d171e0104089816d19861834b2a8ca507aa0eec5098a1507ce4f8c12c8dd906e206c43ad95832c6624641d0880f2486368c100941d27f205cc3a195fea7c73294b1e93e318910fb6b2a8041022605b40d38dd92861044e08995171a5a08ec5e88c3902da334419883b707a60dfcaf783ecacc355bc0238352acbf53ac87e551b9756546c632565d8f26304a089c16d2a2e044cb04c3872863)) (q (ReplayFast.packedGroup 6 0x3dda22ac45508ae5dac47997758ae6543abb0d7632ec123ce152845508ae5dac2be88f32ec25dac22a8457054a15f4bb188f2aed70a9422a88f32ed63dc67b88e6caed7115cbba94c70a6a5daabbace692ee7116c736576b874a5d9698d8356aec35d8477c5483a906116c22f8f10a9073ca42328f0c9ee3117c7384ed7918e0bc2479c2a91ce91156154845511e63b5c79648f388aa0aa413488f3249e0a6c9d18ebc9daf1154154826911e6493c14d8ebd1dbe3b5c6fb82fb00ca093a76bc2a90536115476f826911e6493c75e8ed71c96011c1d783ab2ee60c5ca414ed78f1601a4a4288b30d06093c7b88f5688ab0a9414d83ab06de0a6c22a8ed72ed5115613488f3249e115412a829b1cb93b5e1d5829b054a0dc423e857c88ab3b5c22a829b2eed3b5e14d82a51dae5dd4bb2806d0eee3cf2bbbce6d00da3972bbacef700da3ab2bb9c47d29e1520e038815b08fa04f406195d32a1d3b5e14d826911e6493c76b82511cb93b5e134829b054a23cc76b878b05ee520c76482fd1ede1a8c38c5483854a3baca07c7770eea3be276bd24f1dae3aaa775c48129053b5e76787771dd61e0476d940f27463b5a479c2a505521e1c43a88f31dbe3b3c3be8ee90cfa1ddc77587811db64c6c76992ad0cba142c2128537007a3842479c2a9053609a415288d711e639d2bb8c7890ed95db631c876caebb1e2c3c48221082219fc32a4f7185ee1c62479c78b0bd20ec42ef85d704423dc4209884d0cfe4c64bae484d91e63ab44268ef291e7104c3c585e90f120ec42ef85d7044223cc98c86550d465db4bb7c7771e415db69f997698eee3dbabb3cf6527e63c62479c6790cfa23cc345877d1d8d23ce479877d1ed13dc60238f712ece5dacbb4934f1de55dae344868b1d695da6479934f1e321c7479257678f161e2411084110cfe1954350975caecb1ddc764575daeba5d8e3c087751e0d5d76bae8ef91e0e4c6c3b78f04aebb1df4bae97618eee3d32baed31b0eee3dca7b8cf711dee3cd49f9877d0f023c3479c931b1e513dc6344975d1e0623cc7b2872b1ee15d7634493f30d62195c32c865b2eba5d7e78c872b1e495d761d5975d00da22cc41b88872676152c1b797610f025d7c24681df0866139c2e4576194023bfabafca011e895d767568ec70f024c6c75c575b9e5a3c5422e8d90aeb3197432d8f1eaeaf1a5c13587eb24a22312b95c3c72e555d56039829f01895d4e16b9312a0670b5c819575180e6011c14d80c4ae9f18aca61574d8cf64912223c06b0ab2111a053c68b014d5d2ea4a828904fa4362b92c3d52e495d262d08dcaae8f0f4c30292f6ae8b0f1436f5743822e5a62202c86b10de203c9218895080a5072ba0c61507c2084ab9ec0330cc61092484c66b1211209e16b8281104d4e1601982910d124e149a7542b8b8613cc285942a8a9301c40228548ae775cecb9e8ff0ae7f1fac50387e710655cf68ee846723f15ceeb9d8ff908ba479ab9dc45908c23fa2b9cc26d23195cde03780c2a7e300b413a93f0ac2b00c4b0a573580be09d404d533b8d2e4cea4ffc4af007227fc9f05733807e08c2b98d44d244d5c0e2f7853eac335c0cb0c4da78c06369a484c909084d5cbe0398266ae5b16b4312572b8f661e7a922c5ef0b624912b94c61d253e5072b93cde1275208223cbc79707e95c961dd8dcb1b5e22fc464924310e240dcb91c77307e155361c4954ca8870f14a215721a5e61892b8fc3c70f62100aa53c69d08991bb637694a6ae3b01e44e8571b87b236ba7a0c38f1e8123f603088fc934b00c44d256eb87725baab34c38f2cd154ee1ec953a9bf717bc6fd5719807652a21d6c3ad00061b441d182f09b0b57a46c2545183225142482c409120910ae215942900515c5e0fc881c9bdb0f446f652ed8c064bb4310568b8b5a5a2ab8ad25306a55c4e1df878eae23007c0c7570f877a080ab86c3cf07655bae1de96eaae17068c0b85709802e003408542f584460bd240ac3b907aa2052a3bc18128ed5a4e08a9692ae0f4a4497c570587a636daa64c11529915c0e00b800d02055c063558654ace71814ae15241917e188a83ad67324823dfc0a59004a017013c2194f7ba0ea3dec7c1814b20154abe26592ae85930b2436756b7ad6e10c2b7fd6951fc53fae1dc92f69fc73f8c7f58ff2adfb18e42294f7b828e05247bd56fb87961e8a6d3cda70c455be63019582adef312c1988b02adeb0e7c1aa56f38c060f5497b56f1a5e60fd2b77c3d925dd5b1611096c4a8e70f24176947305e15bb613e8eaa9aff0f5497749d593aa35fab75c3c1194d5ba62578a66adcf16a4b7354298a0650a2b73c5ad15995b967d1910504fa43b2789c1f71e2537c61de8df0ac7f1bec50a49d5ac7e0a2c1478efc926b27644ea832b12695b8e6f388beadc30384b175695ad2a477c22e91f0ad8b08941764feb88b63faab4ac46308d247525e9d69517a60cccb624085877602125e9cbd315b55b7e33c8704adbb2b2c2d18b2ca8ef141ca3b56db8656323ab6cc37903e15b5e0d7836eadab4b5c21787bf0cf60d62b69d23f209d5ade02a96b69863165c2d08c309bfb0ef41968dfcada3273c19889d6ad9f0f2caed87a29b5f180c6d756cd87725842b5fc2212d7d5b2eb65893f064624e2b65c331065627cab64ce5317d15b1e33c9504ad8b2b741969694a68f) (q (ReplayFast.packedGroup 6 0x1ca47a18f2d08b23c52732c457018e191c1d28e650e564df47b09773082239a26f9c45703a6011c06283af0bd237cc9f2d61b27dd37ce0e9804708ae031c2f2822100524f94b85483988ae20e46f981d3008e01d4063916508260ebc2f4822110fe056c06f802928ee4f0a41cc8391c06531478a8e03044219fc2108ebd03a6385c76f82752f31531641c846b03a6531470b975d2bfa1ddc3b79789068e23547a555fd8bbe104c11085d70f1617a41d8867f2632074c70b88d51e9953163c48f111c7e5e8c7904e3f8eee1dbc77983471e3d38be3b78f6c9be720e46c3845703a6385c33f83af074a38fc76b483988261e2c2f483b10bbe0eac2eb82211072108498c8df300fe0dda6f9ce2f08d2088441c842108ae11946f9878b0826177c2eb85e907624c646c683ab089e0dda6f9c2210f121e2c20986550d4610840e983af0bd217940239165048e0b346f9938327ba05c4014957727df056c06f4df382863d240ad8df31db63ae413b938580ca4f7a732d3dd03d20d5a41cce2f08ca11a422b86378cfa19e431c865d08124dbca3e8059010201d46bd8d8d1b2a366c6b6868b2f3e366435d83010c6e5eac6ce463784361ccc31b883904ad390620981d3075e17a4110887f018e037ca3b80289c5f380c73a4df78436031c0dd8409075e17a42f2815b02ba37dc6e280df00ca00a49f2816102e2388c48b93830a2a3d0a701c2210ce64a1a44ec89d121d24f63928f3e901757f449e41d383a65e1414c829d0442108433e880a9bd301740e194cc901739d473f877d1cc91f86bca84559e0a1dec77c41d383a639b2210c78b0f12104cb8041d383a611543f08d8708425e1414e8d910d120a646c182690f121e1c405877d1b361d641a8850b271635ba440c71119b5202ebc2829d08aa074c6c882991b0619f4bc747e1af0a0a7422a81d31b220a646c1975d0d525e2a210d785053a11540e98d9105320e9422b845b08be361c6c687e1298d074e21c978505320a7422a83a503a6108422b84612eb6531c7a187e18a6614d41ab43fb874a0eac31783fb26a9110e3928f6088435e1414e81d30f161084341868f1eae096438c4421af0a0a7414c81d31dfa018413484210cfa19fc7ad8f150ee61dfc0198f5f1e865ebc2a585751d4a22047254421af0a0a7414c81d31dfa018421c82690f12177c2f284431e2a00cc2108f5b0ee63d7cbd7854b1d4a22243f0809d120615d40e18e4a884300ccbc2829d05323bf4134878b0f121e1c3ac823306a2142c71181c9013a1f6c951973d08423d4c253870488875e1414e82991dfa1e243c3975d0d525e0c7af41d3af0a074cbae86a908861df43c087771e9a5e447b94443af0a074cbae86a905325e2478341d388c61a240309785053209a40e98ecf1de608e4119934f0066236446e92a30fbe392404d84a70286052c0a48db926b237a20e9c1d32f0a09a422188fd10163d2c70181c31caa1ddc7b985752f5d380e23180612709202e030978504d21e243c3867d06a2202ca6687db25461d6428593aa901707240e18e0306da1ddc717444383a63c7c22181c91015110e0e98f1f08c61a2403082691c82110c7524e4191121f8404e802f10170d4470c4443af0a118c2218e4106da5dba221c54b0f1222dc9f78f2083a75e1414c81d30efa3bca0e9c2692f0a0a64bd6846300c200cc47e93ab1c9238e428694c511ae23743ef94cd08c61a24030931708863a94303854b2f5e1df47838da1116e202c0e957af8f124fbabd6c4630d121e2443a93171d4a1dbc3be854b27de3c1abd3d7a71d720d1c76397ab0ede3b22bd5c7892f455e9e209878b0bd20ec42ef85d704421dd476493190cfa5e9abd4c76f1d8d5e9e3bd8ec6af4b116c71c57a38d4e15c43b65785870e5e12bd0cf1f0ef63c429d5c65d08d24eaaa5fc76f22a14eee3178e86a6af1dbc7b748d580aa0ebc1d293ba910f3af402f8edf1eae22cc41b87df27e2371402688870d220884208867f29de52fc7a18f2d267a13649c78df71c96235403b802d005e37149ab8e22af3f1e2c1d783ab0d4653c418a8718a77753bc51282f091ab3af402f8edf075e0eac18b8f571166235441b8df70fbe01dc9f8809b27763712bccc67f2f3252fc6e25799aeba1a8c7ab82cd00be3b7cbc3c14b27bd4cd63c4876d0a964cd2bc2d78508aa0ad2bc2c6b3044219cc94397852f0e5ddc3c587892eba1954bcc979d8e5a3cfabccc3ab2f320dc2bcdc76126695e66bcc845d04d21e243b6854b0aea06bc99a8eb9039e1adc4c15335a66a4ceabccc72d1e495e16bc284551b225e5e3968d9ea50f1e2c3c48413250d3c363c585e90762177c2eb8f211e1a104c98c53eba7d64eaabcac7810efa3d2abc9c1cf0392387abc8c67f0f121e1cbc0578f8efa366abc6c6a11b315e2e3bb8d9caf131e1c3b7940f1e0a14ccb505787af0e3bccbae97850d663bf2bc3c455056a11546c197871dee117411086730d663b3c756878b075e1e241d586552f120c5c78182fd0d6e2882bc4c7211e115e1e3c587890442104cbc28efd0ce64a1abc2c4550d5a0ad2a24d44911ad108e2578422af071dcc3bc8f5b1e865e062998758a99b11a4a66577f9e864a8c71d577d88c611a4786577b9e4a11746cf445585360a9422a9776aef33be422f8ef6aeef0eac1b7576b8b064f0a479cf090eee) (ReplayFast.packedGroup 6 0x41108f190cf238fc7864241882620e43c585e90762177c2eb8221048224d4bb393f30cf2108498c884d1ede0d1c717493590724fcc773424184823b8c3958eee8483235c92788d9254620e40e9822104823d946e986791b9a108401c8ec526f639442278f4910e6161ca62424188261e2c2f483b10bbe175c110893504824c6249ac8d7249e24d420981d3075e1e241d285df0756179411094930d560204210958b04864af495a82f11b0a11e40d98582926b074c1d783a507560c5c49a872b05e23b0443f82fd1176365249ac83903a63b2c17e88bb189e11f46cf48b78f161e1cb6f45578e3a3a1a211c76118f90ff63a48c7280d700e421140018002162c2ab806b0002162cbd0800100d60ff441c88b7126a0d143bd8689271638b249ac513145122de6d2806a89231dec24844399b2a0a3c77143fd8002162c2ab83fd1cea000441c86892eb210e478f88b7271e39546d28363126a3b1a6d2c4390922000245bc83911064a8c72b8e2d068a12463c08f0488731dec000c439000201ac248877d1df112460358001087222dc24848f3899e218a45bc43907f512463be8f0880d70ff473a400187fa39d4000865d0cb25d7a000c8b711b2235c46e92a30fbe1d9473f93170872124441c81d3044219f41a8806b00023c847798e1911e6124c6c38bff80c200bc0e4809c91e74c5c927878b0f12276c32a86a90d423ac478e933d0e22390a000c1d306a219f434488390f121e1c3ac850b084a4eac000802b007a00e422282471ade36942a584931ba60574a1585bd11e522de3b28689087220e445b86b100d70d4433e86890872124441c87890f0e2ffc7838ef31c2a00f43ac850b084a21d498b8e1106da5ebc71e854b00d61112708c1d307563ab413e8d831c620dba5ffc28d1cc122de41c8f050d620a34774443989220ff441c834708723d6c7b986892eb20d9476388b711ae1ac449ac2771dd122de1b28ec700da1a243c49317088a152c3b686a11eda3bc4774443989223a0c21c83fd107222dc49a83451c4524d65ff8f14916f22dc1b28e5c916f0d1cbac8839116e1c9449a8e111de23c74bd283451c55384676997a5068a384249ac6892546236435882771cc122de12483472eb21a2441c85d70bca0d142a389352676152c7a693a304ee384476997a52546236445b849303d2171a49ac93511053d364188935a54624d25ffce3910ea493c98b8f4d0d061aa43508ebd1eae01b45ff933c9e9b1e243b6854b06ca4cec75e48f3892637cc06448b791e61ac221cc49107fa10e47a18f4d0d1222da5ffc71104ad22de1a38f4b1e223d0c41c8bff0f12177c2f288b712063ae25ffc3451c3d22de28c938b04ee3b6a248c49107fa39d41a3931e89230ff4248940f1e851d967a585578cfa2ffa2a9c9ff1b89124624883fd07f63d82248cf7507fa154c3bb84910cba20e439587251dfe3b3c4ea8f0313fe3bc42498db91d5a0574ba845538cba1a4c205883903a64d3c46c88d725464c5c45b87771c7a38c46c180331d4a3a7c72485570aa6126c43188bd0c3e1d94784872b0e4a18bc77f8f0313d21aec9d64f7587fa38fc78a4e6582b63ef2718c04709264e0a479cd9f04fa3b2a248c75b09220d1c47949359eea3c94bd28e3089233d843b78f7487fb526c277949b09223994339883907fa2ffc49a8f111e963ddc70f83450ee63be27bbc69300c238e443a93170ec2111249ac3fd0ee239941fe949b09221d6c3398bff0ef24ebc44192a310723c7c782893514530d1428a8e2c926b5cf4394956487fb526c2488e6510720ff449a49e58e52454249ac4390f12177c2f28ed31e421a6c4818a291d610ff6a4d84910bca175c3398bff0a7e399421c883903a61e2c1d78789074a177c1d582211eee1a6c3b689030caa5794391872d06ce0c5c1fe893513ca3b1c7748a2984ea4cd249acedb1d7209d449a49e58a2625744f28a290efe0ca48d34f778e5a3ddaab2cf691e8a1dc48a84bff8f121e1c1a88bfea98b3db41a88e2a9bab3c848a884af1ba94e9e7928f4f274e3dd2a4dce65298a074c339872310721e2c1d7878907560884396949b13b61954777869f062e4a0c765549b8e5a526c34f8ecb04ea3bbaa62c7231cf94a0e17e8c4e9ccb1ca4bcb867303a61e2c3c483ab008e12547078df3018a01c4ba892830a7137ce1d783a52ac92ffeaf187589073115c6f98e6517fe4b5ca628838a937074ca4d483990725e747324bff9cca57f4a5c8bfeabfb399441c979d1be63994a62c72d2ef52ffe0e985e90bae2ffc70b872909992ffe1d783a517fd39967328e74a7df5df46c5845b1b0d399641c8df31cda118c6b94df39072115c0e983af074a3994064815d1cda37cc22d8e691c2e280417848d583a6235470b4df39be601cc038801d07561e2c3c48221298a39d2732c3ab1be601c4039801d10721e2c3c482211cca4fbc79694c58ce64a0c32a53ef9be601c441c8073075657f477b81e927dd39966f983ab00e201cc732845b298a57f61bc836ea98b0e949f781e903ca5d9477953ef9072115c2eb85e529065de4a6383472c1d39966f983ab00e201cc7328e7525071a6c1bb4e6587560ebc6f9806f00e60c54051801d03a61e2c3c482210caa19cc1208edf25062bd26f9c0471072115c0e983af074a37cc208863f048e586c1788e652906)))) (q (q (ReplayFast.packedGroup 6 0x20e453a86212e52209c45f85f5101e29b428c8de0907318bc313862b1d0e4992416c5d9104e29d43178e84904f104420b86212e5222fc3a1880f1bc205cc28c854714d91d963b28a750c5e1a423b2c4110c4a5ca445f8743101e490c6f08e4f2a9e05cc07086d107da1d245364691882244ba28bd243101e1044a0e8de10e8605cc28b854514d91a0e33288268cf31ca4177455380e64f6a04bc145012d144e332929a89f31d54aa6406b8cc601aa254c2d927bd124689982832201115622a90bb0aa244e222ac54f0a9a430a227c4432132144c85144438a2e145489544218efa44da20fc41f220a0a1c87e441f850609fc88b43fd807e109219ac5f32e55090616b827f2625074e02a80011c365372000c1d3000219fc70b83af074a0ff4000833504820d1c1a8975d0912121c23884210002121c2448241066a0d1cbae8839083e1de43c087251ebe36444ea86a9110d108670a8efd1b063bdcbb186a91d5a3a2c13e9500883f1e047b0424183a6000470b841f066a0d441208e1f00020d1c77c975d0d0620e496b8489090e11c46c68f431e525e4c017829100c202743ef88dd0d6219647a2872b1e9d107e1d783a5098a130c1784335848200042eb85e5066a0d142a194c709c6535219ac2410002107c243833508aa3bf219ac001083e121c120842104820cd2210c77d09223d2a19ac3351eb5107e0e98001074a19fc70b83af07fb359c76b43358efe3d0a120c8d5000106867a287811dfd05860b08eab04f63b3a0b0c277051a3ab2053c077268902060f480c68003000441c81d304821b44053808102c23cb478a8d910cc6398443f855307f905867018d8b092a383c3918df309523cd2040c0a70002020479680012f39020670180a7066a3d5c78a80330482198c209883903a60ebc1d582211dbe27fc6e2804d083e110ca4986ab0102108418d8d85256a4b2c33e8159268a05842a581b308f23d6c1038e4b1e8601740d093c11c75110e77e8edf1eae3af434882fd2eee240422781cf1e85107e05384431c063b7c19a8f571e2a20e40e983af07560d1c20f8f5b1d7a0c5c02f82fd1166313c41884792efd110e7018edf0106275413a841f1d790cd60538e030885029e19a80a71e3a1c9479240a7866a029c33c83fd1b321c946cf43fd88fa504c73e40a7866a029c000893d1e69029e19a82410cb220e40e984f9068e029c7b687870eca3b1413e8ebb0ef623647a492a308f20ff4b9e476586ca4d5a053c78b0d461c6417b841f014e0a3cb7640a790725e9c02f80a689f30cd427c8479087211e41d58f030eca20b444e836e8ecb1a9cbb444f988260cd43c58789044213e434186550cfa124477c877d0ec913e6356808313aa090432c883929161ab404189d50826090432c88390f161e2411086b111ba1f7c27c8f490d46195433e8725274d13e641c80331c7621cc27c89f5116e39fa19ac3351cc122de110867d06a231aa27ccef31df23c1443983511c2912a602387071072074c1d785df07565d44a7f80c51d6a37bc18f80710602338c58c8217022e2fea19ac2410da2074c33c8335008e01d423e916502b637cc72096fd048d0cd633c86850482196441c8221066a361c14786b111ae493c2548eb10d56020421092cb0cfa11e4bd044a985fa22ea20fc5df0bca1aac040836306ca4b2c95a84790b050cd641c8335083e0d1c6cd84a9254623649f985870ede0d946ce44a9907238e41a28d6e883f20e414793f311b24a8c1a38e7f107238e41a28e06866b090441c865913fe19e435681d313aa4fcc46c88d711ba4a8c92787df066a12a46b48db9006637a47248da9083e0bdc17e94931b65107e12086d1044222ec6d9842106da113c33e8dd51b821dc46e8433590721ab44ea93f311b6214446b88ed11b24a8c33c868504821aec383865903a60ebc1d585d70f0e179420f973d271613e46b7871306a20cd44f084790a7d0cd63688c8318da1b6c39784ed066a0fa43db44a990721ab44ea93f311ae23b446c92a30cf21a1412086bb03a60ebc1d584a909f21c4c4f084791b1a21cc2898d6f06a2366a27cc2f705fa524c6bd44a98f0e074c41c824127e6236c42888d9254600cc72487070cf223743ef88b7126a052425488d708121a1435d8659000213e45144c6b88423832514c3af075631ac4f0c7070e224af418b8c4e89f313b451489e118fe1eec301862309f250f2514c60d09ba1f4c4618623008124d658186db15f61c4419b48b7875e0eac0a181592e6a026c18d805b2926379233cc0011cd9090600082410cf23cc2426c76f1e7119e63958f3e848320e40e9878b0f1208842098e0304823c547a98dd30cf2371421086551dbe00e475e86830d463d5c17e86371b22011c03a847d1bee459231bc2750296017ca4f97348483104c3c587890442090435186550cf21c947b54439a57a5e7a120c221048218dc2108679257a11f421c46379cc2161e13b8e5c8483213412085871dc624d494b8a288b0f20e40e985871eca374cb6388b71b9a366427184eb02962bda2c3c83903a64fcc46c88dd25461f7c5148587006600e46ca887f1b91161e514865d1072074c2128da5048e18e433e8f691c72161c7138f45068a11e44168eff0c6e37a47264da59072011c028804d1b2a389c6e4817b1d2128a641c81d32b4622dc0158ecc909b) (q (ReplayFast.packedGroup 6 0x10862328fec8753104c208973a810f104c20883a88073104c208808700720ea644e84cd0842221c1d444cd882639b422d87d51ce910862108427882a105c314862d0bd9108644e84132276116444391448073021c22b841308221f5401c9121224a118c22f8fa7224610842138625117e203c9218de1283a553c3a184cd03d21df488844cd806a05cc20884132242101c00e80150186031c0ad90ff20be0b6403380cf0ada13343e281751e0225da266c21b04321442213c421007210442099121010e1f54892845f2246118c7d38457080e007400a89290886056c87f905f00ce033c21380c7132e15b42669099006a30fa266c015003a021c22b84110072104c89087d5224a118c7d3845f2246110c87f8427018e1084070936d0a6e13322b6c8371056389475f8511a1e20a6c86f4427882207a405c9111051a27ba210c0390822104c89080870faa449422f84631f4e393c810880f02ba144201cc0870faa108422e845908b63eb401c80e102ba393c40785108073021c210845b0faa115c22c913d08ba3eb48a7801d002a409c01c87630ada4f3c98880c3213e42fc0dd8163084e144645f86250885109e288887b084d15b604387d50842116c813914f220a199c16c856c8ccf021c210845b0faa11747d6815b20ca44148a790270ec600e422c8027003a00540118a070fce21e421388bf0c4a13ac8064427a4861444a0e8667084d1d8e257856d8e56451a210c0870faa115c209801d002a44cc234865d08ca3ea48988421222607a406180c702ba056c13482a5053e4404811906121c243cc71292512911108604384130faa44cc23291311cda104446f878d0c7e105432884210eb254ac3bb91390ada1d8a210c08708261f5421091328fab104c3ea872d22751f563ea845708ba1cb47da863f0c8e443c35c872904d20aac15482a30e46454c88f90eb21f6455c331803f00da3cec12047d588221cb4897476580da0bf447b88b28c9b4c8c9de44cd8c9a191c31f8027003a00543288023099a40343b289110faa378472981731e024f623b2c64d0c8e18fc328954f25f21b44b1493d8899b105420884170bea151c26681730da21d946f0480bae0e394a298c3892dad14be348835c89bf087410f839c88832454a9d408781a2021c41c424d8a1e218a043c4ed010d066e1f3821282db0f0c1c28de681a305b406884e3010d05b60b6819b117e203c9218e4f095e553a0cdc0870c4a188c2fe86050bfe1804209841713722a842d6853081a3021c297892702da021c2038411117a22fc4608897114e203c9218511100e3784727941d2a9e2a0c01e806b0e86199c126887510f2162c2df85b311ca1f9c3a28989151205d42ff819b14fa110407b80cf01a24ef426f419b9bc205d47278173124e101cadc80e314061ee478092e3033607544ef469181da548a0b6c0870d2213bc0b64691913a20e40438413082e393c40788bf0c4617f430285ff0c0226e4550972d0a635acc4c5452f8c4617f445b416d913a20e4348872b010e0f0420880e102da138c4a989590c02188c45e88bf122a203c9218de1283a54e40b9874312ba15142c585b312c614bcada880a8a5f51ecb1a894282db0384348872b01da03ac04384e3113a20e40b685d3010e1e3420885fb140622dc45f824d092616fc298898911aa14bc78089de91ab023c7d348b78826105c31286232a8216b43028a8913125acc4da416d882a104426688b702e656046f08a83101e205c45f89130c4a50742c5874302d922de2088417116e244444a86250b1616842a08a82916f0f042088417283a54e43a185471505227634884110c5218b47348e6724c920e6043882d89de110a3b1c6470ca21db22b0c811114a1472200c3c30801110607286d50f721eec0cd84410ec61582413c3d507e1145e1be9324888701044b542f58b2e2aaa126c80f24863c9c6f04087849a29d4043844314da0bd428b88bf104e188a3b2d2912a9d0bd6043841122461d9445f880f24860bd4727954f0bea5ba23b2c24d0c4a29d2221c24d14ea021c20884432246144428cc8bf0c49144640792431bc21464a0e4443849a168453a424d810e09345368749010e0934536878d0c7e1944208941d12221f546f0875908864502126c411082e17bc126854109f71d0c0b994b4849b104420b9702810f0f0400a80230b161d945338087049a253c08280ed163a203c45f8dbf14ea18bc6eb8838849b021c1268a6d0a961e34323863f0ca21d643b687490ec24562126c24d010e16f42f7898305ea24641b496351362549c51042f58822105c40792431bc250740b987430a8d0936043854b0b161d94533882d124a104c2038027003a00540118a750c4222fc40792431bc2393c729941d2a9e05cc01a80e1095a039c4fe87430da2216c27b84fb0b9206ec0bf8f010f4e51ec3fa82f503d207847c987b8810f162c3b28a67105a24942038027003a0054208802314e2227453a8621117e203c9218de11c9e394ca0e954f02e600d407084ad01ce27f43a186d1095e1b5c369885b0a221cd40b3885914da227c00585b513063c04a3d89db05ea031c043824d1f8920b645b8a71113a20b245bc60714d122762db85b11306595c53648878c5e3a1441c47658eca221c4d881f7107220b2443c60f14d120b653a88278c0229a23b2c765105a) (ReplayFast.packedGroup 6 0x29164648871117e203c49292b90c8e19443b6951709d629141b98379104d379609883e72571235691e8915244a2354ac14ddb87b21c449764dd790e20f8cb0883791d4d260eade936305fe4bb23eac4ef2a2e221c13087d51482260c6eac5ad1ba30dfc4edcdcb119221c441347d58faa221ca8b87b713b637363958a14904f0ee44134db3821e36ca6e4c5ad2e35367e1ee8d9e9b8b0e141b84dc1a0f2597c8e04db987be4a4a6d9d0f72c8936a630186229b4b0ef492d4d9f870a0dca6c8c3db1b6d2ace8ae8ab304fe0a0c135918e95672acc136918a9b0b4bacacb42f58b420bd26bec0eb205d35be09c83189ad316b43104c6b8c06572261fc3d90e22046444d47cd8f9a1e42560c38d25f52ade94492f89567462413891a4955b03b4555c3d5152f0dfc9924925924a2a3e1308887910e1f9a544c13122bd236e46d8a40932f0f0c48049258e0e265c54487250e464bbc1e786030c4622f448a87a5229e36c4982877512492a263838a890c064bbc31183db117a26b448a88af2bb2295a544c7071afd2a0e8b9918504ee45a24cbca830e4a265a541c72509c62a0a533cfe914ce3fc2541c0390faa29da53ec10f247529d6407970e94d329a453a921d0ee6473a53ac76f0efa474a534d1d1243e1ddc90d4a4593f2394c5224a6788b63ffa068c0d114ed29761e883f2945f03840ff4a2982f60c22510d5c31ca528661de82d90405281e00083af074a0bb2501c1c9212123be477922693ff5c1491f9610933f00e44cf49fd87725d1a4fac3bb2e8d199e3338a568fab10443ea912e8ccf199c52049ef882610448ed8fef08d247f24f0d25b02f635f24edc45713b5277e196904e93b7172c12049d5a5e60fc24e4c0f5205d265e2758bd9251d26462d685a1132125ae01c8a62927b180430289b887f3461c8e1826b23450e46000946285c70f940d3837284c30fe41718a5d07220982326c3cd2a8d0fe61fc82e314ba18fe1dc8201101e110e43588268723110c275864d07222ab4290c18b0a8d0e461fc82e314ba0ee400a8027004600748068201101e21ac40888a5101a24541c8858b09de29d420d85210a3a17341ea97232b050e4612084ef14e90b9637d8ed485c70b8c4f7864d07225662171c9c9004e005422194d3031e0e14a698997070209a41fc8e13082242a470a83c30c7e005432883dd127a4feca2c83532ade0b8c172896b202642b42578a8e939300e456089b58f6222c2480c38528810fe61fc81731202151c3264977878624f2416c3cb06ad151e20884170eaa17dc2a343f9888625dc52e882d0b1605cc1c489b503d606444ea8a750b7216fc55b8aad09ee069c4e483d30ec20fe24eac457035e170c6ed864c936b191c31f80bb017229d44f786b90d5e0df488b498ba242156489649898e9225624bbc64d078f0f1c3d8950c92d71054208870301fe4a624acc3bb24d920b6120882d14e9254e2ac90d2929f185cb5949438822105c2fb8540927b0e141ab4935895e44ba494c385278d249601c8a97124a2862493c6db23d91f56209913b0faa116c8a749259ca6242695086248f3b0f3437d879c92032ab40bd899691ef2a0c0bd898891df00e4559817b133d237e1ec92ec91ab06443ad8584916f0f74982489daac21eac5178711154117862f08630887b17cc3c38415082e10f243dc761154110f60fb843c8fcf1f9c3d784ed048221ea3f3c24109e2139c2768a67129e1f9c076902e8fcf139c27887e690f700e453b48798c26160241cd1b522da0b6c81c47e7802a008c0824241848221e422f88390fce1044396912490f3104441c8413224120e6120845908ca104c3ea91328fcf0904209913b08221164897464d80722b021d4c6652ea50906326883907520904154918110f221ec03687e70c9a20e412088b704d210448f39213084e209492788b30e46485243dc64d075220e412082a323351f9e8de864d8e5a0902213c2d71189107616b9756848322dc43c883904d20ea4208842711aa477c84292090cc62274392920b23721a3c35d84d905fe38743b2887b11de465c20e92d5053e0a6c8e5824122f910f630a85ec884f005422b801d0752056c06188b710f220e413484110046109c25384e7027204ec21e845b2356478432c864d0e5e478c3f3829b22ee0b5c9de88eb0f9608aa3f3d1e30d76196434482f707ce09a48c9831700da094c1d08831250a238c36e878d0f6d193639291e6887b008c00e83a902b604ec43c843d0d1e1a5c9058313232d10f645b8023003a0ea40ad8427027604e421e8725241d10f620891df2412198c8dc82f707ce129c00a8457075221e441c8269241621ec21e864d2ea2465c94982531062238c9ae93e120911936904866322fa1f9c32688c490f7482435d82690eca1c4c8cb88ef0536238c3f393bc884f115c1d4815b10f6104420994d1113a109c27947658d1e1d9246dca450836293a46ac87908b6104489148b78e521cac44ed20f10f2116c20891e690f7104c20894831e8521e620991309073104c89884570c8e18fc35c8411227a116c89147e7a2fa0b5c904456d85aa412a223c693088d0ea6208841307521334396973a899b5a54230846b08ce475a1d4c3a90e5a15b42098411099a1d8e22c845f1fc9199e21d8a4a8c5300fc484456d882610447f145118822105cb3544cd9fc2))) (q (ReplayFast.packedGroup 6 0x3c42426cef908d6360a3f0cd7b08d63ae20b0c3ab02c2363422f884d1b1615f41b741618002058423584631d363ca401894a9109a20942be924f27fa391a052c587087200044778e87074a1f84b8a80a4834350749448dea814b000405287811db63a6c75c8f110d16198c39581a0814b000477c8e8f1d9e360c7568ef30d16017c05286631e061c740d048ef875610e400085870d5a0abc477854906dd23be21c88db80020e941a9484d87560dc23fdc0152d7e1fea21cc4390b0f236c73a443991b63a1c0008e61109a10e404182b111de1c942c383af07560c5c49648ef88c611a447987250e5639b41d783ab062e161cbd5892311de3b22491c92305fa39f2491c001075e0e941768c3b1cb20b5c73c48f388d639c2350c05f2c2910e63508e8711b63984426843912460ebc1d583170b0e00041d28d7b0562366417e872b05da23cc61d4923909a39842ef85e52a3e248c0ee81e92ed5248e1d783ab08720c5c49e8075113a000472e8dad1cb2377c4918886927b01d4a4646a19d0e1a847b8862f2a2e4d52477ceb1127a5ea2350ce61109a1a847368e5d1cc221342c3979a8d43161c00086a11af635dc6ce8d8b0cbe4cd4778978c8d43161c0008e831cba1a8432f865d0cb23a4c5008ea08d4339b499a8ef10d4239f2426ce6111b63a1c4778d731d0e398495e88db11de0d944268e8706ca25242a58e831cda250c2ac862f1c6a07842e449499cc23a1c46d88ef12920d940008e591d0639b434394f327223a92426c46b08c64fbc7948f3d127a21324a4c00105060a3c6bb48ef86ca0a7c47780c903d2250e74187751ce123be00a829f0aa617941b1817100e6586c4a1836504460ebc2f485df0756056c9f28029015e2524a49932d0b1223bca41862f0b912526392831a9287005414f855300e6088c1d785e90bca0124a2d836327ca50da49ec7890f0e19ecbc0492d9cba4a0c73e48ef91de39f473a8e6f1b5924966488b05022e2f9a491c5e90bbe175c2f282fb141123de34494f291e700046bb82d71b2923be0008e588cc7198c01f82d72c05236e3968e86913b0574b214887828e090243dc3b92ce6080a3f3c4ff0b6214fa3eac17b03fd19467a8923f2655148615f8da307c60ecc6ec800300ee1b4405682ec8a2700541f182bf281a52f40fd83ad022600a4b588e9c880f0b5c289426187420d4a120c28305aa57b2068d0b71f4a06f484b40ad802a02b4003403980224de2013d6e5004e3eb413a90f4804f0a3c13b8fa0802b221c1308039002a162c12085a101a229b200ec173244d00563ea875b0ca20074443826107aa458c0c880150c8e1484328801d110e0984ade83d522c6009c49e8621117e203c03192ed0a9600540dd84070772489c10192f502c600d406782ff033e248c9cd40d18a4200e44438261002a16d40c58241128603423eac01d07aa221c6d782608ccf54ec91c92fc8ca3148401c801d07aa221c1308027002a26c412085b5137e5d246d788bd0eb624540d789b92a76269c323c3892901148601c888704c2009c00e80150c8e26c42d497250482273429085c28c8f00744438261004e24f43239583123e22543288dbf110e165c1304651910e098400e803907aa29c42d48dae8c8f00e400e83d5110e09843b08a710b52191c4b18eb310f5191e3b0888704c2007401c8a710b520f54013893d0c4256f48b188bd021e064448a889d07c6291221ec3792cc5105e1be841386660fd201cc88704c20074013893d002a104c2778623117a2454b7c875b007216e40d785848073007444382612df200e420b89632e862a8220bc01d110e0984013893d2b0900e601387611385009e00a8027007209842de87e68073007401c80151b9622f448a89db2df20f940d3841586f2544a208cdcb117a2454ac240398b16090401380390b2e105400a8413082e2af44a780d085eb0f940d3808787120dca013c027002a57641f281a704c2007417a86470ca21db44ed837906e5009e0138039087a021c53b401d882213bc00e4027804e0052208c0152a2e2904120858b082209842db85bd14ae293c304876109ee1f544d68deb12364a74333855a8fab545c5208241002a104413085b714ae1d8432386510eda007449284132a4e287c52586670e22480a208d5171482090400e80150c8e104c32884110b6a295c3b687610cce481c39691fd13de1abc05c89d88823186ca8b8a410482170c2c5801d08261044aec89ad07b635e497684eb1496236c26c91208a2304c4aeb40278b821f9a011c60909ee187445e8915114e1e94479855a803b008c00e826080470054a8b87e70b82021c520401d8a221e1ca8b8949002a007401186030c4622fc40795b913f2009c4d681f72bae503409d45478e56456a013d5170c06188c45e923d004d005600a8a8e8a23545c4b54027845e292a00ac0272a2e00542888625117e203cadc87d511de25fc91381730a8d23bea8b8dd12c7e27e23ead517002a144401c899f1ba2298a288c58b082a16b44cf44158eaa1442013d5170faa25246ea892c802b1f544c880150772372c45f880f11de009c496925b12b9009e1dc820301c2080420a8411163a3a5c47b40159322186c0138015031e545c3ea897f149e25240bd8e05213a1714a8b803914c61e1c30186212b9222f44fc95d9281a48f44d6932b143d) (q (ReplayFast.packedGroup 6 0x292c55c425187aa194c324876d07720fa432082230026088470c8e0f0c7e1d0c0b9835906b60e241c3839f0792279c1bb8a0f1bfa0cb412884e128e21ae41814e1987aa292a70ac869247a24547034e1386a6062c78d4df79c0640a43aacdf70eaa4062708c2d51d51383e92c83f09c1b16b44ed49bf877226fa703ca132c7649226f9c60507e25a9c4374d698c0a35a26e8cde11b8705cc9224a57844608941f38a569b5b180c3d54dab8b461882542c223044245ccb9c91a695071c1c6e082ff05fa41c21fcc22304420fe252bc131062928ce1118221150522e611283c52d8a535c1d947038e060f34b62487d827241d229bc3c500260894110802111725b121a7c2230036009451981b886075d2ca4a90f504de4392136c223260504fe05c96be826f06449f140c18286088c009801b0442008409f80c104da04dc3a18303069e0dbc1ac810303b2407c29b80c28eab0b5c80e45378d6e1df4813434f826e1d0c13682212de90c0e060826d2d7d04de09f834f07ba0f941f18143026e088c00980210206406c802830320390d3e52b826d018209a409f81430c82088c00982250ca60884010837106de040c6d69019203636ac9fd850b069e14dc2999011204240543358141104a20ac927887d2746109481184570af90d3e09f81430026008452b81031b56089432986411b5a0304136822306e20dbc1d993fb203e406c110901904d240941a79011039a1d540d7922303ea4e0481193a3106220d496a885f1d1237441c1475592ea1d54a50899a94af04fc0a180130042040c8154303ad960bec50e426d870e03020f1ca5707e9030609f81430182273c136837903c509b64e7830304d9030609f822501822a146d68dab1b86275c6f7c3dd07860eca6e1c13f150a3742060c0c1065e37bc6f9426d8446088480c901b04da407a060c1430182370a6e8c3312039370e09f8379070a370c4eb4a8582860c0e00980210205030619780c084a326145428dcf148504fe075813e849f3f241fa413f9ba2273c1c3813f0286093c4f9825107ca268c09b811520b90946111813f21de088486e8dd1139e0dc41b78251104a4b5492788d92746444c2be84570d6e53d488b4251806e08a2127c221027e437411190ef1ba2273c17b83e31bb20dc4127883125aa08b47039118849f4e8c128824f22261a2c971857d222e120c7d2413f9ba20de407589cf027e0c0c1f18e0784460894a02871b062d0c0e075837904460c0c4d195d907ca501c1b8430381d627cc08a8143040e04dc6ee8ddf060627dc1ee83c325010c0e0a196cb20b504fe07583790286088c7038d8f13460c0c1b883dd07c627dc4f981372d9604fa181c0eb06f2381c32486530eda1d6c1118d8f134606bc829830313e5381e0758379002600941108e0707860d4c1aa81730e86063ca5a8a15142d381e4ba837f13ed380e6fb90e705aa441a6fbc2db05b2436a6e8cdd10286078c19780c11be524160d3876d06ed078e0a18223044a088498a8df301820ca46fb89f307ca1c8c18b40c1844643b411090db04464c541348013003609bc7d1945726e20314060945528a642d4881845703c6440487f80690a9e425433589049bef050c199832913ee27cc1ef959c9be7088c11090dd21de09ac87e4dd184d2050c009801b0442088cb1c80c51ba209a40a18013003608841119639018a09b4143849521e937be11182212d5e43b26e8d0d904f612548724dc38042006c00981430206088c110901f2032406c1c3838901823de4137932f139d08d605a8235055936763aa94789b3709641b8415382a61fcc3114b3d80822cf26ccc7631fc1363640683089b170c6caf4895c9b0f005c00681049b070f84ad24d7babf208226bbc38906ad3246076932498770f44191967897cf0f4c195944b29912af61f3917095430f4c1dc8919123e2484407882110e2080c509814707e51bb616386ec951f06642cc916294ef0f9c098820e94e31b6c5224a6da47e4bf225bc41b096d19be33792ac903308bc40c83f694c716646df4a57a5e61882527c3d506fe292eab0922f104d0b8607582e0948b0eecab583f294830ee4b134a1f82e628264078de093f30cc404249efa47a48924ecc37f077627fa4e6c80f2486497a4e1c3b906fe26fe99b925a93730f546d7484983322122055c0b7015600a24d8c275116526b616c80f6802b035402580148e9b0a4423394c087db0d6470b83ec8ceb19d4361874d0e091ffe01d87fe87fb19ac28a83fc9047016c41143a5837a0e924d3c07b2599025e71293332a0500b602d802d012d267e0b4883d1002067a48bcde1122e393a4c8c15926b1005600a924688570054215497f802a4c2a4b5c0152d9d258e00a94e492bb00549fc494f802a4da24a4c0152801250e00a8dc28ceb005433a493d802a562a38ac0150e2924b600a8ef4831300540c446e7802a1b9a374c0150dd1248e00a95da92070054abb48f3802a4d0a32ac0150ca900a600a802891df1ffc418484da596190c25247cd82b653fa21cc05128c90fee30187cc814b3a1c21c83fb01491f8602484308b0f50ec1b943a58062017404e41618882241a052c0a50b0e10e40b087890bbe1794481976082c34af4052c587087200041d288ef014a1f84426816111e636346cd84652e2a361a479c001074a11ac2348f4b2e2a) (ReplayFast.packedGroup 6 0x31ba350c6a1266626c272ac159021139463be911c9c9b1e048a14e4b8f024472723c1cb038a429400a90c29c83003496644b98db612e271fc0d9097a4bc271ec433086a130626084bb0a4617b271ac03327d538c60b181bf033d38be023948e9c5b0a0ca364e2b83f2240c1d64e2387c60afc18a82630f0e0f3470a89031c3707e41d94e15879a384e3c383e3057e0eb41d94de987724bd26e2c3d31b7318142d68d9b8c42458c45f880f1b3636761dc82ea9b3706fc9134abfa15606f47ed4ab38b6a3672553c6032b0910e60008438952707dcaa4476388c21d8a541c2911bd128e602f93f093e70004a6e49d5800252da4e5c0011d45271600094649363017c4d849a387ba37123f3c5ef0fcd13e61e584f88aa70a7c2a949738cd65cca1d7c3a7075d1bc63788f3292e311f4a0949439db2250a4abc3e307652526124945090cf0efc433493f806e3b4219fc001067d1c861bc8fb68a6f0e54a1143af875e2522290c3dd1b61110eb318868869f5504abe88bc85d72754310426d8346414a128c7b526b502f61e68abe80371c8400d83c52d8a1bec05e40ff9506422c17d91a0817b0f14b6286d1044a088417580e12aaa089411083c505d6038429b80bd03fe05cc1c28250817b204c449822504420f1417580ff15260384b6286d1096a2a9a00dc721044a088491980bd0e4209b4221839f079e089411082eb01c21b44111801300361bec1a78521147224fc1dd87910666244c4e9887107e20de415694050d6e255a290c2230026006c110832b064e25b449983bb0f221484489887107e20de415689578606030a1a7d3252aaa0de451c832713e204fc1a744438da2000c11282211172110c51c955501c249a2221c3c9088522e63c392288aaf03b4aaa452186560c9c4b6893307761adc3c8940512260b961bc8f2a84db1b44390826d01c21bec17244438da2000c94082231cba3a1c17e871d1c550b96aaa8a6084db1c84112822105d60f2439040bd8e4202f4172826d044a08849198945044a088436886fd1486110c0da82ea8887040c53083b528621e42172c721044636e445c8557140d09b652b89a905ca298411182212caa246440d8e06817b1c8413680bc869f0dfc4cd40bd817a255a172c22105c902f611183b9017a29f41128221069e1e1c1e696c505d61b4407080032e1a4c921a7c3b90442295c4e59655088502f652b80bd069e268c1bd8970817b0de4b5f80bd014a0de41e48520869f0dfc4b9426d8e420884136895714ae0b941ea834f06f204fc71189f0869f0ee411083f110d659541a78df31395255e112822112ae1bf49194957844208940da926884db088c1128221066609b4172896d07760f544d1892f07ce0c5c4ab87070c1a1eac49088711b360fc2136c3b90442295c4d182e5139638bc1ea9655138a246443586032b060fc43ad837904d9268e111822112ea29f41cf837904e609fcb628ab30e4e45a2390d51713ee1c844e78a0f064e24e44f9951713ee273c52b83b91346088c1be8a7d9c2a58424bac223044a0c5c18a870714f91c864ba8223044a0e1c88f940521de1c8488d82fd13e60f8c18b4dd194260bfc924497586f237444ba80c1027e24e26e8c37f2a2e27da6d9c0371ec64c4a557cdb3155d370e03488b326f64522519c2231466370c8c68271237d370e1358283233d366e13f827321b12afe37d96c485e70ee4b7942e5879a0b92081c1430026008408180c1044a08841e686fb05e522e61ef88b8955f416483482fd20b5287e1dc9730942f08849e84a0fada20ccc19789f694170df46fe49bb8a464cc24c6c71f06311c0e00980210207040c3818104849f045412744e99f8e09c47f6434f83fa2afa1a1ce1f141e0f0c4fb425184420f241a941fd868638bc12881fd0b6226341bc86410ca61d640128013031e384c1a783d524e50d3e2738a0a868738bc12881fd0b6226341bc899b07aa0d3a0fec251068607f4274822304420614507839f07aa38b450f498d8c82004c01286530442063ca27418587ca0612274c1fd0686387a0fec3431c5e08844cd83d506fe26341a9817309d20ee4112822107e221ac4078d9b03f913a61ea83b9142e0fc46f8886b1526203c0fe80eb09d126361288e2f0686266c1bf83d50772088c1cf83f110d20dbc1b88915036e1d6c6f589ca8687094471783790772370c1a1899b12e20f4cb0892731c1e21ac4c687431ba10d3e4df8aae86870f541288e1b07720de41f888691b861d6c30989bb09fe37fc4e5834f06820d0c92249bb87720fc4434923d137e38bc3208223002600943298221031e1d644dd835b27c60e7ca514dc3abb2094253fc7431b85282e53f880b1415386e1bc8e1b06860d3c4138869122a560c3068aa69c370de41288e1b248a05cc31f4e1b9c5e0944413886910d624544078deb1c362abca13899a9c37576470d4e2f871238ba274c4e912d937464078dd09c5f09441118303073e5b5a716c4f11495287e1dc83f3143e596a715c2251cf639f41d94e27acaa206a711c9cf1c3f0f245074e1b9376595c4b84e1384424f5a2f0c5d90bc1366e07082ea95730e1c6cd4a1f8e8621ac50f835894975674b654a0f8442279e1aa84fb06a50d3e1ea83b90442383c9a4863e84a3194c324876d044609441bc837506e20d3c1cf83038442384a128c3d504a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e01f90f9229a0a0c355809703b21aac18986c30e3107767d9803f21f24534141803b044e0ea441592d50fbe236403791390d56025ca7983a50d0a430c8aa8f2f288d025e22b936e80df118c47b405b807e43e48a682830092016c96a88d900de44e434481dd29e6447422b829f0f9901be03c937480b70a0c75f88b5075240b4166915109964dfa004c097001212247d94009812e115c03790e9007e43e402c914d0506429401d805b0292208c75780090fb61f7c816915125aa237433b84cb255e22d4b8c82cd22b219d40ecd1550d0a53ca04bc06f21d200fc87c8059229a0a0c852803b012e0bdc17f915503b245441d492d511b20a9c7d9814900110a9e02c914d265a447405981dd8d1253cc22f81dc801301648a6806f21d20a0c852803b075220ac3ef803f21f2208c0048e5b08d6430c89c8e292285076603790e9007e43e402c914d214a00ec04b82ff22aa1a9417b82830cbe19dc264902d028e033c75f82d51b6620ac25387df0866003402482671f660adc00481d386c6430a04bc0971f6605240e991510992221c81641d385060ea416b8d96812f221c04b902c81674af489c4097809200fc87c8283099245441d482d71052214419b8143118e5d5433d81d880df429433f806f006a00bc8168fb30912231a037c67f00aa01648a68e8100de3ecc04b829b00e6074c1c891390d4a019c8aa84d90166115c9c38ee1110a40b44788dd31c3a4542059d2d709d65d4204bc06f1f6619fc02c914d21f2389441887e50912280496b88c722a2129c8168147019e26b2037c67f00aa01648a690a51d023a0c0a4806f039206f40e5911d2186450c1b190f91c4a20dc3ef973508ae118c71e91390ad6543a037c28f1d02025c87c806f016644e44f984730532094e7259142816701bc22b8149119e52443f5406f851e025c87c814925ae4af489c88cf0986454202cd0a500b241ac886806f227211d40598fb3005e0524a5890f9007e09d487492dd298e01fc28590c3037a058c00487db0fee05fa037d10d00b241ac85294b9090e40b401a825321f201bc70592d71f6643a417d8407228501bea5c902d019e051c25384c300de4542129d4b9205a033c0a38487007e43a46b392d722a2129c037c9ad0fc623b43918e1d22a9016685284c700ee01bc03d807921863ecc89c90f9045a43a4886802f02c606f402c82752642450c24594c70a16094c88e82a7294a1a648aa817f0ff222ca263d0a51d02131c87489d521f2443433582a9054e3ecc88e8253805e094ca5c902d02963b0c737466b898e43a402a866b2286122c8868e8113aa43e496e913900da51bc166885522aa1cc4a5c87cd205a5e1c7d9473184e609d439848558d325292398cfb30103020488e466ba5ba44e488684c721d219ac7d98e8113aa43e413a90a5039600bc02f8461013a1f6492789b11cdd19ae02a82a9091e1f32263d0a5045a43e488694b92932121c816913905f6450c2038fb3054601243e644078502072c23084ab13c90bee16a803b278a3ecc140814b00c22154150911d0e62094e0e781c922864e84852422d807e44320ecc1d9223907768a1931b03b31df48ac410783b2429201fc2531f6608b489c803f225a02cc8a6865f04d628048a882d7020e41ac712929b1061041e1298fb3045a44e44b8803f225a28048a880b3009211dc03a826b044e09243e6815b055e030c0ee90c31b86101c418403f84a63ecc17d906b02b60bec835803f04a63ecc116913904d652644b8914d22aa041c45a882525aa493c46c8dc327e6430c2328eeb2285041e16682d705aa454481684c7020d0bee01f82531f660bec8168065045a44e4135897102ba4554459883125aa0ea44629151059a131c08442fb80ca094c7d9822d227209aca858825249e22cc12ac97122a9094e335914d04a644b4018822d2272095417d466b84a644b4335805f0d1611a433188f90fd7454438dc71f22a9094e02f822d227209ac129914d0d161c6c4598e2522aa41ac23894f08e3700c4418924f25aa39b475f83a908ae1a8681684c922a10beea4c906a84ab0bec135825507524544350872922991a86135868b08d222ec9278e6c84ab017c412924f116638948aa87232299094e1169139293241ac13580b3297241d481682d5270a39ba116c26b00da38b412a822d1f66117489694b9205a0b540a5872327be4552116c25508ae38b434b806d04d608b4896803f08b2450c72c825310624b541d489e484a7094c3f5948505ee41ac861806f28064c42116ce2d00da09ac11642559c5a01b413586a11f660954896822d940252e48a8902d045a39e4412425584d60952350ce2d00da3914816893f0296199435091510e364552722c0311c5a09aca5c912d0cd639ec3ec882510ea208c9898e4520d60b342538e549cf701b473cd24f116639be39191549c5b453473c86971c5a39ba73cd14d0d2e09ac113824908ae118c22d845f1f6644b48a18e591cde01246ba8ebf00de2094835924f0fd539be8a68227049240b4737845708c6116c22f8fb3225a450c72c8043098a361c6ba4e6f8d2e01b413594e91cdb197c46b86b09cc3493c9da8e2520d539761d4871b22a1396634b826b02ba056c816906b05aa00dc3f5973f2eae20c4253912d25aa382c45a914c84ab1a5c03687dd10620952637c58508aa) (ReplayFast.packedGroup 6 0x4a8c021803b0926450c3bd8e5722b242943ee835121d1010e018914d221a0a3c141828d1f6643a488e834722b200c48a6803b0926016a01dc03b1f6600248968031229a197402192a32756142c02a913900ca019c8ac80810d6223743ef8097223a1e04541914322b6430c31796a8812f015489c8065001244b4018914d0a8e454404b90e90cc6443204bc067068e4562040c031229a0a44144911d068e43a2033c031229a00ec7d98009225a010c95193ab0a1638ec3be8e39228644748ad90a50c5e079c2e5406580624534345802e80ab4434018914d0d120024896803b1f66010c95193ab0a160a3c47e9143269e1a2403088d711ba4c5c3ef8ea5299a152c0dd85c68087443446c88830fb60024896803b1f6600cc018914d051e4fcc411915520d653c489c88fd00c21a248a18445299a152c0dd85c90c5e456a01dc009225a00c48a6803b21f201cc02a91390d1201940218081012e220c46c93f322aa1a94a23915b04ce41ac3178067088a152c2e481e903be520204bc009225a010c01d90f900e602049ee90a5007a0194018914d0cba238c95192d5084a38e42859159012e44741a387ff21d1025e0398009225a00c48a6865d1d024c1c874915b008e19f41238391059a1a94b5091550f1a1e549ea9150810300ec87c805522724434018914d0d120024896829b21d2198c037c54722a1010e018914d007643e48a18043053e392a021d10d2286010c0328031229a015463794711c950196018914d00ca43a4141910c80cb09a402a803b21f201cc018914d0012011c886828d010244748a1834728e2154c22a8545089e161469e40598506020402390e8808700c48a68009225a010c0228047205a429487485151c210156017803b8062453401d8277221900ee004912d0062453432e803b22a2443402a91391de21c6a02ad10d00b201548354059801244b4018914d0cba019447c825480ab01d411690e9221a011c018914d001244b432e94f122aa23e49f9806911b2430c9518eeb2286056c72b8107018500ee11690e9008e0884018914d0d160024896865d0d62236446b92a3249e01ac816803b227221fc152910d223a38949fe906b2186055c00a9311214a21cc8a1403b801244b4018914d0d16197435888d9254601ac81688d71cc24432018c72d22b500260188fb30076453400493c521f100268868009007645340188fb3091e01542a490c3007e43a41a289492239015601d914d00623ecc1548096807700c47d98489007500c602c914d00aa430c018913900fe4b72018c00900b2453401890e9068a4474740805300aa430c4e590f904f24e848a181cf04421184037906b002a40b4a808e9080df00c48748059229a3a04004805300aa430c4e590f92742450c2308345223a09e40e7910d1bea0524a7d883680ab002402c914d2742450c01890e9068a44740e78083032207cc02a91390b0a115446990f9053a2df4145910c80ab002402c914d274200c487483452286447423a92530efe4562018c059229a00c489c94b100a900c60ec800900b245349d0914308c20184018806f2186071404e87db0fb24b5498b938f0d1e455472e910c80df08b487c800900b245349d0914306c644740379159090e494a0ecc281221901be3348031134a0a14a704059801200ec02c853d22b2121402d40598076115c0048485098a130c8a1902d22a201648748289095606ec0e2806f218502ce1a290e8812f08b4874406f80a610a4980405980120d1488e8e4d090a00ee004925322b21df4004925322b200ec87494c70a6a016a01dd11d0076002492991590cb6014c02c806f045a43e414f910d1f6600c404b85350f7e55cc253915107520b5c41492d511ca236437086350d61025e02c829f1f6600c4886806f22860d8c861805d038a3abc34186a080df016402a829f012e3eca02cc0591f6608b487c806f012f118c059406f845a43e4111803b0012494c8ac805300de025c29a87bf086a55cc63686390c76172c2f8874912d631ca04bc00924a6016c8ac406f83ce016e3bd914280b300242a98055845a43e201dc009007644741a290e9051209c47d9855321f100ee134800905220a1c13d8fb321d243e4717818b298d0026004910c805f4af487c4009805e00ec8748055001241ac02c914d00b6123498d915900de1f32040c269051a0202037c2a51ca1016e02c914d228600ec874806f068e016a037c2532299016e3bd9158805f00ec874800920d601648a690a51d023a0c7d9802f00b6076489c806f08ae11aca6392d7228614b425d94c3134d01be87c8fb3229a01bc04b86a322a907667d98059229a118c02d90f900be0a3c852802f007643a4004906b012e455438f91511d76077446740978d16017c02a82fd11f218dc32c902d22a2132c174899080b701648a6828f214a00bc01d90e900b6454432c809722aa1a140ec913908c6233c03086b103bb052c46e902d0fbe53bc9fb914283b3002483586ab00dd025e02d915100b2453401d90e9001241ac85294470532447404b913929e211cc7264097851e118c34493ed17fd01be238936e80b701648a6803b21d2015451291430ef61e048ac8347223900ee004906b00b24534852803b0506016c0ee915100de236496a8ebf116a40b4166804f09962642037cfb3229a0a0c04b806f2271)) (q (ReplayFast.packedGroup 6 0x4c215419d802625aa0c4c01312c5055e009895c827f004c4a14103802624f2063c0130e290306009892c817b004c0c440a180261b9a04dc0130dd1025e009892280df004c481406d80261952014c0130051006e03486948027006c39682210026088c98a405985023f3a012c2751f81006ea8b80250026006c196832f0642251450e8a5702ae26a2012c01304d219243208223044a0884012806d00b20d047768eef14661b8c1b093bf0d72125c241835f0b0901b6012801304d2192432082230ca6088402c834914661b8c1fc876d0d72471424b8771237901665428012804b429c009822304421b8c5428a33231a45cc13486490c821ae40508457092e120c8d791bd236e0ff4036869710ea4c5c9c79397218e0d9c8e2402190e23c2a009d5170042031c060806f0026016404b910f004a025c1c390fc812f088400d81d3004a37c404b89851c1a2a32012c22304420de415787270049025e99286f91c05016601080c7018201bc00987b70442443c875801b05aa0b5caaa8a971335008606380c100de004c52c897d044616b43018daf0c421d8445e8a53070e576402c89a88027025c27889450206139c00981b5004101be04d806f012f07f43d781d280df026c0ce80c7044229841e0806f01c2393c40b8913283a54e43a18a4d072a58aa037ca6104420e541a1813f0eaa4f4c4a24021844a49aa009c64f0c82004c01089f7021601bc38280972051026e04d80c7017a29644d48605071e29641118221055a04fc05f8945147a040c2d48a612b8a18944fb9655117d02f604d80c1018e088c110838f055e0ab409f80bf017a07740ec95ac83bb0ee44b68967125e252c30285a925ea0c0c70f839f149502f61108103017a1c0c49c875503a60774393902883bb08843958e0283a702f400982210042443c875801b05aa0b5c81791530df2042a0ced517020613c44a241278e5a37ea060c1272a2e03041ea894507b60f644d48a571439049e06383d5024e0f64a438a1c824f0f3c1e2838a818f545c4eb80c71266040c4f883d5024d031ea8b89d7033a295c4e983d10772049c4f880bd139e031c827886b101e0884a8b819d017a031c88789cf0406080470181730f321e541ad4127aa2e275c0ce8221024e273c063904f21b6291443582db14e906760e989a103ba067400d41dd93420ee41e9822307e621a491e89151c0e274c33389e283b30cc400d41d3aa2e275a0cec32313a6055e1f18974824f0eec11082cd00360fcc083d65510d5031e4e789d7141e0c8c4998a5713a502ce2d692f4813f459c04f919d04de3fea04fc28904e23f3204ec44110d1026e32482230ca60f94ae98904812f298436d8a42810329b4972407981ea460c72940258026009450a8387031e285a037c9f701ea290a035c60517cd016648a923d0c220164104406786fa2622032c76d00bb1d84004405b98a2241c48a958880b355c46f5405589fe16c42c1404387ce22e201fc2371da900ee3b095610b3e54ca019c2b5008e0aba018c073008e19f41c8402f82c6018c3dc401580c6033c0934009a21a00bc018914d001244b400a84691f66116c89c807508ca450c22b8058805f00c48a68009225a00542348fb308b644e44b8915508ae019403a84652286102401790e9008e44340198831106620d447188f11006456c39591510d764f84816961b02ba227414d93cf262206ec87c90a52186086c17e8069007a058c389819d0f7a047474a403380624534004912d002a11a47d9845b227200bc874910d008e25c403a84652286115c01985732186370c87c829b2926191c063403380624534004912d002a11a47d9845b2272115c9e1402f8076447400a8457001244b4018914d08b644e40328465228611a47d9803303be079486190a5260e20949279485005d00ce00a8457001244b4018914d08b644e42348fb300ea2274816910d00624534004912d002a11a47d9845b227225c48aa84570cba00ca01dc031229a0024896801508d23ecc22d913912e2455403a84652286115c32e81e9113a4434816952121d200cea44803f05aa20a487c88510d56364c9b7906a802b443402180551f660024896803300ba23743ef882320d600c48a688d92546392425392d5002a01ac213902d21d20564026934a802b016c87c804300aa3ecc004912d0066017446e87df104641ac03c8031229a23649518e492756235c98b8223007619748a884ef0e3e45543428067227211e48a18e57214a01bc0a5902d268a0054474406f80ba23649518009225a00c48a6865d1cae429402180551f6600cc46e87df104641ac96a805b21f2088c04f874d1c8e447481683451b1243a2033c03300c23a7c752809b09aa133c27b814b2965017602e9143008600c48a68009225a00ec32e86b10d1211e489c405d808600c48a68009225a4fcc8aa805b21f201547d9871f22a21e0488e806700ba074a033c031229a1e0488e80551f66010c004912d10ee4294059803305ae1a0c2d38ea880b70024896804300624534345934f00aa3ecc004912d0062453401d805b227211e48a1803f21d2088402f804311ae237492787df1c4a533451c906b1c8e40b202dc043289200c48a680551f663aec0374055807600c48a680550d1211f489c4055808600248968031229a19743588009225a00c48a6865d11b2) (q (ReplayFast.packedGroup 6 0x25a405c8483138e199c55244838332545c52d81a707ca574c0f9848f156911d60cc951714b60ee41ea840f081a0cacad783f28857066421581991a7e14444e34445870a4d02215c96903320102205c5050e8110261e894ec880f1f4c48e953a8737218c1c5c60d15490d86aeb8337852204a4014429d87ce055c1074291825a573a0ccc199066e1024207839b06c2228c148829d0b1e147428d817306071d0c4bb429d83320cdc27689af2e82064418185932a862602148c39b0c120a7440d838b033213b41ed8db7052256544c0429187360cdc2c7829087370e2c0cc839b08161034203829d11322a7c26e84db021e1c1c3888a2d07be4b14a964407873613521c5c199066e0e6c27687b308ea29bc2038aba86c3103c206860910c50cde0cc84ed066e0d84304840f081a0a4442d859b123211121b0c3372e8206441c5433787360cdc2738a86866f066419b836108ea120c1cd819908ea2aa42f7861508561ed431844838736103c205840d1382184442d8a9f1132137426d810f02461c1c9a98a2c88eb0664276840f081a1824148838b10b6166c0c889192e821116abd89ae86c30e6c2768a1106c227ea0ccc39b033213b451f8a5506c3166c148433781ea0e6c204844506c21854ba0833703220e2c25c8aba8717103c206860911560e2a1b0c0f5081e103423a860906c111d61cd8409081e10344e08611111a224c25944458736103c206858b08560a4426789c08523103c205840d0c120a42215c58b07365d040c88303088a25846c1842b15750c0e3048302888b549c1cd8a2d088a2a7a1cdd517033229240cc839b2bb226aa1cdc199073613c44a3442b88121034297439b87b60e6a203c5a5080d0cde2f987b30c610c0e207840b085506662738489066e13b41ea8475150e184c241848b152a0c0c5408a7b08aa06644c3854513650c0e2d283028907162c19b85b70b62120a244c4ed066e139c5324487a486203c6f08a7f2839120e241898680ab184c02a4199866e2a040cc83d308ea199c5438a230c2613fc6ff886906860de41be8d3f13b906662c58337150216f42d88199130d120e2418a808333066454343f9814a17b21d2c44d259a18e40068432872310cc3f3407f80fe4b2a19bc33707220e9430a848a874b0cdcab184f107f20e9449d840f081a0d8219bc487066d11d62cd8474866f13c429e83d5081e1034261861109920cdc42e885b0ba20de40c8891f10de206c40b92491bd6021450995c10eb60bfca40894087f318441fc44878722122424384f1074a1854276894d0b5e166c49589610a8b57540d4938d09fe14562c084c78d4e4dba243c4f1074a121caec8960888b103c2068444891717cc2634489891614543d7848b09e2122228ac391094e13b428a453d874a25ba28ac4090816479c8fc8513886210bc006947c8917122c28984ed2a861512289c48b0a2613b4535840d153630fc51385af0b360f9c4c795d31551122e245853d0a2915162d285a7130114f627684f10986103c206861110c62034ae085a51299122e24585148737045c1cd4515874a144e278895a899f18441b0448b89e2122a263c7af0c61122e24584c3874a24c2245c409081e1034308886310b621a445189190a36144c6f54489874a256c181896e8723162c26184cf091216c4263848b081e10341c8886910c613563068a9e899f162c2db9543090e2702244c4890812133c3d7912e899f17cc25384ed085e5aec33d87af0f3512262c5848909da171c261858b060657644de44c389aa133c308840f081a218c14e8869114624646f5858b0812103c29e8515098514f6204840f131e145628d85138ee6209a26ac611081e1034431886906bd133e308858b0b7a16c4263819906fe132455d84cb8f5e22c2264c40f081a56bc1a144c7890e264a261c58b0b7a16dc2438aa88333182c0cc87a12e0912ae1bf8dbd1012592224bce410861123e2c584868917167c24344899562120c4ce448787aa11d2241c409081e05ec2b0942688eb103c205847488fb1d84456956088eb1d84ab08609115911ce3b995828693216c1a4447187aa0eec1bf92c307e111561bf844f87aa0eec31f8a7f1c1d1116a9d860d2a5d10ae14e88a90ab9109e407835c880f102420795370e924c721fec0ed0f6a4c14b1943f98c1a26da1d4c7b526090e96204840d0d2257021cdc40b081a183c95f820a87230d7c4c9438b881e102c3b0856286c350bc729435f86fe209a19bc40f081a0cda1a4c9192ac10d0e1dd9610868348f44108869123e58443bc9582866f4fd41044321817607c2181c409081e1d2498e8c5085fb0eec81b87732c210a4642d82908333103c20581990ab90a464548290846f08dc35a82b685f716b45d242e9862a2bd215ec25914fa0de469f42a7854e47ac22e91fe854f11a423191dc853f48f448a8dd0853b1034207885a8533087416782bc85231d842ad404b809657fc0c742878c2a0624109428589865aea13dc3d507765c941f887790efe54d4b7c427987360b4c168944d040509c61ec871125dd09566f185a31211094e1db96f2848f0aec192884a845b0c9415d8f371086219a112cfd904f2463206fc2c501bd088e098831884430574b3841fd855239920f3c29b1c5d004e0098e2283bb004c71540ab802602aa0ecc0130a25074e0099286836b) (ReplayFast.packedGroup 6 0x52ac5c641d1800a2ea403584e704a22e6c5dd81d116d60f841d48b8d045a2f0a0e8c3c107ae58345e1400583a20012286c22f198113d664a8425aa7633020e8c10100d505ae91e92fd1a9104063da8996800b01ac273800481670f9c0fb86fd07920afc76c947b103a281c08080c7297a362a002c2511a2a34740cc835d102e244ca0e874301da555436986d71022201c4098893101a225c48a8a510c1a126c6d080b3096613d439a889f0f76106428688751a4621642f7853f000a05d40b5858b03a210922b5c3c91e0208cc0c693508abb045408b8cf489bb49c450944dba25e096e317912280d701ac34140b38e1a1e9434984da80d7096c26e825100d62ea40598b9b1786571c1fb8697171902ce7a8886f112a15aa035c25b09ba0944035868f03ee15741f386a101660ccc34cc69918fa04fe1e4813f04661bac76a46a19a3a1a661fb8697aa9622fa2aec6910aba02ce1e0860307aa02ca2aec32b0666315411996550ab91a4666d82711a391a3e34783e70d22571c68e869587aa2902348c3c1194633041fb96f3117a0ccc48a8c472df21d6c55c468f8c6e32541388cc084b713740358d2b04a20ee40fb83d51482333c1e486891a020f9c15f8ed9103a5bcc06383332526321c12d823302063b52344c3b906565bca26ec4dd0d05101e20395508d0701041284675ab720d7465c46378c0618da26ec4dd0ce919f648a953b178519d62228d0104e23582035c25100d6010232ec601185501ae32e806b0a8f180c2a3406b84a2545c035865d0cea180c17b867d19460afc207867f87c6578233eca510cf919de0cc83bf117a22fc48a92430cee492233ec199077e0f6c31192ef117a22fc91e8915248608bc33bcdeb2e261e44399868d0cc21b5446646758c0630445b583bb07aa19d4a438be1066602ca33acbf304a70cc4129466990d248f47b38d608cbb30dca8b825100d634ac32e8ccf07720afc1e9964107c6321caf0833329c5197669583d3148101ae32e866904a201ac66d866ba65648f445e83f71a3901ae1dd974300d633d2334c65d04a230446018f5110de2254331c3f7185519761288c371a56340430283b917cd195643d89fd0ca7051cb4c464f8cce3472324c3312cf919065e485c5220518de2d695c88c6b300c5f98e991855182e68086671ac117466b483dd87ba22f22b5c3f7178513262648c95065e3152264c3250652311a143c3e5050e03548b844c389364bf409187112499120e1e4823313cd0af62e2914484a309443068b4a84f35a144884251857a2bac2648b550ad609442648b552ac62c4415e8aeb1b062cbc1ea837f1be2130a128cb5704a22cbc13c8b1109922d5415e8aeb1696550c56a85d106be2c8443583c90905174613c8b1107920f04a9d87110b1f246493d83791bcd09e62648b55057a2bac13c856baa862b5213cc19916960f541e0895f06be0dfc4348e0f1d6e18fc93d87470e8a1b5413c81750e1a28c2128c4c916aa15ac15e825115d515ae5ab8b1109922d5440584c28ac71c4493d456187aa0edca9d83232461151e2a386228ab754e494f95968993156c26487b1165e188c1ea83b9057a2bac45e88c9122a21c4ac183f106be1d6c1bc82e315a9156e5ab84c90c361edc26ec5451b51132626484dd16ae0af457581f70ab62c84021c2bf0085156e1ec84dd16ae132437d8623117e203c2908b2f07724bdcb17832701c258a457f44dd8992137459786230ab622fcaa58b208abb21ac13d455b87825bcc3118327117e2bfc2a9c2332ca915263888d7e8a8f4bcc13d44dd89920af49ad8aea899313745978b1107aa13245a18df11ca620344078915117e560c3bc862089932c442648b570796100a26ecb1109ba1324b8f8b5689bb1374588454587860e14b7144c9932e2cbc1de96f30c4622fc4079243099114f643488bd120e0fc4310877f206d14be1e983232da64bf215ec2bd1642199c5a5451d8786379c2154489870e34fa15ec2bd0911135615f83e3281a573440e8a0704ca040a15ec445165e0ee426a8b11065a0af457f451b87b637c472983790a2f598c40644dd968604244e444d589aa2d5c1e58445165e0f6cb208aff0df649fc070851689ab111459784dd09aa2c4226ec445165e0cb42678aff247a245412c8e0689ab0ee430883db07921b7c48c881b10d61ea49f183f10eb606441bc9480899f203448384c99432553a261c4e71685123e3da910e8913123c5aa84c916ae0f2c2448b1107b6133c3d78403098513262448b1112be132459784cf87861ed4a9644c983320ef430883db209e2914b2d88690db21b5413c923d122a21849f187a90f5605a439b868d13d5123e2448b11077a0f6c24784c90f622cbcb3c9363168616a42718b3a89930f2c20195d109872d0cb3c8b2e891f443c2478da90973598c45e448f8c360e143db448987b60f242228b2f07720fcc43589fd16aa120eab186df16ad11d61d38ea68857206c48c8deb27c61d6c0c88d9e87bb0f741c28ea6881f22f4311440d8cf610ba190c5bf064106660cc840f081a180caef924087371dc4a0e438b8df228520ccc199081e10341c5839b10d10e2e0cc838b132a545c1af8a5a871706641c5842b06f20664a8b847514b510ae0cc951714b610ac4f6837d08eb11d4434882688eb103c2068862885706642158a3508ea)))) (q (q (ReplayFast.packedGroup 6 0x123e9ce822e884b123c273848f04a20014ab184250212145e3d7902e89c309949c9446f895e11ba247c48f0d0513264e2831882a30544ae0448f8992123c12883d509c20bcc1988333188e0ee46d48d7f117a2324383891510e25be41f8875b06f256c2270c4e105e5143e2d08cc68993001428786f9091e09441e684c924fe02cc28b44c98df20bcc19584c919ea0fdc45f8653901e58bc327c0e12c51143e24782510a1e1094305cda92c6222fa287c48f000a09441e686fb1b5222fc407850f05e60cacae08cec8a2f0afc6bf870707c6546a287d6e124fd093e1bf832b049d123e128848f1a2a1ba468e827107ee336c45e923d045e02cc608448f84a200142478d1c89bb09941b8448f87ee22f445f880f112218040768309096a4bfc24d86d110c628542878d22872f067c14bc80300150a5638086ef00d908d65e485c5237900161288005052a0a5c11a8517199e0cbc6438397091e137228bc005288608d226ed2fb1ac908d614b8251052a34ac1988ccf0656340415f8333190e0014b34838f1b460964b20823502ae30da14bc295000a094414b84dd1582145a2a9c39725f5145e270860b0aa6550c1c78517066212245f945179946304428b95b88c930f8cacd460b86660cbc6514553988e0cc463144e18c92154a26ec00528860a5c14a825109ba193c19984e107aa0944a438be10a1a182c2738c768c9f137415f84e1182219fc40689071c9e54fcaa7450d954237aa26ec251052a1324270850d0656300c26e8a130466389a305d5c11922205c3b98913206d14363278cda89c31a4c14b44c98992318c1958c5489930ccc1948cda852f09440028295052e1384ad084c9199a0c9467f44c98c16143426483e1246d138633a8297852a094427082970e060cc45f9869919990a5e270829504a219ac350804106660a5c32996731c9d0a5e5f0829718551a863508d288cd709443848d2919b619ac6084709865633fc60186998ca621ea270c295000a094427086990e060cc419995f3188d03a633080e88e0734a4374cca32b8e347234cc6e9066601041f381f70d311ba66948d1d07ee22fc407835d01663452270c64909c2154e64a832b19451386270832b066633fc62a829719e9138666d832918c634a468e829787ee154c45f4295800a1384560829704a234ac14a84e10d27550c00244e1852e138466782511aca123e24795b889c300142708693078a1ed4a86469389c20a5c00282511a56550c14a44e1800a510c14b8d6505e634aa247c80f117e0fdc6b0429789c2123c270800504a21a4c37483bb2a860f545208a4507e61b44434886b247a203c14b962f01c251ea375c18b079235da374c00509c21a4c128954318223474117881b101e490cadc8e4f2a9e54fc65146e78476328a349c4e1000a0944349808510d248f448a954309ba284c615953b18051b0ea9d8d1c8967106c259469399b6138400295430c9f193c60844e18d06138412883d50d25101630184048d270eec1f994df10de22541fb8d4909c634dc33ec5a90c4919a6399870f0e1603a607493bc89c3138433495ac8ceb510c0024669ab42001232ec6050cb918d6acf85ec8abb0ea4349451d8c464a7c97c44e1800a1384af88683000a0e3428e450d8aba143228ec6350a3a300a31ac25104e230ac1ec839b822a0e6c995460b992a571c67a455d8c0a18d2286c6232b8a22f4a8c8bf289c31a4469444dd8aba300c08c8c2a87373a5440d8d7924860e6a255c3bf0ab511ce1df86030ab5109e6d48427117d109607680eb19710ff630287d726550a5661b83d50cd2498a002c06b09ce0012071c11709b900160028bcf04a2038c6958aad1aa9038e0028d5501c601ac128829507be0ff214ac60b186d038e0028d5500d609441f083fc800b038c1288005084a2e6c14a8b6b08e621a4042833316fa59044fc8b8c88e748f41178bc2852b0f5414a8a4117190a5614a80b3177510967a8867d10d10a561ea95c11922203440b8915122650745e1860d08e5038e14a80e3000a094425593b3084912ae2538a0d07aa0d7c434886b122a490caa7941d1982198430687ab2b061c2438693bd0e6603a2212c3311b790a56071829500090a5e2868bf2852b09441ea8a41155a32e2071c06b09ce038a0e8c2332465038e071800504a207441998aad290e31da0e8c3d507760fccaa5886a81c7001412880e303a23254118c331276602120e8c2511ea221a44358915101e56e421240e383a20014071806a813b02747a840e3859a129c1dd80e3145633d41ea860d06fe49ec7078eb70e121c343a387450dc203a6472869681c7094419586fd1ea221a4435886d122a203c921883b2c5e3784a0e954f01c2038c07481750cc21384a9d82cd153a34dcb14837f0956024463e86af052e0a54118806905331aac41241d1800a09440e886751026203c449886b05323d446764299881233d479b8c948333066414c402f833200ba00ac19900291ac60cc89168017066400546ab83321ee234bc199111d1a4e0cc88a08d1f066444f453f83321eea1d4c1990f8908b60cc87bc83a309441dd81d119da35241e8832b013a0fca0e8c251077657040768813101e205c449886b1226102467a84b506fe54e4368941d082633ec3a1856b18a9001603584e703a200145d4806b04a22eec1ef83a91786) (q (ReplayFast.packedGroup 6 0x419c396863320b64194473885f071241741468382849b186c3db86fb045200ac2e685b90892189445e88bf101e2244126847b2e3606bc3ad84a088f71c1cb7744498e060fdc45e88bf101e2244138824c86a309e46074229845200ac1a88b172dba376c59543518c3600acb468351089200acaec813d010e418a1a8c02b2d1a189445e88bf247a203c448824d265657641a8424d99ae33641268cd488ef36ac9508de2889735e40918b2a882b17dc5594351981e2d845148c0a810f021c3fb8c0c810f045c08c8bf8805700ac043810d9d0a556a07dc2bf079251ec17694730e5e361c11f84c8810f00ac30d87b707921054709402b810e00ac2c5810d06a21bec5ec80fa86a30434015858b010e0f24aec86030c4222fc464880f10e2489c0b983510b6a16e40d783892d120dd41a9975103d50d4609e906d2a120d441bf8387223d0436015858b0792186c08687b724f21d4c22594770b725764301813d0c4206bc1c488bf101e58bc91380e102e607ac1a9931b2ea208fc74b83750e36127c29c444b821a186c3db963f0056112627185ca821b00ac2c580870c361edc37d80fbabb2180c31092ab11920434438837d01f50d4607d837d261d03ee1fa96cd2d3900ae043802b01f6451427188090a925aaa07dc3510056021c30d87b72c7e03ec301844b0c4222fc4078389003a382207dd2790e9e58fc0d4844913721d6c2c295bf09c603ea224c4e32d4510a60c592b686a300ac2538087059a186c1a886fd0f6e1e34b1f92790eaa1d0c89f863311d61f2caec8603027a188483188c1119254243e8887106fe1e1488a83f50cb20d1c871828304550d4625382cd228a5b9c3aa85a129ee10a41a892b680571fac0158449031617340d787990b0a07b423b95dc889311ec8a2802b010e5a8c224844a88f7186c21b802b0b9a1f64043810d2bb20e24225837d2229112e3cd877e886f58fc3db402b810e00ac8a295d9027a41b42d69508805700ac114d63f0c5100ae04387550e1a021c3aa91450b9a186c00487b70df644fc015810d2bb204f430190630c420df4a8488c910e20fd4b4e832707a6270c58f402b88ae09a411986b70056438c89e92d50cca1a1ca35402b859a09a411990e312e608ac11491230cae00ac21b410d8e822bca07dd2790ea61bf423d844b021a509409d843501f64a62086d4770792043438d83a724c111ee03687250de111260d4936b0b0a141423d8449020635fc383872e89431e64adf85850f6e5bec2248f0f012d09ee217867b2d6d021e13d86fd010e51ec20ac0e10c15021e043827b0c361284b1f813d09c61edc83684150b520ee4b79832b0caa2fea20ac4e3094e142c16691450b6a443c0a38149205e3ed426280c9225e08cc20a44a18c363c5c37e85f509fe0f240fb8617016617b425092b1074e12f4178427b810e58fc30d8f1704f61edc7aa427b810e09ec2d985cc8c53186c3db427b8fd6576409e861b010e58fc00487b70c0635fc2e6906d228a188c45e88c910e218a489d88d509b209ec617462988f61dd48a745cd8c3613ca1a8c351225e105631490ea810f0f2430d8655010e105415f8f170b9a1bf4a3d82ed01c208ccb17880f117e0fdc39a85f98f6e17e437281d88e6b443c1998bdc8b9b10541e480870c363c5c2e686699c261becb10940c8b9b19546d488bf101e1b7c3ee4415810e19541dc83c9082a208c600841717aa0e1c1198e8d06a61d0c0b992271022203c45288bf2b261734acb4415810e1954437889507ee5d246144405985231446174087810e0fdc4648871117a245441396f907ca06dc20a408783ee0f2404382bf07ce02cc76c881d018e0c6ca3986fb106222fc6d4408787720b341ea8405010e0fcc1f8832b06f233cc2d089c31b5e2e643ad81a92889021e3c381f710d621bc40788952b8219a493c87530e9e372c1f281b70e6a021c3804669ae92351a202c3d5077210141f9832b04f633e2202c3d5080a129c43788952e9219a2418c80f248657046a38c511a9919a6435924310d2245454c8d5d19e640dcb2e86030f565be43308668880b0ee420283f3065633ac2138cf8880b0ee4435880f2b82351c2028d4c905717e40ce4829901e22fcacb424d8c0203b424d8309049a4bfa411c32b14b909e6a9b85a104f113eea7b84fb256d20262d48b368fff16a460b47f988b644ea3fbc11519ad145628a915e8fe70e9c95847eb8eb61c5228ac1a90c2e14549b547e58b522c9a3f1c10f14251f76ae08c2685430a8487d47db83f248aa38dc71b01f600a23ecc3951db91f5e58b92fd16551f3639694108f8b1814b4b47bd8d921eee06e84a48f73168461447a58b4233623d0c37d064e0fd23cdc5a11692199c58f47998baa51fa3c0c5cb22891dfe2d08ae88eab16842d68ad28d33180c5968b2b0d322c5a3a6c9b92e362c5a38dc71b005114e63b587690a711d062a48afa8e6b1dac4bf473180020eca0aac6250fe60552153c2a714cd1c6e479939e8e2b5be448f88951b511c363ad89b88e13192c2529308835b06bc32341a5835a0692381c5a11a351c062d685a117811bbe2d08d468dd301d4b0b46a18b42303a065cdb10df61ec43ce83a705da0d1c06541a5834a00a234ccd852a751a4e2038bc68d071684693405980b245a233fc675116e109233ac0050f621092335c2650631) (ReplayFast.packedGroup 6 0x43600a80f92a2e043400a4677970e5714567451d9a9a307c53c8cb50cee35a2205cba5159652ac5d64253abb2094a17ec60307aa0082129c40b05fa14745b0879d0c162b0c1298b5c8f3b0bf420580150a3a1e743018b610e2a188c3ad88c910e20f5407c880916ba277c5ad479d96de151c5b0451d802a574400a840b05fa2dbc30186230a3a22fcba28b5c81c7038c5e34699876e5d1a17ec40b0d320bf430586050c4622fc4078e53158e19545c2479ba57a136489d42fd802a0bf4302861b0eae188a17ec60514421a6420583db0c0a00543118da7117a22fc464924310e208ec3ce82fd17211a6600a860510a6103a340c7172a29111e07a8adc88175cb4223860b117e203c205951710a9102e302840b07a61a62205c4472a2e181400a8681117a24546f5875b247a4f8c0c8939304ca0f8c30d95e1058e025c20580a12df628542ea85d30f32162423c85ca8d03182c34084270f3521d63008c2e90e704ac097802890cf09641bb4275800209d242fd54b18292156b64837f10cd111e00a8855088e217c43980f90c06219cae1837f2d9121ce30d8f170f6e3a14a0686032b863d1cb64485f86f2217c07c88678b5a180c31088bf101e276cb64485f8c363c5c1bc87b71eaa16b43018621119221c44138c152b6a2fa2223c4470b5a0054302861b0c421d5e45e84a3922a48f41f195e127c637ac70382c703221d6c1328097081602840ce8a1509461e6207cc78707c60afc1e68e15002603f407c812f1c3600a2329c4b90c41111e00a8855021a0f8c2d684ef0c36181431088bd122a48f43db83db2bc24f8c6f58e072492284c15c92bd22761364223865311121d5c3cd410d8c361edc086485d8e4a0c6242ac44500291f0637d87c090a70e14b3148518b52187230fc6010c3d212e6d592a11b49210e2d685a1171520ce37b92d88f9f16a42d68b62802b545c00a43dd87ba18923abc625117e203c45e83c11bc25ca443081630e661f3a14ac757031a57aa121c5ad0b522e52037c06f052a0bc417782c311e6090c036473181da4b1a33fc5ad0b5216845d8434b876e0eec65e429b86961cc2018c29b00611256305867e83fb12540fe4831857e368a404c3e315711a1e0a186868fab0ee470747a387a635ea011c58d00450b861de82e083b30f240ec46d7879a1bec3d146d38772260a336c3d107a62ff2329c3d30c0a366a19cc3bb05d50be61dd8020805737245fc40158a960be400a802b07a636e41e98605172e25e43119699117a22fc464923d101e21c410492272c5e209c0b180631c6200d407382968057005417c95d91baa2d7a00ac2f92bb2180c66a8b9317f20f6c9778da70c461a3445e88bf247a203c9218209032e064c00a8cdf14361d74727954f01e6039c36986d70ab9005617c95d919aa2e4c2d68bf90c06188c45f880f07b622f491e82090326065c3e28a1b0c36394c645802b0cda58fc0a1833919b2214c00a87d5023a03cc1d442f98ca6375417c47f98cce3442329c6030c4622f432987f9053e1ff2340c60b0d011ff630d95ac8ff3194c1fe86030c4622f491e92fd053e22fc407861b16560bec688866d0fd7394c64f466dac7e128c8814653abb2180c31188bd122a54ec60642f9abb219b43f5854b05f219b4aec87eb0c0a188c46488710e6a5a640918b890df65a6409186528fef1bec0e88233070e0e9c1618d8106e61dac04b47eb8a922d9a17cc3d30c0a188c45e923d0412232445f92432d32047c0918bc713ea0eec3c782f910ca1d144cf478587a21e123eec8710e691a063408b28802b181431188bf101e22f491e87d524b603cc1cc87c50412064c00a47cb87ae0e0a3cecba3175a14745c2479b9a32329c3018a208f2703d45834785864629c239ac3d10e691d061ea8f0a8e6b0c8c82746998772008631180211191194e1dc86032de6188c19388bf0ca62dea340cb330a3a2c1a336cba504e22e4a27ed41d01e6059c0bf87450ffa13f2251c4ef0b950b261238ba48517128c164423d847a1a0402482b084eb0afc34c4229800619b41d64045808e01141309510844b08948d3919104ea3f7a112c225051608a238dc28922e51c0e2d692ec878b0f14abc46f1851e09d48cf4281851e0a048c240ff81fe370235bc6b500d91a6613180ad076517e613285f88d0f000ca73866d8da25882334c66d0f25195e0b888f28c670374ad9460baa2e00aa2fcc76b06e91776130926a8a8313fc2a085dd0185150602480450a81177603880752aad173695e951f06e914e600085ec8893045422444c983863e22250d3671f123e940e68faa893f1774aab447b857e587c9cc80c48893045c67c424d9b0e590a08cc11502322d9a114c2731f9d00ae126802b045211244588b3307922cac3008623117a22fc48a880f248654ec727954f251a2c5a224c22900560934596844917b209e459944498056093459685a1045211ec5708e850c0a188445e88bf247a490ca9b8b330df636ec3ce874f08921f5a23dc24d00562cb411481f704f22ccc37d8dbb0f3a1d3c34c8449818e03ea126c2290056186caec824d1e2e3d5221bc7f9229d0e0e09187c4849b04f4043906c845308a41e4861b049a1bf450385f8849b08a41e4861b26aa19a43db42298c3610dc01586990c361edc12684a70df61e3411481bb00560b34aec813d010e))) (q (ReplayFast.packedGroup 6 0x55541bc86d1140e076226acac506fa3adca9f9324889f558c56c83d519220df4a438b8083bb0f8cae6826303ba04861e484d481cf004c03c80e717462ee4ab18bbf07762e5c1e4858e81cf004c03c80e72ac62eb45c983d9078225ec5d2849b0c1a1c4409043038782273214fc11b01c5039e009807906060f54073829f0f623244564429f853e113c203885e889f0eec1ea8ac5064e0df499f967715a6113c21240e7aac6039c2b58b9f159203b43a695548ad70f5414f94ed07aa2b0c119965512325584205d5d908490a7eab1869315b1039e1ea80e7173e2b241e48233070e0d543a19037120e48f47b38b9881cf039c1dd86511bda31443c8878f15a61b443a1856a81cf2e7c4cc83b9079208cc073837906a605cc913824787aa2034407829f28d1039e1ea932501e6039c413863f10d2061691e891501c758d443b4079802601e40718ba307aa2e1c2788a41159d038e0718b8509e21ac420540efacde5cda071c4f10d62038c5638b9107aa570412394df192220345ae833306f224545b8956104b2061421240e38d620f5427887e32ac210940718331065a2b1424495d91585038e1ea904f10d6490c97c8ad901de57645b780e315b11f8e48c8921248621c497c904f06622b62358c7af069313c443d42c990aa1132123c3d509122dc41be927306862e2c434886b090e2454ab08b8c82a313dc1a4407980260c0c358807917262e0c564967f11a21f8c5cf407980f22e141648aca80f301e43c28ac7080e2e2203cc15100f2091c42f407995b217cc3d780790da24a9a3f1c7af221d05463ab8ac717120cac0a846b197462e1c5cb856117710c0e278801282cf0f546fe4121aa762464407924310b60804a9c889b02ce04843584013aa2e2ef4009804115ad004e5d5888111060afc0098bd107760c0c0988de50e0e2f14306927b1b4653aa181cbab17a22db43db8e870605004e441888117563854070962f101a48f43f18b6d0262004a3f1c7e30025220e5c7888310162f42441cbab171e2204441813107aa457c5e68e5325665582442d4cb2b05220e5b68b8f1102394c4068915094655ec5e6458f8e2254ec306858e91032eac4408b8f07722e745e287112a76183493d891906f253ac407801d29f922065ce8c3b175521fe3ab902e90f71d5cb194877a7c6284c0b1811f072d217e2048ad08eeb002493b91410eea452a42ac9a70d45214e15f83e311711f46b7f84cd1b311a8e35192bd06311ec65c9837d16e51d5e07680f5158d17460b186b086070f2436f81d910d60de41a142bd832201520f1c5ad06fe078a0b6cdd5005605b42e883030f0e298c45e8915057a58d466a8a930eae1e766e688b0857b005430d859905790c0e30d8a63117a22fc48a880f24860c0c3db8d190ec258d44578de11c9e553c66a870702e60384368947b193a56e450c8b2902620c64adb82650e5e47141b2965109de1ae2181ca63117e22f448a9243101e5584b1a8399040205cc181844519e10c0e181941c8ba305b401580151a2a005401586030b5a188445f83850786379c7e58d5482db1e742e88599002a00ac30d816d057b1ec415e479d8ba200ac0b6802b07861f44480416d82da1e723e8ca63117e186c3db83c3070a379c0b68c268ba300540158d15002a00ac2e88c228f8b0e1c1b747a787923c4a0eac08f03a91e6e921880f27291e0e16289568e9b1b44955470387420d5a372c7c30d1d18763c3940d03b2176437244f58ec21c52015cdd500550af645882bc8057187400a802b2a2e10942cc86030c4222f445f8915101e13d4361ce53160d187600a802b2a2e109430185990c36188445e8915117e203c78b861d09ea1b0a373c39916391b0e0fb859907ca1d8492e874c8c3b180c21285990c4222fc40788bd122a05b427a8ae08a3b187445e8915117e203c27acb1d0732558211ac259044501761b3805c805700ac00a823509ea180c2d68621117e203c72988c10fa222f448a813107ce07dc28e86c30ec222bc38395b7187a0e043c186af09de326a361cb7f257114766518ed907920afc95c881d018d13d6222802a846b00ac00a8603088a16b431088bd117e203c729880f0c363c5c11a816d2d920f8c15f81d90f82217a11ac6e7182105b61ed8a8e805705b400a802b0c0616b431088bd117e24544078e531f9608d4b1a956119160e6437d8a1524b6336211acfcb0d86336a015c6030b5a188445f880f1ca6180c2d68621117a08d41b487610a4200aa11ac61b09ea2fcc64a8ca3136a0a7c3d8823489eb186c37d85211822336c14f8a150c8105b600a851d0b5a180c31088bd117e24544078e5309ea58d464c816d1915147600a861b0c0616b431088bd117e230448a92430fa214741cc83d92a2e1edc66f8cdb0f220f246f38761115e1b441bc957f0f05147630185ad0c4222f448a87032ac2545c4408d1c84a71d84b8d410d870a1e9a00ac253021a00543058b87159e545c34a8ba2802b005454482532a2e04345d183b9002a180c5b2851d0c45133e43484cf209d04366ea9517021a182c1298b29193a571c6884757993a344c301884a8a3b22f46eb88c8821b005454482530c360054a8b972d021a1d5c3ce410d802a2a24129861b002a545cb9688bd122a48f43db810d05ee13bc28e879b0f3b3754605479b87b61f14924879b1c0d) (q (ReplayFast.packedGroup 6 0x3c406581f7008601ba07cc0fd1eb901be0a880cb03ee01bc0dd80f1079a1e1c1f28f132a0e0b0407c8097025a08fc1a3818906e61aa41b7412d81960f9407883cd0f0e3c4c16086fb05de03f40c48159041d03e63c383cd1e260b041f2963f0df61b5c2ea85d301f208fc0c48217025a195c1a2858706dd03e617793d701fa03e20a8c0f100de06ec0a840f9a602084a065c0f101f2545c06541518df60ab40e840cb80de06ec078963f03560ab4a75815101960d84070881504090d86078963f0df601bc0dd82ef29aa13bc2e58bcb227e448c2579024855b0b0c1d3963f0df658a4119838701fa53f49ff9301012e097c3e241ab80de06ec078963f0df60f340e882f129d603840a881ab079e4c94102c7e319b906ae3e08e63117105466098c3307aa26fa065cd170cda26fc6a8406f89d603c41e680cb01e218740788013040a33741ec8d1700de06ac0a8429f8df6074405c839506c23a32102c3d501e2004c37d806f063a05441568a8b19de31e41dc844f06fa0c9c43493250c7e1e5c91e8915006a0a7a0d5cd1f00f3126c03c41519826004c22180f189d603c207ac6ed105503c629080f1035603c407a8ca502530f544e140f581e232ec00983c701ea3292078c52101e2054468b81290b1e22c469283bd02f6081440b966528c1163e07895d902a203c468b8129037634a42cf82911a3e163c66e822318ca13bc3968d0d259a172421d86af23e1163e30483d90b1e37346924129879603c400995d7034e0a441c48129030e1bfa0a8c0f102a20f54328865b0262457c1ea83b706fe0fc4434886b122a203cab08e531aa5194619183d506fe373caec8df11aa50546078801301ea352c2b0851119dd03c60788d17182605440dd8e53101a48f46c88d290ca2128c66e465181e2304c68b8e53101a48f497e8d1e82a3345c1de83cb002613e4692865119ba347c24d838907b618440a88d29035a06bc3ad86ff1bd605cc48c880f0409194600984f91a4a0ef41e5838907b6184468b86511a5206bc37f817310aa081237fc1eb01725982328cd17276e05420b4c16907b61844abd87a9033e1d7441e8800872f0f6c3b08848830b246440d8dd081e30e5c0dd80f5184a06ec07a8a8b076e0f2c1c4865106fa31e42448cef05760c8c1238735107e080443480f101ca0612328c61107a62a2c1db83f1264a18fc42f87a310d203c4072875b032248f448a80e3290233ba1cbc01307aa0e5c328865b0e3a53ac1db910f07e20cb4435880f0dfd1946009839707aa0edc1e5865b07c61c74a7583f10ca221ac132880f0dfe0cb487e8e5f06ca4ca40048097221613bc3958a150ee252ba38ec37f0ff5196e2e78cee872f0f5400983b70f1a0aec19187950a1622c450a86d10e3a1c9c43b839722124414434886b0e1e1c2c32d886109be1cdc29f88fb0e951e56009887710d6203c3ca487786460edc1bf88fe90cf1a8c96546f382561bca0c1c1832ad1217eb03882690ab203448a953b1a3d088e12c813104460a4453b8da303620b1401480b102be0134b0947ad87b61eb23fdc2590ca11eb691e891514264f8c08781912b6e1eb425b465187aa0ee453e8bf51be23092261c6110985081632882048fef337460987e38cce347a3d8c59b2a511e566d28e531aa11bfe7298c78872f442c3ca910682ef05dc1cb411d823a046c67b45dd8dfe20aa16fc2bb0e6a57d416f45cf86fe37c225bc3e310cd110e1dc86fb00de0c7460283d5185a2f8c193837d119654ea18ec38903a208cca7e831d0582061a156c013055a110c1e686fb096d0ab630883d307720f3437d85cf19ee126c1c482ad02a20df467f8c57035e1fda2e7c3cd096f0e241dc8667048e0ab4913962f06fa05cc07085dc888713e467e436194760b0c3a787fa80df0a441c483e51b6a01bc12f8d8e855b0f4c10393250b9e0384434847505e106ae3ce8cc881eb004c07a83b90a220f540d58bf507121224168837d189106ae1ea8df106f20f8c288837d0a362f8c1e580b904b259a440495e71bb214dc29882ad0d6606ac014876d015a0b1440e42d188860fc207ac7b1192e0edc1ea8013079613e467e80f510aa0df462b85370fc633fca3b8361180a18447299679101a204c408923d122a224c45293e31426560c03181810ee60b4425b84ef19cd1f8e30487e290ab0f546f847e38fc633da3d8c3d1002630ec27c8cc90f622fd492a95d90bfa333466187e3893605423d8c66719851d3609480b9030e07aa0c0c91510c237ac3ae899e80df0e3c1e682331d1a0d4c3a7818100dd1ac605180288d27170c0f741878302061c014444f864e113a2eecc7f04660e542ee465181ea32922e7d61107e20f4460245a5843a087c430411982322e6408b8b5e8b1f126c388858e80f31c4403c458f8ec254c22b5c23f005112de20d85a50b9e12da2a1cab72ac112ce15d8323249505860b092f8889f0df41f74349893612ca03cc1231135004e009807906921ed445b434980f2004c27881090f6a0d245c38d7d159d0d2603c80130f6a0d220eec7611719039e3b08bce80f3004c03c80e7089e2e8c0ee822903ba2b2cab18bad01da55543688a0728190776a9381dd16c1113e2278543159e558c5df83c90dbe521c435841716f1150e227952703ba2d9226ac5ef0a85113ea4384f1089e0f5426a80ed1922) (ReplayFast.packedGroup 6 0xd3c66d410d97f213d460140a1804606ec010854b014218140b48cdf07a60ee46f486212b7a458c45e88bf00c6203c913962f02c600d406792ed021a06020b4c0230486008c3028621119222fc40788bd122a56f41e9916300c606ec9768169077237a4913962f10ca058c01a80cf0219090e20a83cb0c0a152c0dd8a1b19b2565c1ed8d7922c622f445f8063101e22441c4847504e205dc64586fb2a8a0bc466a80e119ae13bc1a48cd282ef0ef4b8780e5040200d40bb40a1a8ee2fe460383cb082a30041ea86032e9236bc97688bf0eb61c1c1c481af101e0dd46ce922706fa05cc5ea8d77146e14dc12e825f0e9e00a4050828b00d906662cb8cda829b05349138395046605cc1a9414d98aa0df46ce410d8d820662035c1cd038e5c9a011d5170042008c03584eb002a05b45cd8b5f010f0f4c14940238042008c086816d16be1954564402380420534305830b004218a430d814d092a008c305963f0b8a189445e8915027a418c5538086829b053412584e30485092e31288bd117e232491e880f10e209541dc83d507e659ec1258605124a082a12acb172b72322a125c3b706620fc41bf8ac8829b04340b68b5f15922e0cb3f8698810f021c58b40238a960b8a010c0230352053401080232be2180c58b824b19aa095430584250b2e147212ac603162e5714645424babe2092c66f83c1162e095464584950bfe165caa0855b117e230c66c92431116062ca0e87431eb23c0466b8cd3189a024c21d846c84ab571c66b424b962e07dc3c3838b0c0633642d095c9191649e41f2838905ea363c3a9874f0d5225fa086cb9300563352011d51700460534010806b85ba2e4a011c14d004601ac0b68b971592109c2908b9e80d707dc30d971f04aa01ac2ff810d164a2e7c2cc838514c6572414988bf118232641cc880f100e1bf41018201140e03840b98def09c658a412585c9019207541c08abe821b186cb8f825500d617fc17e82e3074e36fc08688be85fb186cb8f825500d615145314255ae3e07dc30b860b04aa2c945cf863719310956305836f0c16095427d80a525be4ddc6f7425585fa095430095c708ee324a1d3cac92b922e0a1b7cac91706571c5cc425584aa2c7a17ecb9904aa33ca011c14d00422c5c5c982fd084a1d8431b8c8b06de337cb1f802286df2e4c0b6861b0f1a1edc185c4e30559008e66c802319ad0bf62d6860304e32c5c30595c91915094e15a803326210926a129736843f2eb45d387c91709053610f81a9043e0084af8814d0c1609220a6c253029a09260738424829b2c1c15d83d916561c44a9d891d123e211c44a8345164e5754087936106162bd412483950299094e1ec825305261252129c60304e2571464f421f84a60bf410f43458c02214217ec4eb002a54ec48f88950c3e13bc5d942e1a486203c1e08e4f1bc21e4407081730da20fb216ec4eb02d9094e12984eb043f09c410f825382da00540738bc2843f0084301821f0df25c7c50a8b2b2d1a5724b8d8c9f0ec2125210fc4a70c36094c1a2849500d60bf410f8ad1169e168c2d58b4909f62cda10fc2bb077a0f6430195b901d60c94b1b880d10260b8410f891510821ea46d682dd0d1a1ce438586650a7e238436e877129410bf65c48cc50b4616ac17e8cbe868b16642ca84e3175d094e1ec860325da5c6c310870b0e1e22fc407924304a612541a28ad112aa2d3c58683c107f611dc7278de10f1e1b6407281750e661a3c34b8859093a50fa1a2c6030c4222fc921880f2b920d141e0878f0e6603a63018621117e490c97683c107f61e3c26f80e885fb13ec65540e78b2e094a010c02101ce13ac0d4801502da0b8c1e78b9a85c716b42cb8b9a8523245426740e781ce00820eece531719039e07381a987ca575c1c481a71b6a0a443a640e781ce06a4275963f002a2f240b6971b0ec20b8a0d4c1a902da00540ee80150b2e5a2c61d8bba83bb180c1e88de92e360c8c0ee41a981ce1be40738a151baa57645e481a905f9039e275816d002a151c5e780e70b2e5c6a17ec1dd2e3506c60d8942885c700542a48bc283531cd443788950ac2372c5e0858d1785008601082e305fa06a46ea8ac883530fa41b7860307aa10540d48b1f0b4226e46ce875b06f2511217ec02105c6151c59242f394325972171c021074e0bf41ea82f31b4e5a0c3ad839505c50bf61dc869505fa2e0a125c3c91bce09841198c5880431a2401083a704960f441e386031bd2188419188bd08822c321e3c3e90b2e16842128415078d092e125860b285a0fa421283cf8bfe10420f1c3d103c50f1e5a48561161d092e1e883c703c7078c6ea824a83c7180c0f143c78eaa50b41c58014874f0fa4305836f884a17fc208836187d20d1e2cb842483c74bd40f183b7158d0c163018de88527550496088bc80430c142a383d1169e0ee4300802115b20d1c58a84950b2e36741bc8292868f0ee41e883e9064659e497a8a1f168e165c2d485a102e6109459f92b716a50d16adc8cc4860b0fa430d87b729f10ab630d8bb30b924512149c49507a20ee414996f91b5e24842ca8871167e0fcc3ec969e85271d6c171424b8656517a102c5ab0c49042e0af84eb021506ae0d1837282a3092c1828685052504b689f8faf0396428207ed09d211a07147c440f180a610ca065cff5241209f48cc406f89d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c6f295b7171a282c5be425d89d6102a092c12504ad0956162939e840b138c33f411982325422073cde716dd008e5018f9880430084073802283ff2fa46d28c0e834b03e40b68b8d10162f3a0ccc00509ca2eca0bbc80b1ca620a45a9416b8b5232b2010d5170041047e05786b081e72b742398ae880572bbc0158bf6810f2d745b7847316d100aeae38c2e804303cc212811f004600840b581770056066410281a50f9618141e88d61010e3fac2d483271a6e1f6463e41a58f96081414f963f18fa07fc1dc81a4840b1f2c61d8cc083330f442128205186e1e145f981990cc508161e883b918762fcc14f963f17c230c4193865d25e900ae0158b6b0f962f0a0bbc0f30d2105ae0798425023e008c0108c231a2a18141eb83b902ee35540b5853c82ef0ee407c8177197258fc14f8d4f18ee16840d2c32726c505de2978d4881f305b45dd40f382ee03cc011811f002a081407c81a5092a1f2c0d78389069209540c583210a8e0e9a12ac5a10a8e35720d2c7cb1876151c66240f984aa125437d80f907960f5ca3b83490b160ee4123962f244e03840b982f1058223cc0d280a32db237ca12ac4150f960d2461d85a1197d08160bb80f30046047c12a820504e2125400a860507ae0ee416e923d05ca097216ec18b10d20fcc1f8832706f253f416e42e5a5fa13bc2d48d2e85bb14f463d4271802a081428583b900460f5c30281bb04e248f4105922525fa0ee46a68a79196a0434937873484e321a439a853d19790816102802284071684101425d87920ee41eb86051af218841758123117e0de46f38d4c84ab005420a82058692199c37742038b5234c20ebcb470ab62d02079c11f002a03cc0bb80230ff2008c10187cb082a0ff40eb850b07ae06ec523811b0b5213bc68342038f96105469041d78c162ccc4058b0682370f043028d7922c61884950810c81e7047c011817701e6181400a811b0b42103c91e92fd1a35046e1eb8605037635e48b18621117e203c1e0827909be0432079c605002a1fe410181d7040a1bec1eb8d790246346c3028621117e203c45e8915247a0f5c6bc812302360f240dd8a4701e60e2423a80e3145e0bc2101c203040b16841b7420387ae18146bc8621024622fc40787ea83c72c1c2558b2c83af0d1445e923d25fa34820ccc3c9077622fc46482e51bcd05de08f8021004605dc2a381990a9230ba0ccc015082a06642a487b88333005420a81990c06188445e88c9122a21c416e829f2a761e845ee419987a2182cb3d819882ef008408f8c0b002a008c0bb8c1506a2142c60a81bb07823034301849b07ee103c43188bf101e490c10184fd040105de00a841504a9047e08f825c810f0f5c30281d71af20ce4191812306f2021c660411f85f60814011817704e2078c0dd811f052f062c2da9624823f0ee41eb860505fa199c1cc820b244a091c08d811f07360804101873502c64fa401a8a05052d0be60918115169d078e0f184ff0bea0d2417c92fd1b8a151c5e343a78b5234ea1cdc86b0b42203c54c810d1ab90e661dc83d70c0a48f443487350a7a0e0e2d08cca8607168458742fd87ae18146f495bd0c420c8c09188bf198a4ce465f42f98b16206c91e88690e6a37141818b9083c70bf41eb86052b7a188409188c90fba2e2417c8cc482ef0e2c0f1834904e213ac333817686930f5c36941778c0a16841e38177197d078e1c584eb0c16078c17ec8430a5e1c020f1d69303c50bee102802307320e0c17d842909d60f5c17e87e507360d2217dc02309d60bea1ccc38b07070dbc2d084eb05f90dbe3338d1a869316a468742fb87ae0bf41c182fa868b565c693430b9a42346c2558c9e85fb0f5cb49844a840b008c010820485bb1cd4a9d8bee840b081412ec4eb0849081616e85f509fe081412e82fd031616d421493e70e8609c41e883b906161ffc1a283230b522faa1a2c60125ed0c2e1e8830b06462fdc5f78beb060622fc1a2430bacb621d46f442fd840a0bf4182c4e30f9d0bf627583d10c165a6c18242dd84ba081427582dc85c716845f842dd8c165a6cb48886b10de490c44a83f7080909c62758494840b097460a820506a213fc2da84fb0bea0c0c60488bf0cf9081612e8c1516c2595c60784fb181213ac3058ae117d256e4950820484bb097437c8a1509d60f44305969b0333180c6f4877f0b42066212ec6f9142a095635088df0e223032125c16d16d5090e6538bad1096349a0ffc5a11ab1075e3028de881e703cc0be81fe833348b45f84177876e2f9a0b4c06302ed021e1e496e30c41008e01194d3010d02862cb8004810f021c2a38023010e02842cb85a90f4a0664669842919aa202c64584ef092902860108023010e02843028621117e203c921941d2a6e1d0c66c81690dd6322c40584eb19a905a63758254821b018c2e882008143151c5fc40878046534c0118021010e0284302810d19be188c464871510e21de4b66410d821a165c2d084f919f5043620a87a50b4210542d48ce50b16043405d8389035e07c40b992270c7e0536406877903ad043658f974319e5028660385970b42300c20a8c00810f0084050810d029a337c0438d00829b05a41e983cb0c0a008c31088bf101e090c149814c84870f4c14986050c4222fc40795bd07a6458c03188bd004606ec64a83b91bd258bc167818082d3) (ReplayFast.packedGroup 6 0x2fdc1e081dd0ab503a607386030c4222fc407924301d25724a9b8bf681d356e45f840ab802a03a40158787079602aa043c655010d02ae1c481768057005405581710056039c0a980f882e3005407980ab831602ac2c580150b2e589400240f382a603ca0b5c5a102d503ce079802b0c0a206418540f3815600ac07380152b421a82055c0ab0056039c079817102a6181431088bf2486203c00a8b3301360694a0e4171802a2bbc56e8ae110160e4c57285192486561c17040f3815600ac07480e7002a03e41e1839301e6181431088bf101e379c58a829f02e65982079c0e7015603ca07cc0f90c0a2b82055c0ab0056039c0a981990c0a05c4ae486050c4222fc921880f002a0d74a0e8c9d034b1d0c1c482e0833331ac5f44153ab420052055c02b015618140a9817107be00541c983c30c3606641ff417780fa59820b8d5c9194d054e05586050c4222fc921802b02a60f7c00a83930c0a188475388bc82ab0d54000807c82a75724a9b8ca08157039c0558bf710ea5722055c0e90056039c00a80ab0786054c1c996611ce201f20a9c01503d24d02055cc0f041a2fa2030c7b7239900ae07480150056162c0b8815306c251dc0aa83d30c0a0ee418196a302ee02ac0eb8061065a0fcc434886b247a203c105962f021e038412a41718caa054e015858b07d2039c00a834702a605560c5962482a70fa40b8837d034d011e3a1943880570ee401580470c0a4d8c0d28621117e203c921837d16060bcc578404787d2039c5e98adb06fa5c841fa402b8caa180c1f480e901ce2f4c31088bf1192490c43883f506f200acb2e90370da21d0c00a92e10106039c0aa815301c2043c0f18255030e0d640238e17005256acb8541e381da03ac5f641a78d420b8c997877e834b181431088c910e206941fa83432ded03a60748389002906963028621119221c41e982eb08265a02074c01501d207d40d28787079601f20d2c01501d207cc30d8199228a0f8c0d78401068d06669a087b682e316845ef407da5c205b40c3407780ee01f2074c61b26823c5c073801525c203a41e5816d030e20b41a98a370e9e031c1f180ad129e09946b7416d83f61e0a074c58b01ce186c3db910f01d22f4a07cc1e31665039e1f38015034e0bd41c492e120a60994ae992552bae176c099818703d605c414e8047274a0d6205bc5b9016e07c204dc6c31651021e2d08ca080c3168457e4015802a00ce010861b00663c5ca068e850c3a1eda019c44500410056043859700c206940308015010e5a2c04d816d006600844da82430b2e0054125851b1775026e03080151792021e030803301f10186030808709c60e2c04d80e70b522e842a38bb681cf021c1c580610b2e0664019809b00c20c142d480210786021c1c585f50b1613fc2718bb7091210acb61879a810f0814030c0e70c36021c1c5809b03fe1edc3028621117a24548a2802107c655ec753837900c216cc3028621117a48f41ed92ed1b5e4f8c509875b03224e4c95e913b09b22f1cb928ba483ff0f7407340e98c0a194a073c087071600cc04d8b6f0c060ab431083c3117e0e140734087813603a40198021010e181431088bf248607fc10f86050c4222f41ed83b9087a0baa0ffc0e9013600cc1ee8b6f04f22da2074c09b00420f2cb8f855f05021d3c06386ed012e03a40ff824380662d841a78ba881d30f2c2af80210e9e0a0406386ed012e5c7c04d803301d207fe01089b913b61d6c1bc83e309b903a630d8b610c062e9431083db1d6622f42518aca813716b40ff824307b636bc3ae875f0eb6458c0c892ed2a2e186c3c687b7094e008417e934707c60ddc132809b22a61aec074828f00410bf630d84e30f01090e1218dc503fd0bee1f1826306ed090e0ff86052a2e090c1c58ca72b9213ac599424383fe0f6c30295170042090c37c916325da36bc0c887070eb61bb4270882a85cb09941bb42dd97d211cc60741ff83fe545c156c6030c4222fc407878d0066186cb9287b717d20efc1fd8a19221d07fea8b803303fe0e2c6ea8c1483ff180c31088bf101e37540ff428f8c0a188445e89151bd61d7445f9243077e5c4c1fd87470daa245491e83db2bc24f8c9248deb0572064c34684df0dca21820eec60117dd03e6301862102da22f445f8915101e0a3cabd801503ba03e2147cb651ca62d72140c6390c761772079c0f315dd0986b7f87d1099a1d8c21041a5802a069212ec25d0502594a12ed1bf0e363f620ced64f0de2599c8df4131837e1322030c9db175100ce12e85ff0a9607dc0108033055a3a1c271816d281a13bc084887f0ced00ce019825d03ee008430d951726aa50340ce813102da17fc2a5861b021219dc3ab901d0e561cb42799029204e115c32c8597204a171424284790926142c81090231ef201841478e34833b008430d951707ce08542e987b70e4a19ac3958725033a08e6163831a806700cc30d951707161eda019c02105ba04cc1f3826104b20e1c3e281890472572c0194261aa2e186c12e854b0c82008416e813117921714271872d0c4a0b24064913d117e44c47d5880f051e118c13042dd80420f9c30d95170f6e0f2c2af87530e9e031c18d831904ca0eba14fc3bd040109c61c38dd884c32ddc62d942718d908e611c955d04c10976a8b80210816097400a80f902da2ea41ea81311afe)) (q (ReplayFast.packedGroup 6 0xb3e00a8d62857b005455142ad802a356a14fc01518fd0a7600a8b4c8533005456b4297802a2d62149c01519dd0a3e00a8cfe8503005467b4279802a337213ac0151789095600a8c2c8497005461c4243802a3512116c0151a71087e00a8a72843b00546994219802a339a107c015196108361ed8611090e246440d8deb04121d6c15e41a18efa1ddc0d0420b8b3e47e201fc03f057e49aa102c6f72cb100fe1e4883101aa587415f83e302d60bb401f804d018e0414b8b887282d71b4437b800302d5080e3738f6683ff361cb0d41f9818e0ebc18d41dd802a13c469641d98f121e2c03641d781d603b462040d3873e5172020c0150081025e30483d5099e202c91e891527c6284c6f592490ece155443180d309a6025a07cc3d30772209c07c87a28353184479141a7802a4d9463841a5898a53620cfc0152711066600a8ca52c022cc20c1cd0719a6101c68241818c1a158a0bbc0150fed05c61928c9c8067347c00ac0330029048609083b1023502ae3c380ab02d105ae15f83e3103a031c15f83e3103a4a4c132827502060bb20b4c3c9071205b403e835325c215aa0a9c44905f22c920a6d2cd2a1e01ec10740f38da203ca09bc7cd0449046e1c481d880fb0e2403e40f386460b7a074c6070f61039e304958e81cb19fc5e540bf8a2206a2055c1f910a5010e0fb8042814302848b782d9206502868bf856d2375025e35f871310ae23d201ec03d04320a640a040878b6a49f2023c1a3030500ae05c95e680430ebc3674015804200540158087052e02dc05580970142011c07380e5101613ac61180bf17b5039661b8be5017f5504196837d2de102ae04b80a1008e039c05f4087812e0054055839501420fa430d8087084a1edc88f910f07d60a4a05fc54717ed028602380150056039c05095a117d2039460a880b017d039600a95a1082a30442cb80e88143021c00a80ab072a011c0738097000a17fc07285972b92188457780a115c103960438097000a00540558395008e039c5fb8be92a8202861e196e2810f005404380aa808f02841e98015005605dc28581bb077204dc05b8047002a05dc05b802b09f204dc07980a101ca5a9419689fc81cb142c00a81bb01c9011e267814d0b4a011c2c5811a81cb0f4c30286212b7a458c45f8063101e489cb178e5302c600d4072817f0fea13ac54886aa826f03cc0508015005605dc27c8389016e04da079c015052e00aa050c0150056054c14b860501e60284311880b002a00ac27c95a12dd60a5c1c492e1031622fc40792430f1e1e443a18a1905c250e46888d150b7e4b34ac88d0481430054ad084f9071212e405040f3802a00acad0829701e5054e00a80b702ed04de1dc83d30c0a00540c5850b0376054c310858b28721d0c0b4878f008e04dc4834169aa82333a0a9c3b9117a22fc464923d101e21c491281532d9a0df4625415387a6181405d853c829b0f4c30284cf026f02ec4f74047802a062c407881710d6244cb66903706f2011a07cc86910d6203c05dd23d0416169408640b7872a0964b3492e12cda00a40958efa814355046954097802a13e4015c0970142039c00a802b218a2fa41ea829301762fca050c097014202dc2cb850e816f025c050816b00560f2c3c3801528ee0e24970807d02da06bc05b80288143025c01586050c4222fc40788bd247a005486281bb017603cc1e983b92b7a4894913962f00c6058c01a80cf05260282079c34f194502860cf8801045a08740c0409781ce028401580f3012e039c07983d514821dfc2758c211ca637c440689150ef25be204bc0e7012e02ec3018621117e203c72983d50526308a05dc01507960e243c3807d1aee1d3c51b835325c20f8c0d785f9015a253a04bc3cb002a0a042af874f018e1bb404b838907c6099405d40f3802a431435080e9802a431430195c90c422b8445f880f1ca602fe2758c0a81771c341b840a1817e00ac00a83bd01420f2c2c586050f0e0d04912819102ee13ac07480bb040503a61e98e53029a37c205fc02b002a431405f968f01d23d0405540e9802a431405f84ef2d1d02fe1ed80151b5e458c3ad81910c8d02ee05d838900fa07c2043c3e3033100ae073802b010e2fc40738170810f021c01585470782181400a95a10ab63282043c02b002a568465383d32dd618141c1916305d60df40c883791bb2312a015c02b0a8e0054ad0802b010e039c16e402b810e00ac07380152b4230544dc80bf0eb60cb44048be4817f180c1ea8de8810f00ac00a80872b420ef43028621117e203c921879114321ff2043c02b002a568405080871a4d02863028621117e203cb8783bd117a48f400a81bb07a64d8cade9225059e018c48a95610301021e00a95a10c0a188445f880f117a245491e81bb14be0f6c9f18a132ac205a2015c02b01ce30d401580e7002a1684ad08547181d00ae1de80150056568434183d30b4216a46a08f4107120b441be8c8280570ef440585a102a600ac2a38d1309ca5a3a015c605010e039c07c8341026e162c04380152d4600ac1ca80bf03e5021e0a180e9034a050c00a80f30142165c04381a7000902860a180a1002a050c07981a52b8e19540d38605061506960a180e7002a02ac0748c31034a069e1ef8198834b0b8cadc88171226571c20286a08333096429840e981d205de24480aa82e3) (q (ReplayFast.packedGroup 6 0x55ec3d4875b00aa10ac2124197ac1a341a04cc37d104e21a411d80a5281a0ee404c86d107c652f40b482bf0f4e0f245b1837b07e226fc4358c19142a1b7c60e408582865704b17821d0356558cae08143010a21ac43889211a6a490c0fd8c511a61021669a83b9010a208c199819683f734d410e83d507d2121cab0842483c70da4657419798d200fc67040bb87760f541f88869122a4924308923d1e461e8c4359243101e49cc6f0954f283a393c3308745006a217c05d81970326033c3af86bb0ab9073e0f1844715c904c607e801281a3034409881c88357113c23f41a787720f4cb06840919c5068e304876106fe0ce20cfc4a50d9208e205bc4332e9a10c2056c04101e90136037951709d613bc3db80a5002603a48878e85281a0ff418283b907aa0cb41f881cf041e0c2c4368eb7264a025435785af111611ba018c03100de3f0a018c0b7015a098c12c83e300621bcc0c38389009a056c9629660809b00c41c483e30de602b41318187016e096413284ef0592029428884eb009a056413681f5000e06ac2e1861910e60a549a386b900da1cbc362819e809b0f8c37984ef06360e8451b86b9009900c6056825909de0b24052851107c613ac1898723061e18640d181fb00620e240af8e3f033e170cb6a81f5054e0a6c0d3419f8712062c0cf81eb2a560db45344031834607ec05680b70e4613ac1c4825904ca0a5c018950504d629a214bc38900de107a0d1c4ef059202b412c80b706260e243918263030e013408f804703461a4a026c4ef02be042c026804f054e069a136c36506da0a6205bc4ef014a046a056c4ef014a046ca8b806f016e1edca8b83e309d601bc0568315062e056c391819d05c60b8417682dd05f20f542a140ad89d60e24162806f25c209b4a0c802925c20b1c16283a107c6061caf78a37015a5a243a880c7052d0a660ad81eb03e602f42e142978d521a6c94987050e5d077634081f8833f128492b801282cf0954a9d83ec81eb059c07a899682cf0f3c1dc819f06c20f4c0ee83fb0c22209c42f927b0f4621a4435875d0ebe48f44078a1300c60a640b382971d6e1f5440a80f91bc21aec3a380cf032605e42ae416785320edc0cf836103ba0f3c4138869247a284c1dc86110f46064493d885f0eb603d42fb829d25fa13641fb913b0f5a4e4c32692bd09c6059a14cc1dd079e209c435880f01ea447ca138389053103d60cf83612a2e0f3c0ee83d307720d04a8b81dd033e0d841e783d307720fc44348915247a1edc308957b24f64f8c212870703220474244861d02ce1be407a434187ee57ec14e419faa2e0f3c1dc81dd033e0ce43b0840a85a31a6c1b8416786820f3c1688167077d0fbe0e087a2860b0d441a7880b0609041e1e0810707dd11de15f947288eb034c18a419f8c1a0a720ccc19f033111ce351845088db4b24965426b8c7a5db202cc5f300dd009602c86e304d6009220fc3fd083e4394a0a90dc88af0f8cab343fd85c20bb440582dc815b0f8c1fe835306ae28dcb4480ad0ea2253a227c2cd01d62cd2225cb3913862c9a1c8c3910fce014c9224449a08647cc25791d4888b1acc35b4443a81218c2220c3d507b209e202cc059231910f63df8431009207c213ec38729f909be13e919504de45e213ec28904fa4582214c4812785109e2a6854f21a906f68608faf037a42820e5d4c32d6903f607e8427037a072c85e44279f5607047c8442186ce1dd2040c38b0692090c10c808104591056527801288270df419c44118b2213dc23e433987aa22120e7c041067201bc1a041cd895e41420aac15506ad05167d79029028a419a0e4c0d11f22072484640238822008c0e781cd1f0d10467ca90c90396423a207ce051ae206f471943fd80020d4a17ac7490671097e07481dd00de0df412f80b705c1097e07481dd06fa14441f18379016e0bac7538121099e0bb2074c1dd01d213ac00942358f8e0cf20eec0e903ba010414c41dd83ba01041be82d106f208d41b0848907ee199c14e423585ea4954aeb95d91b1e57cc2fe810f04be0fdc14e84b3274a3a341a040e986fe03a40eec041079d03a60dd83fd081e5764074837f06f206ec037840f07fa57641c981dd032206fc6ec82792c6a282448c40e986fe0e4c019876101d24a7448d88af2a761c1c11a8278881f0dfc1b781bb07fa12240bb40e981d213bc1a44407ad424df21bbc3bb2ad90b963c383cb1e260f9430a81f70be6192c32186c70d9a1db4b7d8a150bda14ec284837306ee00641c38266823b0f8c3b582e4802b005408e406f802a01ba009c0150025101600a8b3c87ff00547cb43fd802a53aa1fdc01512c90fde00a8b2287eb005464b43ed802a30121efc01517390f7600a8d0287af00546ab43cf802a2cc21e3c0151a950f0e00a8a8a877f00545a243b7802a2d421d7c0151aa10e9e00a8d248737005467e4399802a357a1cac0151a850e4e00a8d288717005460d4383802a30921b7c01518250d8600a8aec86ab00545d54351802a34b21a7c0151a2d0d2600a8d0c868f00545e64345802a2ed21a0c01516250ce600a8cd0864b00545fa4321802a330a185c01519750c1600a8ca48607005466442fd802a27a217cc01519090bce00a8c5685db005462442eb802a2f8a171c01518c90b8600a8c8885bf005464042dd802a31e2168c0151601) (ReplayFast.packedGroup 6 0x562465c86130b6e122a19ac129196d062e3ce818a86370874434418b86160c6c00985bd03160b2c585830b2a8658945f680051542562218dc34b197a0c2c1ea837f011a0fc465c8315890e21aa165c4f106150866165821883ab167c0ea40f981f204ea0ddc1bb019202447bc430f873654ec156430581a64ae2165c2cb12a6485a16bc2d7226644f4121912485f345148978297229d0b9614881e322610b5e16b8261052e448216bd131049e448a16ad553040717543cc951f10f1045e0768117029e1fb43f7923d101e080a06fc87301bd0b2e2a7854d21ad0b1e8d691b3048646e2153d1ab04c246a214eccd9165a0ca4630408d8c121d8419c401d811a007214dc46700390a66234801c852f119400e409381260072044c08900390a562ce801c8523166c00e427d88c60072136c4610039098622f801c84bb117400e424f88b60072121c459003908ee21f801c847311ac00e421f8d5e0072107c21f041d08c61ea8410845f071cb564199828606620aac38902a905a60b48206821b0f0408641d983b225fa035c61100d60fbc31f422d8ce203c2111c675084a569c002421f884e433c2ac920c843348148fa90cd0b0a154421283350009083e86591f10aa247f20fac61308850246048801c83db03ac0768c8e839306cca1441c786625b6a0e2c37f1651070e0e08c41066231720e0c32f066632720dcc07125ce06e20dfc1f50942004a011c023037e0722098c1ed0261008e0118abf038207147c541bf837e071c0e18f8c840f01bc056405980b217cc05641fb80024b5ca6384bb25bd07be00e8437225d078e21d801c832f1d8412841839072060c81882d7208d060e16a82d922f505a61e5813f8f5e100a090c01d054e4b5c12e4095812a007208ac2232a4e144402640f983ee17b406e821681cf098400e409d88360072042d4cf25c902062d7801daa2e02041a480850996343c04e8b2701ce139c6828d0703060074a558c09193611dc55e40e7aa2e02041a480850996343c04e8b270da24f4c2ab8c9b0dfa3412042d5170102039c68780f91a1602146048d0906921d24a0e890d2a86229428f8ba081cf545c040834901ce558c64d40e7aa2e02040428c091a1202741a4954301f2342c3c383cb1e262e842c9817b07ca185459382cd2b72203440888a7100e039c045819118b6085c1c38dd901b60b9416540f9aa2e020404295d918110216a8b80811a1202745938349010a342c30980f91a1e1d2405296572a6e52845d08907193616dc91e8dff2656179ca068cd281f3545c040834909ce0204a8b83490be60f6c04e8b271a0a1ebc3268c9b077a065a042d51701023424042839717410216a8b8081013a2c9c10380f91036021468340f9aa2e0204684809d164e203cadc8c9b0ec24a2c74a8d0f022a02ac669409d8102545c27883488133139c009409781da12d2042c081045e3022040c121013203e41ea809701022c2459b860d05221ea2040c099010204fc6554081812e0f54040860d0f52021448c4097812e02740b4809924ce0f540408a4119562facb0684e71951025e04e875b0242026407c83d501020fa45848b3715c618342978b19099e025c91e8915084a284c9f187ab0c26134c0c8939310c64af4b3a409d81f2027459b80f901322c242b081e3163102760908099027e32ac04e8c8d03c70f9c040861501f20fa41098761036e109209fc231024305a404c926701f20f541f48b3f19660cc41f98869247a2454ab084251a765474aec8c1c813304840b483d503c604fc60e861107722f9c6748099290e31ca09fc16903c607bc69a81f702420f54a6f8409066633a463983e7027d07be0b481e3024202cc1dc8ce9104621a448a953b1a75078e1dd8121010206ac0f1886b010b203c273808483c70294090841710460d7c5bb811b189d06ae1c384828243020407c81ab079205a459f83bb07aa0fa4aa1838915c6120c6f381212d8251a20d5c0f9159a06ac07c8169167e0f5404083e908aa112a0d5c0f902d22cfc1dd83e90347068c212416981f202040b481e3021206ac28b41e3aac602020d3ca4f084905a6273808081f313c4040c40500de0fa40b481bb0486078c1c583d30102086412f9273045a183c07c408183c6069c107806f07d20bdc191808083c702fc0b441a782d202940d3811b0431069e0b4822d00de090c1c483c9017e379c1c5881b25f905a60d395d902d1069e0378243068a0eec0d1839482d301bc121838b043e0fa407480ba803b05a400e81e3080905a600e840503f6129c0d38169167d069e00e840503f6129c0f7823902d305a4009820d034d08e63da8cb32ab233a20f7c6112992207c41087d3123e5544abd8005041a34ea0f1c7b31161069e1b480052ac6078a0b4c3db0b7a56a41c68169000a558448f882127c606440c581ee82d316f430984ff1c1208346ff81731b1a2cfa00ec40503f605a410e8869101a129c0d38b09164e1e8457b801d04f9069e17b8611022a3a543ad8761084a01540d78013049e060a0b4c16919a6069c58c4169880a07ec10e880d014a129c1f182392b82326c244940d297a316c0b480130192592a11cc3db16122c9cb20809915ed087630883db247a24549f187a92af606443ad8055084907ee0fd840503f601bc405824283f713c4b5e881b27c6064448c861107b6)))) (q (q (ReplayFast.packedGroup 6 0xf4c1bf834324e621a410e8c44811701040a18bd307a62bd4286875b154255840d6842480ab01040a18bd303320154198833307a6310c1dc960d02050156020814317a6066402a832f194e05a427680c480ab01040a18bd3187a010e2478c5e80830294020809900860ccc197808f01f2595c653817b0702169c04589e1100a0ed4407813f0612070a021c099014a015405980970086319c6f1881712260f2415f83e503ee0eccaaf8a06812f02cc0208c3d2b72204c449810f18ce17cc3d783cb02d24a9462e86d1012e317a087c0a52cae0262059c0990252029204cc04105720262052c143015a02cc276805503ee0294a0640b381660cbc1998055057232845c2808f023a13b40a1842507ca03240a6822f193d03e607c8054816702cc0878c610f3a319a087c0b30662043c622879d1895043e059810f2ac60ee415c8b81028657640d1410f8166066416f963f05c102ce02a82b9021e004c5ba833101662dc2087c143021e102a08ec1b7023a457c09981350c2e17bc2d8955703924dbc0da8157031a5772087c47100aa03e461e82e31016040e27381c281f307dca0683c902d6281a02ac2b90286050407c83b9034603e419983ff02862bd4ab1832b18b20ae40a080552cae0a7207cc143021e102a02ac1b722be18541f285ef0b62555c02a84ff00f61a9c3b48103140e03e2087c3ff02862bd4ab1815518ce3134087814b2bee393a087c3ff0c2a0f9410a83ff02862bd4ab1815518ce043c0a48c5d01da0d7440987f1029d05561ff814315ea0ae40a095630c2a0f94194808f19be052466a80ed06ba204c40887f1100e0554212814f021e085c0c881d482ab457c087814e8293139c1ff4141ad0e2dd41948b928237526408bc7230631044e7d382431fe104467ff82971fd1041614b8fa681ab4b6c1cf92b8819b263415f8474818b0ccc19781c10126045c64f40b5816a41f4840824f210902d605a907b052e420a05ac24304c241fa055cff91ffe09847f840a9815202ac14d826d047241ec968907e815741f414c825d210a4b4484040a9a972231c31c92cb0152421413e9080815309b411c9082814f029c824904504864102053c0a7207e093c82140a784c20a5c81e403d828600f42e080ac807b010401e92fb071a00f2022c0d9037d00f602085b70b7a011401e838f014e0ad415b890f298e01a61038068814f010401e80450d660e3c2db82b9014e02a4365880903b64e9438187230c9102a60a184e7021204f483a40a78e520c7203ed06104fa4192034cfa71f5a093c7d44045807a050c02280410b7a16dc03480a71f620e247d2807d15ea1dcc3be80091f5a51d4a0d407d9ae63ec46b88143084a0ae40aa940d079601f41988c4b0e923112053c389008200f4317814902960ae40a1906d205e029c06a81eb030e563409e407d98c22f5c9458c6680d300f4049806907123e92034c28d04e609fc7d68fa1293a3e7a022c143015a050c2db84250b7a00f415c804515ea0e2497080692d424df405a93a508a6076c004807d069a4d9421181e322261ddc899407d82864024ab7966f20e901a61c492e102861e1c1e5816d00fa402443e40458b6e16f401e82b9008a558cb508389274a0f240a1813d09ce41d4343862b0c4e361cb04811304ce00a41ba837101b20eac29d40458b7a02acb50804503c2076c46d811a808b16dc08d97710c8d00f60a181e503be07a401e80410b7a16dc03480a92d4202d402280c5002e03342738d86819b539c31586271066139c3848758816b050c57a93a50c8d02a60a183590e063ef4ba88357073e0f241744069808200f40a180692ac62bd2034c0410be61e1c2db85bd007a07a40ef82b9028601a4b0c94e724ea4b841f180c50c4e139c0078011033e17b4acf837280d3050c1e683e308f500f602080b5015207a40ef81e5028616f42db8425060e18ac3178627066a139c3438111068a09a40a0916b12160aa4879909b2176408c870806902c60414066803c828340bc082960901b244ec48796b50a7235d2088c6870286093c1a081470222409c85f8e75020a58242ac80d90c6a0022088c14704d2050c8b582a90222405c85990b102120b34bab411184761ca40a390eb0222428420e90928223058c0a1803d02820334088882526be493c721901a8683093c134905520ba41948b582a920b2415ca1a925102810cd605483070c4e18ac0a185b7084a16f405a81df066a18bc1a08345828e41b21a0c62f0b16136c262902e866b050c34387e11cd2417c85c814720420414b0480d90bda072cacf898a860f0ae40ef86cb2c090a760a1829d06560ccc62942cb9f56052c81242b9aa860102117c1e31f51081e103912504ba44ca103c27d053244820dfc4bd094905461b181be81ef003421a40678316081c165818b040e010407a834105260cd41e4822f07760f0c1be806711fe25641bb83af10d221ac43687430e8e1d143688845101e20ecaa68013020e4c946f0822701c205e40ba82f1057221840a8833d0f861fa434780f70d76033c1834341808203d41e18115007e0e0c16e837d01750cd619382cb83560b72117c3d307a20e0c08a8292840f081c1eb418b831632dc19a8013045e21ac1a0924318a232f2117c2cb16160c2c1dc83d507e6105c1178c412a8612245f6434186160cd40098869122a) (q (ReplayFast.packedGroup 6 0x1cc391872d0c920054042c01307fa02547da407382b613ac021807304b20ac496b806880e7056c00084f100de13ac021801500ab004c1fe806925ae0262013c15b000213c403784eb0015005604380308017009c1fe40018002015400a400180160574000947a807f01cc8e7400182ba0eb4005815b007e000415f82e712ad01ce8e3824f239100feb1680d4802b00fc278804d0017002c01f808500e62744910815b09e2010c00a92bd0146135c0f3810721c2124407240a389e2010c275803f00160054042972f0c7201cc4e8922102b64af41c480af0866041c072911322020a34899408589e213ac01f800b2a2e0054042971d02be038402a801302da03941bd8814810b13c402184eb007e005404292d700aa004c0728099812a3e7c7d682831f450216021800b257a01a200ac4f10075002ea8b84f1007602640ae815b010a13c403784eb0016028c057844102da0e2400a86d10e3e1ca43958aaf07ba0fb475b81a1229d00561e482f101a656ec479400b89e2021401f84eb002602c4285816d01ca0dec1dc844100de0fc4434891502ce184400582cf0ac60f72005c3b908820fc4434923d035221ac407922702f20054308820902ea27fc0058e4e8163004c220816d077203941bd8168813302640588385026d02c6278806f0132010c2758055002602543db8fb480ab13c4a21806f0f6e015204cc4eb09e200fc16e829f0936021417983d90e22226c091803b05d5021601f84f1022a0264042963d05d502660ad815d0199021601387290e464a4c18c815901a501e609092bd033901562789443007e01bc02a811500f20bf417082eb05c6443c04c80ba80f30afc01f84eb00860f8c22b846d02421c8c95c929302b219a4042405589e200ec2789443088213ac1668055007e02c414f82eb00f20bca058c03f09d6010c05892bd010a04841c4947481630e241124085a92e048201fc0b10e3e00fc27580130e461c9405c8269059a050c887914f0676213c11992d5010a43aa05cc64f155500fe05c80b10e461bd4058871f09d61a9401f871905860742083c16b049e43fc894810720bd05ae8a49065220a041e17f84d9050102c605883c502d60b3402184f1020e02c41e284f100de1edc0b584eb00860de408e823700864b5c4638679056d041e03787b704d2050c7e8910f22ae44ec7da827d105e0a848a740b189e20f1403787b709d605ac02180b902ba02c40748205086644bc3db8fd122760aac083416b80864af40b583872ae905b613c8033069e130c1b7416b80864f3495e8233070e0aba05fc2df013a0b72042c65f045500ee05695d9022a545c220806f0f6e05ac05f80e900de045401d8393051e02141dc8180807703a40378a4f2ac200ec1a889190d5a490caa786d10e5e010ca0f85c90066078c105416baa2e02fc07483551c320d1a0b4c3f110d2245418789bf04ea54ec1ef414d8226479c0a68ff882cb1d2416f416384da09841218fa3220a382c87f40fd838e05c2047c163011e03f413091d882c74784904824f23e5055625782db0281053e8d791b7048646f208cd1e122fe47cc84397572331020604081188227044c136829b23b9053612e91f8829715eca9e41498c5a0fe20a0c18b1939019631c863d00c904fe31782d6826b03c429580b38c7202cc00b92ca82674ccc016411d9f6a44bc12e913a821f04147fa8fe7052e3fea082c10523c208e48f4410585320a6c90440fd811e47a207cc37f030102ce31d842d0949018e7d582611f510096012862b004a17c407c80130bde018c974842f0f7e1f84b6a867b084203f2031c0250166018a081cfad020a3eaa059c0250c5a02cc897914505363ed2059c0f9004a17bc02c85d90ba6175410193cd036615fc059819506d61dac3b4866f2ca20764b26406b87aa0ee403540f9804a16dc0d78389040607ca031c62d05f100960568025035e0e2403192bd0b9a0dd42b881f280c7009402c81af0ba617542c085b509d617ea012c103009a018c081949301f201643db802481f324a42be89a2804b018c0819493004a57648a7910f21f609dc07240258d3a1ae4339869d29265264391845101fe0094179406382060134087872d132e1104aec872900b213ac2fd80e901f2454c88781770166018c992852d1269043e02c84eb0bf6545c3db80f9016614b40f74107849e453a059c5d30baa02ca081c10300b23f0a081c38701f3265c02c80e91fa10396175829f0cce0bca030c0e50b960182062c3a7013a0d3a059d34d0afd021604282cf06420f5452080f5101613ac1e3408581660b3c05683d507ca07dc1dc8115017e0a0413a81ab053e0c9c1bd8085137e041c156833f047e06c41608189011a0cdca33839881670b3c12a82bd01760df40d5829e814b0f7440583f481330fac12f40358e6a0aec01a886a80c70a4c1918054806b0f044079243073a3784727941d2a6e00d40b2817f0e8a08d2017cfc9104d002e03183f110d621a475b87d50b4a19843a2802f0752002c470833d10b2218442d86bd05a612b437040978cd21ae2047c297048647ea045c0a104da060a033c2c7054e093c14b91b080ab019c1a7404389de13b40564041811601040a18bd300aa0cbc02140558286022c02a804117a606641e0810307b6583464f408b80aa050c0208bd303320cc4199808b16e2) (ReplayFast.packedGroup 6 0x12ec2f6857b0af24544868801b106a20dc40187df1bf200b4857908700a601cc9b7416f9cee059c0b4416d9c4252fa07bd2cd01ee11320b5c0ad0162037c96680f78c7203da0b4c013016202b424b4167810a02ec25d816107f215940b2d2cd089a006432241058d5a041404391ec826f12343f04059826e2892002c00500b2088a0b1c1631fde09847fe416384da08e48fe412f815601e4a6c4125825e064c092412f84360ea441b825680b7016c0974161815602ec29183f882bf44040b1910282bb48048f682432425056e0ef856902de04320acc4310281049e830824f20c9016e093826d00b5049e7e982611fad040e05e80ab09fe0fe2026c103024e0a6411c9122808f011c026920f0532479a0a4c5e70bca05220a0d13b0282093c13e8fe88293149429d41419ffe09748f5413f8a06171a09bc00f2b6504be8dc8fd504fa46c2095cff7241a09f48fb4127824e040a094c039026103a6081812704720a640744127a27a0a6c892406380c608e413e9130824702841778140818f02f4055854080db417c831829720c9008603680c70041048684293cd2101047e6fb803a81af042406b9232822b02f42944027a866009a089c553004d044610c8026821b06e4013410b843a009a083c4d5004d04062f0802681eb07d401340b7816e009a079c391004d03ae26d802681d3096c01340e7850e009a072c127004d038eba7802681bf582c01340d5aac6009a066d171004d0316a928026817f4f2c01340bd8c26009a05dc627004d02e62d88026816316f401340af8b76009a056c5b7004d02ae2f78026814b170401340a38c2a009a04dc4e7004d02363188026810f18bc01340858c56009a03cc5f1004d01ce31c843480df009c2ef83b10bd217942eb80610c62010c0a44061a776009a02fc49901cd016e11c91b2807f09641298dd8804b00fc0d786130b6e016c1c485cd2aae009202dc5b7035e0e240f9405586ca4aea026c239053647aa023c1111ff100fe01f80ad00de534c3db403f804e0e2401f85b7276100fe2db81af05a900960129553071206bc2e685b709ce1cb421e813e806b040407a402f808e00fc57283b901ea00d45a383cb005e0de41be8af909122c6c123820102e61ebcab1835325522c2c11380f2805f00fc572861107720f4c1f4895101ea0ce40469611005e1d6c128886910d648f448a821d101e2d0492d863f264a004c0be80cf035a038c58d4035807e2b941e983e9009a07141be8af9091206ac58d80351615013601f8ae507a60fa407a927306860c6c5a0403f807e011ea8b8b28807f03d401f83e92bb2069a01fd543002500ee01982512a2e2c1c01d803f158e0ee40238b0f01ea013456e8055160a1ebc58a8ded2a7101560268add0c2212240d68af10eb6104a026d54301e9011e01d80f50f5e00cc128803f158e03d427f85b7162a083456e84ed0a2900fe01d80f5007e1ebc58a403faa2e2c1c1ea837f01ea00cc12883bb24e60fc418a8b0e807700cc12880f500765494587403baa2e2c1c01d8b152d0254e4921803f158e03d41ea933f24e60df4aa18af115ba12240c28b04807f54e448988710e8100eea8b8b070066094401d8b0f007e04a4563403f81ea17ccaa9403baa4a03d2019c0f5006604045834033807600cc56e403bab12247c4108919101e00ec58a805b07aa1d84304893713b208240868e9480771824ac48919123e20840198add2e0a2b1c27c8b0f09ee08c46e3885b09a22c32019c0f52a86293c5634031949e545c583402b81da03ac65a4027800202b2005c7d72752026a000c4f100de13ac0058001059e0f5c1ee803b0055000601884f1000213ac005803b004d00c62789517001613ac0188033069e058413c4031801613c403784eb000200c40528292806313c427587850ac20f1a015c4c30495009e1858321064a130c1fa401581563fe497481128017009c0059517000213c403784eb00861edc01881af00561ca497486cb002a00fc062837d008e0cb4185809d0605011e1c491a6807f010c27592e90e520004278806f235e47b4023832d007e0d42023c30305ea101c8f7403f865a1b6c1a7402b804e002c00084f100de13ac021803f00560b840b282ed053e02fc16e8e3709361b6c258403faa2e13c403787b7004e002c275804300aa056c23987e1071200fc897837d0189009e005951709e201bc02180e900c20e1c026401585ba0b8405f892705d9002e278800b002a1c8cadb80270099005600a815d2a2e0bdc278806f02861edc013804d01d240bc8a7910f1fa2090415290ea804f010c005801508e605742788047015e00c408f81af0b6a127c06f4015aa2e0004278806f09d6010c01380152bce0ff402ac7b700f10056391802707c61bcc005831904c602f400a402780160004275804309e2057cb848867004e042c02780690e4656dc02640278016010c275800109e2057cb84886707c601bc37982c50e46368c02a400b800213c403784eb0086056c097812b004e02f400587230e5a017c12c8084801701cc02a92bd001501ce12c83870569009e0008043010e0c4418680a300be01cc01384c71011017e278815902b6000403784eb0086050c394872d010a09a481790fb1f6a443c8ab915300be12a2051c15b002b13c400a4087825e056c1f1800109e201bc275804308da))) (q (ReplayFast.packedGroup 6 0x401784af20ce1cac8364025804a00cc0008034806700940198001027a001404d804320c2010412881e31656026c0028414808341840158f7f00fa09b497480b920c500ae3f080b9018d009602280e10066001404d8013008600040488025019201242198205039e00ac02083db261901160198001027a022c002809b0026010c0008093200a361c0d29623201618ec0228161020602a412882951f05024e04d8043000a000412690048117000409e80050136004c0218091200a09347bf40338066000409e809b00860014802906120be093412e8f7e8067000409e809b0116000409e8043004a00cc093905e811700bc021905f095e049c39490668083026c0008041039e00bca8b87930e620c8c044c4c3161900ce00280010086032404d824d027a1ca439682a905de00cc8078041813603b40f6951701f900ce177809b200e41cc83b90db2a2e0552012c043000a026c0098091000204f47bf40119ad635b404d8043005a4b2c96692d31f02190c7c28045052e038c7c1400580860044000802500661ca400280330e52026c000804125ae52e4044829100790226019809b00825084007800125d2039400681392972382c1488f7a8083009401994a70136057c04994d3011600cc39480010136010404481ff0712025c33480d305a21ae2049c08b0522009401994a70e521cb4000809b005e00040a691e702ba07fc0e6408b81160a440128033294e1cb40a6809b000200cc39482a9007a035c9af403d85de00f2045c11304d20a440128033294e1c8c39480010136022415482a30126042409180ed089240ec825904d011640d2049c03301120a8c154826905220094a5387230e521cb4356809b059a0bbc110814f0232024c07591f923025d5c8cd4093a1120484837808b8d76078c3b24089804a00cca53872d0299018eb1080fb021100ce0318025006654f404d83a527861d84148920d23ca0a647fb4063804a0004031403385ae026c0128033009210cc33d826b0ee900ce00080250066018ea69842480670a4401981e300c647c2019c0330522024c045809b00be009405080888117026c63a94d30116317a049c093043e3fca045d5c125665622019c0250002094401980898ec2058c0954033814a009400082510136027c3ad805f25ae09ac078842f01161db435480891f761c84130854f04da00ca052c02500be026c050d2d704d603c41c782b303e1027e012800104a20b9457d408984de022204bc69f012d01ce05e8581282e160a012c043004900f6050803a803b075c9dc4011814a02c4056801101be05ac96694a702ca190c00b80730176021404d801c8023021c01e80a51d0a004201ec087014a047404f80ad085202c404d8137010e000405280af0136021c817912f22a612bc887803d005d02be39481ee813f02b4058809b010a02ec04381e900020294084960926be036411483f90a12567c39e809f0e4629a204fc09f03d202ec04280a50136000405681ff021208a49af80d907f25824058959f03be021c39782a306e9027e05d8085014a026c00080ad021208a49af80d907f2582405885090e7a567c04381e90e5229a204ec3db16562d3c1dd837f24e658445a4810b10d1022e280873b020d02262748fb880e739cc733824f053239ac2148d7080b30a8c077831880673e6c7fe83671fb9009e00080b1017202bc01980270012065c04880930ec22df2013c027016202bc00080c901724f247108068806702c40578001019200c60438fb4804f021c00dc09b015e4b5c00d85350a665ae4200401b8a6a148c29980b1015e000406480b90156109405d802700e6004c96b835b27ae0e8c084803307f20e9402c801b1f523e7c7bc81e305b600ac018407380c202ec74284c0804f02ec2918533015e02ac70080270f3e28941d1800f2b660fe2019c09501222c0c017880b0065004604d8085017602b4058842f086218f431d800f0022129428483f880373ebc00d8073226a09b489f4079811600ea039c08722a500de04280bb0bda05844dd863d085d007625283f88037006c20c801d021e021c8018299010e486200ec72d003a050c34e936f25a2051404d8d86803b006c00094a7018a1a749b792bd01361c8c017811b013a03fc58f401b8136006c00e8e77224e00b61d280bd016602dc007800d2596213431c842f0a5203ca00ecf531e3219c40e9401b9cee1ab400e8fe71b2a006c0008ff5005a40049298f8f011201e425d8073257a45447e680370a9602f40fd85ed013e15e49b98f9c811319ec2068433001e00341d2884d022901ce03c84bb029500de111950f0aa23e72016c01b0ef63fd200dc02d0ae6006ca5d81bd02d1006e01680b9298e3efc32f85731f3a15c48a88565017a36543568e77097e3df495e80371f9a027c477801a805b03dc299816d20010076082801d005a0e9473b8166805b00b473b857302ce52ec0de401d820a08e401680910112007403980bd1e8a39dc04d812d016704d43df4073921e4664345950f074a269ca0f90d1098a421c908904b0602033c092402d84721ab40b7802d121e032c48791992a1e54f41d289a721a245442629087003604cc825402d847205bc7a28e77017a07ec8bf8289005a02ac27f85ed097602cc219800f001a2132016c513257a46640d2904b017a152c7a28e7700f2) (q (ReplayFast.packedGroup 6 0x7dc004808700c2545c0028001002e004400d801d04925094512801f2986050200fc01b0002545c00480170086004400e9425144a00141248087134e050200ec0030086021405181f700c200040cd856f084a017401f401b810a000c051804303ee00241fc8011002e0014006801f010e0184397801b033603040ab83130ade052411e401b8086021c00480170e5e53c400280850006028c0fb83f901360004124942502b2148c0a04011800a010c0088002802f001402180850006028c0fb83f900c200043918729001e004601395d90b8d003e002800d01461acc35a800f088a1b3c14587f2801b1414006400f814607dc002819b004215bc006c5010b8d002600080430136000c04380090006002e1f280cc8013028c06e87bb0f7a56cc31d86430e5e1ae400483e5256100263dd86cd0f7a1922003c3e12469000ea8b800700060024005805f0e5a010c0018009000e0534005c007000600240058043009a010c95e811a800f001c00080610176003400780170a4e4a540084017801e000400280850176018400380030012002c04d80430b8e012c3ed818f2cde014400b80690e461ca40114017800a010c2e3808700c23a14071400f80020014006800700060024005809b008617ac96780110096005c034884d001e5c4200bc0010e461ca418c84390045004604380030012002c0218027002e01a439195b6801b021c003800b0086001400c800d0022063c00bc0c50591004604380030012010c08e40078006002400580050136004c0218011010e02ec042801d004a103c1fc8007002e4bc408e92bd00f60c62003c011008600940058007257a38849c940078002004405d801d0086021400480050136004c012840f07f24b3c00d80070006002c03487230e520c644e28022804b00740008011010a02ec00380030012002c04d80432eea01a4391872900ee45d41fc92cf0632272ca058023a0ea0c1408f401d800a004400180090016010c01185c70a0a4cc40058011000a010c00480030046171c2b3801f000e0bec00e80288047178c04280610086009c280802500d21ca435986b50041007e283813e803b004400180090016007c1628023003900962f385e329860b22011c04307c61924236872300d100762f385e3010a021c0308043004e072c08e401b80020044043800700060024005809b00864d2c43380690e461ca403140118016002400180110036026c0008077003a04e406d83e302a20c5a00ec01100160024001801b0136054418c401b80861c8c38b807f00bd0046004809b0261001e004809b000e04c40028007000259bc00680030012002c04d801309420d8c02188670039001e000966f001a003c005809b008602ec042801b002215a41f1819f07f2001c11481088023006c05d806100220004b3780030012002c04d804307c60014009840f001a219c25b93930b120994a6d8505021207e412280568037004400580050086171c01c84b7004d0046000966f001e002400580050136004c02180110176021400d85c7007209ac013840f07c607740cf873f07f1006e04280bb000a026c00980430ace15d4068840f07f2129497886cd07c60d9418f4011800259bc00180090016001404d80130086004400d802306da15f400ec11700bd006e000966f001a000c004800b06ce010c039857700be1c8c02a831880230024002809b0251000e004809b008600443689327050a000c00780252b660582008c001000a010c04d92d70012002c0098011003602647728109003a37dc0dd8af0804b0004b3780530016001404d8013008604c4250803906c60d9c42e80bd020203d404685d70059006e04d8043000a1cb4974822d2842006c062812880230004021809b25ae002400894b928420bbc6fb966f20ea00ea008c00b0086002404d92d704b20ac2004c0050136010c0008009009200ac2198065084900260088009010e002c0028001008603bc23981ee8023001400080430192002c39180588013002c0028001008603bc239809b0022012401584330186109433d826b00e20444004876f041d004600580050002010c06480ef08e6019c05a8011113a029c0a38259106200ec4c682d9011d00460218001000a032403882708017026c0008011004a00bc019951707b6002c01a803100022c5c2618b2a806300040a980050136004c021806b008206ac0648af3012a00c47d54041800a026c0098001005e545c261809c806b0044019800101360094a8b83db0016054c017880b01122492005c02f000a004c06a800b0b9e00ea019c025000200cc57083b9000a026c5738adf01f2004a019c001006a009602180050136004c0488011000200cc0128041010e3ed40088001000a026c0218033004a0104043824d205e00440008043006600940208087028e443a020c043000a026c009809100023eac1269025028e057a012c0010086001404d8013002200cc04880251f5609348128147220500ce0028080804b0014021809b002602440438fb500c2026c02180050002093437493c300ea539c00780328023000409e80050136004c0218025002202446ef8ddd1efe00b437493c300ea4f34007806d006721340714011804a000409e809b008600146ef8ddd005a417c01990051b0e0934969801105324192019c0431bba026c6ef802d20be) (ReplayFast.packedGroup 4 0x307ca000c04d80cd001618cc0028003010e000402180a304265dd4037809b0012020c0fb80068017000402180050006028c1099775019a021c037809b0012020c0fb872f0f7a001e01b81408003010c00280030146591c066809b00021c8c00b87bb01ba18ec32186cd0276192435c40058006001c00780110002010c04d8003001201bc005800d0e56020c0028013084a0a5400a40118002010c04d8003001201bc005800d010607dc01680e8801b028c041808d008e02ac0028013012207dc96b802d025e09ecb5d80788017010c04d80030012028c041872d001a023405592e902990026004809b0086002c007801127860e9402640118086001404d80130002545c0078425052a002c004800301460044055808d0e56005400c804905ad006605197370186084400c810c802b000c04d80430002017c02d92d7002a013c0734015859600f2008c013052a3eac3f082d6801f5764001400b80065764005400d8006010ca569499017d002e02180050136004c0009517084a0a54a5380090006028c396808d01561ca40058015044207f4091803d01da4092004c003014607dc04d8043000a0004030808500120fe400680110422056cbba80372662009c00d87230e52003a00dc04300d1004604280030086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38612 : (runProg 6 (evenMask 217) (s38612,get4 s38612 0) p38612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h46 h60 h63 h64 h78 h80 h88 h90 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have good : Claims4 f s38612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,Z6875,(R u1 Z3 1)⟩,⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4334,(R Z7790 u64 64),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5228,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2384 45),Z6170,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3642,Z7138,(R u65 Z130 65)⟩,⟨Z1001,Z4595,Z1001,Z1001⟩,⟨Z1853,Z5398,Z1853,Z1853⟩,⟨Z2574,(R (R Z6342 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z292,Z3861,(R (R (R Z7425 u16 16) u80 80) u88 88),Z292⟩,⟨Z1167,Z4794,Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z5575,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,Z6518,Z2778,Z2778⟩⟩,⟨⟨(R u90 Z488 90),Z4083,(R Z7551 u64 64),(R u90 Z488 90)⟩,⟨(R u60 Z1433 60),Z4950,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨(R u60 Z3072 60),Z6738,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R (R Z6936 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4384,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,Z5278,Z1734,Z1734⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6210,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z167,Z3706,(R (R Z7197 u16 16) u80 80),Z167⟩,⟨Z1024,(R Z4628 u103 103),Z1024,Z1024⟩,⟨(R u109 Z1906 109),Z5457,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z319,Z3886,(R (R Z7444 u16 16) u80 80),Z319⟩,⟨Z1202,Z4820,Z1202,Z1202⟩,⟨(R Z2162 u46 46),(R Z5730 u103 103),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u120 Z2871 120),Z6564,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z538 u27 27),Z4190,(R Z7629 u64 64),(R Z538 u27 27)⟩,⟨(R u93 Z1486 93),Z5002,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2254 60),Z6030,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3208,(R (R Z6780 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z61,Z3531,Z6995,Z61⟩,⟨(R u90 Z927 90),Z4516,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1783,Z5318,Z1783,Z1783⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z188,Z3760,(R (R Z7302 u16 16) u80 80),Z188⟩,⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1961 104),(R Z5482 u103 103),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2694 49),Z6432,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3995,(R (R Z7471 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u90 Z1345 90),Z4869,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2184,Z5772,Z2184,Z2184⟩,⟨(R Z2942 u89 89),Z6630,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z569,Z4231,(R (R Z7684 u64 64) u88 88),Z569⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5029 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2286,Z6076,Z2286,Z2286⟩,⟨Z3321,(R Z6805 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R Z7073 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z972,Z4546,Z972,Z972⟩,⟨Z1827,Z5366,Z1827,Z1827⟩,⟨(R u49 Z2527 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3810,(R (R Z7402 u16 16) u80 80),Z247⟩,⟨Z1119,Z4773,Z1119,Z1119⟩,⟨(R u104 Z2067 104),Z5542,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2757 u56 56),(R Z6474 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z406,Z4027,Z7492,Z406⟩,⟨(R u91 Z1393 91),Z4926,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2214,(R Z5826 u103 103),Z2214,Z2214⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6672 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z601,(R Z4281 u103 103),Z7749,Z601⟩,⟨(R u93 Z1582 93),Z5202,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2321 109),Z6114,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,Z6839,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3437,Z6890,(R u1 Z11 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z4340 u103 103),Z7818,(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5258,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6178,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z150,Z3651,Z7154,Z150⟩,⟨Z1005,Z4600,Z1005,Z1005⟩,⟨(R u104 Z1857 104),Z5410,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3874,(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z297 u78 78)⟩,⟨Z1173,Z4803,Z1173,Z1173⟩,⟨Z2133,Z5710,Z2133,Z2133⟩,⟨(R u63 Z2801 63),(R Z6532 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z500,Z4088,(R Z7567 u88 88),Z500⟩,⟨(R u91 (R u90 Z1442 90) 91),(R Z4958 u103 103),(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z6941 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z904 u26 26),Z4396,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1749,(R Z5285 u103 103),Z1749,Z1749⟩,⟨(R u104 Z2469 104),Z6218,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z175,Z3718,Z7238,Z175⟩,⟨Z1031,Z4651,Z1031,Z1031⟩,⟨Z1930,Z5464,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z6402 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,Z3954,(R (R Z7449 u16 16) u80 80),Z328⟩,⟨Z1207,Z4850,Z1207,Z1207⟩,⟨Z2170,Z5738,Z2170,Z2170⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6576,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z545,Z4210,(R Z7643 u88 88),Z545⟩,⟨(R u93 Z1491 93),Z5006,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2259 60),Z6040,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6784 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,Z7016,(R u65 Z65 65)⟩,⟨Z936,(R Z4523 u103 103),Z936,Z936⟩,⟨Z1799,Z5322,Z1799,Z1799⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z192,Z3764,Z7346,Z192⟩,⟨(R u93 Z1088 93),Z4737,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1968,Z5489,Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6444,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z4008,(R (R Z7475 u16 16) u80 80),Z359⟩,⟨(R u90 Z1349 90),(R Z4876 u103 103),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2188,(R Z5790 u103 103),Z2188,Z2188⟩,⟨(R u60 Z2958 60),Z6640,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z579,Z4236,(R Z7704 u64 64),Z579⟩,⟨(R u93 (R u90 Z1531 90) 93),Z5036,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R Z2293 u124 124),Z6084,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3327,Z6811,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R (R Z7078 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z989,(R Z4560 u103 103),Z989,Z989⟩,⟨Z1834,Z5373,Z1834,Z1834⟩,⟨(R u49 Z2531 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3816,(R (R Z7409 u16 16) u80 80),(R u14 Z258 14)⟩,⟨Z1140,Z4777,Z1140,Z1140⟩,⟨(R u104 Z2071 104),Z5549,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u120 Z2763 120),(R Z6484 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4031,(R Z7500 u64 64),(R u1 Z420 1)⟩,⟨(R u91 Z1404 91),Z4930,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2219,Z5956,Z2219,Z2219⟩,⟨(R u91 Z3041 91),Z6680,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z611,Z4293,Z7754,Z611⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨(R u109 Z2325 109),Z6128,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3378,(R Z6847 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R (R Z6902 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z4347,Z7823,(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6188 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z159,Z3672,Z7181,Z159⟩,⟨Z1009,Z4613,Z1009,Z1009⟩,⟨(R u104 Z1861 104),(R Z5423 u103 103),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2588 49),Z6362,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z303,Z3878,(R (R Z7434 u16 16) u80 80),Z303⟩,⟨Z1190,Z4807,Z1190,Z1190⟩,⟨Z2146,(R Z5717 u103 103),Z2146,Z2146⟩,⟨(R u63 Z2807 63),Z6544,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z512,Z4096,(R Z7587 u64 64),Z512⟩,⟨(R u90 Z1450 90),Z4964,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u60 Z2245 60),Z6008,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6764 u16 16) u80 80),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z6950,(R u1 Z38 1)⟩,⟨(R Z908 u26 26),Z4401,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1760,Z5292,Z1760,Z1760⟩,⟨(R Z2484 u80 80),(R Z6232 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z179,Z3735,(R (R Z7293 u16 16) u80 80),Z179⟩,⟨(R Z1038 u88 88),Z4667,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5468,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2651 u56 56),Z6412,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z334,Z3983,(R (R Z7454 u16 16) u80 80),Z334⟩,⟨Z1215,Z4854,Z1215,Z1215⟩,⟨Z2175,Z5754,Z2175,Z2175⟩,⟨Z2893,Z6584,Z2893,Z2893⟩⟩,⟨⟨(R u91 Z550 91),Z4216,(R Z7653 u88 88),(R u91 Z550 91)⟩,⟨(R u93 Z1498 93),Z5014,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2269,Z6050,Z2269,Z2269⟩,⟨(R u120 Z3305 120),(R (R Z6790 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R Z7021 u64 64),(R u65 Z69 65)⟩,⟨(R Z958 u27 27),Z4529,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1814 u103 103),(R Z5332 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,Z7378,(R u1 Z201 1)⟩,⟨Z1099,(R Z4743 u103 103),Z1099,Z1099⟩,⟨Z1990,Z5501,Z1990,Z1990⟩,⟨Z2734,(R Z6454 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4013,(R (R Z7481 u16 16) u80 80),(R (R Z377 u16 16) u40 40)⟩,⟨(R u90 Z1353 90),Z4884,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2199,Z5797,Z2199,Z2199⟩,⟨(R u90 Z2982 90),Z6654,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z587 u16 16),Z4256,(R Z7731 u64 64),(R Z587 u16 16)⟩,⟨(R u29 Z1555 29),Z5049,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6092,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3333,(R Z6818 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z7106 u64 64),(R u65 Z116 65)⟩,⟨Z993,Z4568,Z993,Z993⟩,⟨(R u104 Z1845 104),Z5377,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2551 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3821,(R (R Z7413 u16 16) u80 80),(R u14 Z264 14)⟩,⟨(R Z1145 u88 88),Z4784,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5557,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z2770,Z6494,Z2770,Z2770⟩⟩,⟨⟨(R Z455 u89 89),Z4054,(R Z7506 u88 88),(R Z455 u89 89)⟩,⟨(R u91 (R Z1408 u89 89) 91),Z4937,(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨Z2223,(R (R Z5970 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u60 Z3055 60),(R Z6700 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z615,Z4306,Z7776,Z615⟩,⟨(R (R Z1629 u16 16) u64 64),Z5215,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),Z6142,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,(R Z6855 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R (R Z6932 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4364,(R Z7836 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨(R (R Z2433 u103 103) u127 127),Z6196,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z163,Z3682,(R (R Z7192 u16 16) u80 80),Z163⟩,⟨Z1017,(R Z4621 u103 103),Z1017,Z1017⟩,⟨Z1868,Z5429,Z1868,Z1868⟩,⟨(R u113 Z2602 113),Z6374,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,Z3882,(R (R Z7439 u16 16) u80 80),Z310⟩,⟨(R Z1197 u88 88),Z4816,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,Z5723,Z2156,Z2156⟩,⟨(R (R Z2839 u103 103) u127 127),Z6552,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z519,Z4113,Z7613,Z519⟩,⟨(R u29 Z1468 29),(R Z4971 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2249,Z6016,Z2249,Z2249⟩,⟨Z3199,Z6772,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z6973 u88 88),(R u1 Z42 1)⟩,⟨(R u90 Z923 90),Z4414,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z6242,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z184,Z3741,(R (R Z7297 u16 16) u80 80),Z184⟩,⟨Z1042,Z4686,Z1042,Z1042⟩,⟨(R (R Z1950 u40 40) u46 46),Z5475,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R Z2678 u124 124),Z6424,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z3990,(R (R Z7459 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R Z1225 u56 56),Z4861,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2179,(R Z5763 u103 103),Z2179,Z2179⟩,⟨(R u49 Z2908 49),Z6592,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z560,(R Z4224 u103 103),(R Z7667 u88 88),Z560⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5021 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2277,Z6060,Z2277,Z2277⟩,⟨Z3317,Z6797,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3559,(R (R Z7069 u16 16) u80 80),Z88⟩,⟨(R u91 Z967 91),Z4534,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1820,Z5338,Z1820,Z1820⟩,⟨(R u49 Z2523 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R (R Z7398 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1111,Z4749,Z1111,Z1111⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨Z2752,(R Z6466 u88 88),Z2752,Z2752⟩⟩,⟨⟨(R u104 Z383 104),(R Z4020 u103 103),(R (R Z7486 u16 16) u80 80),(R u104 Z383 104)⟩,⟨(R u90 (R Z1357 u89 89) 90),Z4896,(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨Z2209,(R Z5817 u103 103),Z2209,Z2209⟩,⟨(R Z2993 u124 124),Z6662,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z593,Z4272,Z7736,Z593⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5198,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2317 109),Z6102,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,(R (R Z6828 u64 64) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R (R Z7117 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z997,(R Z4589 u103 103),Z997,Z997⟩,⟨(R u104 Z1849 104),Z5385,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2555 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z3830,(R (R Z7421 u16 16) u80 80),Z276⟩,⟨Z1151,Z4790,Z1151,Z1151⟩,⟨(R u45 Z2089 45),(R Z5564 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2774 120),Z6508,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u14 Z470 14),Z4065,Z7533,(R u14 Z470 14)⟩,⟨Z1413,Z4943,Z1413,Z1413⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u60 Z3062 60),(R (R Z6716 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4328,(R Z7781 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,Z5224,Z1639,Z1639⟩,⟨(R u109 Z2363 109),Z6150,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,(R Z6868 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R Z6877 u64 64),(R u1 Z4 1)⟩,⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4336,Z7792,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5229,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6172,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z141,Z3644,Z7139,Z141⟩,⟨Z1002,Z4596,Z1002,Z1002⟩,⟨Z1854,Z5401,Z1854,Z1854⟩,⟨Z2575,(R (R Z6344 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),Z3866,(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z294 u78 78)⟩,⟨Z1169,Z4797,Z1169,Z1169⟩,⟨(R u109 Z2116 109),Z5579,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,Z6520,Z2780,Z2780⟩⟩,⟨⟨Z489,Z4084,Z7552,Z489⟩,⟨(R (R Z1434 u26 26) u27 27),Z4952,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨(R (R u60 Z3077 60) u64 64),Z6741,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R Z6937 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4387,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5279,Z1735,Z1735⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z6212,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z172,Z3707,(R (R Z7199 u16 16) u80 80),Z172⟩,⟨Z1025,(R Z4629 u103 103),Z1025,Z1025⟩,⟨(R u109 Z1917 109),Z5458,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z320,Z3918,(R (R Z7446 u16 16) u80 80),Z320⟩,⟨Z1203,Z4821,Z1203,Z1203⟩,⟨Z2164,Z5732,Z2164,Z2164⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6566 u64 64),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4194,(R Z7631 u64 64),(R u91 Z541 91)⟩,⟨(R u93 Z1487 93),Z5003,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2255,Z6034,Z2255,Z2255⟩,⟨Z3209,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,Z7002,(R u65 Z62 65)⟩,⟨Z928,Z4518,Z928,Z928⟩,⟨Z1788,(R Z5319 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z6258,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3761,(R (R Z7305 u16 16) u80 80),Z189⟩,⟨(R u93 Z1077 93),Z4734,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1962 104),(R Z5483 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z3996,(R (R Z7472 u16 16) u80 80),Z353⟩,⟨(R u90 Z1346 90),Z4870,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2185,Z5774,Z2185,Z2185⟩,⟨Z2946,Z6632,Z2946,Z2946⟩⟩,⟨⟨Z573,Z4232,(R (R Z7686 u64 64) u88 88),Z573⟩,⟨(R u93 (R u90 Z1527 90) 93),(R Z5030 u103 103),(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R Z2289 u124 124),Z6078,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3323,Z6807,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R (R Z7075 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),Z4548,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1828,Z5367,Z1828,Z1828⟩,⟨(R u49 Z2528 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3811,(R (R Z7404 u16 16) u80 80),(R u14 Z249 14)⟩,⟨Z1127,Z4774,Z1127,Z1127⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5543 u103 103),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R Z2758 u56 56),(R Z6476 u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4028,Z7494,(R u1 Z408 1)⟩,⟨(R u91 Z1394 91),Z4927,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2215,(R Z5830 u103 103),Z2215,Z2215⟩,⟨(R u60 Z3007 60),Z6674,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z605,(R Z4282 u103 103),Z7750,Z605⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5203,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,Z6841,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,Z6894,(R u1 Z18 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4342,Z7819,(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5259,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6182,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z152,Z3656,(R Z7169 u64 64),Z152⟩,⟨Z1006,Z4601,Z1006,Z1006⟩,⟨Z1858,Z5420,Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z6354 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z298 u78 78)⟩,⟨Z1174,Z4804,Z1174,Z1174⟩,⟨Z2136,Z5711,Z2136,Z2136⟩,⟨(R u63 Z2802 63),Z6534,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4092 u103 103),(R Z7572 u88 88),(R u90 Z501 90)⟩,⟨(R u91 Z1444 91),Z4959,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6753,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z6943 u16 16) u80 80),Z35⟩,⟨(R Z905 u26 26),Z4397,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1753,(R Z5286 u103 103),Z1753,Z1753⟩,⟨(R u104 Z2472 104),Z6220,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z176,Z3719,Z7241,Z176⟩,⟨Z1035,Z4652,Z1035,Z1035⟩,⟨Z1931,(R Z5465 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2617 113),(R Z6404 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z329,Z3975,(R (R Z7450 u16 16) u80 80),Z329⟩,⟨Z1209,(R Z4851 u103 103),Z1209,Z1209⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6578,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4211,(R Z7645 u88 88),(R u91 Z546 91)⟩,⟨(R u93 Z1492 93),Z5007,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2260,(R (R Z6042 u16 16) u80 80),Z2260,Z2260⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6786 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,Z7017,(R u65 Z66 65)⟩,⟨Z943,(R Z4524 u103 103),Z943,Z943⟩,⟨Z1811,Z5325,Z1811,Z1811⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z193,Z3765,Z7364,Z193⟩,⟨Z1091,Z4740,Z1091,Z1091⟩,⟨Z1969,Z5492,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z6448 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,Z4010,(R (R Z7476 u16 16) u80 80),Z365⟩,⟨(R u90 Z1350 90),(R Z4877 u103 103),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2189,(R Z5791 u103 103),Z2189,Z2189⟩,⟨(R Z2971 u26 26),Z6644,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z580,Z4246,Z7712,Z580⟩,⟨(R u93 (R u90 Z1533 90) 93),Z5037,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨(R Z2294 u124 124),Z6086,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3328,Z6812,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R (R Z7080 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z990,Z4563,Z990,Z990⟩,⟨Z1838,(R Z5374 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2532 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3817,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u14 Z261 14)⟩,⟨(R Z1142 u88 88),Z4778,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5551 u103 103),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 Z2764 120),(R Z6488 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4032,(R Z7501 u88 88),(R u1 Z421 1)⟩,⟨(R u91 Z1405 91),Z4931,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2220,Z5958,Z2220,Z2220⟩,⟨(R u91 Z3045 91),(R Z6688 u64 64),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R Z612 u80 80),Z4294,(R Z7758 u64 64),(R Z612 u80 80)⟩,⟨Z1611,Z5212,Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,Z6849,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z6906,(R u65 Z22 65)⟩,⟨(R Z773 u80 80),Z4350,(R Z7826 u64 64),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z6190,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z160,Z3675,(R (R Z7189 u16 16) u80 80),Z160⟩,⟨Z1011,Z4614,Z1011,Z1011⟩,⟨(R u104 Z1862 104),Z5424,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2589 49),Z6364,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z307,Z3879,(R (R Z7435 u16 16) u80 80),Z307⟩,⟨Z1193,Z4808,Z1193,Z1193⟩,⟨Z2150,Z5718,Z2150,Z2150⟩,⟨(R Z2810 u56 56),Z6546,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z513,Z4099,Z7590,Z513⟩,⟨(R u90 Z1451 90),Z4968,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2246,Z6010,Z2246,Z2246⟩,⟨(R (R Z3183 u46 46) u61 61),Z6766,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z6952,(R u1 Z39 1)⟩,⟨(R u90 Z920 90),Z4402,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1761,Z5293,Z1761,Z1761⟩,⟨(R u49 Z2491 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3737,(R (R Z7294 u16 16) u80 80),Z180⟩,⟨Z1039,Z4668,Z1039,Z1039⟩,⟨(R (R Z1946 u40 40) u46 46),Z5471,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u120 Z2661 120),Z6414,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z340,Z3986,(R (R Z7455 u16 16) u80 80),Z340⟩,⟨Z1218,Z4857,Z1218,Z1218⟩,⟨Z2176,Z5756,Z2176,Z2176⟩,⟨(R u49 Z2895 49),Z6586,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u91 Z554 91),Z4219,(R Z7654 u88 88),(R u91 Z554 91)⟩,⟨(R u93 (R Z1499 u89 89) 93),Z5015,(R u93 (R Z1499 u89 89) 93),(R u93 (R Z1499 u89 89) 93)⟩,⟨Z2270,Z6052,Z2270,Z2270⟩,⟨Z3306,(R (R Z6791 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,Z7024,(R u65 Z70 65)⟩,⟨Z959,Z4530,Z959,Z959⟩,⟨Z1815,Z5333,Z1815,Z1815⟩,⟨(R u113 Z2519 113),Z6282,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,Z7380,(R u1 Z207 1)⟩,⟨Z1105,Z4744,Z1105,Z1105⟩,⟨Z1993,Z5532,Z1993,Z1993⟩,⟨Z2742,(R Z6456 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4016,(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z378 u16 16) u40 40)⟩,⟨(R u90 (R Z1354 u89 89) 90),Z4887,(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨Z2203,Z5802,Z2203,Z2203⟩,⟨(R u90 Z2990 90),Z6656,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z588 u16 16),Z4258,(R Z7732 u64 64),(R Z588 u16 16)⟩,⟨(R u29 Z1556 29),Z5193,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2313 109),Z6094,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,(R Z6820 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z7108 u88 88),(R u65 Z117 65)⟩,⟨Z994,Z4569,Z994,Z994⟩,⟨Z1846,Z5380,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3823,(R (R Z7414 u16 16) u80 80),(R u14 Z265 14)⟩,⟨Z1146,Z4785,Z1146,Z1146⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5559 u103 103),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u120 Z2771 120),Z6496,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z459,Z4058,(R (R Z7511 u64 64) u88 88),Z459⟩,⟨(R u91 (R Z1409 u89 89) 91),Z4938,(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨Z2224,(R (R Z5972 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u60 Z3056 60),Z6704,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4314,Z7777,(R Z616 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5216,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),Z6144,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3399,Z6863,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R (R Z6933 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4377,(R Z7841 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5272,Z1723,Z1723⟩,⟨Z2435,Z6198,Z2435,Z2435⟩⟩,⟨⟨Z164,Z3684,(R (R Z7193 u16 16) u80 80),Z164⟩,⟨Z1018,(R Z4623 u103 103),Z1018,Z1018⟩,⟨(R u45 Z1873 45),Z5454,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z6376,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z3883,(R (R Z7440 u16 16) u80 80),Z314⟩,⟨(R Z1198 u88 88),Z4817,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2157 u46 46),(R Z5725 u103 103),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u120 Z2867 120),Z6554,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z521,Z4114,(R Z7617 u64 64),Z521⟩,⟨(R u29 Z1474 29),Z4973,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2250 60),Z6020,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3205,Z6773,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R Z6975 u88 88),(R u1 Z43 1)⟩,⟨(R u90 Z924 90),Z4416,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1770,Z5313,Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z6246 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3756,(R (R Z7298 u16 16) u80 80),Z185⟩,⟨(R u29 Z1044 29),Z4687,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1951 104),Z5476,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2682 49),Z6426,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3991,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z349 u103 103)⟩,⟨(R Z1227 u56 56),Z4862,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2180,(R Z5766 u103 103),Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z6594,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z4226,(R Z7668 u88 88),Z565⟩,⟨(R u29 Z1504 29),Z5023,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,Z6062,Z2279,Z2279⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨Z969,Z4535,Z969,Z969⟩,⟨Z1821,Z5363,Z1821,Z1821⟩,⟨(R u49 Z2524 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z232 65)⟩,⟨Z1114,Z4768,Z1114,Z1114⟩,⟨(R Z1998 u40 40),Z5536,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2754,(R Z6468 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u104 Z386 104),Z4023,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u104 Z386 104)⟩,⟨(R u90 (R Z1358 u89 89) 90),Z4921,(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨Z2210,(R Z5818 u103 103),Z2210,Z2210⟩,⟨Z2999,Z6664,Z2999,Z2999⟩⟩,⟨⟨Z595,Z4276,Z7739,Z595⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5199,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2318 109),Z6106,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,Z6832,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7128,(R u65 Z127 65)⟩,⟨Z998,(R Z4591 u103 103),Z998,Z998⟩,⟨(R u104 Z1850 104),Z5388,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2556 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3842,(R (R (R Z7422 u16 16) u64 64) u80 80),Z283⟩,⟨Z1154,(R Z4791 u103 103),Z1154,Z1154⟩,⟨(R u45 Z2096 45),Z5566,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2775 120),Z6510,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u14 Z472 14),Z4077,Z7534,(R u14 Z472 14)⟩,⟨Z1430,(R Z4944 u103 103),Z1430,Z1430⟩,⟨Z2232,Z5980,Z2232,Z2232⟩,⟨(R u60 Z3066 60),Z6724,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4331,Z7782,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5225,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2381 u78 78),Z6154,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3418,Z6869,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R (R Z6886 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z4337 u103 103),Z7794,(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5230,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 Z2386 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z146,Z3645,Z7152,Z146⟩,⟨Z1003,Z4598,Z1003,Z1003⟩,⟨(R u104 Z1855 104),Z5403,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2576 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3868,(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z295 u78 78)⟩,⟨Z1170,Z4799,Z1170,Z1170⟩,⟨(R u109 Z2121 109),Z5708,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6524,Z2785,Z2785⟩⟩,⟨⟨(R u90 Z495 90),Z4086,(R Z7556 u64 64),(R u90 Z495 90)⟩,⟨(R u91 (R u90 Z1440 90) 91),Z4955,(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨Z2239,Z5990,Z2239,Z2239⟩,⟨(R (R u60 Z3078 60) u64 64),Z6742,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z6939 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4388,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,Z5280,Z1736,Z1736⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z6214,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z173,Z3710,(R (R Z7200 u16 16) u80 80),Z173⟩,⟨Z1029,(R Z4631 u103 103),Z1029,Z1029⟩,⟨(R Z1920 u103 103),Z5459,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),Z6394,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,Z3934,(R (R Z7447 u16 16) u80 80),Z321⟩,⟨Z1204,Z4824,Z1204,Z1204⟩,⟨Z2165,Z5733,Z2165,Z2165⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6568 u64 64),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z542,Z4196,(R Z7637 u88 88),Z542⟩,⟨(R u93 Z1488 93),(R Z5004 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2256 60),Z6036,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6782 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7003,(R u65 Z63 65)⟩,⟨(R u90 Z929 90),Z4520,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1789,Z5320,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6266,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3762,Z7323,Z190⟩,⟨(R u93 Z1082 93),Z4735,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1963 104),(R Z5486 u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2713 113),Z6436,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z4006,(R (R (R Z7473 u16 16) u64 64) u80 80),Z354⟩,⟨(R u90 Z1347 90),Z4871,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2186,Z5781,Z2186,Z2186⟩,⟨(R u60 Z2947 60),Z6636,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z574,Z4234,(R (R Z7687 u64 64) u88 88),Z574⟩,⟨(R u93 Z1528 93),(R Z5031 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2291 u124 124),Z6080,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R (R Z7076 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),Z4555,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1832,Z5368,Z1832,Z1832⟩,⟨(R u49 Z2529 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3813,(R (R Z7405 u16 16) u80 80),(R u14 Z255 14)⟩,⟨Z1128,Z4775,Z1128,Z1128⟩,⟨(R u104 Z2069 104),Z5544,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z2760 u56 56),(R Z6478 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4029,Z7495,(R u1 Z414 1)⟩,⟨(R u91 Z1395 91),Z4928,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2217,Z5855,Z2217,Z2217⟩,⟨(R u63 Z3011 63),Z6676,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z606,Z4288,Z7752,Z606⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5206,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2323 109),Z6120,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,Z6842,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6895,(R u65 Z19 65)⟩,⟨Z768,Z4345,Z7821,Z768⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6184,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨Z156,Z3665,(R (R Z7173 u16 16) u80 80),Z156⟩,⟨Z1007,Z4602,Z1007,Z1007⟩,⟨Z1859,Z5421,Z1859,Z1859⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3876,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z299 u78 78)⟩,⟨Z1186,(R Z4805 u103 103),Z1186,Z1186⟩,⟨Z2144,Z5712,Z2144,Z2144⟩,⟨(R u63 Z2804 63),Z6536,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4094,(R (R Z7577 u64 64) u88 88),(R u90 Z505 90)⟩,⟨(R u91 Z1445 91),Z4960,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2243,Z6004,Z2243,Z2243⟩,⟨Z3158,Z6757,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R (R Z6944 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z906,Z4399,Z906,Z906⟩,⟨Z1755,(R Z5287 u103 103),Z1755,Z1755⟩,⟨(R u104 Z2475 104),Z6224,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z177,Z3722,Z7243,Z177⟩,⟨(R Z1036 u88 88),Z4656,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1934,Z5466,Z1934,Z1934⟩,⟨Z2628,Z6408,Z2628,Z2628⟩⟩,⟨⟨Z331,Z3976,(R (R Z7451 u16 16) u80 80),Z331⟩,⟨Z1212,Z4852,Z1212,Z1212⟩,⟨Z2173,Z5745,Z2173,Z2173⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6580,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z547,Z4212,(R Z7646 u88 88),Z547⟩,⟨(R u93 Z1496 93),Z5010,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2261 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6787 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,Z7018,(R u65 Z67 65)⟩,⟨Z946,Z4526,Z946,Z946⟩,⟨(R Z1812 u103 103),Z5329,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3767,Z7367,Z194⟩,⟨Z1095,Z4741,Z1095,Z1095⟩,⟨Z1975,Z5494,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z6450 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4011,(R (R Z7477 u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R u90 Z1351 90),(R Z4878 u103 103),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2197,(R Z5794 u103 103),Z2197,Z2197⟩,⟨Z2978,Z6648,Z2978,Z2978⟩⟩,⟨⟨Z581,Z4248,(R Z7717 u64 64),Z581⟩,⟨(R u93 Z1535 93),Z5042,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2302 45),Z6088,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3331,Z6813,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z991,Z4564,Z991,Z991⟩,⟨(R Z1843 u40 40),Z5375,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2549 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3818,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u14 Z262 14)⟩,⟨(R Z1143 u88 88),Z4779,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5553,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2768,(R (R Z6490 u64 64) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4042,(R Z7503 u88 88),(R u65 Z434 65)⟩,⟨(R u91 Z1406 91),Z4932,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2221,Z5960,Z2221,Z2221⟩,⟨(R (R Z3046 u124 124) u127 127),Z6692,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4295,(R Z7762 u64 64),(R Z613 u80 80)⟩,⟨(R Z1627 u16 16),Z5213,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2328 109),Z6134,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3392,Z6850,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z6907,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z4352,(R Z7829 u64 64),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6192,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z161,Z3677,(R (R (R Z7190 u16 16) u80 80) u88 88),Z161⟩,⟨Z1014,Z4615,Z1014,Z1014⟩,⟨(R u104 Z1863 104),Z5425,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3880,(R (R Z7437 u16 16) u80 80),Z308⟩,⟨(R Z1195 u88 88),Z4811,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R u120 Z2817 120),Z6548,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z516,Z4103,Z7599,Z516⟩,⟨(R u90 Z1453 90),Z4969,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2247,Z6012,Z2247,Z2247⟩,⟨Z3195,Z6768,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,Z6964,(R u1 Z40 1)⟩,⟨Z921,Z4403,Z921,Z921⟩,⟨Z1762,Z5296,Z1762,Z1762⟩,⟨(R u49 Z2495 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3738,(R (R (R Z7295 u16 16) u80 80) u88 88),Z181⟩,⟨(R Z1040 u88 88),Z4675,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5473 u103 103),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u120 Z2667 120),Z6416,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z343,Z3988,(R (R Z7456 u16 16) u80 80),Z343⟩,⟨(R Z1223 u56 56),Z4859,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2177,Z5759,Z2177,Z2177⟩,⟨(R u49 Z2901 49),Z6588,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u91 Z555 91),Z4220,(R Z7655 u88 88),(R u91 Z555 91)⟩,⟨Z1500,Z5016,Z1500,Z1500⟩,⟨Z2272,(R Z6054 u88 88),Z2272,Z2272⟩,⟨(R u120 Z3310 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3551,(R (R Z7038 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z960 u27 27),Z4531,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1817 u103 103),Z5334,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2521 113),Z6284,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z7386,(R u65 Z221 65)⟩,⟨Z1107,Z4745,Z1107,Z1107⟩,⟨Z1994,Z5533,Z1994,Z1994⟩,⟨Z2743,(R Z6458 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4017 u103 103),(R (R Z7484 u16 16) u80 80),(R (R Z379 u16 16) u40 40)⟩,⟨(R u90 (R Z1355 u89 89) 90),Z4889,(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨Z2205,Z5805,Z2205,Z2205⟩,⟨(R u90 Z2991 90),Z6658,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z590 u16 16),Z4260,Z7734,(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5194,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2314 109),Z6096,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z6822 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7111 u88 88),(R u65 Z118 65)⟩,⟨Z995,Z4572,Z995,Z995⟩,⟨Z1847,(R Z5382 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3824,(R (R Z7417 u16 16) u80 80),(R u14 Z267 14)⟩,⟨(R Z1147 u88 88),Z4788,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z5560 u103 103),Z2083,Z2083⟩,⟨(R u120 Z2772 120),Z6498,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z460 14),Z4062,Z7516,(R u14 Z460 14)⟩,⟨(R u91 (R Z1410 u89 89) 91),Z4941,(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨Z2225,Z5974,Z2225,Z2225⟩,⟨(R u60 Z3060 60),(R Z6708 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4316,Z7779,(R Z617 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5217,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6146,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3412,Z6864,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4378,(R Z7842 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1725,Z5275,Z1725,Z1725⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),Z6206,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z165,Z3688,(R (R Z7195 u16 16) u80 80),Z165⟩,⟨Z1019,(R Z4625 u103 103),Z1019,Z1019⟩,⟨Z1894,Z5455,Z1894,Z1894⟩,⟨(R u113 Z2604 113),Z6378,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3884,(R (R Z7442 u16 16) u80 80),Z315⟩,⟨(R Z1199 u88 88),(R Z4818 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2158 u46 46),(R Z5726 u103 103),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u120 Z2868 120),Z6556,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z533 u27 27),Z4115,Z7618,(R Z533 u27 27)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4974,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2251,Z6024,Z2251,Z2251⟩,⟨Z3206,Z6774,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z6992,(R u1 Z44 1)⟩,⟨Z925,Z4514,Z925,Z925⟩,⟨Z1772,Z5316,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6252,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3758,(R (R Z7300 u16 16) u80 80),Z186⟩,⟨Z1065,Z4688,Z1065,Z1065⟩,⟨(R u104 Z1954 104),Z5479,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2688 49),Z6428,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3992,(R (R Z7468 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R (R Z1278 u26 26) u27 27),Z4863,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2182,Z5768,Z2182,Z2182⟩,⟨(R u113 Z2927 113),Z6596,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,Z4227,(R (R Z7672 u64 64) u88 88),Z567⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5024,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2281,Z6066,Z2281,Z2281⟩,⟨Z3319,Z6800,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3561,(R (R Z7071 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u91 Z970 91),Z4536,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1822,Z5364,Z1822,Z1822⟩,⟨(R u49 Z2525 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R (R Z7400 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1116,Z4769,Z1116,Z1116⟩,⟨(R Z1999 u40 40),Z5537,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2755 u56 56),(R Z6470 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u104 Z392 104),Z4024,(R Z7489 u88 88),(R u104 Z392 104)⟩,⟨(R u91 Z1391 91),Z4922,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2211,(R Z5821 u103 103),Z2211,Z2211⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6666,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z599,Z4279,(R Z7740 u64 64),Z599⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5200 u103 103),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2319 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7130,(R u65 Z128 65)⟩,⟨Z999,(R Z4592 u103 103),Z999,Z999⟩,⟨(R u104 Z1851 104),(R Z5391 u103 103),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2557 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3854,(R (R (R Z7423 u16 16) u80 80) u88 88),Z285⟩,⟨Z1155,Z4792,Z1155,Z1155⟩,⟨Z2107,Z5567,Z2107,Z2107⟩,⟨(R u120 Z2776 120),Z6512,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4078,Z7546,(R u14 Z477 14)⟩,⟨(R u60 Z1431 60),Z4946,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2235,(R Z5982 u88 88),Z2235,Z2235⟩,⟨(R u60 Z3067 60),Z6726,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4332,Z7785,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1654 u88 88),Z5226,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2382,Z6156,Z2382,Z2382⟩,⟨Z3420,Z6872,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,(R Z6889 u88 88),(R u1 Z8 1)⟩,⟨Z724,(R Z4338 u103 103),(R Z7796 u64 64),Z724⟩,⟨Z1659,Z5233,Z1659,Z1659⟩,⟨(R u45 Z2393 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z149,Z3649,Z7153,Z149⟩,⟨Z1004,Z4599,Z1004,Z1004⟩,⟨(R u104 Z1856 104),Z5406,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2577 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z296,Z3873,(R (R (R Z7429 u16 16) u80 80) u88 88),Z296⟩,⟨Z1172,Z4802,Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R Z5709 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6528,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z499 90),Z4087,(R Z7565 u64 64),(R u90 Z499 90)⟩,⟨(R u91 (R u90 Z1441 90) 91),Z4957,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨Z2240,Z5992,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6748,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R (R Z6940 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z883,Z4395,Z883,Z883⟩,⟨Z1737,Z5283,Z1737,Z1737⟩,⟨(R u104 Z2466 104),Z6216,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z174,Z3716,(R (R Z7237 u64 64) u88 88),Z174⟩,⟨Z1030,(R Z4642 u103 103),Z1030,Z1030⟩,⟨Z1924,Z5462,Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R Z6400 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z323,Z3938,(R (R Z7448 u16 16) u80 80),Z323⟩,⟨Z1206,Z4849,Z1206,Z1206⟩,⟨Z2166,Z5736,Z2166,Z2166⟩,⟨(R u120 Z2877 120),Z6574,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4200,(R (R Z7642 u64 64) u88 88),(R u91 Z544 91)⟩,⟨(R u93 Z1490 93),Z5005,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2258 60),Z6038,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7004,(R u65 Z64 65)⟩,⟨Z932,(R Z4521 u103 103),Z932,Z932⟩,⟨Z1791,Z5321,Z1791,Z1791⟩,⟨(R u113 Z2513 113),Z6268,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z191,Z3763,(R (R Z7342 u64 64) u88 88),Z191⟩,⟨(R u93 Z1083 93),Z4736,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1966 104),Z5488,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,Z4007,(R (R Z7474 u16 16) u80 80),Z356⟩,⟨(R u90 Z1348 90),Z4874,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2187,(R Z5789 u103 103),Z2187,Z2187⟩,⟨(R u60 Z2957 60),Z6638,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z575,Z4235,(R Z7696 u64 64),Z575⟩,⟨(R u93 Z1530 93),(R Z5034 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2292 u124 124),Z6082,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3326,Z6809,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R (R Z7077 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z985,Z4556,Z985,Z985⟩,⟨Z1833,Z5371,Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3814,(R (R Z7406 u16 16) u80 80),(R u14 Z256 14)⟩,⟨Z1139,(R Z4776 u103 103),Z1139,Z1139⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5546,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 Z2762 120),(R Z6480 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4030,Z7496,(R u1 Z415 1)⟩,⟨(R u91 Z1396 91),(R Z4929 u103 103),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2218,Z5954,Z2218,Z2218⟩,⟨(R u63 Z3016 63),Z6678,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z607,Z4290,(R Z7753 u64 64),Z607⟩,⟨(R u93 Z1593 93),Z5208,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2324 109),(R Z6122 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z6843,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z6900 u64 64),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z4346,(R Z7822 u64 64),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5261,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2397 45),(R Z6186 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z158,Z3668,Z7177,Z158⟩,⟨Z1008,Z4604,Z1008,Z1008⟩,⟨Z1860,Z5422,Z1860,Z1860⟩,⟨(R u49 Z2587 49),Z6360,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3877,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z300⟩,⟨Z1187,Z4806,Z1187,Z1187⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨(R u63 Z2805 63),Z6542,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z507 u78 78),Z4095,Z7582,(R Z507 u78 78)⟩,⟨(R u91 Z1447 91),Z4961,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2244,Z6006,Z2244,Z2244⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6759,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R Z907 u26 26),Z4400,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1759,(R Z5290 u103 103),Z1759,Z1759⟩,⟨(R u104 Z2478 104),Z6228,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z178,Z3733,Z7273,Z178⟩,⟨(R Z1037 u88 88),Z4666,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z5467,Z1943,Z1943⟩,⟨(R u60 Z2648 60),Z6410,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z332,Z3982,(R (R (R Z7452 u16 16) u64 64) u80 80),Z332⟩,⟨Z1213,Z4853,Z1213,Z1213⟩,⟨Z2174,(R Z5753 u103 103),Z2174,Z2174⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6582,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4215,(R (R Z7651 u64 64) u88 88),(R u91 Z548 91)⟩,⟨(R u93 Z1497 93),(R Z5013 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2262 60),Z6046,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u120 Z3304 120),(R (R Z6788 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,Z7019,(R u65 Z68 65)⟩,⟨(R Z957 u27 27),Z4528,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1813 u103 103),Z5330,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,Z7377,(R u1 Z195 1)⟩,⟨Z1098,Z4742,Z1098,Z1098⟩,⟨Z1989,Z5497,Z1989,Z1989⟩,⟨Z2731,(R Z6452 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4012,(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z375 u16 16) u40 40)⟩,⟨(R u90 Z1352 90),(R Z4881 u103 103),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R u90 Z2979 90),(R Z6652 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z585,Z4254,(R Z7722 u64 64),Z585⟩,⟨Z1553,Z5045,Z1553,Z1553⟩,⟨(R u45 Z2306 45),Z6090,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3332,(R Z6817 u64 64),Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7100,(R u65 Z115 65)⟩,⟨Z992,Z4567,Z992,Z992⟩,⟨(R Z1844 u40 40),Z5376,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2550 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3820,(R (R Z7412 u16 16) u80 80),Z263⟩,⟨(R Z1144 u88 88),Z4782,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5554,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z2769,(R (R Z6492 u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),Z4043,(R Z7505 u88 88),(R u65 Z447 65)⟩,⟨(R u91 (R Z1407 u89 89) 91),Z4935,(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨Z2222,Z5964,Z2222,Z2222⟩,⟨(R u60 Z3054 60),Z6696,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4296,(R Z7767 u64 64),(R Z614 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5214 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2356 109),Z6136,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,Z6854,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R (R Z6917 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z776,Z4362,Z7830,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5269 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2421 109),Z6194,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z162,Z3680,(R (R Z7191 u16 16) u80 80),Z162⟩,⟨Z1015,Z4616,Z1015,Z1015⟩,⟨Z1864,Z5426,Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z309,Z3881,(R (R Z7438 u16 16) u80 80),Z309⟩,⟨(R Z1196 u88 88),Z4815,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2152,Z5720,Z2152,Z2152⟩,⟨(R u120 Z2820 120),Z6550,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z517,Z4104,Z7612,Z517⟩,⟨Z1456,Z4970,Z1456,Z1456⟩,⟨(R u60 Z2248 60),Z6014,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3196,Z6770,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R Z6971 u88 88),(R u1 Z41 1)⟩,⟨Z922,Z4404,Z922,Z922⟩,⟨Z1763,Z5301,Z1763,Z1763⟩,⟨(R u49 Z2505 49),Z6238,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3739,(R (R Z7296 u16 16) u80 80),Z182⟩,⟨(R Z1041 u88 88),Z4676,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1949 u46 46),Z5474,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2673 120),Z6422,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z347,Z3989,(R (R Z7458 u16 16) u80 80),Z347⟩,⟨(R Z1224 u56 56),(R Z4860 u103 103),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2178,(R Z5762 u103 103),Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z6590,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4223 u103 103),(R (R Z7659 u64 64) u88 88),(R u91 Z557 91)⟩,⟨(R u29 Z1502 29),Z5019,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2275,Z6058,Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u127 127),Z6793,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3555,(R (R Z7068 u16 16) u80 80),Z87⟩,⟨(R Z962 u27 27),Z4532,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1818,Z5335,Z1818,Z1818⟩,⟨Z2522,(R (R Z6294 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3793,Z7395,(R u65 Z226 65)⟩,⟨Z1108,Z4746,Z1108,Z1108⟩,⟨Z1995,(R Z5534 u103 103),Z1995,Z1995⟩,⟨Z2751,(R Z6460 u88 88),Z2751,Z2751⟩⟩,⟨⟨Z380,(R Z4018 u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),Z380⟩,⟨(R u90 (R Z1356 u89 89) 90),Z4892,(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨Z2206,Z5809,Z2206,Z2206⟩,⟨(R u90 Z2992 90),Z6660,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z591 u16 16),Z4270,Z7735,(R Z591 u16 16)⟩,⟨(R u29 Z1567 29),Z5197,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2316 109),(R Z6098 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3339,(R Z6823 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7113 u88 88),(R u65 Z125 65)⟩,⟨Z996,Z4584,Z996,Z996⟩,⟨Z1848,Z5384,Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z3825,(R (R Z7419 u16 16) u80 80),Z270⟩,⟨Z1148,Z4789,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5561 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2773 120),Z6500,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u14 Z466 14),Z4064,Z7524,(R u14 Z466 14)⟩,⟨(R u91 (R Z1412 u89 89) 91),Z4942,(R u91 (R Z1412 u89 89) 91),(R u91 (R Z1412 u89 89) 91)⟩,⟨Z2229,Z5976,Z2229,Z2229⟩,⟨(R u60 Z3061 60),(R Z6712 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4326,Z7780,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5220,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6148,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3413,Z6867,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R (R Z6935 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4380,(R Z7852 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,(R Z5277 u103 103),Z1733,Z1733⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),Z6208,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩⟩,⟨⟨Z166,Z3703,(R (R Z7196 u16 16) u80 80),Z166⟩,⟨Z1023,(R Z4627 u103 103),Z1023,Z1023⟩,⟨(R u109 Z1905 109),(R Z5456 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z317,Z3885,(R (R (R Z7443 u16 16) u64 64) u80 80),Z317⟩,⟨Z1200,Z4819,Z1200,Z1200⟩,⟨(R Z2159 u46 46),(R Z5727 u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6560,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R Z536 u27 27),Z4116,(R Z7622 u64 64),(R Z536 u27 27)⟩,⟨(R u93 Z1484 93),Z4977,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2252 60),(R Z6028 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3207,(R (R Z6779 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,Z6994,(R u1 Z45 1)⟩,⟨(R u90 Z926 90),Z4515,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1774,Z5317,Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6254,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z187,Z3759,(R (R Z7301 u16 16) u80 80),Z187⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R Z5481 u103 103),Z1957,Z1957⟩,⟨(R u49 Z2693 49),Z6430,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3994,(R (R Z7469 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R u90 Z1344 90),Z4866,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2183,Z5769,Z2183,Z2183⟩,⟨(R u113 Z2933 113),(R Z6600 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z568,Z4228,(R (R Z7677 u64 64) u88 88),Z568⟩,⟨(R u29 Z1509 29),Z5027,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2283,Z6074,Z2283,Z2283⟩,⟨Z3320,Z6801,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R (R Z7072 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u91 Z971 91),Z4545,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1826,(R Z5365 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2526 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3800,(R (R Z7401 u16 16) u80 80),Z244⟩,⟨Z1117,Z4770,Z1117,Z1117⟩,⟨(R Z2001 u40 40),Z5540,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2756 u56 56),(R Z6472 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4025,Z7490,(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1392 91),Z4923,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2212,(R Z5823 u103 103),Z2212,Z2212⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6668,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z600,Z4280,Z7748,Z600⟩,⟨(R u93 Z1581 93),Z5201,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2320 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,(R Z6838 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7131,(R u65 Z129 65)⟩,⟨Z1000,Z4594,Z1000,Z1000⟩,⟨Z1852,(R Z5392 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3860,(R (R (R Z7424 u16 16) u80 80) u88 88),Z289⟩,⟨Z1158,Z4793,Z1158,Z1158⟩,⟨(R u109 Z2110 109),Z5572,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2777,Z6516,Z2777,Z2777⟩⟩,⟨⟨(R Z483 u26 26),Z4080,Z7547,(R Z483 u26 26)⟩,⟨(R u60 Z1432 60),Z4947,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2236,(R Z5984 u88 88),Z2236,Z2236⟩,⟨(R u60 Z3068 60),(R (R Z6733 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4333,(R Z7786 u64 64),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1655 u80 80),(R Z5227 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2383 45),(R Z6166 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,(R Z6873 u64 64),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38612 ok38612)
