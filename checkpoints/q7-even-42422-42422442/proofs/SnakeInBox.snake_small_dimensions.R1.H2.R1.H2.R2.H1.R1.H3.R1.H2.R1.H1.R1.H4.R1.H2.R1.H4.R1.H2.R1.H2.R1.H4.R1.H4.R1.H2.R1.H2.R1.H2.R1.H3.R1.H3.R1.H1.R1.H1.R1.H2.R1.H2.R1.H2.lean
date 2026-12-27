import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 6789194527430081380360) (lf 57349)) (node (lf 1302683) (lf 900815593925050414) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 7084360458003596869660) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1130534357481406472) (lf 15638241477) (lf 15638241477))) (node (node (lf 13355835527) (lf 3342691) (lf 82473304375316) (lf 13355835527)) (node (lf 15906152589) (lf 139646433067075) (lf 15906152589) (lf 15906152589)) (node (lf 15638012041) (lf 7896071241543333707806) (lf 15638012041) (lf 15638012041)) (node (lf 17114718383) (lf 1130511268542185492) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 79169938022416) (lf 17181491270) (lf 11745222795)) (node (lf 99517816152213) (lf 9371729694952907980816) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 7822230230848925761582) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 891802896575283236) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190661) (lf 1008895937198424092) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564843) (lf 783709903146827800) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 954863182198439990) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 936857579513495579) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 3522881) (lf 1153029265873731592) (lf 1204359)) (node (lf 10551960982613777399822) (lf 878307492533633076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026930679425286276) (lf 8265006121918684200988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1130500272888872972) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187435657) (lf 3285391) (lf 1153055654958497812) (lf 110511187435657)) (node (lf 61026049777679) (lf 5756068777307456864272) (lf 61026049777679) (lf 61026049777679)) (node (lf 12248998395249496195084) (lf 9371954882630858309662) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906709713) (lf 747682760361295894) (lf 15906709713) (lf 15906709713))) (node (node (lf 44533509398537) (lf 13087473688) (lf 17181868148) (lf 44533509398537)) (node (lf 65424767508503) (lf 8265006115321614434320) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 900815588086579246) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007273) (lf 1130533259983028262) (lf 2007273) (lf 2007273))) (node (node (lf 47832447000599) (lf 878307491057238046) (lf 47832447000599) (lf 47832447000599)) (node (lf 499741) (lf 9371765728147973521432) (lf 499741) (lf 499741)) (node (lf 14967038111) (lf 1144019866924712000) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 1130537660848177232) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 6493893502061884063756) (lf 4630618117)) (node (lf 1351717) (lf 954863182198366262) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 109961766567966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 197919140266084) (lf 698139315632504846) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 42333143932939) (lf 3375485) (lf 114360215797796) (lf 42333143932939)) (node (lf 167129056133136) (lf 6715317483540607893520) (lf 167129056133136) (lf 167129056133136)) (node (lf 1071978771065159878) (lf 123157382692916) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443662547) (lf 16845668388) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638247921714299016) (lf 963859940656201752) (lf 1153052358302613552) (lf 7674638247921714299016)) (node (lf 9076653868811560468630) (lf 7084252369413516525592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255833) (lf 7896026217641687826484) (lf 15101255833) (lf 15101255833)) (node (lf 2089087) (lf 1130531061630828592) (lf 2089087) (lf 2089087))) (node (node (lf 100615985488007) (lf 11678277678) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 9371900836136794882072) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1008923970718318668) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 5239505895649074839560) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 114358739402766) (lf 1543577607)) (node (lf 1035923583015338118) (lf 963877535526600768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 7379508364282998194206) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 1130531059349127182) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603766799) (lf 702640711203520528) (lf 17181311024) (lf 25840603766799)) (node (lf 16308936883) (lf 95667175669776) (lf 16308936883) (lf 16308936883)) (node (lf 1712273) (lf 117661166649416) (lf 1712273) (lf 1712273)) (node (lf 16443416757) (lf 15570526312) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 8560226107782356140102) (lf 29139004497941)) (node (lf 12953526425) (lf 8264852997332330070040) (lf 12953526425) (lf 12953526425)) (node (lf 1558297153620230170) (lf 1144013269854945332) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 17249067201) (lf 891820488761327684) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261021641035644936) (lf 14362001475) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11806208975238779568176) (lf 98966515908636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 16845438984) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 8559955857719852957704) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3211577) (lf 8560081958509419560968) (lf 548871)) (node (lf 1279038238836817932) (lf 95668450983982) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 9371756723147742019612) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 140754333794312) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 3260777) (lf 108861583835156) (lf 1122313)) (node (lf 1062952877965000844) (lf 1008922871206674499) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5167996939) (lf 7822320294045380313118) (lf 5167996939) (lf 5167996939)) (node (lf 16040911023) (lf 1130517865612050452) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745353871) (lf 963877532305375248) (lf 134154378182736) (lf 11745353871)) (node (lf 103915996881045) (lf 810727102864588816) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650685190164) (lf 7379517380278345973806) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 135805995245751) (lf 1098968479434702884) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136348821) (lf 10603487262) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466523) (lf 9371729699350954491928) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 8265096208204882935862) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1044943975603830854) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3227973) (lf 8781541966586139164680) (lf 1335435)) (node (lf 999903581552459926) (lf 954862082686615587) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687883271) (lf 9371846795140289593372) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 891797947766325260) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803497552822404) (lf 3178869) (lf 114359276273686) (lf 900803497552822404)) (node (lf 97318524477583) (lf 6641512492847125954576) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027415695) (lf 109962840309806) (lf 14027415695) (lf 14027415695)) (node (lf 17248886961) (lf 1130511268676403222) (lf 17248886961) (lf 17248886961))) (node (node (lf 10035389090457605750792) (lf 819738698689306648) (lf 1153022670682914852) (lf 10035389090457605750792)) (node (lf 93696104730989123407855654) (lf 9371846788543219826704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038151) (lf 954858784151928878) (lf 14967038151) (lf 14967038151)) (node (lf 17248886969) (lf 1130537658029604902) (lf 17248886969) (lf 17248886969))) (node (node (lf 47832447049751) (lf 954852741804097566) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548469) (lf 7896071238244798824472) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 8265105220901695832128) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 140754334384208) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 107761535320076) (lf 9463472261)) (node (lf 15369412773) (lf 1144014369366499382) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 123155906297886) (lf 40136939708425) (lf 40136939708425)) (node (lf 197919140249672) (lf 16845488142) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 107763280150566) (lf 9887797105876965343236)) (node (lf 106114751783057) (lf 7895909104260166680592) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978771065127054) (lf 12214435894) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007157) (lf 16845766704) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 734173611149213724) (lf 8560172056890246201400) (lf 1543675923)) (node (lf 35737953558553) (lf 7895909108658213191704) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843413) (lf 864790089602433076) (lf 1843413) (lf 1843413)) (node (lf 1720444884563509310) (lf 140754334122032) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6715326495144419672198) (lf 12215148598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575583) (lf 86871887822876) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 9371909876321398472788) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 78074452492296) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 17181032462) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 109964249628744) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035271) (lf 8264952079822667284510) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 1130537656418992142) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 10939924496) (lf 135252279214136) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 109960827043856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 14362001484) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260759) (lf 15973179502) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 46731190509573) (lf 864776894858919964) (lf 1153049061915164752) (lf 46731190509573)) (node (lf 499755) (lf 100065759117336) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 9371909858729212428340) (lf 2056413) (lf 2056413)) (node (lf 17248821441) (lf 1130517868833275972) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 15033172035) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187618913452080) (lf 10469605404) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876069) (lf 1130500272620437512) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 7231799291609604079624) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 7674674271766769500168) (lf 548883)) (node (lf 990878240020267148) (lf 1008901984982138926) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115943860034904130) (lf 7822239228152575868956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 698140415009931276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79791760533807327459983364) (lf 3195245) (lf 135249863294996) (lf 79791760533807327459983364)) (node (lf 26941189349415) (lf 1144030866671910996) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 963857187447865374) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960209) (lf 1071941933398343700) (lf 16040960209) (lf 16040960209))) (node (node (lf 26939175854093) (lf 1144021517400522768) (lf 130857453863016) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 7084369458605781860368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 8264961095818015064110) (lf 14295802005) (lf 14295802005)) (node (lf 16577896633) (lf 882796796832153638) (lf 16577896633) (lf 16577896633))) (node (node (lf 7822230220957885309074) (lf 783715955963707422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056347) (lf 7822230218754297856024) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 900825483691229248) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 1130537660177088582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8707908112678497615880) (lf 7158066364012550996100)) (node (lf 303139) (lf 1008913530995081268) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 9371900838335818137628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 1130531059214909452) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3228023) (lf 7674674279463350894614) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 7822104113566684741648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845521) (lf 123156980039726) (lf 16040845521) (lf 16040845521)) (node (lf 1071986469257216176) (lf 1130517865746268182) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 114908697059469) (lf 864780748853870616) (lf 1153035864956862502) (lf 114908697059469)) (node (lf 101717107859607) (lf 9371900831738748370960) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650839) (lf 8265096203806836424750) (lf 16577650839) (lf 16577650839)) (node (lf 2089211) (lf 1130504673351368752) (lf 2089211) (lf 2089211))) (node (node (lf 100615582834835) (lf 963859941058854942) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592311) (lf 7822320290746845429784) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818512) (lf 963880277192048712) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326231) (lf 1130537662458789992) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 135249326424076) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 900827140743299136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 7379481342685233922078) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908937) (lf 792718756098211854) (lf 1908937) (lf 1908937))) (node (node (lf 86321394720901) (lf 3383707) (lf 17181229094) (lf 86321394720901)) (node (lf 1581233) (lf 6641539514444890226704) (lf 1581233) (lf 1581233)) (node (lf 44535388905489) (lf 109964048269376) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564533) (lf 13154607172) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 10940022812) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 101717107974297) (lf 6420178589958019465240) (lf 101717107974297) (lf 101717107974297)) (node (lf 1745049) (lf 9371810779537410097204) (lf 1745049) (lf 1745049)) (node (lf 9445881521099734106302) (lf 1130512370469748792) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7896026205551489900678) (lf 13422362659) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17114325175) (lf 7084261378811794538524) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 138001863180315) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 7674485120582419595272) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 7674638246268285353998) (lf 4765048839)) (node (lf 11745452171) (lf 1144024269602144328) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 819741998700740638) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648378493627318318) (lf 698140415546802196) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9731956875) (lf 878297594512916496) (lf 127556503011396) (lf 9731956875)) (node (lf 64324987412501) (lf 123154966773776) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 139652204838996) (lf 16309199059) (lf 16309199059)) (node (lf 69826975031351) (lf 16846340214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86321931657363) (lf 85767007526940) (lf 86321931657363) (lf 86321931657363)) (node (lf 417835) (lf 116558433779736) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 7822284278442500816950) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 1071964473856475204) (lf 3195139) (lf 3195139))) (node (node (lf 101715094446217) (lf 17046683715) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151792) (lf 139648446742556) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 891797947497889800) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 101164197019656) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 7674728314962298044424) (lf 1204357)) (node (lf 1302559) (lf 1144021519413788718) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 7379562406379015110684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 738675560435449868) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205143287027277828) (lf 3162479) (lf 7674728321559367811092) (lf 9740205143287027277828)) (node (lf 61026184060967) (lf 1144031964036055126) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 8265096195010743402526) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936145) (lf 10066550806) (lf 17248936145) (lf 17248936145))) (node (node (lf 44533509398543) (lf 711652308504789016) (lf 17181802604) (lf 44533509398543)) (node (lf 1499191) (lf 9371765723749927010320) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 7822284274044454305838) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023609) (lf 936839992360697894) (lf 2023609) (lf 2023609))) (node (node (lf 17044108140563) (lf 819741998096760862) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575901) (lf 7084369463003828371480) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 9371846814931498893376) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 1130531063778312272) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 1153049057083326472) (lf 2483101701)) (node (lf 1351843) (lf 864791188308672547) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 95668115193886) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1098963530625744908) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3342711) (lf 1153035863883120662) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 5829873768000938803216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13624729743) (lf 109963242962996) (lf 13624729743) (lf 13624729743)) (node (lf 7986913395) (lf 1130538756467507222) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697043081) (lf 89620398833688) (lf 8560181059691454447664) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 85772107743256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101255893) (lf 9371954891426951331886) (lf 15101255893) (lf 15101255893)) (node (lf 25502318700) (lf 1130512369932877872) (lf 25502318700) (lf 25502318700))) (node (node (lf 100615582834823) (lf 1008893184392585246) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309039) (lf 963853888912982040) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 9371954905720602493000) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 140754334613612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 82472901722126) (lf 13221666949)) (node (lf 100617059360903) (lf 954868685058244672) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532530700077023300) (lf 8264925058224903012382) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040960235) (lf 891797947900542990) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3506559) (lf 114361021104176) (lf 702640716170477700)) (node (lf 3691421747) (lf 711647911062257680) (lf 3691421747) (lf 3691421747)) (node (lf 1712329) (lf 123158187999296) (lf 1712329) (lf 1712329)) (node (lf 16443662517) (lf 16845946950) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 810733698323603484) (lf 1153035866970128452) (lf 1220629)) (node (lf 12416639129) (lf 7379409281792660979736) (lf 12416639129) (lf 12416639129)) (node (lf 1008923978503880856) (lf 9371846808334429126708) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2105599) (lf 1130533261190987832) (lf 2105599) (lf 2105599))) (node (node (lf 31337759301653) (lf 1335372) (lf 31337759301653) (lf 31337759301653)) (node (lf 9371810785588483047582) (lf 7895918118056491204636) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990887) (lf 1130481580922486792) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 6124985639985762959368) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 8560181040999756775438) (lf 11208302727)) (node (lf 12685025445) (lf 117660831105100) (lf 12685025445) (lf 12685025445)) (node (lf 15638012101) (lf 9371765731446508404766) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 1130493676355878932) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671497359) (lf 878307490117713936) (lf 114362497499206) (lf 10671497359)) (node (lf 64324987297813) (lf 7084333429808762830864) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 6715425586424339398702) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 792723704772952100) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283283) (lf 954870333855924252) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 6641611576436974796824) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 900819986133090358) (lf 1728667) (lf 1728667)) (node (lf 3293443) (lf 1107993270875504708) (lf 3293443) (lf 3293443))) (node (node (lf 828746454143238280) (lf 819750800632234030) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 7822203199355556839452) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1044920334828765192) (lf 7852564549) (lf 7852564549)) (node (lf 3391797) (lf 127552476479496) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7231916385199915925512) (lf 90117)) (node (lf 1269907) (lf 900815587818102830) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 7379508363183486566428) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1130537656016338952) (lf 15638241445) (lf 15638241445))) (node (node (lf 11208417415) (lf 3178857) (lf 7674521155976508391444) (lf 11208417415)) (node (lf 846773498378748044) (lf 139651063988300) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8560226109437932765320) (lf 8265006123018195828766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1958063) (lf 891797948303196180) (lf 1958063) (lf 1958063))) (node (node (lf 96217938911367) (lf 107212048007184) (lf 127557308317776) (lf 96217938911367)) (node (lf 103916265447589) (lf 6715425569931664982032) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685304900) (lf 8264952088618760306734) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577781975) (lf 1130512369127571492) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136316053) (lf 1008892084880957468) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564827) (lf 7822203197156533583896) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 963870381587398710) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 936857584546742342) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7674737322161552801800) (lf 1335431)) (node (lf 105014031999119) (lf 900818892459933748) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 9371810766343270563868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 828747552983023628) (lf 7986798663) (lf 7986798663))) (node (node (lf 684626317392527492) (lf 3309935) (lf 96767089967126) (lf 684626317392527492)) (node (lf 91277957943850287122169870) (lf 5829855753602429288464) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531337228) (lf 98967723868206) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17248919761) (lf 1130500273559961622) (lf 17248919761) (lf 17248919761))) (node (node (lf 10035244958226898321416) (lf 783709901133471768) (lf 17181884534) (lf 10035244958226898321416)) (node (lf 65424633258007) (lf 9371810759746200797200) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248672278) (lf 7822320302841473335342) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443580601) (lf 1071947981182058534) (lf 16443580601) (lf 16443580601))) (node (node (lf 30238650327059) (lf 900827138461597726) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559221) (lf 7379562404179991855128) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 7896161332227578953792) (lf 2089183) (lf 2089183)) (node (lf 3522833) (lf 1107999867945271376) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 7674485122781442850828) (lf 2483200005)) (node (lf 1315106069256880132) (lf 954870335600754742) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1646665) (lf 10603823134) (lf 1646665) (lf 1646665)) (node (lf 1621353597059760200) (lf 698140415144149006) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42332338626565) (lf 3391869) (lf 135250937036836) (lf 42332338626565)) (node (lf 12953460911) (lf 7084252365015470014480) (lf 12953460911) (lf 12953460911)) (node (lf 999913480043151502) (lf 139650057355316) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880275) (lf 11141341222) (lf 16577880275) (lf 16577880275))) (node (node (lf 936845489248256140) (lf 1008913529116033048) (lf 1153055656837546032) (lf 936845489248256140)) (node (lf 1515577) (lf 7379400274593406222360) (lf 1515577) (lf 1515577)) (node (lf 1761481) (lf 8264961099116549947444) (lf 1761481) (lf 1761481)) (node (lf 69826975227999) (lf 1130533260654116912) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 118208171532423) (lf 13087653934) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341855) (lf 8265105198911463276568) (lf 8523341855) (lf 8523341855)) (node (lf 827459) (lf 1144031961552699468) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 76974940848136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 127552879132686) (lf 2617319431)) (node (lf 1035927981061849222) (lf 1144019866924638272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 810734799445983262) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639370194860933196) (lf 1130533258372415502) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 25840603750411) (lf 878287698908119056) (lf 107764488110136) (lf 25840603750411)) (node (lf 12282388627) (lf 98965710602256) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 123158724870216) (lf 15101206729) (lf 15101206729)) (node (lf 134705544077493) (lf 16846225512) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 819740898585133084) (lf 1153035867104346182) (lf 46731190542357)) (node (lf 864792845495992472) (lf 9371657641756916432920) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 8265096207105371308084) (lf 1827037) (lf 1827037)) (node (lf 141304358772929) (lf 1130512371275055172) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1261038683667218452) (lf 14362894422) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1441187619047702584) (lf 100066027552796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 738675560167014408) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 9002677715489687502856) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 1153018270757289992) (lf 155659)) (node (lf 1279055281468424212) (lf 107214061273134) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 46734412161093) (lf 7084369465202851627036) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 698136016963354636) (lf 16443547845) (lf 16443547845))) (node (node (lf 40133315338247) (lf 3309929) (lf 114359142055956) (lf 40133315338247)) (node (lf 1062952877562298508) (lf 1008922877850550356) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12175328511995280900106) (lf 7896107270340352737310) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17114718383) (lf 1044920335634071572) (lf 17114718383) (lf 17114718383))) (node (node (lf 6420178585566483398790) (lf 1008885487811190800) (lf 135253889826896) (lf 6420178585566483398790)) (node (lf 134702322458773) (lf 7822230214356251344912) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 819750794793762862) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 1130537657895387172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056371) (lf 7084360455804573614104) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 8265105215404137693238) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 1130531063107223622) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1153030365385375752) (lf 1597579)) (node (lf 999903581552459918) (lf 954862087988478004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736550504451858498) (lf 963856087936237596) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 936833944040112140) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609030) (lf 3277173) (lf 127553416003606) (lf 900803498022609030)) (node (lf 131403519221927) (lf 6715299469142098378768) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966988999) (lf 11677564974) (lf 14966988999) (lf 14966988999)) (node (lf 17248690353) (lf 891797948437413910) (lf 17248690353) (lf 17248690353))) (node (node (lf 10035389090457605734408) (lf 819738699561877528) (lf 7674638259462424887334) (lf 10035389090457605734408)) (node (lf 93696104730989123407855638) (lf 954842291477512208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 963865983540887598) (lf 14967038103) (lf 14967038103)) (node (lf 2105529) (lf 1107976778201088038) (lf 2105529) (lf 2105529))) (node (node (lf 84022336846697872777953286) (lf 954849988058832926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058205) (lf 8265006119719660945432) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 9371909865326282195008) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211543) (lf 1130533264412213352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 114358605185036) (lf 10000343173)) (node (lf 1026919682161262724) (lf 1144021519950659638) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874311) (lf 139648580960286) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 738675560569667598) (lf 1908967) (lf 1908967))) (node (node (lf 86321394720907) (lf 3506557) (lf 114360350015526) (lf 86321394720907)) (node (lf 12953460911) (lf 9371648630159615164432) (lf 12953460911) (lf 12953460911)) (node (lf 1071978770662473870) (lf 117659958689846) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852679253) (lf 12349300792) (lf 7852679253) (lf 7852679253))) (node (node (lf 3422740499) (lf 711654507528044572) (lf 8560181064089500958776) (lf 3422740499)) (node (lf 35737953542169) (lf 8264843990133075312664) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101239449) (lf 7822284277342989189172) (lf 15101239449) (lf 15101239449)) (node (lf 1720444884026638398) (lf 882806692436803640) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114341567) (lf 6420178592157042720796) (lf 17114341567) (lf 17114341567)) (node (lf 876611) (lf 9371954912317672259668) (lf 876611) (lf 876611)) (node (lf 3473695) (lf 6493893499862860808200) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 7674593210272011567118) (lf 4764852231)) (node (lf 1433771) (lf 954873083104755784) (lf 1433771) (lf 1433771)) (node (lf 114912455614601) (lf 9371756724247253647390) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324271) (lf 1107970730014720014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961448981879698046982) (lf 13087408144) (lf 17181376568) (lf 9961448981879698046982)) (node (lf 1482805) (lf 9664299024) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 15033172044) (lf 7718232147) (lf 7718232147)) (node (lf 69826975260727) (lf 16846274670) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46732801187861) (lf 878307490923020316) (lf 1153052360450097232) (lf 46732801187861)) (node (lf 499739) (lf 105563317338136) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 9371954894725486215220) (lf 1810587) (lf 1810587)) (node (lf 17248821441) (lf 1044942876092203076) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893333) (lf 15033983072) (lf 10268893333) (lf 10268893333)) (node (lf 869299194305118384) (lf 116558702215196) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 1130504670667014152) (lf 7315726437) (lf 7315726437)) (node (lf 3178801) (lf 7674521149379438624776) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8560117987306438590472) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 1008913530592428078) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926090784102505085681668) (lf 7896026204447548293148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 3244397) (lf 17181081620) (lf 9740205138888510980100)) (node (lf 26941189349391) (lf 1008923970718318627) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 1008893184392658974) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248936169) (lf 1130534358286712852) (lf 17248936169) (lf 17248936169))) (node (node (lf 44531361898509) (lf 734172511369134104) (lf 135255500439656) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 819734302119346192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 9371765740242601426990) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105591) (lf 1130511269750145062) (lf 2105591) (lf 2105591))) (node (node (lf 7822230218758660702340) (lf 878297595452440606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150015983770) (lf 7896017195049270280216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 7822320312737077985344) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 1130538759688732742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3211591) (lf 8781695088973470040072) (lf 1089541)) (node (lf 319523) (lf 1144013269854748707) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 8265105201110486532124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 1130533258238197772) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3252619) (lf 7674728322658879438870) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 7895891089861657165840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988943) (lf 139649654702126) (lf 14966988943) (lf 14966988943)) (node (lf 1153052362329948336) (lf 1130531059885998102) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 97316511015049) (lf 864774695835664408) (lf 7674674293757002055728) (lf 97316511015049)) (node (lf 135802102669479) (lf 9371909838938003128336) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9371900848231422787630) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 882802294390292528) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301511) (lf 963857187447791646) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592303) (lf 7896107267041817853976) (lf 4362592303) (lf 4362592303)) (node (lf 23623114832) (lf 1144024264971223112) (lf 23623114832) (lf 23623114832)) (node (lf 3408153) (lf 140754334580840) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 7674584201973245181964) (lf 11074117765)) (node (lf 10847144912193109418018) (lf 105558217089088) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 783713201681711134) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 828747553117241358) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940485) (lf 3408255) (lf 101166881374256) (lf 9731940485)) (node (lf 1450129) (lf 6715326490739862650896) (lf 1450129) (lf 1450129)) (node (lf 53331750395921) (lf 12885524544) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 16845930564) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 10469531676) (lf 8781541999571487998020) (lf 12013723795)) (node (lf 12416639157) (lf 6641539518842936737816) (lf 12416639157) (lf 12416639157)) (node (lf 1843401) (lf 900818886621462580) (lf 1843401) (lf 1843401)) (node (lf 9445881521099733975230) (lf 936849887965347896) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7896026205551422750854) (lf 13423108168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 7379409283991684235292) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 698134917183275016) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8559928836122088685576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 1153018271159943182) (lf 79187223900077411688054791)) (node (lf 15772016811) (lf 116553870311459) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 7822239229252087496734) (lf 14027399365) (lf 14027399365)) (node (lf 17114718443) (lf 9932333076) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365063) (lf 819734301515366416) (lf 129755526299716) (lf 87420906365063)) (node (lf 31339638464533) (lf 139647641436176) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 123159664394326) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390070) (lf 2097307) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99516071190675) (lf 85767007789084) (lf 99516071190675) (lf 99516071190675)) (node (lf 11584834534455200006170) (lf 117657945423896) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 7896071254737473241142) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847))) (node (node (lf 10268876937) (lf 17047249022) (lf 10268876937) (lf 10268876937)) (node (lf 1153027620231119024) (lf 6715398554930970476572) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 1130512367248523272) (lf 7852630117) (lf 7852630117)) (node (lf 3195187) (lf 107761266884616) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 8560172030501967134728) (lf 1335429)) (node (lf 10551816850382935736334) (lf 878301994975412276) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907571875973) (lf 864776895462899740) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 747682759690207244) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 3211631) (lf 8560172037099036901396) (lf 84122371432583)) (node (lf 61026184060943) (lf 1144031961552699459) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 9371900839435329765406) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248936113) (lf 10403102742) (lf 17248936113) (lf 17248936113))) (node (node (lf 26939175837705) (lf 878288798956634136) (lf 135255903092846) (lf 26939175837705)) (node (lf 31339772796951) (lf 7379562399781945344016) (lf 31339772796951) (lf 31339772796951)) (node (lf 65427317907527) (lf 7896071250339426730030) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248985321) (lf 1130517866820010022) (lf 17248985321) (lf 17248985321))) (node (node (lf 17044108140551) (lf 878301993499017246) (lf 17044108140551) (lf 17044108140551)) (node (lf 532541) (lf 7379517368183718068248) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 954868679756578880) (lf 15101321375) (lf 15101321375)) (node (lf 3375377) (lf 1130533262801600592) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 1153055654153191432) (lf 4630585349)) (node (lf 1368227) (lf 864791188510081078) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 98966650126366) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 1130537656284774412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3449251) (lf 1153049058022850582) (lf 11476787339)) (node (lf 1450033) (lf 85771570872336) (lf 1450033) (lf 1450033)) (node (lf 16040681615) (lf 12080218164) (lf 16040681615) (lf 16040681615)) (node (lf 7852679219) (lf 140754333909014) (lf 7852679219) (lf 7852679219))) (node (node (lf 114910844559497) (lf 107212584878104) (lf 8781587024572645507120) (lf 114910844559497)) (node (lf 9076653869361651925142) (lf 6420169582758764707864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150857) (lf 7084369478396991160372) (lf 14430150857) (lf 14430150857)) (node (lf 25502318652) (lf 936845489918836784) (lf 25502318652) (lf 25502318652))) (node (node (lf 100615985488019) (lf 1144003926154002462) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 1143997876692156440) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 963886874261880908) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 1130538762373087342) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 91268994875406) (lf 13221798021)) (node (lf 127005875364007) (lf 954868679756505152) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101424440460528091144) (lf 9371729702649489375262) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9224444023324234301610) (lf 1130512367651176462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3539327) (lf 127555160834096) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 7822131135164449013776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027399313) (lf 139650862661696) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 13959913552) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15944596496403) (lf 810737553593761820) (lf 8781695121958818873412) (lf 15944596496403)) (node (lf 106115288703129) (lf 711652309108768792) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 954862082686812212) (lf 778323) (lf 778323)) (node (lf 17249067233) (lf 1071957876786708536) (lf 17249067233) (lf 17249067233))) (node (node (lf 31337759301641) (lf 1597516) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 8264852999531353325596) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1130484879457419272) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 7231790284410349322248) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 8781587005880947834894) (lf 13355786375)) (node (lf 11879620749) (lf 123156241842252) (lf 11879620749) (lf 11879620749)) (node (lf 13490495625) (lf 7379562407478526738462) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 747682760227078164) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 900799095143686160) (lf 127556637229126) (lf 11745239183)) (node (lf 93089501971846011145191444) (lf 783705505100316688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 7084360467899201519662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 828752501791981604) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 963856087935901724) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548443) (lf 6715398552731947221016) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 7896107283534492270646) (lf 2056395) (lf 2056395)) (node (lf 3326211) (lf 1130538759554515012) (lf 3326211) (lf 3326211))) (node (node (lf 237595) (lf 864786790262095907) (lf 237595) (lf 237595)) (node (lf 581699) (lf 7895990175650529263644) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130531058946473992) (lf 7852564517) (lf 7852564517)) (node (lf 3424565) (lf 135249057988616) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 7305703361494888349704) (lf 286725)) (node (lf 1269899) (lf 900827139535339566) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 7896017197248293535772) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1130538755527983112) (lf 16443613413) (lf 16443613413))) (node (node (lf 13355901063) (lf 3211625) (lf 101165002326036) (lf 13355901063)) (node (lf 1062952877965000868) (lf 963886881576763476) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1663051) (lf 9371810767442782191646) (lf 1663051) (lf 1663051)) (node (lf 17114718443) (lf 1130512368053829652) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 954842291477176336) (lf 129756331606096) (lf 10671480967)) (node (lf 101716973625493) (lf 7084360451406527102992) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531270608053633044) (lf 9371756733043346669614) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 1044925283906158628) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 1144000075715338268) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 7895990173451506008088) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1008906378532192310) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 1130517868967493702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3178821) (lf 8560181037701221892104) (lf 1597575)) (node (lf 855771350710796430) (lf 900827139937992756) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276495052932) (lf 900805692481929244) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 882790748511567884) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 101165136543766) (lf 7379382255801213173892)) (node (lf 97318524510375) (lf 83572547584016) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415751) (lf 100067235512366) (lf 14027415751) (lf 14027415751)) (node (lf 17248919729) (lf 1130504671606538262) (lf 17248919729) (lf 17248919729))) (node (node (lf 10035389073414974177288) (lf 810737553325326360) (lf 8781397866791225835556) (lf 10035389073414974177288)) (node (lf 65424633159703) (lf 7822320286348798918672) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134471) (lf 8265042160611307880494) (lf 14430134471) (lf 14430134471)) (node (lf 2007225) (lf 1130534359494672422) (lf 2007225) (lf 2007225))) (node (node (lf 47830836371475) (lf 86866519416862) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581245) (lf 864774696439644184) (lf 1581245) (lf 1581245)) (node (lf 1826975) (lf 8265096213702441074752) (lf 1826975) (lf 1826975)) (node (lf 3195157) (lf 1130538760359821392) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 96766418878476) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 1008906378532012067) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453701) (lf 116558836432926) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1130485979371716622) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143965709) (lf 3416479) (lf 96768163708966) (lf 42333143965709)) (node (lf 11879702673) (lf 7379400270195359711248) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074081079438) (lf 105565330604086) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16309182643) (lf 16845684774) (lf 16309182643) (lf 16309182643))) (node (node (lf 936845489248256136) (lf 1144003925751349272) (lf 7305793459875714990136) (lf 936845489248256136)) (node (lf 35737953558581) (lf 702645109854011416) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761433) (lf 9371765743541136310324) (lf 1761433) (lf 1761433)) (node (lf 69826975227967) (lf 1071953478740197424) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 118209782210711) (lf 12080930868) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 9371909843336049639448) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1144037459110920268) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 6493884492663606050824) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3440987) (lf 130851414065166) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 1144021520621748288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 7822230222052832739358) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941739) (lf 1071941932995690510) (lf 1941739) (lf 1941739))) (node (node (lf 25840603750407) (lf 711647910458277904) (lf 114361557975096) (lf 25840603750407)) (node (lf 16308953267) (lf 100065222246416) (lf 16308953267) (lf 16308953267)) (node (lf 14027399313) (lf 139651399532616) (lf 14027399313) (lf 14027399313)) (node (lf 1103514964915290292) (lf 15838961772) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 878301993364799516) (lf 9003056051943247773766) (lf 46732801155093)) (node (lf 516157) (lf 95667712540696) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9371900851529957670964) (lf 1810643) (lf 1810643)) (node (lf 2105569) (lf 936856480001851419) (lf 2105569) (lf 2105569))) (node (node (lf 1261038683667218440) (lf 15033172003) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1441187619047702576) (lf 105563585773596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 1130493675550572552) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 9076464691784659927048) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 7231952413996934955016) (lf 286731)) (node (lf 1279055281468424204) (lf 954858784151683107) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 55531042086981) (lf 7379517370382741323804) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 698139315498287116) (lf 16443547813) (lf 16443547813))) (node (node (lf 40133852274697) (lf 3342697) (lf 127553281785876) (lf 40133852274697)) (node (lf 1062952877964951692) (lf 1144030864524427348) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1925323) (lf 9371846796239801221150) (lf 1925323) (lf 1925323)) (node (lf 16040960233) (lf 1130531059751780372) (lf 16040960233) (lf 16040960233))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 17181573200) (lf 1187857)) (node (lf 6936804533563976614036) (lf 8264952072126085890064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832804037) (lf 7822239238048180518958) (lf 14832804037) (lf 14832804037)) (node (lf 9372058511608756486326) (lf 1107975678689460260) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6641530511650192507012) (lf 10603749406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1400987) (lf 7379508360984463310872) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 9371909859828724056118) (lf 8523620447) (lf 8523620447)) (node (lf 3260681) (lf 1130533262130511942) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3293509) (lf 8560226073697495678984) (lf 1335443)) (node (lf 8191210140077751713934) (lf 963877534721294388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027664485213765386246) (lf 1144000075715411996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 1130517865075179532) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609028) (lf 3162487) (lf 135249997512726) (lf 900803498022609028)) (node (lf 105015105872015) (lf 7084234350616960499728) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730823) (lf 116559910174766) (lf 16040730823) (lf 16040730823)) (node (lf 1153052362330144976) (lf 1130512368188047382) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 79724190736521) (lf 878301993096364056) (lf 1153018272770555942) (lf 79724190736521)) (node (lf 101717107957927) (lf 1143993478645645328) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650887) (lf 1008901980485681198) (lf 16577650887) (lf 16577650887)) (node (lf 1908921) (lf 140748629696550) (lf 1908921) (lf 1908921))) (node (node (lf 84023517546404981246148614) (lf 954870333990141982) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548445) (lf 9371810764144247308312) (lf 1548445) (lf 1548445)) (node (lf 193520556818512) (lf 9371954901322555981888) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227927) (lf 1071984265065775208) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 127552744914956) (lf 11074084997)) (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 6715398556030482104350) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 747682759824424974) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731940491) (lf 3539325) (lf 130853024677926) (lf 9731940491)) (node (lf 11879702673) (lf 86871082516496) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 123157516910646) (lf 1712209) (lf 1712209)) (node (lf 7852679221) (lf 16845832248) (lf 7852679221) (lf 7852679221))) (node (node (lf 5570224147) (lf 878288799225069596) (lf 8560226100085774745656) (lf 5570224147)) (node (lf 1405154423445291032) (lf 9371648634557661675544) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1745097) (lf 7896071253637961613364) (lf 1745097) (lf 1745097)) (node (lf 14093884494345342271550) (lf 1130511270958104632) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7896026205551489900690) (lf 12886237248) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819292335) (lf 6641539521041959993372) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 9371954913417183887446) (lf 942147) (lf 942147)) (node (lf 3490079) (lf 7231763262812585050120) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 1153012773601722382) (lf 2617434119)) (node (lf 1400971) (lf 954873085252239432) (lf 1400971) (lf 1400971)) (node (lf 15638012103) (lf 7084369466302363254814) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 1130538755930636302) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 87420906365067) (lf 783705503086960656) (lf 108864805060676) (lf 87420906365067)) (node (lf 31339638579221) (lf 116557896908816) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438002440724053245970) (lf 17046683724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975162455) (lf 16846323828) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 83417800140907063963435012) (lf 900805692213452828) (lf 1153055658985029712) (lf 83417800140907063963435012)) (node (lf 516147) (lf 109961363914776) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 7379562420672666271798) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1130531062973005892) (lf 3162371) (lf 3162371))) (node (node (lf 10268893321) (lf 17046683683) (lf 10268893321) (lf 10268893321)) (node (lf 9445602264933595545776) (lf 117658213859356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852597349) (lf 882790748243132424) (lf 7852597349) (lf 7852597349)) (node (lf 3211569) (lf 8559964864919107715080) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1153022668803866632) (lf 1106053)) (node (lf 990895282651873420) (lf 1144009973803499566) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681079912863791333380) (lf 8264961085922410414108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 10403020812) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205143286557491204) (lf 3309933) (lf 7674674278363839266836) (lf 9740205143286557491204)) (node (lf 61026184060971) (lf 1008923970718318659) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551710733) (lf 1144001175227039774) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927441) (lf 1130537656821645332) (lf 16040927441) (lf 16040927441))) (node (node (lf 26939175854089) (lf 702645109250031640) (lf 17181769832) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 7822239221555506102288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 7379562416274619760686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023657) (lf 891803996086911014) (lf 2023657) (lf 2023657))) (node (node (lf 7822230220957885309060) (lf 810734798842003486) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548349) (lf 8264952076524132401176) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 7896107289032050409536) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 140754334302278) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3227975) (lf 9003056017858387312648) (lf 872488965)) (node (lf 352291) (lf 1144013269854871604) (lf 352291) (lf 352291)) (node (lf 14430052551) (lf 9371909845535072895004) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 1071941932861472780) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033287691) (lf 3277175) (lf 8560172038198548529174) (lf 5033287691)) (node (lf 8781442908838841073806) (lf 8264825971336519286800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730767) (lf 100067638165556) (lf 16040730767) (lf 16040730767)) (node (lf 1153052362061512880) (lf 1130533258909286422) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 114908697059465) (lf 878307490654584856) (lf 7305793455477668479024) (lf 114908697059465)) (node (lf 135801968320663) (lf 9371954874934276915216) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 8265105211006091182126) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1130511270421233712) (lf 2056427) (lf 2056427))) (node (node (lf 100615985504407) (lf 963877533244899358) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362592287) (lf 9371846792941266337816) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 8265096218100487585864) (lf 15101321425) (lf 15101321425)) (node (lf 3424537) (lf 1130534364192292972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 6789194529629104635916) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 107215269232704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 7822203200455068467230) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 882790748645785614) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 3441023) (lf 107763951239216) (lf 10537279629)) (node (lf 12953460881) (lf 7084261372214724771856) (lf 12953460881) (lf 12953460881)) (node (lf 53331750363153) (lf 116561118134336) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 13288128539) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161207443) (lf 13087506460) (lf 1153030369411907652) (lf 14161207443)) (node (lf 106115288719513) (lf 6715326495137909162008) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843353) (lf 7822320306140008218676) (lf 1843353) (lf 1843353)) (node (lf 9445881521099197104318) (lf 1130517868027969592) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1253401) (lf 13422362691) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 711654508132024348) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1130480481410842632) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1152999579059339272) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 7305793436785970806798) (lf 9597689991)) (node (lf 11879669925) (lf 116561319460940) (lf 11879669925) (lf 11879669925)) (node (lf 128107132035269) (lf 7896026205547059920926) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958123) (lf 16845537300) (lf 1958123) (lf 1958123))) (node (node (lf 9731956871) (lf 864770297587589136) (lf 135253084520516) (lf 9731956871)) (node (lf 64325255864357) (lf 6641611572038928285712) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 139652339056726) (lf 16309215443) (lf 16309215443)) (node (lf 13798700558169410289718) (lf 2097403) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339626131) (lf 107212853313564) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 123155503644696) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 8265006136212335362102) (lf 1728715) (lf 1728715)) (node (lf 3227907) (lf 1098986071620747332) (lf 3227907) (lf 3227907))) (node (node (lf 12416393365) (lf 810743601377476654) (lf 12416393365) (lf 12416393365)) (node (lf 1153027620096901296) (lf 7084333436405832597532) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693637) (lf 936833943771676680) (lf 7315693637) (lf 7315693637)) (node (lf 3277107) (lf 108860778528776) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 8707745983091911983112) (lf 1597573)) (node (lf 10551960965571011592206) (lf 864790095440904244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026937276696404162) (lf 7822284264148849655836) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 1130494775330652172) (lf 7986864231) (lf 7986864231))) (node (node (lf 110510650499207) (lf 3244399) (lf 7674737328758622568468) (lf 110510650499207)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 8265105202209998159902) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040730801) (lf 16845553686) (lf 16040730801) (lf 16040730801))) (node (node (lf 44531361882121) (lf 10939990040) (lf 17181818990) (lf 44531361882121)) (node (lf 31339772698647) (lf 864770298393133072) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 8265006131814288850990) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 1044926383417786406) (lf 2105589) (lf 2105589))) (node (node (lf 30238650343447) (lf 864780749256523806) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 819738700165857304) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 963875879145537600) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 1071971070926241872) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1153056753664835592) (lf 1409392645)) (node (lf 1400995) (lf 900827140072210486) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 100066161770526) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 1107970729880502284) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 91270471270436) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 6420169578360718196752) (lf 35737416622097) (lf 35737416622097)) (node (lf 14966907023) (lf 116560312827956) (lf 14966907023) (lf 14966907023)) (node (lf 7986896979) (lf 11006148635) (lf 7986896979) (lf 7986896979))) (node (node (lf 792713258540826760) (lf 954852741401444376) (lf 9076734929752535203888) (lf 792713258540826760)) (node (lf 9076626847213796245654) (lf 6641530511643681980440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761493) (lf 7379517383576880857140) (lf 1761493) (lf 1761493)) (node (lf 25502253116) (lf 1130517867491098672) (lf 25502253116) (lf 25502253116))) (node (node (lf 118208171532435) (lf 1144001175226966046) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 7896161310237346398232) (lf 8523341879) (lf 8523341879)) (node (lf 17248821457) (lf 1008922871206674508) (lf 17248821457) (lf 17248821457)) (node (lf 3440925) (lf 140754334629998) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3424599) (lf 96766553096206) (lf 1105927)) (node (lf 819750800901554310) (lf 954870336271843392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101532530700077006856) (lf 6715425577628246376478) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1941613) (lf 936833944174329870) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204107) (lf 107212047671312) (lf 130853695766576) (lf 17043571204107)) (node (lf 12282405043) (lf 8264852992934283558928) (lf 12282405043) (lf 12282405043)) (node (lf 1843409) (lf 13422395464) (lf 1843409) (lf 1843409)) (node (lf 16443547861) (lf 16846028880) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465171) (lf 810733699330375708) (lf 1153049061109858372) (lf 29139004465171)) (node (lf 12953526453) (lf 7822131139562495524888) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 963869282075770932) (lf 778267) (lf 778267)) (node (lf 17249067201) (lf 1130537659237564472) (lf 17249067201) (lf 17249067201))) (node (node (lf 31337759285257) (lf 14228414548) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356228145) (lf 9371657643955939688476) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 1130485978969063432) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 7305577260705321746440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3260771) (lf 1153035863346249742) (lf 10134610055)) (node (lf 15906250917) (lf 123158389325900) (lf 15906250917) (lf 15906250917)) (node (lf 128106595131529) (lf 864777994974527518) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 1130504671472320532) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 900827137522073616) (lf 134153707094086) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7822203192758487072784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 7379508373079091216430) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1130504672546062372) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339658901) (lf 963856087936163868) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056381) (lf 7084333434206809341976) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 8265042165009354391606) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 140750642962500) (lf 3350935) (lf 3350935))) (node (node (lf 253979) (lf 878307492130979886) (lf 253979) (lf 253979)) (node (lf 614467) (lf 8264925057125391384604) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130533257969762312) (lf 6778560549) (lf 6778560549)) (node (lf 3522869) (lf 17180983304) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 7674638242969750470664) (lf 548869)) (node (lf 1286173) (lf 95662612267043) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8264952078723155656732) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 140747891343368) (lf 15906676933) (lf 15906676933))) (node (node (lf 13356032135) (lf 3228009) (lf 107762072190996) (lf 13356032135)) (node (lf 1062946280492531852) (lf 1008922871206674467) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 7181279307) (lf 900806791993557022) (lf 7181279307) (lf 7181279307)) (node (lf 17114718439) (lf 936833944576983060) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 954870333050617872) (lf 130855843250256) (lf 11745222791)) (node (lf 134702591025317) (lf 7379508356586416799760) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531287650685304852) (lf 7084369475098456277038) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577650871) (lf 1071946881670430756) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 1144021518205829148) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466539) (lf 8264925054926368129048) (lf 1466539) (lf 1466539)) (node (lf 123160135106716) (lf 1144014369366573110) (lf 123160135106716) (lf 123160135106716)) (node (lf 3358983) (lf 1044943972181000219) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1204363) (lf 3195205) (lf 8707754990291166740488) (lf 1204363)) (node (lf 999886538786652302) (lf 98961147199523) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 7822320292945868685340) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130511268005314572) (lf 6912794663) (lf 6912794663))) (node (node (lf 900799099506311300) (lf 3482023) (lf 107762206408726) (lf 900799099506311300)) (node (lf 105015240155303) (lf 6420151563962208682000) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730827) (lf 105564793733166) (lf 16040730827) (lf 16040730827)) (node (lf 17248886993) (lf 882790749182656534) (lf 17248886993) (lf 17248886993))) (node (node (lf 10035389090457605750796) (lf 810731500307120152) (lf 1153012775078117412) (lf 10035389090457605750796)) (node (lf 93694038668630720082395158) (lf 8265042144118633463824) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 9371846805035894243374) (lf 14430134423) (lf 14430134423)) (node (lf 2105577) (lf 1098969578946330662) (lf 2105577) (lf 2105577))) (node (node (lf 47830836371463) (lf 107212987531294) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953559197) (lf 7822284261949826400280) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 9371900858127027437632) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 140751448268880) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 101164465455116) (lf 4630814725)) (node (lf 12148056197) (lf 1008906378532118582) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 117658348077086) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266056) (lf 10403037198) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 42333143932933) (lf 3441021) (lf 101166210285606) (lf 42333143932933)) (node (lf 1450159) (lf 7822122127965194256400) (lf 1450159) (lf 1450159)) (node (lf 1071978771065159822) (lf 109963377180726) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9224480056519836713138) (lf 11812429872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936845489248239752) (lf 1144021517937393688) (lf 7674728341350577111096) (lf 936845489248239752)) (node (lf 31339772813337) (lf 7822122132363240767512) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101239497) (lf 7379562419573154644020) (lf 15101239497) (lf 15101239497)) (node (lf 1720444884563640382) (lf 1130538758212337712) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782145159) (lf 13087703092) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575599) (lf 9371954879332323426328) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 8265105231896812109908) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 7674476113383164837896) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 135249460641806) (lf 1543626759)) (node (lf 1400875) (lf 109956263641155) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 7896017198347805163550) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 1130534357884059662) (lf 1941733) (lf 1941733))) (node (node (lf 81604190059559036492267526) (lf 878288798419763216) (lf 127555697705016) (lf 81604190059559036492267526)) (node (lf 16308920467) (lf 105562780467216) (lf 16308920467) (lf 16308920467)) (node (lf 15101206673) (lf 14227767372) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 16846258284) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 864780749122306076) (lf 1153049061244076102) (lf 29139004465157)) (node (lf 499763) (lf 98966247473176) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 8265105214304626065460) (lf 1810635) (lf 1810635)) (node (lf 2105537) (lf 936856485035114564) (lf 2105537) (lf 2105537))) (node (node (lf 1261038683667202056) (lf 15033720928) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1441187619047669808) (lf 109961632350236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 1130494775062216712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 82472499068936) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7305739390291907379208) (lf 286739)) (node (lf 846763051944411276) (lf 1008901980485435427) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412128261) (lf 819740899189112860) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1130484879725854732) (lf 15369543845) (lf 15369543845))) (node (node (lf 9739988966106397196292) (lf 3178861) (lf 134150351650836) (lf 9739988966106397196292)) (node (lf 1433647) (lf 1144030862041055299) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 954849988058906654) (lf 1663115) (lf 1663115)) (node (lf 17248936173) (lf 1130533258775068692) (lf 17248936173) (lf 17248936173))) (node (node (lf 9346855575561) (lf 1143993478645571600) (lf 129757942218856) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 9371756716550672252944) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 7896026214343152943150) (lf 16443416773) (lf 16443416773)) (node (lf 2023669) (lf 792724804284579878) (lf 2023669) (lf 2023669))) (node (node (lf 7822122132367603810436) (lf 13087522846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056363) (lf 810731500911099928) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 9371954895824997842998) (lf 6510338079) (lf 6510338079)) (node (lf 3293449) (lf 1071965573368102982) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1153035862943596552) (lf 1597587)) (node (lf 1335331) (lf 1008905279020490804) (lf 1335331) (lf 1335331)) (node (lf 12027736542807803314182) (lf 8265096193911231774748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 1044920335097200652) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3211639) (lf 17181098006) (lf 1138699)) (node (lf 131403384938639) (lf 684626313297985552) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027382927) (lf 117659421818926) (lf 14027382927) (lf 14027382927)) (node (lf 1153052362330144944) (lf 936833944711200790) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 97316511015053) (lf 864774695634100248) (lf 8781587019075087368230) (lf 97316511015053)) (node (lf 105015777091751) (lf 8265096187314162008080) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 1144009971320061998) (lf 14430036119) (lf 14430036119)) (node (lf 1153056760913526968) (lf 140754334040102) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 87421443301523) (lf 963857187447529502) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564735) (lf 900803493458673688) (lf 1564735) (lf 1564735)) (node (lf 23623114846) (lf 954873077803089992) (lf 23623114846) (lf 23623114846)) (node (lf 3293463) (lf 1130534363923857512) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 129751768203276) (lf 13221568645)) (node (lf 56628003266567) (lf 900825483422752832) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729259986953) (lf 7084333437505344225310) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 1130494775464869902) (lf 1908965) (lf 1908965))) (node (node (lf 10537246859) (lf 3359103) (lf 135251071254566) (lf 10537246859)) (node (lf 12953460881) (lf 6420178585559972954128) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 139650191573046) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852564565) (lf 13153894427) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 10469269532) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 106115288719541) (lf 86871619387416) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295834777) (lf 8265006135112823734324) (lf 14295834777) (lf 14295834777)) (node (lf 9445881521099734106334) (lf 891813891691561016) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7896026202252887867526) (lf 13087801408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292319) (lf 6715326497336932417564) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 137997836312584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 7305550239107557474312) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 6789194530728616263694) (lf 4764917767)) (node (lf 1925291) (lf 963880284506996808) (lf 1925291) (lf 1925291)) (node (lf 13490512009) (lf 7379517371482252951582) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740300103782) (lf 140754333843470) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 96216999387275) (lf 783715955024183312) (lf 114362363281476) (lf 96216999387275)) (node (lf 64325255864371) (lf 117657408552976) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430150867) (lf 123159530176596) (lf 14430150867) (lf 14430150867)) (node (lf 69826975162423) (lf 16510050422) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 83418980840614172431630340) (lf 900827138327379996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516123) (lf 10201169944) (lf 516123) (lf 516123)) (node (lf 1827019) (lf 864791189114060854) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1130533261996294212) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 17046986878) (lf 12416393367) (lf 12416393367)) (node (lf 1153027620231151800) (lf 123155772080156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130511267736879112) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 96766150443016) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 7305793433487435923464) (lf 1138821)) (node (lf 8117414155484147122316) (lf 1144009971319988270) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 9371765730346996776988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 16845471756) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205143287027277830) (lf 3342701) (lf 7305793440084505690132) (lf 9740205143287027277830)) (node (lf 26941189316623) (lf 1008923977362178134) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 7896161313535881281566) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927409) (lf 140754333892628) (lf 16040927409) (lf 16040927409))) (node (node (lf 44531361898505) (lf 734173610880778264) (lf 135255768875116) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 8264961079325340647440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 864786791067549742) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 1130512369261789222) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 9371756720948718764056) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 8265042170506912530496) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 1044949473161969744) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 9076842994153359736840) (lf 1409359877)) (node (lf 417827) (lf 1144021519816441908) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 9371954881531346681884) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1130534357749841932) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3309943) (lf 8560226081394077073430) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 9371630615761105649680) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040681671) (lf 105565196386356) (lf 16040681671) (lf 16040681671)) (node (lf 1153051262549885104) (lf 1071941933532561430) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 97316510998665) (lf 900809545872900120) (lf 8560172052492199690288) (lf 97316510998665)) (node (lf 7010591510958326464662) (lf 5829873772398985314328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 9371909855430677545006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852630077) (lf 891809493645049904) (lf 7852630077) (lf 7852630077))) (node (node (lf 118208171548823) (lf 1008895937332641822) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523358271) (lf 954846689524023320) (lf 8523358271) (lf 8523358271)) (node (lf 17248821471) (lf 9371900862525073948744) (lf 17248821471) (lf 17248821471)) (node (lf 3522841) (lf 1130537662727225452) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 7674638245168773726220) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 954868679756480547) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 7895990176750040891422) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 1130511268139532302) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537246853) (lf 3473791) (lf 108863462883376) (lf 10537246853)) (node (lf 1466419) (lf 7379409277394614468624) (lf 1466419) (lf 1466419)) (node (lf 1513254010118275088) (lf 117660629778496) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443662549) (lf 13288824902) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 8560226106682844512324) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7084261376612771282968) (lf 12953526455) (lf 12953526455)) (node (lf 1646745) (lf 8265042163909842763828) (lf 1646745) (lf 1646745)) (node (lf 9408965512754617893054) (lf 1130531062167699512) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13745439023113) (lf 13423370312) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 7822131141761518780444) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 698136016694919176) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 81372987424776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 8560172033800502018062) (lf 10134560903)) (node (lf 11476967565) (lf 117653516156963) (lf 11476967565) (lf 11476967565)) (node (lf 114912455598217) (lf 8264961087021922041886) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943791) (lf 738675560972320788) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938927759) (lf 864770297789153296) (lf 17181474884) (lf 96217938927759)) (node (lf 64325255864341) (lf 6715398548333900709904) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 139653010145376) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 747687708499165220) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670547) (lf 954852741669879836) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 139648178307096) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 9371810780636921724982) (lf 2056403) (lf 2056403)) (node (lf 3260675) (lf 1130537660042870852) (lf 3260675) (lf 3260675))) (node (node (lf 12416393353) (lf 819750793317302307) (lf 12416393353) (lf 12416393353)) (node (lf 1597507) (lf 783712102170083356) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130517864806744072) (lf 7315693605) (lf 7315693605)) (node (lf 3309875) (lf 114358336749576) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 8781532959386884407304) (lf 1138823)) (node (lf 10551960982613777399830) (lf 864790088998453300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 954873085387358340) (lf 7896071240443822080028) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927751) (lf 792718755963994124) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 3260783) (lf 8560226080294565445652) (lf 84122371432581)) (node (lf 61026049810447) (lf 1144037459110920259) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124497688531386436) (lf 9371909846634584522782) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248919785) (lf 738675561106538518) (lf 17248919785) (lf 17248919785))) (node (node (lf 44533509398541) (lf 10201096216) (lf 135256305746036) (lf 44533509398541)) (node (lf 65424767508519) (lf 7822284257551779889168) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672326) (lf 9371810776238875213870) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985273) (lf 1130531060959739942) (lf 17248985273) (lf 17248985273))) (node (node (lf 47830836387863) (lf 864777994370547742) (lf 47830836387863) (lf 47830836387863)) (node (lf 499765) (lf 8264961083723387158552) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 1008911876090331200) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 1130534362313244752) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 78074720927756) (lf 2483134469)) (node (lf 1466531) (lf 954863187500105782) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 105563719991326) (lf 15503777927) (lf 15503777927)) (node (lf 1621353597059760200) (lf 140754333827084) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1155085) (lf 3219847) (lf 107763145932836) (lf 1155085)) (node (lf 167130062790702) (lf 6641530507245635469328) (lf 167130062790702) (lf 167130062790702)) (node (lf 16040648847) (lf 117659824472116) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 11007123492) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 954846689523949592) (lf 1153035865627951152) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 6715317487938654404632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843415) (lf 819754093328646196) (lf 1843415) (lf 1843415)) (node (lf 208914994790460) (lf 1044931880975925296) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782145171) (lf 1144021518340046878) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243487) (lf 8265096191712208519192) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942032) (lf 1144030862041055308) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473693) (lf 1130538762775740532) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 101164599672846) (lf 1006706695)) (node (lf 1035927981531652258) (lf 963875884313002048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455614661) (lf 7084360459103108497438) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742797) (lf 1044920335231418382) (lf 7315742797) (lf 7315742797))) (node (node (lf 17043571204103) (lf 117660831105059) (lf 135251742343216) (lf 17043571204103)) (node (lf 12148170899) (lf 9371657637358869921808) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 116561655005256) (lf 15101206673) (lf 15101206673)) (node (lf 16443547829) (lf 15570108443) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496389) (lf 878300893853155356) (lf 1153055658179723332) (lf 15944596496389)) (node (lf 12416622745) (lf 7895918115857467949080) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 1008905279020564532) (lf 680011) (lf 680011)) (node (lf 17249067233) (lf 891820483057057819) (lf 17249067233) (lf 17249067233))) (node (node (lf 10330428896601853558792) (lf 14228676692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806208975238779568176) (lf 95667980976156) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 10402988040) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 7674512142180183867400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 1153055654555844622) (lf 11208351879)) (node (lf 15906250893) (lf 139648916504652) (lf 15906250893) (lf 15906250893)) (node (lf 14027399305) (lf 7822284265248361283614) (lf 14027399305) (lf 14027399305)) (node (lf 2089199) (lf 882790749048438804) (lf 2089199) (lf 2089199))) (node (node (lf 10671480971) (lf 79169937760272) (lf 135253218738246) (lf 10671480971)) (node (lf 101716973740197) (lf 8264925050528321617936) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 810743595539005486) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783959) (lf 882795697320525860) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525703317) (lf 963877533110681628) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564851) (lf 7379481339386699038744) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9371846809433940754486) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 140754334285892) (lf 3416479) (lf 3416479))) (node (node (lf 1286299) (lf 900815587817930787) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 9371729701549977747484) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1071941932593037320) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 1153012773199069192) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c12b447988f2108a936c23303b60c749368096a59f0a5c12a52cd80a248aa965c1f701554b261eb85a70a45223644687e2a54f0c7417b8807254d4b1e288818ea58b219c3f052c38bd61912295c52b0a4e15fa960c645257f48f444152bd85320952923c40308ca491a95dc60b0a1e49228cbc401232d4ae619292a6911b20544468640a0a700e401a9052a56f188c28e8430a56b4a74032888b012a1e3e433878ea56707b4958c07701510cfe31a807b08810cf619e837f067d48c61189230a54f08cc95352af839e073400c80f901491e5e4598796a55b178c2ec920ca557006400a81c8a55300540e552a78c3601b412b52a5890202aa18bc6ff0e020732189c31706ee0c4a8e7c087239d4a8e26e92a18b2e16fa8ecc5a30cfe1d3a0e8c3d523b107360e88021039948263809208a53f0ed42c79222a53b1864322529b81fe00c294cc3cd066d4a5e0a781ca845308049158228a52b205444652938c8a1dbe3b78882848708c401f8242a523053c0c9528f83120c42946c0b7021546be10091af0afd0fd61e383f4a517158c2b384c084531694114481386e6208c409528986562354401c8bb10051096200860b084a161428983e8a50f0a14146826d01b108ae1e9822a842b07fc10a5285816e0362941c20503fe0362278c4f10d8d4a0611e826d0061495e0329256a4ff0c7c12b527d878e0faa418c7890edf1dbc418842ea4f7008c2f352798c4e10be1fd842e91572284455527785ba0e4a93ac1ed243d49ce1bd838d050549c602c818ea4df08ec31985e6a4db095c935d1930f1149a60aa852709f5499e319807904c1499604987d38fa6498e45f878aa4c3221c3f7c8b30fdd497e321925d84aa496e8c98882a4b322f43f5525787f610bc0499255906222f43c4525388ae112c6f952519eba0bcc74a524f80ea130a926c5032497231c429c8bb10a54926200847b248f013c211524580261f4445e876c91870ecc1f0477f91861dfc921c86b0b5d49061cc83e2882b0fe420a442b87f610aa91fc7d1247b22f4418523b863e331a91cc231048548de03a807b09852ace5598aab03522a8a360c7330d8148d61fc85ef08a21052919c7930fa91b06360857ea4630bcc2f88043048948be119806d063a0954403c34d0fba22f4403522d84d602ec085522b829e063a914c5a707ae1d528ccc3cf2331488e91185ae8e171cc42cf870b0ea5489e0fe83bb033a087a8fec3b323f948962d8922387ca48864388873103d148e100822887eb09ac16182b687e7148c3c087c8832b123439a85a30d0a1d541c0865a8323064400c8194815b0fd41ba83f2815702b400a80aaa43f01dc055477380b2107a3b8c0130ee61dc290ec7310dee1d4c2b686c6a43716c490cc74b242f233c43451b9858646e23dac8bb0f694856300841ca3f7185432350d780ca047408d91fb21f2435c3559100a42717c41215211847609828fdc11d00c2017c8fd90a9095e4162905c23b24151f6e20187daa3f7046c08e806300be01748fd90d920c2432c154920f847618e413051fb80c6017c8fd840300ba18e43ed520d8a5e1102905c33104c548261e88750a40f14b42205205847618bc13051e1801200048f0520385ca0e4a900c2dd067147fe02c8192a3fb0e6c1f24809a3da20223abc7310ead202e450880a84bb08ec12e51fb895e416a8fcc401084947de200823900b600c28fac607083947ce8f886448f4b22fc3d24899910614ce45e88988957129425585330afd39967338e650afd47c68f68884a3df183c02d8420905b219c41651ed917e1f4a8f5c34516cd1f6e297846708811df63be87da817b081405e42a5854e0a941c951e18bde19148e284168f9f12bc25682b68f0b1f3c2d8878510e91f168f087c4a3d319a415b4265847609928f3c153039145de2c19176a3cb042415b51e3875a084a8f0c8d110d1477e0c381770061084e2c28212a3bb12d425f90f8a3b7436482e84af21ad08ae2d28201021208aa8ecc7310b461a2c3aa51d7847618e413251d5874e0fc23c9c8b30f25474e1b08b76905705bc41587a791421e9a449c8b311251ff63c287fca3a322fc41351cf8c72098a8e6c86910b3234442c51cb8f4221aa42fd18910d52176439885e8f031e0442e480590be21cc40251c9905a219c3ec47518e621d428e3c645238b209c45f8884a2f7173c8bd888ea3871fec45d88c6a38309ac15951bf8f82232a8dec0bf0cba46d28ddc8cf118146e61d283eaa36f08f411f8392a36b09ac144519b8762466a8d9d1a307c51eee40c87a1918a1eea3c1c7830f4146c6081822aa35f055411451ad85fa20643fcc8c50ff146ae20284070afd46a62748522a34f0b748d2c26b07520e4a105c1fb0415468e8c48818a3430eac8cfc17d07d146761d983b11a11466e16c832aa33308040da8228a32f182c21151958fa2464e45e87dca323038482e518f91b60f84410c785104121de3b788770b9d1fa645387e8a31b053c018518b840208aa8c4c8c51185461e40b918591a21f128c1c8d90f9b21cc3e648cf91a2233a8c0c0bf051145fe1d183eaa2fb0ea4142517b917a21da8bcc8cf11a2205a8bbc3ad04291f063c187c0a2eb049c3dd88c50f39084e0ff817f04250fa60ff821287cf0fa41b283e6a2e707ec1cc820aa2e307f42c783b5043d45be1a483b107cd) (ReplayFast.packedGroup 6 0x19229c2c883270748f493c52c18c3210bc2f792c0a70349e42f7923d11064a729bfc5ed0c894d36020934ca6fb17e420b4d7b98de322c0ce8d7a98df06840cf8c6ea6f7471420853798a22108a9bbc3cf04594dd61ba83408f2f1e5c0745365809e4d929b9c56f0b7d4dc61d383e8a6df0f24112536d879e08929b5c2df02ad4da602480a6a6cf01e405353658c0210829b1c49919b91e5e3cb8774a6c30aac93346499106191e32485c10c8d4d7e2cd8226a6bb220c31f51978a26465a9adc07b114d4d662d3822ca6af3c04781857ea6ab1694113525ba4b64d3a9a9d34f0bde011444291d1082d4c76034931ca6a3186c12a534f8bde190a9a6c499246920e603588388fc71f8c93c532f8bda1922987c60708414b160a788bea56f15b42ba84c2a56b123c01852af819600c292fc76b0159486e2cd918aa427126402085ef238e48d2108c583042120e693c8627052e1f8e41c87e304a946c6155919b8c664842468c767015923162d283d72315004e3d38012917f072c0e788bd879e22ee2d2918a916b227433848b38c721102453c62d0881228603e92ae9103113c95a487f8c36497a43ec61b265d21ee031930e90e7017c98e4871863e486a433c063259d219603892c490c70fec95b48618462484a10dc1fd043508860fe8220848b08c4122420d83f60832104c1fb041110461fc841088270fe4209441987f21062426c3452335087e0fe821e843b07f410e425184660942218c3fb08610956119825484a708cc129482387a646c2219c3fb08651f0e41187c28f6f208c3db47a390461e8a40ac87310e11dde40a87768ef720543bd4799902a1e623c8c8150f211fce43387f28ef3219c3bc483790ce20da3d7c8670f5d211e45388469077229c41d479f914e1e7a3fdc8bb0ff5203e462880e8fe323143f84843918a210a408c8d1102101ce46880728fff23443ff47f791421fda3c3c8a10f0d212e45088b4891722cc245484991662122276c8bf09d91fd645f87f48fcf22fc3f34269917e09a23f2c8bd0fc91db645e876c8b9f22042e7484190fe173a41fc87d0b9d20f643d85ce8ac321942b0481190c21582407c8630ac113b642584ec8fef2134276448b907e122a3fac83d09151fce420848a86e720441b947f1901e0dca16dc7f705b51f9e3f982da8fcb1fc416d47878fea0b6a134c7e504d11dde3f3826880e71e1c03940138eee004a3bac77500251db63b680128ef31de4009477b8ef6004a92cc1ff24b14b9e03592e6a55b021495652a583ee4a92968c07125a1499e11d926689e31ccc2785269880e49a28ecc73123b149e603892788ee710043b951b9878e46e28fac40123e948562009214a417020c90547db810a1f6a8bbc1ff22ed055e10181568d8f1ccc363474f8e621d3a3a9c7310ea51d56398875484bf08ec12f420f83fe083a108c1ff0421085e0ff8216849708e4125441f8802107a32dc7350cb51106201844085d308fc17444fb880e13ea113c201044d08b6100822c844b0804112534b87421cea210c40108411076200841ca5c318d4970470b87a21c2a914c7312451475e04391d6a3df10048f75349870e0e0419c521f8266487a9a3c1af00610a36076803084af186c119932d04ad098603c823b05520982143c28706f20a329a2c567098d4d0e34186b0a68304cc965533f8d061ad219fc46f080614b419f533d8ac6159c261533b8c0e4bca8d3c3cd234d1f8e40a87e2a67307cc0259330865b0cb41c9533782164a3405d86a50515497611991fb0532497292fc2330532497a99ac04f08f64aca999c6190edd4cc603c80a8a65f0264996d25b0c894cae2ba8536866708ec199863704bd098e11d826304c20cb415252d984764b62994c503264f21ac428c8c510a14c963dd83de882f0fe420b53238466095a418c61910614c860878092a63f186421751cf8476473a95ec2332579473e19891cea63b186c96740b9817215fa98dc5ef2633185432152d98c6e4b6298bd1c525394a563c892950c854c5694a8790a62749ac047520d810a4832988c4bd0afd4b8620180850a6a110243cc6530ce2173c44d88bf10f1002e00580e8a437018c97048b9916a228444f4891876e1ec62c6921a801f187432986f5115e22e445f881510f21ec42e7800f0359132645f8890898b13142b784c8a61f0c7c40380988f2b22f43ca489d91662272986c5f5093a4bba985c7dd05814be60f992f8a61319c43f18815114911e6300851108f12036468880d06e54c1e1e5876107e14b3e11992ce885b0fec216530583e64c0e02580a4a60308ec8e752e18c4a026435c86f525c21f8a97fc70706794bf60f480a8a5f70e9414152f9809602a2211c40108454bde21792f581d21e5c41a52598b0a08423eed2590fb91ea645e87a8a5e7100402a8420a5e30a3c338409984660262977c6530cc54bb60a481aca41b18b4201846d24194bae2ed85dd00614b161fd8325256e4b449628836a5d3100c2ff805508c61082903c4030c5611b490352e78c3e10ba972c6f70bcd4b8e2e09256a5c3205445c52df917e21e42e752dd8476098a96dc6f5115222b645e88aca4ff08cc03180998c4a49fa04bc0970002026296cc33304c54b5e1fc803b082d11e62008478a5ab189c92b52638f421f1a413d263104d4b4e30e867088f3016423c52d18466)) (q (ReplayFast.packedGroup 6 0xcea984d30904a9550e20184caaa83550414d82971e4555062be85730ad615e472682991cc954fe9358092aa7b0ed41f1553b8c32495aa9cd1ed110a1902a9bc09528aa019470584af1c5154d60cf821ca86718e40439432aa6746cc39e55319006206aa97c1bd038600c2a96c271056d54ae1e785a1038a148aa94c58b0b1a36aaa93c3cf036a0892a92c5a1036e089aa91c5a1036e148aa90c3cf03820892a8fd1cb0b5d1e8e8e585b0824f16cc09387a310e95476110951b8f8a16ba995c8cf230a0f0ca7882210cd2036c26551618b3a4cac26551578b1a163c642502da2ae40b42249160aa33114c2289038a2bb4564810845722b9545e07a843d098954562748506aa271c041e885a30ea5167e0be83128923157c248850485731bfc2cf8752856b0ae41c082b4a9db0eaca76551181f61a0ca87c2cd056d54363ac86ff23b1542e3af95078d02541aa84d3490565541e1ea8754aa0b160c8d0550391aa1d22a80d1790e9153fe31b825ea9fb02fc10754fb89ee055aa70c36129c153e61d1835b07dd53de03f825ca9eb4c0426254f3a5c222cc19c54d5a9aa231aa78c3c30b2a1d2aa77c48f017953b60be820ea9d70564a4d46c38d8613ea8f4c0db23d153a61ae83ee86cf0d9c19354e78e021d4a400c7f110020c9aa72c76728fd538e16a88d0a9c30e9c1f754df884e132aa6ec5832999536e16c94d98da6470aa6bc7590d02482217ec36d05f953564298506a987123ca6154d38ef22102a68c6670cca179aa67c3b70e9153363b292a2a75f0f149d754cb8ece5212a64c39f0da61ceaa53c3ad01aa083c0b8817b28c6159c04d80312502529c09980bca98b034ca6254c784d60b1407d868b8d160f5415b54c5819a00c2a61c0f10179530616e8310a97f468c39d54bd8dce065c19e54bb87c252e68d1873ca3870e7c8e1873aa96f18cc12f54b58d020f54159807f056d52b61d694aca967233c3a554b18d060aca279c4f302ad52be3e18856a95b160ca3154a781aa083ca538288a957529414154a987961d741d2836107dd529e141817b294b182412554a38742197439e54a182fa0c42a4fc3a528df0b0ca37549d8876179aa4dc6c90621526616894978ece52561b080aca927137c950549180fe00c2a47c583290552363b383f0a917232ca44c8150b55521e3b4948586ba02b2a41c76b254552062cd9198a8ff0f141ab83eea8fb0f0c3a49183044151ee0b0820aa387470c17e5479870e0a12a3bc38105091d8e1e5876307e151d60c483e8a8e7214c2815471859251be1e383f0a8db160c9b8546b8de21d22a34c0f7056d519ea3081dea8cb0134054485d90ba2362a31c0d5042951863d087b2a2ff0f141a7917ea8bf065ca2ec6e70675516e00a9210a8b3160c10a47cb8f3e1f2aa2bc5fd04854d6e238935a9013500417a8808a8ab017c08a808ea31b01f48c654538c4e0952a28c24302364992a27c03902364994a1550d7812a435c04b544d8c364eea9bec50126f9512e307847325e54ed603f93b4a8931e3c44594478c361912a22c0b104a2510e073944183461dc2a1fc039287b1e2ca1dd1ed10c150563079414a87317ec17c808f0fa60912a02c057280950de2d0918aa86b014c0a054338c1e016c9e7430b80ae1834185824aa863216c28f542f80aa107a9bcc46126f150b601b81dd110150ae2f88242a853183c02d91f8a84f024c9ecc78f27b1509640c83e2a84718642278039284317c4a09541f80760252a0ec57f02a213eaa0dc5f10c2a47cc1215321806a017c9905419829e0c140c954178a5e11844594307860e092aa0ac05b0845504e94a8092a8231294294c5290a4a15faa07c2a126a1503622f92f2a81714443b952938c2a4a4aa04c5fd2471501e300847525e5465e02c9196a62312e498852bd8c424af2a02c60328070c14125540185ea50029fbc621006a043c9fb54018bf609129ffc2f319714ff630f8035023a495a9fdc2dd06752026404834ca7f3188412a53f785424fd6049926b04a90a9604193d084c709e413185d104960bfc13a82a507260cbc12e53f388c610829f8c2750725495602f92e724aa02429f7c44b0c854fb68e38414a7d701141798244a7d3120402692b2a7cf01b418e9322a7cb07b405153e38c1a092a9edc047088e4f6c12253c7a78e22129cad395014d4f8616e83cd0675498616092610c8d4f7e1d491b4a7bb0a5c65453dba3da221494e53d99116191a9ebd3830fa14f560f480a2a7a701dc05351bba3761d2a9e8c62f0c064f3e96e9211234e092a9e6c60f04954f2e1c08288a793013c05353c7a3da09129e2c5a50a454f0e027847d014d4f0623580a6a77f011c9dec5f10c8622148f69238a77717c432253b9906e222c9dbc61b269d496e30d925a8fc7189c03882990fc54c5e2f7931726990a360a7828d252d4ed6157919aa76700c40dd810aa7630f3c19d53af86aa0faa9d6c3c507d94eae2d793a9901e21aa97ac06b25ce0a6c97a53a7829e47fa9d2c2dd06194e8e31b9210a7431bd4425888884e709cc2f3456d8ada15d4263539fa38a191a9cec8850c7d4e6e44e9396a73315cc2be84c2a72f0a6c33853958aae028a289c51323f14e4e1e483f0a723125c91a538f87a20e4a9c6c7a122e54e2e1bc8214a7134d3424c93879052212426b525ba4b64c72324d31d2326) (q (ReplayFast.packedGroup 6 0x1e22128c29703b60c74a2a926b04a156663e99230ab2f01549415595871a0dec0ff82052b270364ac8c0530509563e224842ea6d304e49b4558d8406081411d8087006149962fe804724ca48e2ac5c1db012d484e228921281cf08cc3ca919304aa094407385c703461db2ac4c4570c36508257dc29715f556162ca8220aa97375caa58f66aaf70e8439e5579a30e0f8aaadcf3f089e3cdaaacc087241d4b1e10181ff258d51362be8573098d4b8e14b8ae0a46711349fe51c98d4213027bec337063a3292009c01302dd389640688689ba702447638e150222046c72380751bbd0246aad80911ba63a2c7124e91808e17f474894569d17181c0278477084138961c6837b1c4a08e41414e2586f60e340488e8b0406081401884031c4a374c7be88eb09ca275c7d3d5591da13df66e98091021a13640534e259c4a374a7add42b1e0b55ec3ea4e91a3921052745c04d0505397e20184c09ba70e341bd8dd30505381e76182991dd137e672f82971e3937c677b82971c95378e9c2944c9ba73b6c0488e15040a080c11c804d006247dc768849913b5354e1c68383040a080408584bf0565309621395728123556c7638dd32466378c048868d2ae5104e7838f5b280a3a42048ce2f1bf23e5c7c495791c0e01942268035040607fc1028df11e0a08e48fb84831ed63094534803100ae091c7458d5302c205ac0488827082537c6032844d006a37c2703c065089a00d4101820509323dac8fb8f051be34b8ca284de39ba63b84aad868d0e4e378c6f892331c0e3df42298fa69be311b4aad9585246615cc2be84c71be23b1cabc920f01f62ba2ac3c3830712481c906833aab0b1a7c703557f8bfe0e242bc86590bce1c8c38b86c6aaeb024c93592bc9be337c4919857d071a15cc1c18205040255fc1599575098d560e78c84531e214c4e0319313257956067ce84531ee155fe346955a9bc70e34101837b040a378a6f8d2331ba63b1c1c6820306f608147178df91f2e3c746f88de31ed537c6abf8fad00c6046c01a849908a6024c3c5878923a2464c20a85c110ce37c2abfc063023655f614c930b257955ee3f782c0a71304f457052339ba6389477050539c363c8c78a956f1c993896350955a9c3300d401d8e249bff15f42b984ca9beb187c92b40c9a46603226f8c4bf1cbd374e1c6820306f6081470c8dd31bea378c6f6c4ad1bda1154227956c9bdb37c42238dec9beb38641c6820306f608146eb8de3a3ee0a0a6e9ce19040608149c48dd323ee375e6eb845508ae3d9a6ebcdf508a237b26e9d3891c323b1c102820120a6374c6ff8de31bea50ac08f87d50fde551c1608dd7051e55d60a3810aa0a7080c102845508ae113cabc8f671c56414c7ce90c11f061004a1587d50fb21fbc3c782c105323c6411d941700623abc02c955f1d0d4e261c6837b27120a0aa9bc4e115794e2670c8ec7071a080c1c1820523ee54dc6e98dff1bda111c6f884af1bae0adc0889388aa6f081410191f71d8e0e341c18455089e38947b88f61023612bc15b8e5527130a6c2708ae0a1af017c03087db1c853a7eab58ea69c333b1c6ef955b2aea55e470c80351d3e435ca9d857d0ae615ac2bc9357289e506c031805f1f1e3c549da8e58a6c73d84a118efea1af00d4abc863d040608148fb848321ae54ec7b050d7806a4d8c7c1861900ca552a74fd55b1d8e377caba8e192af63afcaba955b1d8e377c70c95372af255ec2018203040a08e48fb803100ae4e247b88e7f23f600d4442888b23a21e3c86b955f03aa55ac74f5389880600d49c48885111647443c7957d269a435caaf81d52ad63aba9c4d31b27123e72a9bd57927b254daabec203040a08e48fb803100ae3a1c9a68e7e9d3f080c1028e9f1d5e47dc9a68ea6aa6f00d486b932101260754030956b2a6d55ee01a942b289e506c3ec805f00c21e3c86b81d52ad63adca9bc4bf1c853866abc957b2afa386401c93d92a6e024c0ea80612afd55f6abd84030406081411c860923ee00c4712803300ae3834abe95372abe0754abfd56b1c2155f63c5878f23a2222c9be931b269e38e471a86170c36196471e8e1b0d7e49baabdc203040a38a4abd861900ca47dc712803b2a97552c9a755798242046c71555759bbe3b1caba957902363852abcd55b0d2215f42b9856b0af255e4abd957d26ae506c7c7557d806a54eaabdce191c52508e0329422aaf3556c3488203040a47dcabc8e251c6a38a401d931b00ca552aabcc205040647dcabd8f711f1e1864abc557b806a081410191f70c2a55e492b8f60aaf300d49a7888b0f1e55de04980651dad55d66ef84e1095e119c7638ae9022a046c70555738afa15cc260557180e221faab7c0b102224bd297bc06b25ed55b62568f60aa6f54dc04b90d7024238aa218c065086155ae10182010a5e072aab4c6170c89559e1238282aacb181c2398420a5d7080c10292eaaac70bcc18f8cb4aac3080c1c183890402072c0e981ef0671557e03081d7011d557605881110191556e1bd838d0511556676b84471dc1555e223929caaab01942f5844f0c32504aaa9c8270125225636c8310905b22544168414aaa30cc4955554f88aa4982aa6c4af1f393bee101820103aa07740eb8efb1d3e0cc40e4554ba62a024aaa4c58f2a394bb628b831900c2075c97655478536044416055458a5a) (ReplayFast.packedGroup 6 0x56ac71c8efe8813181415786911dca102435f8649002a01740408873095a4a0c08682810126499477c8df11c2921ce79d88731e31192635f8605055e1924717c4ad1e32018c72584ad097e21ce72e81152a7e21ca324c6bf0bde102430282af0d220e341c182b30c923c3c79d8f4508ce12bc9c48ca88c931dbcaa0864900be3854715c115012538563c4878f2326222c9a88e2a8c9339343248dff80c621fa3b7c08901b6354c324810d0262185478c80632a951afe30282af08061a44ac680511c2a3b1c08a86bf1d0e12bc72046bf9c5e100cac680530c72021c2f781150c9237fc30a888511164d4c8f6878f0d7e02543b784af1ca138be25f84ad1e76387e08a8e5c9c2b0abc201958d0d22014402985ef1c3e181470a878b23da38bc2568e5190c24302725c4ad1e7538be1c683831c5e0adcaac4e2f81b637fa70ac4032b1a014402985ef1c3e18e4049805f0ede12fc6ffd31b0c911dbe02f90d71cb919262be85730ad615e4aa68e648c0b0abc34886490ede015402880531bfe385430284bf0cb217bc3238e1f802a221444591d123da1e3c20b8093012e01840ea86bf2ad639c235fc6bf1df519661008eff1cfe17c47b886150c86221444591ed0f1e48c404b955f1e960754aa88ea68c0b015470a805300a2100c77286591dfe39fc72a85f100be024c3c5878f23da222c122864305f2185c30a8f751ef218147b8465980aa3854029805108063b9470f8e2f0f161e3c8f6888b10c24c6c9a78e770c2e4df432c4e2f8126017c7234e1f840220bc8e88791110a024c04b934f00be01840ea86171c8639ac19a92aa8d7f059412246599e0e3c3478486058cb21afc302926e9c2b048408b8f331ca212fc7a28615269e38bc4424dff8ede00541578dff021a048408b8d531ca137fe3b780150c920abc6ff8093012e018c03081d52ad63a826ffc6910ede014c028805500361924157878f111637fc70a80632b1138563c7888b0f1647442018ee51e2238ac73d86590c624df49a78f270c2e181479586bf0bcd37fe77f93b71ded1dbe15784032b1a19243489283021a1dbc43087d90f1e024c419c0631d851dbe941810d1dca0a04201958d1df23bdc031957d01263c1c3c4919310e61dba324c2af08061a447728001006600e46ff958d02420a0477b957d1c3e19243b7c4bf1c291c461408efe855f1a4477287110ede0abc019803b007200dc1408eff1cee181c28891f8855f07fc10282af1066043406c483390660abca9d8ee51f064a0c0988e590502017c7808e39a87a024a419c12110661e2cabb483382423b942be85730ad615e48f6828110c254ec9ab42af80a6005406982af23da218475f42af855e20cc98f8ed6855f0814100806500c6017c78a8e59055e042a3b7cee51e6e01943b78dff01261e2c717d1ed1dca0a044308ef88edf01940ff8205021a1dbc01980d88edf04340ff82051c5e0362388c6910ede1c42717c61900a638e477c476f821a38bc03286190ede4a0c01980531e0e38e6430923f085d1dbe30c876f250600cc02a8053277a3bfa3b7c61900ca1dbc98d4e2f9f1e4a0cacb803300a63d84780931b1bf347c443047118d22080c0ff82010e2208ec6fc8e392a763e3c30a8e2f263617bc442888b23a21e3c20b8093012e13f402e806103aa3aac0e483311e9e07749668e829c5f3b9410182051ec2100402a80311c5e0174a104e3d8502430271cc23b1dca080c1028033000600ec01c8e1f1c5e4bd470a807f0062100414093629c5f15f42b9856b0af20a049ab4e1f85023c1a70ac2811c9537e63488ee51bfe556a388c6911dca1c4430d8df91e6e495c6ffc03905023be26fcc7111dd2219630d806324b91c463488ee51e2a508c1408ef68d233b940488dd3002a01746fc8dff00fe1a4470a87111c363c54791803527fa024c78c878f111655947154711812237fc03f86911dca37e470a8e2f00fa01746e9861b1c7a00d470f8e291c22219471a957124da17b471187111c7138f630d809100ba374c049878923264d4471e829924ae3cda71ec61b1ba6495c7c74e2f812201746e98f3f1c5e3c747d680352ae93856048801524e638547b58f889c2b113cad848659c5e384470d8e3d089e2192348c691006a3852348cdd3012201746fc8dff00fe3b943489427002a56b47b592d51e39509e7c48e291f0600d422b9426ab63110c22a91ef1ec156b630c844f1ba6495a7cbc5ef08293dae7b5844d1f2d3dae22784492aca3daa6ffcdf92b5a37faad7ce4b25ce3c1aaadd55b1e6e3cfc7a2861524ad56b66fc93990d223b926fccdf924e556ae22f930eab533cfc22a8f32a7ef188495e825527130a847284e2b9e3a3c8c98d8f1081cf39747578e2b1e324e2401a80b1052e039a9c4d3211c2937e604880811ba602246fc8f3f27123ceca2684572b554e2670f8091010239440438f0f00ba4e249fb84ad1e894e26221845523de3cca42fc85f0e7937e60488081010e374c04493891bf25504ad495ab810210e4256814115d156a6aa08457095a569e78c82971cb94e261c1809101020e3404382b11ba602249c455a5888647ba829d0531e1d568e1a9835f0399002e00581aca58f016496355a18552132aacfc12d02660242acec18f0629566e03a9398a46f15f42b9923701210c1e3068306a4d71cb418840e781ce)))) (q (q (ReplayFast.packedGroup 6 0x8843e58128802702c401e801291ff164c0cf821e91030b3c1f848738b4a219e07c918a906716bc405d2170e911f6e2d383d70ea51f4e0da83cf066d1e3633f92288f170acc15b80b729211dbe1d49479061d1d4634386fd0e9d1c461d0820c8d7f0314106469189a6364232cc3cb19a117fe1ea86810ea117261eb85a724521d4c33c92e48afb0f5c9ac4579807217c4440457380c64d422b5c46b26d1144e02c851288e311c49b2447580ee053c0f481ce8813080c102840888d30be41224413810a14bcab0434da65a0952157c31d04ad023e03e81d28117022c157847500f611bc9758441011e1514052408f855e022c03d846f080611d4ac68205040600c40488ee526760d34047857d0ae604b4263868d1dc1023e0488475014e04b47688383071a0ac44e989c108a2104a045c08b1bbe11d404784690ad602442be8573098603ec941456b840215f42b982050986567c0854469ab36023e23a8469011e3b941c683831d160d34048807900ea0ac42bc856b1d8d15e603a8e468ad701e47d393dd1d8511a6157847f08d211d600a8049012111a691b92830afa15cc09684c28827569c79d434d82724a0a157c08b1bbd039e0239408811f3b94346865881173b94047868d01160abcab9408b811e3b942be857301160244040868d0699022e07384431dca4cec201808b2b1a3b1c1c682030706081420984af010212fcac1958100620acc14c89c088273b94047868d0afa15cc1a6c4c7055f3b94350808e81cf3b1c0458ee5011e0e341018383040a039c23a834d055e100cac68469095e0ac42569541140200c402e808508264a0c08682810b91104e1c1838d056255044ff8a030712374c049878b0f12464c3ca856b27ee386c7268ea11e5a104c39483371a1115ae2be85730ad615e471a8f231cca511475b40e781ce0abe1578ed681cf039c763808b011e3b94201958d25d21afc3488d53021a20cc76884032b1a08141018031047217fc01d80930f12464c95e84bf0e211a46201808b2b1a1a44031805f1c991a46201808b2b1a3b1c10282030d7e00c411c80e7011e3b94974868d0d211afe073808f1dca4ba4201808b2b1a3b1c02e80810d1a0a04348c6910d7e1c4678392651ee11afeabe85ff9dee499478840e781ce3b1c15780911ba60174772808f1c5200d4049878923264e6403f8f15257a1a347c740e781163b1c15780911ba6039c02e80251dca023c2ff8089071a0e0c316958d010a02049f982b102823864049878b0f1a1afc70d8e111c16094471146bf87120e0c19b82010d7e3c447508e4d07f2126405888ff15b2510458946bf8ede1afc75387111c851e360488023004a3b94abf944c8edf3d2c729871189322bea35fc38307120d0c18e8251066e395424c8b1281cf01740128f832b1a021404080e6855f023c35f82af006a00dc70684791c311afe15780391d7e0a04772434d807200ec23a87111c310abe032808b011e3b941a682af0d7e11d49418131021a0a040498789247a56bc9328e5525ce3dc235fc2af18491a460908e1e8b933b449328ebe8b83009493d434d9dca023c346834c882702c4a21434d80ca374c049878d10161e2491e91930f1602441fd8ec701163b9404785ff0afa0e342b983830ad615e434882b70d7e18bc04192570b82172430f8e351cca3adca2880b12b5e1dc4125814904be0bac209831903b60d3235fc42720a65504a29469180ca374c04987892326024403f8ee9257a3b0a23ac475261d022e7638ee5011e022c15786598afa15cc8e442af9dca1a34047408b802a024402a808f1dca0e341c1808b049a1a84903920d08da1a3415982af1db6114c76842af87120e0c12683411c0e3bbc74d83251a11022e0478ee50d423b0c045808f002a02440298051017e0abc77246498c922aa40b18abe8c9305ac0b28aa0855f00542be837b0ae60e0c1c49207241a11b4346872d0eae131c186958701b6475c07d82af02423a1c8608fa31d5e3d4c17983211a790abe10081ff16522b1456b8b070b2a0f0c1ce82210f8e1e84106408b811e0054048805300a20abc045808f002a0244029805100663b9435084531d0e4304906872d0bfa3abc7a9955f0fa64faa045c4531dca1a84743808b011a114c22188a70a2e4304903920d0bfa3e8c75781490e5a3d4c9f583210c0b1f443d481ac855f0054048805100aa39fc32482af0242045435f8f66855f0054048805300aa3bfc0288e7f011e00cc9068ea700c250e43908f74811f0224772838d03fe0e0c34882af08864cecad48ee1089e11546eb8f610c0a0054019805100a637b473f8eff1ee212bc15b85f11caa017c08a829b2a6e192404793130f161e2478891ed0f5218e445991d7048a1f6c28b831902ba06b4753464983aa075c74f460588063b94ac692831e2204c4140861b1caa3bfc4338039232a2182204c23900a600c2157cee10d223b941578605081200ec01c871110e638f2204c605055e1a4420486491c5e100c213958d00aa55b47b346498d220abc302840908061924ac6805500a2014c7b38f330cb2045435fc4af1ca9192634882af0c0a10243248ee50406081435f91f710e643047ce8f3b1e3217c46ff46bf9e221dbc0318f331caa045435f809290e7181ca0646bf9e66550470a46499dca005402e808701024a0c4398281021a) (ReplayFast.packedGroup 6 0x1f1c93d8c491baf53c48f4958481670b1c1db828f07362fbc66680b314260f8c46987c71be233cc6c88c490b2a375a6c8c1b71b213e0e4f5873d0cee19747c152d3a37e1c42509d1890f421c4439e80bf0cba4f7a32accf703a2048a0cace0d17dd048e09182dd032a195472a86c91e560e6c50983b717fb52fc1f24a13873634e4a5f91fc8cab06541cd8a131a722ff41db86549427048c0ca8a129f131cd413783929e8b0ea412486df061d284e1d982bd07520b741cd83e5102e20648c288cf1c1a30dc509935126c5284e16e83cf0fa606d419d86e70c6e1d242c4822d020a48423c1c5951e891bf633486b086e31e0c09441239ea606541cd81230dfa34e46888c5926ae0dc43bbc8c1119a377c78843718b2a0dc411080dd1a5a07f41cd873d0e76197c3648f2b1caa0f9416b8817101a233c3bb94f11c22229496943718736461440b83708dfb048c37e82bd23fa205c8c281231ea6065467b8f89057a47f45098816a6c756145ed4f89ab0a31da509c8cf0a8a4d8a091c3a90246036c7c48a1114264d5ca76919f019e035c2b19365844e4d1e0d99346a6af3d4c1cd93649f13048c06d83a907360af48fe881923123e240be919f0ac6462c39d837f29353e2615e91fd10321e8440b88cf0246036c0ca839b1f1205641058c37182a37c4a928c329f130af48fe88192312048c06d83a907363e24188837f1175048e7a9819526ae048c69c8d111e560e6c1f28817119e37c42a28d34824753b406b80cf017e05f41cd82bd23fa206440e91890f3e1cec09186c9011239540fc823f05be06cc4f58030a6af3d4c1cd935726cb2ff432ac0b306e33cac1f240b3875220641b887a123121c4435f934b0e7a02cc2f98654a6c737c4679535980ea029a9abc2bd23fa20643d0839b1e7d4d465ed80e117f94a6e941820a832b19fc0ca4a0184921b7c18948978eb2482237fc105253506560ca875923b11bf60708c48832b1bdc37e87590dfe05f44f583a913ce53442d181950eaa179c1bf921c8dff32c450086ff0eb20e6c5f793170b461f1c3aa87a106fe082c0ac8896a62f31247878cf2a5eb168c3aa489787521c3c188426784ce0a1232ac6550eee225c33143719032205c0fd8e0d05ae2032194c371053a0ca2975c3bf04414ba68c4873ca5cf080c16f91a4a59f0e84967820aa35f040c8d752e5848e06041894f0f81c20efc78752cfa37e4d2a966c24725094b0618e8ccca5570a2c3528282a54f0ea4333824905154a4e70687c6a51f05d40c280309eeb0f4416e86510eb23e3c90487011eea1c2c33986790fb60ce419d85570b8249bc01781ca9f070b1c33e8f82a5071eec1f2527b836a3642939d18707c949b61d5928ea4bb461c110525b83a233da91fc3b3076a316291bd52f0a454876124830ca40f0ce48fbc633010648425e1cbc303522d828e4c38706f20c3a8d7c0fd0061435e0b98030a0a71014aa14fad8a4646bc0e74fa3973e362c0cf8c769f3b0b843634f8f85c21b6490e4f898d921cea32dc48d0cb53e0e13583a923820adc9ef8285047602dc03f9595048e4f3c8d285db1ef30b7c0184f758dbe1cba7b8c6c906291e0e3c1881e9ed70acc7b582b684e746dc13983929ea70ecc7a94f6b80fe4b727b3c4d90cfe19443ac86b49ec31d643c64f53876234427a7c11d20893d2e17083929e8b03841104ef99df20c5272fc4051cbd3cfe67586bf17dd3ceeabc92268cdf194c44185330cdd3cde7958cb116ea333462483b31e123cce8c383de85ff0ea417f93f09e5b01548fc4f2b857a32c2793c0db032e0892791c2ff07253c762d383d70ead06260c482169e330af48fe4e1b8b0a386a0e8c75903a13c561d891b29e2320841f14f0f8b260882786c7a10d7d3c260708f07833a086a780c3cf072538f61d58e3c9dff06a42c9821e9df7179c772825b06713be61c3828a9def1b2c96f4ee58df61c142f34ee18cea19ec2f34ec785ba4ec2761c3ab07d13afe2ce84c68cfb0ea4163824904d60a1233bc6770cfa179a75bcc25294d3abe222933284a3018c1284eab8c364b0a753c44b25253a862fe93da9d3f112c98b4e878c324fba741c45124b539fe22392c09cf7182c20e48818792220273bc58b235139c630a92c28bf717b4ab444698bf611a2735c0652b1d39962c995349cbb00dcaaf4e598b2a51f272ac3ab2941394e1ce947a9ca3018ca074e4d80d24b3a3fbc3ff0fed13b61ff84ec8fcb08dc3f242db846e0b6a3c3c2370f0d1f9e11b87e68eef08d43bb4269846a09a2245c3fd09151fd61fe87f48fe70ff43f94e4b83b24a9a708c5951c2137c61de8df08ea3168c3a8456b80f615aa723c0852ad5390e022937c9c830eb4a314e3d8b0a51d271cc05926f138d6042941690c701bc431461f8c3e0a6c717c6530ce1208e10088229c530e9c1094d918b4a3642289c60b0a25388e201958c88fb11f49b248b3810e22ca70fc3c92a45386e1f48215016e477a70cc187042d38562ca88c1119a46144678821044253c414d91fc9c230f0c3a44e0d87421e848c4820b29d64d2a705c1631c0f0e841054df18b2251aa6f6c59907a21d4a6efc595230a233c6ebc21f06421d226c8c3d3021208b26a9c58d0b5d1e2e16f878a984b0354a764afb8e020cea55fc58b0b5d280e3408a018eb248a24e9c1c526d90fce1f9821e8f97)) (q (ReplayFast.packedGroup 6 0xb9436b84f0abb3013412555d7a30a233c41183871bad505e0b09416abab0704a7955d38f424624105953185ee4d2a426c84d2a620f7aae8c2f92695573e1ce816b041553660b594d8ab9b2064ae5c3b107c546f61d087a1231246f26ebc3c31bad3bfe1dd8efea37b1c448de873ca79b016c9e647fb8f7a1fec17d55c985960f1c1f655c78032008405146dd8dba179aae2c289050a014c9f155c38052006c06c55c180a6014418655bf822e3fbaadec7032a7f10ec31d506f82c63f5a82ad0552a7e41baaddc5a5235556e600a818eab6f0c4402b830e9bbf0ef46ef87b8ab6b16541e1821eab670f0c6ef55b180924d9aac2c3c32b0956be1f1918727d54ef69de8cd8ab5b1c74ac655ab8342067464e55a98cd2036c15a54f5a9ea0ad28f4d1e90e9509c613894eeab4f08f411d82b28e9b1bc43a65057838206ec01846898d12020c1584323877a16547088323043d3d2e3998f4a9f97014402983128d131a2415b4fc59f8a3f2c087811720ad567e27b857eab371ed40f15597847208fc187549d898e1314246949c9f1f0f3c7c74a7b94f629f4018526d8dc249b2411c595078646144678822a9cf0f44a73558f891e132a9c4c5a5271156361d581850626014c1075589810a073a780c2dd1e01561e8c28e64ab070edc1f2558180fa0722194c3b9119e1ffc194880caaff05e41885569879655a2abbd1a3269555d63de87b503c155ce36f86d91dc155b6aac84c4aad716948cc55698ec24d5aab0c7b9078246143c1555f83f215140e9555b832e078aaa8c7bb07c50fce274859307e55186a3081e6aa9b06cc9aa554b9126221aaa1c3992a83058c10546898d124b74158553f821e4002795cf2b19b154ee0b19514aa6f47e4a1480550505496e1d4824724b54fce1d4824727e554d600e802f031d54962b79523819e02f2a75c3a10d7d52fe0cf8fe6a94f020c9aa54a18dfe4d52a4dc437098902ce0598cd929230d74a3ec2d111a11be627a86f90db23e72a3dd4d10cb6179a8c1c3c30b2a460ca785023888e408a509c3a1142551d616e8336a8d7159410b546788163fcaa31d18527d5517e06c8282a8a7148c03e918aa8a30ea40c280d7041d513605194410096083aa22c8c12887233c6f850dda18a417415090dca883012405150418dfe08927e5cfcb2082047483854398ac6159c2654fc59f963f140899006a51b48b49468288a84f0e1c14154258092029227dc4fb0afd50862c983c31be206a48c154178742519c105540f86020e4aa06c1b5281a1f4a9bec5a50a464df48c5540d867618dc908807f044950261d48247030a0c329fec2dd0e020ce29fbc077039d4fce0248282a7e321443d953ef84b60aca8d2c07925b940ee38087da8e8f09ac8f2467d87a646920cac6670cf902ce3a3819503fe02cc4f589e720764fbc1a18efb27794fbe1db89e713d60e6c0ff80b307c6205c8c293ef06a63bea9f7cb75058e09ac66693eb189247961e991e4a4b7035c141503ba4b61d1a7c7c707038a0cea7b8c1970a4506262c281889e6f19fc44b47479e6e0b74795839b032a0ea44f589e719620ecc7b883e5102e20648c291890f0631241e785a506a61cec364830f0622091c0ba87469ee3279c4f582dd032a07fc1d48cf70e620f441c9826f06a6225c3ac8f450cf23e3c2f34f37873602cc79b903b1ee149eea5b927aa7d7165491353dd89361cf2199c333296e475c12e94f7262f020c8b0503b9ea63cac9de83df10361ed440b88cf021a2dd46668df119e6150c0558ce3011a1cac39287190a7a079c0f2903b207a33bc280832520424c5c7ff4f7181663cac9de8f5307360f7c40b88cf1e6e2dd46668df119e6150c7b8531784be174420e4f3781660e6c9de8cf71ec23cda93dd1d729ee131279fc75926ad06560ca82bb1e7e043479589e713d62fbc1cd9317076e284c40c83e306863bec6e9c08b1ba61974aca4efb85ba3d148d387331df53cfe79f819501660e6c98b83b724f64ef4a125317a4b63cfa960c3b106920f8a7b8c10d277a4c5c6714f3f9e56065218bc1591ee106560ca831706860edc1cd8f3f07bd065618b92c105ba0edc1d4839b07ca065440c52c181660c5c1db839b25823cfe40c87a11e7d4f6e2f58640a77b2dd41a48ccca62f02340558ff0862f496c18b52c187ce0f941cc8b4b0692305218bc0b319ee3d84a86831706860f9c40b9185262d0c5e3ac91d9062e42bc9ab83d129fe434496090eaa7630e6c39d539981563ff23abc67f0ead15762ae8748a3cb1a0c8f2538986fe0b7c3a3c6ff23150ca619487469df70b748d383cd0e6a3bea9bec1af0dfd172691486730b914de694186bea62f4c5c658536da64a1afa9b1c6e723b14d5e33f92f4a6a30e6435f40b386be02ca93dc39b0576284c5f751e99e22236a8cfc43509891e2e1bf83870f15460e8c1821e90473844a2f821e8cab20641f245ff847e3de2091c2c704d60f5434085ff1ed618dc8e040b38caa0ea4091810d058e02cc0ff817d10460b741e691a71caa0c3439987350c1a08e44f585e70cee3e0e12d91c090470e6c4f389eb199a208c62487770e763e0c364837f1ca91dde1db87769f07279c39e873b0cba1b2433e8e5507160b847c1482387520f4ca76919f019e035c2b1856910464b9c01840b3858e0edc1cd80b3079a09ac5f78a1311a6) (q (ReplayFast.packedGroup 6 0xa241c3838f2356431438e83109387273c4e182bd11d559e694783e8ab270ea4080826b2b264f7ab2fc399041958de11e8284ab0758dc5b551db8736560a43dd04510f52cb639386b090e3432c7fb9109221621c48724b29880618e445986f90bcd2b5eb2f8ad695b32cb42678b2895af2b642678ad72c762c6a86acfef21aa436c8ed967780ca39fab35d04521b158fe32e808a9f2f441c7fb904b21de440c8828035093a115430a934f238a3e5a56ccad92c7e2cb2b2fc4d509a6321cb1f8db2ac9f53dc9d193faac7f0f0caa455ad8b4a397c8625537a08a5974a8ed65f22054116822963f15d14cde8f7841d0ee6182c18951c989f6107a7a7cc231b4203145914833876e2ff205dc4d90eb202ec3b386510a861cac38e8483075220cc15d86a5058e313420080db285247e418785d705ba0b7c37f865b2a3a3be62c683b71cb30e6c9114c4d80b63be2419c3a90d62181ca9b94292391196e6599641189511b62c688331cb20f041de8c4c8177036c3ac8403010210dc21a846d057602ec3b3865b058e155c39587130e3a59ac1148c4b179230fc2c683b70732590c9124229875203fc2ff8f450622063c27c8229031e0e04016947a8cb711b435283a9048e1cac38e8fcb23920a2a312c58d106502ee23686a5086e020420183ab2b5a1cac389871d2cea02ec05b80ff0202196c10a93370aca09247ce85c089f70eac0c28055041d11b62ab846c897b593c7a744b985be13ea236c46d086e12f425c840309b216a432886b10cba022c312872b0e261c74b3c83a92ced59e611f82e129a159de18783111e8a199411c818f09f2179a312c4350e561c7431283a92b6d189600c858709f70e2c17084fa88db155c21a80810806136406d87592b5a118423687670e561c4c38e9675004e02dc07f810103965564312833d2b0e5922b3ac3ab0bfe0c441878239251d56b639595acab0f163caa485af07860eec4348d8d2b0e2e82b39c39b2a7959c60cb8f22acdf47bc189421d8b1e1e1410e566d8842006c2f3566b8b1e5524b1d83bf0b5e346c5be958710d14a1e1438285250e0e1cae05669a0ba045408c8ff6accf2b345738abb07324a7ab32d0f92206113c7fb56638b6621ac3d08869230a036c00b93592cc2592486d8fef23b6113cb2e56618b1e08841b283b5077e345c5fa86bf15f1597e7fb845521dd005e00b8015021559760938be719ba0314574565b95d232a415e8cd0a1af014486b4f2d8c0e3cb2b2cc04b21ae02a2b2bc11502223f0ab2ac4a50a5210f4aca8090aca706a4791565180f656fe02680a68f8b1f1410f505da0ba56fc86c4f238b1e546c10f430386063c8a9c7c73105ba4e3a99bc3a9266d0abe03682ae824f049c57450c5830205cc37f504589aa133c5754ef98752015402c8ef88c4b437c86290d921aa411486d86252425593eb27904b02363fdab27c11f02423f0a7a7d0d91e9e3fba093c12719b9593603e807f28e9592e77f8b10a27b0eac0ff8f79a36e3de41c950cd85360a5c866513387360f8a5fec39b17f9401eb25954890f744f4803912b10f644cab25d63b077e0eec6835649959a30fc15e8c38824f134c09356478b1e0ed4b22c5b10f8a0882b21cc4309a62b32b20c3bf2a91348626a84d31a4158fe2698cdcaa3b331466b8c3f0b260eeca8e563d89c203540a3563b8b1e0ed4a8e563986922b92b1bc2bd16c90f9e04684d508b50dc61b883e6ac6b162c28f4dd7919e461413582c5079a375ab19c5851c8158c62b286c68dbb573c9318efe8daf1b5c36e562f879e21cab16c3b7076a3282b15c0f911891d4e1ba8752ac0f0a2402b94a4ab570d5c0564fa387421e848c487110e7a02fcb0348678b4a0f2443341b98372096419e4bc397863e8a2e0d6090b82179aac0d6232b012f0ead58bc2ac533334660834519b1589e06b817b041d40ee1eb903b0572073a426c3b1109958968228fef021e4172b11c0270042042a2e0c5c10056042a8d1c23f005a008c0e58340a31f463c6f848c387360d14a6491a311853dc62d28f7082cf06a40b352378b4248da70cc585075a035c70c562187924f123a6c3bd0e991f2e07087ca8f070f043c155d7874a51fa617c161185d44b61e695d687db0f141f6455d854244b2194c8cf0aba0ca2b0fc39b0e7958761488326aa9b1bfcaa68030ac3713dc0ab838b0afd04ae268812aaa2b0594a8a5619874e4e4ab0bc08d024958563698c988e7f0e7c39f5613802e009c0c9561181ae085ab07c3451e655746ae8820a909b0d14426560d896a2312b05d2631e1d5826014802302150cae1a3832aac0f197414346c580a20632174c6c509ee0ba2ad7c3c32b5d4d161728338a3d3158c9a250d3876e47a227cc4f90d8d411e82390e5023e434ab02c7130e3a1b1ab01c02700320362b00d185119e375a8e1c6d302ca470a3a6c5910e9957fe32e86c90e7d4de61cc9378a6db0af49b655fd8d6e12d43574c2f82ca30baafdd5cf237e5322afbc3a12bed57e61a595511ca557de46988db2beb1dec78843ed86ae0fb2af9c1a102cd57c61928e10abdf0ec41db8d8eabdb18b42f355eb86ee0ceaaf4c75d0ea5566eacd87bcabcf1d6481d55d3868a363a3bdc3a12ba5059e1de86f1251237c20aec15d02ce1deaaf2c2832bc71824aec55e184b20ac2aefc28500a65776301824aabb7) (ReplayFast.packedGroup 6 0x347ca108d1aa00b22cc262500381c24baa7e7ccaf196650846524fc79f8a045408881191f8d3f362018ebf087a4ad27e4c5710af6131a7e0c121023e3f027c3c08508811f163e285b0913318e42f347478b1e1ee43d0918510d6088408c85b088735894b2b8fc9023640fa0c5c3c30f6105e682e96691f920484830400d811e16941d4800d0d1e1a64341867b0cea1a6c371843902f21cac38e87130aa214f43b7818b04924adc2618f9d080a179a0bcc439001a1a6c1d4868f0dc61a6434985a5011e16a43958179256e130c99b84050e3a1c4ca3d8f9d1dc105e634d83a90d1e1b8c20195730ede11b412481791dc21be42ac44398a9a003434d86990d261a3c395871d0e26155c56b83018ede091c12483a90dc6100c21c846d1dc20c0427c818f00624a04067828888db0ea4371876f06220924236417983d64d52006c3a90b4a023c2d490530e3a1c9c39587132b2e003435286ab098e13142ba848f1f3a05e425c84ff0a7a401491644ff989a1564a3d948889731314a4d846128f651e2006c3a90e3a1cacacb85a5011e414c2d487472afe00343518667098e1314247948902f2062c2ac41798752565c2d292e526c9003604785a52afe1d1c1d4871d0e56565c389872720a61dbc124800d0aa214f40c584cb0aea48b47ce817928f2529c31d418b83164014a3a831106fe0b7c93e400d811e1694abf871d0e561dbc8f782490e4e1ac426687470752565c389876720a608643ac85a90972132c24285751f3a51e43098fd309fe0034801928d0b1a16ac437883b1f0e407480f845b1f9a17ac30f88990c813e1e2f784470c82409c8148fcf1106194c299939689ff13fc227845522a641d47c3913489ff44dc946858d0b5621a427f907722b63e1e08a829b15c113fe2248f8722ca41e4408811509fe2bb27e9d65b1952339466883b30b1a0e6c91240eba01a111c807400da01240dc81a90331fa6406c818902505361ae42f9865307f201ac30f889b114a4b7c3cc800d01d544de89b8449227117068a48449229512e61d495970b4a414c10084a5291215642e0858709724d540f58310aaff0ea438e872b2b2e1c9c82984d92936131c35894d10aea0b84b02554fa57e10caa9bd2bf1cd5522637c843b28f151ee36f947a989b313420f547b84921842a3cc5e704de51ea946d28d15e54a1e1d49286a8eb0b741e795d528e94b362c69224a54f0e64912528d99660af466d5285864a329293ed589044948b62ba856723b940160bc808526a9400e801844720094776b378514a1ab17442204179830605e445f93549f2f522446c480b901616c22e0ce5506fe462a278d63915cd12ce1bf8375061d11b61708ee08317475c4e988b2811f1d6406d808f0d1e1a0c33d86750d360ea43718f9703164a3425980250e561dbc12485c105c213c43738ee508d92cb624e904a83171d9c3ac808f1f2e19a4370854d0e562cb40c54f978ece3e5a803d4f10e962b3c1dc8ad2965b23ac4eb84d516593e5e047869b0e561a4c34784bf0d061a6456b90452cd647748818ff7089e596a596c9cf112227ca56bc4830e3a50a43b746e3847258da36dc3a9050a4b3414444b38dc61b6c2e0408f811e2b5c35586a3096638f4ac944b395ae1aac353808f09661d643b38e3d1f2d11b6236865a95af023c259872b01b61d643b386e1165a0b1c71e90070cba022c86a84bd0aa214f42a68ad71dba469cac38acca1ab3f2c9425007858e564a596c767011e12cc3ac8e3d165a1a7c3528f9781b6153456b9662965b2cb435482bb011e1d9c2598e3d01b61d647cb80810a9a2b5cb32965c9f2f023c25987671c7a005c9428b2d0d52036c3ac922d254e153456b84211f2d3c062b8857b0981167e1d1927c89671cac04780db0b4a04243b386e10316100472f84cd0d561a9cb3e418b875212cc1878313047e062c9c444b38752041407f8239048e1bfc2ff957e83130eac0c4422981b2091ca3c95c0843b02340f24127886e18ea05dc2011e01023e3ac80bb0ece023c35286a90d561cac10e82bb01b64cdc56b8f971fee440c87780bf08aa049a10ec08f0d56169472f810501fe1cac35482bb0176036c38e821d266e54da10ed4512ce9023e3b380bb043a0d7c11487270966133435185450e3a023cac99662811f05f472a81f905ba0b7c04744b3843a0d7c11487270ece02ec06d87590d6247d438e92e509664a14b358ad7097a598c7fb90ef22060a3caa744b3a9da0a042cf4229843a0d7c3b380bb01b616a408480ff020a1c9c11484cd0d464cdc38e92e50ede59fc1af85872cf508a607f81050b4a0d7c1d48e5f0e3a4b942ff830f062208e4ad6421d8ece0ea405d80db0b521cac11487272d02133425986a3095e4cdc86a85590e261c743b78247200e041c08095932cea101c29b8197043a263a803c0db251a592403e807f200d5a063938767045202ec06d87590d6247d456b85b31fee440c877886908aa46146729585188121c648184cf11f908a639587670176036c2d48109020a21c426686a30d4e12bc99b96810ab21c4c38e952b0ede53dc123863b2cfa08a2b40c72b10e21a9c05d9337099a041407f81090ece036ca28871d2cff59d4b3ec9c321a921c6084872b017616a42ac87130e3a145ca9594f7208a21c2803c33d200d59ee07f85a504020ea411c824701b2))))) (q (q (q (ReplayFast.packedGroup 6 0x15ca0c54a7888e390aa44c837263d51d62f7845525ad4c5632193152301507e39a8733080657b293fc88d24fd4ff601a811d01254ece24e8414a72f1154a0f53658a5a1c32997c44f08aa3d8a995c5ed0c814c36986844b08a23d8a986cf85088e3da2975cf1b00e23e12450c46f0a5e07b445051fb88061cd4399823925d6179c3098631269e47ec7b952fd9f6a4c6c7b752eb8c121834975861b265e3ca2975d2c326fe3eda974c6190c363c5a968cf8b1eda11246fd51958c4e39348ca80e6869b01c41a652c580d20a5c1a652b780f256fa95ac76706ba572294dc5ef2aad4a361d3820e885f111424b85f5085e000420a434d8c360d32943c1632b3655021b4c3a505a20fc2151c3e506d20a8a93ec3b50b1e4892931c81f248320542d7523782c6381c916d1cb157d48661e595e882db07640a4804502d9201e03b804b25f91f7640392d0857f01c414c92bd0fba0afa908c4e1028547762218420a32f00e4049518180c6024a416c49d008220b49864433a47a10ca8b2c3d70a45456e1cd929aa2a70edc2c8950123b5452e2c68f97299d44e69ac84caa26f16344055135abf62ec283cc079242141de01095b8a0eb0f2491b5061878a0d5c1f5505d833a0eec79150538b06085a81fce0724c6087a81bce5324c623fa81ac2d92be540ce91085b2a063532436994d4a04f0e741055007878218927e9d13708aa113c89a4fcd915e1bd27e5c35327f93dd61a98f74910304dcad84469808611a227cc3a5110109c6080827085cf0b9c27c438d871a022c32e837b05110a362ca932a80fb01f41464f9d80fa4eca70ac08529e52cce1de8d0684530e64114478b81f2051232dc08f05a658f404784e105a61d9c3ac8147017e051406d80f901f6217c32d85af166621acaa487a10f15329e1d98e1496670edc1e08ca69653163490c85ae95af14bc7c34ac9876e0ecc1d88d1290f70c3c8cb830c90bf16342c78c4a8ceb0dd419d44ff87364a7a25ccc6d1be23212236c85f0b5d10e65378a3d14e250844d1430187364ba2114d5510419074e2c6858f0b16327a047c08f001a1a6c355856d0b521d6435284c50ece074c389871d1f3a1cac20191e90d520b1c11483a92b2e12e427f42298a9a4774288822883a7155c00686ab0aa21cac0e987670d521d6499b8229a08a54747e941d3858e003621c83ab0b521d6404781d30d261a64114800d1c7a1cac38e95970e2605e416f86750cf61a0c34786690b5e21a423682dd1e8a21ec20183011dc2156427a960490f71cac7a292b715ae58142ac85e70b3a1014261446d919e4614803846d15bd10e60e986990d1e19a4006808f0eb205e439582df0b5e21a443588cf1f9e10e2236cab7244e2c62114c1d30d321a3c0ea8229075605f43b3871d0e561c4c2ab831105ba1a0c33d825f05d621ec4e1846c88732b2ca788ab8886f0384b20422983a61a64347800d011e1d6438e872b0e2615140bc82df0b5e21ac3d0903104510b7e2c6858f15bd074e38e872b05be0eacacb958d1c7a074c3898727011e16a421c84c523d215b435884031d863e740ba8fcd0ab210dca6844398e3a1cac16f83ab2b2e38f40e98727011e16a426c86a30ab216748298439042a13fca1c4439811e16a40e982df1c7a1364351871d0e56563438987270ab2167482986f90756565c3b780cf049213fcb3a947922c2020c31d42df8e3a1c4c04782df0ada3e740e98fc90e4e1ac4262872b08720b7456485431d7e14bc246833d067608ec594860909652b2616e865d0116100c1d486650cce469cacb83110bce556421f92c5067910e639382df0d62197438e8713011e15b47ce84c5080600340bc872b0eb210e421d83a92b2e534221cd02707421cf446588150b5e2afc2c68b3285bf00343b381d30e261cac38e8727011e16a426684d90d4616cc434886b230a1e8416f82dd08720ea43719287048e0c44564859d0a7a414c91584ff22c12b260ac83a91f960a2405f820915422b245618ab9203b0ed447f4fcb87024d249fd8083252d10e616f82dd001a1d9c0e984cd0b6621d4410886b0f421a8c389872b0e3a023c21c80bf2b8656547e580d920660ea400f802700560c4445f8efb02b20cec10483af203a552479180e117f6067c59d42df801a074c26685b310d61a8c389872b0e3a023c3ac82df0b3a14f4829903307521b8c94382490512091ca44838722c248ac18850338b3a414cae18fcb01b24a1c12494892b1d0b7e3d082df204e3f3e3d08711017e0ea414483871c190b7e21c80bf2b863f2c06c83a905be1e2e3888bc885bf561c0708fcf005610e47e580bf0f1654b418883af02b23c8c1048b3917c606845f641d38ece003404785570a8a074c26291e91166468415a817915ce2b845669667076a4334aa441d38a8a1c4c395871d0ece00340478759099a1a8c0e985b310d221ac43a91850f42208416f903185ba39541d4831102b207ac19d8381051202fc1048aba85bf0b7472a8439017e570caca8fcb01b20ea401583111df60564104901d2cc203845ef41d3a06246840be8e55287207e416f808503a540c62d9886b04531e841d48229204e40a67068711070e4602813cac915962b04a108ab884530ea421c80bf0452007c013955f02b208245f18bf117da50845e4501f876a490280ed649187247f461f50099a0e) (ReplayFast.packedGroup 6 0x18648f08e7e886318dc72d85ed0c3209243228883247a10c43a1c065263d10c63a1843108fe3822218c74308fe396c21887131ef659dc7024737910648f439b47438862133412487311dea16f46728ce30b1a16ac43488cf299e1d9c66846378c6e3bb239bc6191cd518de21886368c9b019401b81dd012918de3878ef08a37337c3698cb883e3013418281f12b8e064a218c51b0862188c32683fb04921c9423f87370e8637ec70185ef0c7e221444191d1247a529c4318ddb1bba39840fa941909fa18da3a1c4310e6e19343a1872b1f651d0e0328623049217bc999887c8e6f1cac7bf451b88623b4c39286230c9a092428d8ead03de1cdc2f7874309fa50643a28e0310fa220c91e882490fb092431f48258c4639aa3a2c5ef0c46140431f8883247a39ac6ed47438e6e193428d8ead0e4a188c1fd82490ad215dc31b8e610a2a337a31bc5ef04921744304920b0c6e380c7db8f2925ae471475546378bde1ae431f888523a251d420b84110c6e37f239bc64d0a3607bc75687250c460fec12485690aee3ec46fd85f90d721cdc412874319be145473085d10c12482c7d58f1f046621dc3298faf0d323eca3a1c4fd0a02506474647378bf2092472192d71d1a13f4a0c451b9dc6092431185ef0c7e220c91e88631d3910c672d84310c4609249a78883247a218c28d8ea51d5a39ac6f5451b84921cc428d84d919c9146e77a862304924d3c445878f110648f443185ef10fa146c3a189e5099a0fec35185bd0e8a1cda4f2cead1d391cde124934f110a17bc3988dcf1bfa1cdc38e8e028e8b188ca9b934e8a37146c34c8eea8a3709247de8ebb1e5e1a7475693b51e9238247378e45007638aa218cf7f0c9a3db46e88623099a0fec12487310d461a642de8f6f1ee617ac9618885110648f44318ea91d5a37bc218851b0e6e1c747bb47378ca61ae496f8235046e27b44f287450e6d3ac619c923a90fb01c443e4e4580ca01bc0358dd91c8a3ab6026847f25653a0613d8e3e9cc3015ca014e5b8c9a3b8a712c27d1dcd37de09d80aa8e6f1cdc71285aa8c9b194430182490e6a1ccc11c89d70c96179a21fc64d0bcd09266fb8249279a110ca0a84791cb50926124843f1db237842248ed29cb70df41c586e124d537de6fb8ee29be74cbc6f984471bdd37de21f82490fbb3b642278de0863b494c6fb844f1f09092621f8443071e0df40268eb1049257749e6824b27c618243ee8f8b1f224c3418e80ab0272555a18ec07925d201dc7568f1700ea396c2b883850716075404d81f703e63d4418e8e848fbb09249e6804d2bba3ac403a807700f210fc22187dd1d024c2409c80ab1da60e141c782b1088e3d047308f1f052e07dc7594e81887e09249e6804d2bba1f749f18eb100ea01dc03c813b1d02111c7714e81888602ac0ea8571070a0e2c7b68f131cae3aa47bb92e9259607cc7a68e81063b0bdc18e42499d6201d42b8843f0af6092426147dda61a3c6a124c43f08860e3c1be8249015604e409d8ed90fba111c7698e8b05111f7621f8eb100ea00942b887350af61ccc11c8f571dc5092675880750ae2009421f87350af61ccc11c82490fba3e2c7abc6031eae179a3eeceb100ee10fc75680791e2e01d472d809b03aa0bac2b8838507164ba418e81f71ea10c761168343063a0cdc5728c3d01c248ba124ceb103aa0bac03b80790492111c975834326d21f741be838b1f3e3aa29b4c37d07163c4c7cfc1f31f3d1f7618e87dca5d70df41c581f703e63d347cfd2bb06213df62b8857b0995092675880750ae210fc2bd82491dc63d5e31484ca9d673acc78f838507163df47ab42499d62009439a8733047209242f34eb1809a10fc75885d50496110c054837d071655cc3908ee31f3e111c76c4f9f88023b4a79ecf8b1e373db42228f989d63110c02680a906fa0e2c78d8eb127993c6e221804d014e4e840138239298a013422180a9087e15ec1c780a727424da40fb92f925664c3408687350e660df41c2838b047202f409980ef2612593c90e85e71e363b4c2228ed89e373e6479e8f1b25d618a4abe8f9ea6d34da409a80bca7430134221838b0aee08e47b48030a6130e3c1be824b0c120a227b4d2b325f2055a21fc43f2b4a3b4a758d2bb2ae522d637a8653116a22c2296d1ef1ed23ac47bb93091e264c044598319095a145c2968f731ef6185432086b927414c2630d84ad1ee6190444191931ca212bc72b4eb18e3a3dfa21fc4030e6a1ccc11c8eb10bce10fc11c87330e6a100c75885e70c62184c44c955108a211542f784432afe37dc6f38e01095e37641508069261237a4ac3c88d26394c2613e8dfd0ca64c229b2ce011bce0e3c1c282b326ca37a2abfc23908060e3c1c58577009a594495992f902ae00c4a6294c2aae74be40fb83109d635544228845508860e141c5860d2ae637dc7d0804d00f602a495992f903ee3ac4744952d1eaa392c78d55738c123784aafc38f06fa59442b5955782760a22aa8d41f1dc555161c7857b071615dc09a8139017a00c4b2c92b302ad507e11c8603283d4d9614c8ca48c6b1ccc398863526c954b698095451165547603081db272d54068e28e42a9e74f6404b54d580764e4244cc7350e66100c44c470d9eb2445c323888b0f1e562c75a83358a620cd231bc65f000a4b7a19ac7330e6218dc19a870ca833)) (q (ReplayFast.packedGroup 6 0x1324315c885258514b632e852d1e8201ec0268403071e0e2c2bb823908de3da4b288031026e530a296c669085e120626682bb0d6110be24081830a5a3e2c21787291f2910be0c186510c06092439a8733047210bc7a88385071618ac3178f931d623c5a296d41f1dc61206240852d1db914ce03b93d48a5b060c76c84ad1dd5120676e84810bd6092432986150c6e1f3c43185330a5a3cd46f48f3107f221f4321888b0f1e5474751873108ce14bc67289d125c2338496f86e91e8d14b676e863710c61f3c30a84810bd60924416887d23a2119c355852d03ea3a0243ec6150bd609249ce482d890217ac124939d1bde12042f5824923a22792299c8630f9e185424086530bd609244168885110647448c985331d92276c43e8def13cb07d413d8dd493b74bc4aac487da3a212042f5824910fa394478981f504f6387243ec4810e4a09244f289db046621f24f2c4af1cd121f630a86530e3217ac43e86b925be119c4ea487d895e39b2416c4810bd621f23e7c1830f9e3ce409d847f009a19a42bd857122711f3e4038ec88c6f3b74240865d10c618dc235955e8c6f3b7443182bb0c2a12042f58249071e0e143e78def0c86220c8c985730c6e3c4a2b9c2990ae51f3e76e8481049217ac41688632636220c29987cf13ca0a3c14c95591c39279630a8e2f09011f3e124931b110614cc76e88630c2a120432987cf0ce20a3c14c95591bcd1f3e1248edd09024c6c01d866910c6222c3c789e513da045444185330c2a194c3e749db895e393a3e7c2bb071e0e1433884af0f9e0a644ed49ed89b22ba24f2c2bb071e0e1408681312302024c15b805f13b75564727486383063b62240c18309023e343518f94904f209c8c0448184921cd439982390806507c2408f6d1f560a04304827d1c6222642f38f4100823c7c30986311f5e0a644128dfb009a01ec23596512a8a092a412c11b00c64fd2240c4ad1c4a1202403c46b027659423a2d51d1d691206124823909024bf4304889923f512062408f430d463d22240c883232608e42408fb50c122264792931d095e399a240c883232612041c783850c6f1f3caac4481871e0df41c282b309021a8c1448f210ad60a642b98dfc8903092476282990ae632a42358e0888631944534430580d64c7a0c1c1831da507c638986b68307092439a8733047207c40c18603060a125c4f68cdc860b060c21889e4830707c40c1804502b210c412485690aee120430685150c6e18641828fa10a024d4a182d391238a0c1231bcf991f62125c2808ce6890307c42fa865d0306011421882490c6e1864321848126a6221413d850123a21adc9c8871d1f4118de0f885f50306011421882490e6608e47cc849713b61054414889325de3b847d744818bea1864321888523a24e440fa8e2c83e3060c2188249047207c47cd860909023e6430c93530a023e8438e8fa889031cd4399864b0ca210be4eb85e683e3060c12481f1090218dc3a2842f0bf2140466f89df087e3eac4128e02887f1cd439982390502182421f8e308e8b05641be8569017e126410b8ce717d214040b581631f6232ec5b7835f10c518de0c1848104923a7c94d9501085d120638e87211f663a7c7dc82811c7d07c60c18159086215a42bb85150ae215ec21384c104721ccc124860d0a9a275c7704183849207c440381830932373a0c1c8070e8a07c41248dd103050c1630c934e8307060c27e824909020a04718861923c20c12240c6371f5510be7db82811c75060e27e830b00ae109caee81831bba12042178e03050217e47db4481a80a09242b883850e620e2c2bb848127d2339497c8b6d0e2a14dc03a833b19c208b46638c6f0de23ae2701c249085e0a0413d8dfd1e86019401d92d70242554a6eec2491ba3125c6e7c54d19b927b64ed843e93cb1c9c7d441f183e2201e2188edc83eb01049d941f18e8a10c421381f1092e12640fa8807104a1a3478048258c06092439a8733047238cc13d8f43104a179c31786291e421f8c7da48258902275a403c0570c06092439a8733047210bc140827b1bfa3d0c01d81211bea3ed431485e7005e275c47580d50aae063a217c2491baa38cc01d827d1c421a340908df51c6d07d624c849703ea201c2178e311baa0194757929a900f201c41241f5892e126402b8431084e120c0f981f5245620962178e1300de0c120fac499092e015c0fa80a300ba0c14217c2811dcd0c1673f8e3083eb15a472041f18e8a10c421382490ad23374673842f280a0c140fa8483032239040f8442f8e8a10c44ed824919ba0c2c02b84270e6a1ccc11c842f0da632ec2a185530aae33a46758b6f246e2fa44f28825090527964ed857b0ae22794927939493cb0df42b4809d2cea032c10a442f8e8a092418588631f6218642178fb70502484c71d442f8bde186432188851106474491e842e90c73d744ed87350e660e141c582390c06179c317862b06723ca47df831f19912096301843e8e8b20943a2872b1d2d20962188e890ad215dc27e85150e423a3430c88252426383a412c5ef04920a04747849726f64b0a3a2c4311d121d14412871d1d2d20962188e89084e092439a873306fa0e2c11c8e950622146c125801d009a014c2f38ddb0906383c91986291d251d161be8569071615dc304860d243a3a3c74a8515092e339c3698cba8c6f) (q (ReplayFast.packedGroup 6 0x17e4315877b105610623c9c82d0a02111c4ed86a108923fe4881813520c604ec86d9115209a2794020802f004a0074015955d0f2620a420c85f990d616cc53d4419a31218ac9a585f90831279624e86a3221d1a9e012801d0a59140641684430806276c35090fb220211547fa8403004a007438e90fd01524be42a890890a02277a350c4030d4243e435391008d43279422183f7004a00742248727221a3ff438a87210e5a448c89090eb0bf21ae434a86a1014e02a4959911d223204d40ea90af20d2019c190851d001d279620090f70d4e43ba4edc82d12861c9c4e8c40308022744876844b21e12746222845121f5250e201840121ee1114880493b88aa408a31ac6351c0d244643585b2921b08d411b87f091330b1c9ef484987464ad2417c9111e322992416c849105e226441689d7040e243449d908b0aae54d249dca8b02c6155c4a1490d905e22644248a8b2bf6209426d89d6913320b4306c60d1db63b742db910c909315344eb482f905e212444c886b0f424624388849d2af5226641685b2910f136c43e482f905a16cc42489d710d618ac417484993ae1364416840121dd20b64eb83a1105a21242a185530aae153454b8943151613a444345b78b7616dc8d5487d880610142d2887c910f55040b188658f7a214c282484990921d14432487d81f2130a424c84910cb21ac2a1879090931e84424882e90c70e8c1f848499c16155c49d482d93ae18dc416882f8a9a29d2416c63713ae18ac43585530a8629f43c8c7910b5d209e1db83e2904b24340598a308f9f126c87947918b1a162c2c484cd080610143178a9c8e8b0e84386c7a123124f74388469f91ce134c4d346378932125c2fa4635a37e55ea317c67f098118ae3d091891c0e14049a546298d920564967460d8b7a3bcc2de85b50b723bd48d545f5a5a655ea197d34d08a2471a196c32f065917a60b2816117d5171665e8be102c62d9a26bc05f022e115c0494481874e51ba21fc3a71c3510be24c8e9083eb17d40fa44178292491220ac047082d0cfe02d81831c4650ca192c51128510c7e1d091b32af50aa637083108493381418f936483e311948f74183830607c42a6942883e347bc0c1c42f099a218c1929559010e18ac11c8863064a22642f481f1283e060c217824905523db47a0803b092e10540909386855307c40c1842f04920aa4769432583e2218ca0f8183085e0924192833f0bd610fc79a8f13258a018c72b887f097e3dca21fc42f03e209240c18863283e0c9419f94d523a222147558ec4867f3db47a08f1f007617d424b8121104e1052192c1f110c6507c0c1842f04920c947b6803b0bea125c20a88291092135c431941f030610bc08e827b1c610c960f88183085e09241928f130c36018c755888323264c8c19f849b04f6389a19fc31910c609243988cdd19da18d47bd86f10a8633a2192c249030607c421782a9a73e53520f8c863283e060c217824903e20c947b78fab007612642f78e3305523c8419f84318c36048498a42a9864a08e4399873510c6100c1548fb50c62179c3068fb703063dbc01d941f1f5610bc124808723624ed47a18e630242017c049878f111617ec88b87190e190aa61928863283e10bc26686690d620c94217886308623c84aac8669099a0aa2218c325085e07c47b784991c66218ca0f8fab0bde060c124806310fe0cfe13d8f42864b07c4431941f0806060c21782490e6608e4140860904fa534444c8631064a12647188e371c4238742f78dfe864b08e44318609113209f4a0f818304923db419f8f3510ca3c4a0f8c863071e0e1411c81f11ede0cfc304827d0cd2226479a82b309023c4a0f8c1f110c6507c201818304921ccc11c803b064a3eac304827d29a210fc44c8f410c2618c478f8faf05322092192c1830076218c21782490bde48d441791d10f22221419293190b890c962f78249064a511c790432590c6060c1248239113218347db85fb222e1c6419a87451eb107c61248cdc830710bc2668183049208e40f88603283e3d8c1928f8d092e3c0439a87330c5210c42f343258306507c34f8f9483e3060c76c842f03e218bc1928dfd1bde0a042e28dd50c2a484a192c325067e3b9c2e2c403085e1cd43998239050218242f386130c62484c71b433f88061cd439982391ede3dcc30486310bcd0c96217824904720c947b782810c1209f471388991e6a3c4c08f829924c10c96026842f04920e141c5846f067e171431b92b32602126474e8d791d8a0c9477846379dce0a0470b462f83e2100c2178735071e1ccc1c282391f563db4140860904fa38c444c85e71e82126478f86311f5e0acc240c299195507c60f884811da518ae8d882a985523f222e2c07b08de0cfc05492b303ee0cea240c42f04921202296c1f70151120624b846f19b907c6240865d085e13341248dfb1c0237bc24b852d1baa07c49618887109217146f3862b04f637a2315ce83097e37622e2c08723624ed46f48dd90232135a0f8cdfb0c36185c6f38e05010e46c40f8452d892e17ac9a6882923a2224c442863f0b8a198a240c42f049214b46fd8def0c2a12046f4827b1baa18ac9a64481885e19a432e84808c574744315452d8a5a10bc334865d099a18bc13d86b08c5f17ac21782490c5e389c24d8e712a964bba317c6150bd610bc124849725de) (ReplayFast.packedGroup 6 0x9941ed802f0806458c89f916b057e44c24cdc4e10ec5264e27288da8ec71d9c16887630159261e0ce86a68ec70e943b382d107da00ac1ae8343004a0074051892113e6272c4e3903513c6150c396876292f30e941f6802f0bb60f1c1358f6a92eb16344b7495f805e100c20285a509b21302475c4e109891d8e4eb876311d525361e188fe928f2a445428df1148524b63939122923716342c58a9c91e303ec15a48db8ca21ad21f5c3c705960faa46bc3a7275d21c639680ac90570e3c71046938896115c80b45d58eca16fa017c02f098714044f5449189d20594818434fa9e21d2c2c889b4854713a40b18491102100be01784b105460d3a017c02f069b0f24261402f8baa0a8c258802f0cd2100c200894d221a3b6c87790f91dba0e9c349869b13a2440c3d885ef075e0f0c1e083bd07d6264c1a6899b04d60cb486547e983f60dca34fc7670901175601785d48bc720ac528435586aa46e2151c02f0546175643e84b10cd21a0c2ea8a311325175625886691c390a8e258866905461a0c51888f089871d9c1b442a389621634017866908061014269868314160f043a588d711b2236c3f487cd10421e0c34f85a50986036c2ea8a55057a0a8a2eac4d309621a0c50586690b1a0f043a588d90f9a1e0c34f85a50baa00bc2f183a70792148ca468403004a0074200869727ca120a2f1c4d3083225d22eac87109a6135453445159e664072258c02b13e500be01584cd0d3200bc26c86a114e100be01784cd069f19a444889fd0f6100be01786990d3a1334015866907460d3c3d883af07e10d3e258834f137d12c61d19392869f163c10c818b149616c44349185119e489c48d835b0159062e1d1834e805f1a7434c84cd005e062c35094950aae2942203ca3729922a420c5c02f0d3200ac2ea85e30802062c5418a370aae154453886e51522102c369915e831713343348890805f13340158669005e062c266802b0cd20e6c4488a37069640cc1f183b30d0628620c5c891128d00be34e8699099a00ac334802f126a251c2c68f970e960ef4ad5892c805f1064017895f0a2a2882017c69d0d3200ac334802f003a062c203818d0b0a12c44f645158d3a1a64266802b0cd258641d383ed0b6621a4467851520ba26fc4b2c3bd0f61145652594f11335101e2668407130e25ac3d883a5077a0fb44b24407899a100420385850a2a14f436493712a520e7ca45873a83171a7434c84cd005619a42ea802f003a178c37281931c5a25e452e9619031538b60b286d3214129d653a8e528ec7100c200808d20421d8c81545b781ee16da4fec3c10d0627f2713c0bf0285389624c8497209d1d8e2239038859f0b3c3b143ef8e320fba711c3b307c91d8e1d28762965b43bc59691049c43060c1424e1d87862ca270bd51922b9384e6f992d08f2725943c9898683172a440c589ac9c1f16342c789be9237246ca788946929b16343d885b106ca0f0c43588e7129a3c344d34a6da03a461ca9e4a25944a532453649d193a2100c20090ef21f2111c8814e09a30e47f2702c8690b5d380e2c780e1077e5912700c39924f937fe1cd927c8f231e442d9449389264eaa350c4010d4243da6f7c3cb1bdd255e20c895691c710644714dfd883225326fdc44f203137be3ae94e080571d642d1802a9bd34ea42d64de7aa82058ca304785a0764592085c785203900aea838403004a1014015810a8c5f48841f1410b8cfe132c317878d021537761eb82b88c5f13843174dd9877e40da6eac1a1250d18be20184050b4618ba3e5c3bf0f9537460c193ce9b9f0f3c0da93fa8b8303540a14507ab9e52bc28340eb81d617048094cbd8da6423a655c2d5299532a6205909898df067484042a986fe0aa21a7c34f27592bee16e83d115f503ae075844f08aa451254bc4491ff11eee3dd820a95170e6c9604a7d89c2443219bc2dd069e0f1419b4a7b879253a2350c40322021a84223911494eb472c2d94a3187822ca24f6cef51de646aa4f2c419130d276e43591892991255620c8954905f0f6c20c895505ba176c2ea8025003a07fc1d5817d061a060c9e791a712fe20bc50c497f87a23f2a4b7c4d30b6122962c694ce905b0f24a1b459f86b6167a3ccc2d5292d03a6452879901d117de2fb9238905729542058a5c9053158c1f448258c2a4f6a404d3270a091e4e2c685b110d2233c6f8854512fd1a9e2c783bb0f8916de1e9918a8a03140420c94cd0b0616da315c5971cbd17e635186ab050916de2a9896e8a03100c2804419880620b420c85018a0217e42db8ed7088a18322fcc4031db2111c22286a11dc516de2db89430c1914062008ed321ee3b442db4419905a110c2ed85d50806009400e840113b61a847d384191da643b4878844f1fe614044f585b310d61e848c48e07269600f42fc81d503ee07b487190a71c9643249e791a5217e0c6440445f9804a007405445018832100420190ed105a276c35090f1089e3fcc8778443004a007438890490f421f0c09c886b119a4c1405285b32696421c0fb882505ee438a20cc82d13b61a8422180250a02112422391031ff21a9c8738419017e04e438893050f421f0c846886b119a16cc9a582f7104910664168501088e276c3508443220611247fc86a721ce44540178025003a00ac826804113ca1e4c98293d3014a423485581d50292)))) (q (q (ReplayFast.packedGroup 6 0x12c40c1929d110a220c8f6923d0e8637946f592311bb5108e77a840903060df41c5933908461c7418744239dea10242f4857108461c743ba81831db23b0476985c51d41108e3ba83850716016428884230ba215e48ff8021029e0994389833a8af3060c0ea8ed91d8215e46f044a38ae210242f487750c7a1cd43ee8385071601e435081ed266a37dc25147358e6a01e42b884090bd21dd431e838507161fd425193350d411fd60c1838f06fa3bd43c9c6a305091cd677a84090bd21dd431e818306fa0e2c39a8e128c233b642258edc8ae310243ba857b0ae2091415595a0848b3bd420487750c221fd4122477189d240c2122c5e91dea1c4c3b8840906fa1c74258818307160c3c320888523a21e4c6f98cb91dda3b4c3699475048a37923c9cef508120df40c1838b0e6b1c7418787352816162239ac5e90fba32e2308c3850812060c1c58ef50bd218f439a87330c223bd441586a30f2520ae1be882a8c23003438e871324de18cc8d2833b266a1a3c30847f583060e3c1be868f05091e4e20487751e011e46027841e8eeb0e2c1c2863915ae54b23b8c6170c2a3eea350d3a306760972315d1f124611836a9c92308bf30d14ae545c58b8a3b322f4cee30e4e3bd22f1c3492b5d171617a8eec8b13060c2c48efd1e160bdc73c4589a4a20bd417c8e7c8afb30a46ac95fb1b6d14d65e98c610a3b57ec644450180c6465a261c137259512c60c185f10bda3c2a251d30d1e7910e630c93ba882b0484a1144098e563bd2122c04723a247b420a86d30489101e09c9424880b04447ad4403870a0e2c3738eb0880315f429a84c487ef0ed41cc820d0f421d1c32a4379869629b2104c16304110d3e78c91870f05081600683cd04d60b748d392e7040a0e34ae080312c9a578215fc43b22c104c61c383790619030e00680d1255d02468528ff103ae4212017d00f2026112c808402b8bd21712012c00d08120242001d2f70006495a00ec01925510036015800d10d2030a006c0250aae009415f850113d600748c281310a8a0edc0068e0f0442036c017843906b223ac47e8783140a0b1c8964131805e00340128557134500be0128551005e04c400689ad0a0227ac20089a7099e102c27090ee826300bc15f850113d600740618869001a0edc8c28e0f0261030e28089eb001a383c2d7402f8a0227ac15f800d005e100c06184cd09aa239c4fe84c48187030c006898e818714044f582bf003a16cc4349185004a15442a283b7001a383c0fe822122e210143c180dd018600942a889de8187019c00e850113d60afc00680250a8a0edc2d98869119e0d3c452861d10d621444218e0f07ee101c46f8a790816128c408849f0942053432980c30ce222743ba44a38c3a157c32b85050a0619c40a486b911364b7c3b885f3007a128a203c01d0a0227ac15f800d004a15141db85b310d2233c1a788a50c3a21bc41d8e0f08061004274851d2756195c338889b0fea102c8aa914f08b61c9c35581151fa5101628089eb057e00742d98869076e46140068e0f044245c403381fd119e0d3c452861d10de20ec435885107ee2374483890909d21ba40d2851d2756195c05a89030816116422d85050a0617b401b94d2826326d4110401d803a14044f580250aa21624435918913ca3094203401d804a00344df8545153a14044f582bf076a154479181a914960d642c48875104221ac8c4882f080d003600685510049003601584c3005e101420185a5098213340129199045621f42a2800d12360afc564802511c6255c3c982bd254d0036012850113d600ac2a2879110d221ac46791890aae12c4350872b0e3a1c9c4e8800d080e16948cc8947299228b46f88a1a801b1aac28089eb004a00748d094ed1caa158c1bf918b0a4604c49e9800c896300940158545144a29bc53891a11be2158c8cc8a3c883309ac50542bf857e273a012c02513d6183401289eb005e18aa012c4190b52221c15f8025003a1004258893512d623e4015858910d221ac8c291890bf2161452e94c9144224842a180a514a2178c046808f204124864d0895f0ab117e615f84b1005616244349185083225ac0ff8921134256ec15f84b1083225ac2b885f913d9248615f841912d607fc2ce91ab1dea17e60ff91ab071e060c0178403080a0eb42fc84c08963248425849c39516255626990329243221c15f8ef9057625540ff83ad1aa6270c43a882110d646241db892107361cf454583e30cba272c1a5882b234e271a2c4c02f080610142c44a439aa648844f945898b5e16cc2c484cd098128de9c6886a946309aca874a19872e28624d0c2bf126a29944d0894d14c128661a583e294170f4ca344943ac764a7c14d8b28910f221c350872709c22742443c4c3057e250c5288887057e00ac53289a1078600bc20184db098a036caa4494390fa250c4d188eb13fb036cb1d4943805e100c4a184db2515250e7208403005e136c26280db2c7637f243ec4e110f918ae266862a8d43250c35049f38732209a4cdc0db13351576839855d2281278e1e382c32381275e867911b0542419a4dac0db11d700bc20188ea9337433486e497987920da215fd499057d1d8e16894948bb7035414142bf874a1d9c16883ed005600bc20184050ec613e44c9899b057e13042ce894308710afe01285db074a1d9c16883ed12f2) (ReplayFast.packedGroup 6 0x4b324a0c39d0d7d24e61db83b31429236e28592688fa70f5450e43d193ba14f43e9823b047e236c38083d123460d6419c48db93de27144a887d3137657dc1cc823b047a08fc11c88a50dce250440c87a10e2202fc49c83590672236c1ba92aa928357dc45286e7073208ec1f183430ef60cf43e3819722e2262a3e9c9c512a20e643e983cf14e2579c49c89410dce282c4a283b72bee2292505c9a11ca648b454c4941847608fc19c83410686065c4f9894502c2282a49cc819103e1e848c488151ca61c444a0858b0b624f7449c49dd92a227744e247d3847608fc1ac87d293bb57ec4ee4753847a08fc7748eeb072518de16981428c530e643e391851f46205c15d83e48b3318dc87b4317938a0c4e1d4862883930c5c1ed81c90eb616642aa83130ea632f2189c01b005a08e42aa8549031e0c4a65eca55003600b411f82390a921c94ace43138e321c3c189450789d2141a18bc3db03920c5c1a18555197918a611f8239061e18a41864cbd8752295218bc3db039225441d483db039227bc1db8399047e08e451583170f7531be2cc950a953b0d14548c39b1e2a1cea542c65d2c3d0db6534836d238529ae16c91c2947f163c9134a2baaee0f8a511d5852b5253c250ec681056526a6150829b22551e1611d823d07a61e124bbc58d0e9524de11d823d29612496467880d052a1d2a483c58f20051576334855d05360a64836478581ee0ac2372c45127d9178611e823f074a1b8cb1f839288832a740e48555003600b40c6844100530e9400d823d047200a4168945e888315542f085dd0bae006c01185e50aa6139c48380a90a9214fc49b844113ba271448e816514c907262aa81c90a9224c450e85d7003600b42f286e5032632f452c41c98aaa006c01681c90b062a420e4c5550bae006c01685e5031a152437289250392256c51581630eca424a0e4c1c902ca05844bb41c9804600b484786d3150a1d6c4908785039228fc63789a8926f006c01681930bae17943728937144629ac65ec16519792a762c18555003600b4548c549032624f61d683e8924b1554492893c8f0b008c016859b0f092a361a28fa32b99236e8c487a1073e1decae8912889c7138c46d4a8592ee26845464a838eb63772195c6f1065526ee1da83b7137529e616c94d894e308ec11f83cf038a1c1c1a04a6f876e29a652e94c8924b2494afd891294cb2994534909d08a6425a534c449089a4262532cfdd1fb611147ef4a61811a079a52ec8cd1042286252ac01b005a08fc11c830f061a1b840c74a4b83fe292a528c9c1021a58248c8898a94970f141d391b686570b641954a3d9f8a3f1c7e08fd10236410a516ca2d1fd642c40ee9082945b28b47ef81db212928b60ec81d7202128960598af094430adcad386769437007c00a80d89417566c7034a05aaf2087a4fec2dd06a20c422afc0c5045108260b1820908161efc3de884710a612842af850493db0ed415e9273200527ae0cf8f2293cb19a43d849df81f24d524e8c3d301ee08924e7c6690989272e269927c938f0f4c4b549bf881613448ac49b58b4a26b68c594530c5523f62c59242804f009c01088fc934f0e6ca5c83e4934716343bfc77f2991040613580cf020253ba074c0e90ce11eee1cc87bb13e526861db898f872e57e24b5c59b243600342914687876e1892283c16b0a0d1a163438685094522b6a0086b90fa222b437a495f8bde018ca24939692af02dc028800c928f462c49ac375042924863808dec9237017c7154117a216419c08b8ffa8297052c18d87e70f5606b2009ce0700261c423e2c4e90b161482196c58f0f89097e31982ab065a097a006c00d231910fe006843e9213003483a4907801a59b2481c00d2cf123f6006967491f30034a3c45ff801a17fa475c00d2189239e0068f7891c7003489e48df801a435a46ec00d2cb1221e006928e8daf003436b487d801a415a417c00d2a991fd600693468fbb0034a504793801a52723bac00d1dc11d0e00690408e6b00349be46ff801a4e22350c00d0dfd19de00691ae84e7003413945c9801a172231ec00d1df518ae0068e1a8c230034a6845fb801a19da2f4c00d1dc9179e006952e8b8b00348ef4589801a53122bcc00d1d6d01f6006807c8ae300347ce44b1801a4a02251c00d0bcd00c600680308847186c03185f10072108c99184a3012a0d1c9e39446894717c494a44238c3617c49964409a87e1402201c13526b10e3e027846508410e2e08b925686fb0d4c900431d824253ca124c6172655091628881eb274d026677a87130132100c20485e9048a3bd40c1837d070a0e2c19c8423071e3b14124807525f20c3473a8ec11d9a558c77842498c36060c18e84bf0492115c7aa90c11f4a17c493f424987160e1419c82491bd50e3e77a8409048a17a420180990846060c1c7837d0f25108e3558ec50e3a0e2c1c283391d9a3bb43088edd0102115c6f0813311424c1474e8e4b1ce9026620485e9048a3bd438e84b10e263b147668e491de2186c034888d0131100e20482451dea3b1476684030e263bc219ac58d08d90916122857108121dd41c2838b066a01e49b086a11efa07b490f43358812108c2518ef50bd21dd438e85890b8a0cd42bc45c583060e2c1be830d03f23a745c68de103ae39d22bcc1830af23d447818f911f263a1431585fa8af3)) (q (ReplayFast.packedGroup 6 0x11c488980c920ce12fc88d829901ce04340968f5b20a1039e03690f504a23fec01f90ff009e2522064c2511ff600fc87f806d21ea11c488980c922160a5c98e8119261503261288ffb007e43fc03690f508e2444c30d85f10932561c833406d81ce0324833803f21fe1f448c9806d04a712fc88d406d8192419c1288ffb007e43fc3108299257a094c0368319114242b224cc03f08fb12bc87f40c9807e43fc1288ffb00f60324828804908fa043408c93c1221511f614b8f0501cd032603485fd007e43fca2b811101621f44064919309324af42314251807e43fc01c825121ea11f4229910b095e189c833447d84a243d401c8063007e43fc3139067095e442c090926488c711f488d425180c600fc87f82512226186c23192bd263a446c25f906688c700e43ef919323da2584a1585f70886414499d911684a300fc87f84630c0218b4031825120ce12bc25f910b2236048495e87e11c722b5c3c790911cba42b2128c03f21fe118c316803915ae42b4128872d21d1189e01f90ff01ce018c3e887d923261e3c95e891b2236114c23ec4ad221504d6256911a807f260401f81351ff600e42268449221643d4a03847920a2424408d872d1ff643a40ee86952626446a09ac03f1302189c038847d21ea011c222910b026a4a9487489910fbe47b4a00895a93234af4726911b096a419a23ec47d130100fe4c8803f1ff5264601c899b22162644828811b25a9266e01c899782424b524c8c0391302501c87a85fd27061f4491c4981a226378c88986270886113c22584471ff6442c87a81351302013c053942b00ea1f4483391931c99260688990511bc6110c22784471ff643d409a8049014e286ca178585075a14441f449618be24d723f1d31d20cd00fe01f8de322251a369c28e86807f20e48338075007e41449c1812d0fa2039c9e190f4807f1f8c88d93d7007e17dc3469116826b189c09c813520a2419c01f8e4d232a1f7c87a91ed08fa2184889495b8e42447a4a4c07b128b1194053493b8c2a048422b8df5282643fc03091cf215924de03c804d04c524d637d82e50675248616391b4923b089c11285631269073e00c8015039d245ea648bd69227080c2c4838c9207330c5f88cf719ea23e65bb88efa45a394a426c3cd0d0628c23e9c39924451f0608c91da89c71d942714379872e0de23c9c18328651e161d18a7a8cfb080433e477788a224ea3a9c34720690a960c182a48dff060c9e84533809614ca013c019004d18f61a98afa860b112c182462f8eb62482301c6032bb118a6a298fac86530ee419445e58b3a1e4a2e4d1f5189913e61d5890288831dd447c43dd872e213217fc18305fd0e561a9863c84c7060c13143139c7a4722181c18306050c0611f86fe85eb1d642e442b985ca1b1a14ad12d102d0a461e5875d057109ce31785ae805309cc14883a505761b8c32e808b05ea08f411c8283005203541898295149615a418089f5142a23bc504839f0e7a232c40a948312ea2842180c295078a0c0214ac2bb0cba022c17a823b052a27d450a89f9073e1cf44609185119e1d9c8689619132257c4ada429584760aec18083c92c120a54347899b19790c4e15d94ca852b434414b906880530a5401442f5847a08fc39883cb07250a561d2949906ba2952014c2bb047a08e41d28283017e1b8c32e85f512b60e7c014873d118246141d294990ece110448983ed09f226044b08a3f12910a46139823d04720aec14a86e3050e45f41ca83ad139a271405f82bb12a20c4c1d9822903f602fc11d82390e221ee43e188cd26960bbc17a880d052242f2189c1c912a208e42f2429584e6273415d865d047a08e41ee85db12a2072414a8a110bea02fc14183a90626271214ac23d057608e42ed82948bcb2844189c93707a227e214ac3b312a20e640fd865d047608e4abd831f1182232c1a187c10626381c4e282ed05e620341488295224e1a3c89245d7818a17d21eec9c1057a23a218bc3431e210c0615d865d011646dc11d8ec51dea0a64347875284e708ec139868313c509ce13989cc85670234268902e84e708ec15d831704e60acc4a883ad0dc619743e9961f118246144678301128a288c6f5891686031f4c1a1834913de27248968deb13150ace1398343062627141a5891c84e709cc15d82b306ea0ebc371865d063d0ace11d823d057652c2139c5dd0bae08ec11e85e5047e0aec4a881ff075a1b8c18082b304e61a3c77a4301857625441d686e30cba0f341e98301073626c2180c917132e0c045454317847608e415d83dd0f0a1ddc3e989bb136e0d0c4c5831713de18a4afb8a22936f0e6411c8de107c51dde11c823d0bb625421eec2bb07ba1dda49bc39915191dde11c823d2b860a0c1ba893687bb0e6c15d83ad0dc619743e983dd126e0f344f789c90eee587a4d8c3012a790f7615d87d30cba0f744f783b72a650c06180881887bb0aec3e9865d07ba27bc4d88de50602234a4d8c7d313de16342c88deb136e15044d84deb847a47926f2c23b047a1d2c33482b307a6262a6f0cfa31031176e1d685da9bbb561414d94f0819300fc064923882cf0b640b34db79336437465ed0650532416a54cc06d257a446c95c911094e306a41f94a1d876a583c77f411387320ed42c78e0107ca044c92e47d3847608f43e94a0b878e0b0c2f049dd876e) (q (ReplayFast.packedGroup 6 0x108c86f90c3012a019413d9050812b186c0218443012a000a032c06308864ff4064405d80ba4144021844300b643fc032944f014e430a02ec0430886000c087805b00b9043e87490cf0846430c11c830b223e17b415792c5215a255c833405d814e43fc02e911b0c32010c8618039276a419c07380c988e6442a053c325000502563c7851311164dfc88f4087810e46c488d408780b643fc02ec0650086000c288847322163a9c91985eb20a23cb488b405b88c2010ea058002806f183c7304003808643fc043805b215a01bc02e803721d2000c86f892d2226424404a911f285a392c7fd90cf009e4d849b3911b02763a9c8854095810e010c87f803721d224b488990912576143c7fd9415089e1934acc90c2810f010c87f803721d224b48899091088611ec7fd8065014d016e02d805d925a444c2f885ed21860e2c88f405b808643fc01b90e9125a444c848942d266a3fea021c461025e010c01b90e9125a444c84885f10c19010e01b90e90006437c496911321223bbc30c861b0c2a43fc867911b08c21e4c71a88b326c20aac86190ad0a2e3fec8eb923100c2075c0a483190c0900de00190df125a444c01b8619010e43fa01bc00321be24b488990911dde3bc402190cf012a3fec02e80372186016c13c879304c609ec87f807f0106414413a844f20ce42b412f810f03ae047204ac04f08f607dc998405d80ba1c9488f405d8006437c02190cf125a444c84884690fa21ea402e80c90886113c87f91cf260222cc97690ac80bb424423491ed110a24b49dd9112808742441198095218604cc0218ffb00c6017402a90510e4a447c23487d10fb21e3c9fe93212216419c9c1847c80bb0254861892d222604cc2f8909100ba447c8f9846880bb182c28791f880874244021800321be013c23d92bb268207dc99a80a90986275488f9067215a017482884690162105a099c0952186000c86f892d222604cc064cffb009e0322099c92d2226018c227845721fe442c49691132122010c12688610fa2464c12a84ad095e275a04ad5a50129032622181f7015237dc03d910b089643fa04ac00321be016c3078eef04960bfc13d9051060e447c4969113212202547fd847b05a64b2a04ac5ed00c600f432282571106222c18c91930f1e095404a809326420a3c0ea81d7021a419c85682232b01021e30d8615219e446c04391b0814f20c4326406b860a419a001c13321fe032403590c300b6000c833892d222611ec201910b089624b488980c92576447c2f6813321fe1864321806b2186183c064924909fa11ec001906700ea016c84888850f4a092c05480a7266a0bac0ea812d215a41440a4803d02dd04ce064806b03e2430a064c06b2186000c833892d21223bbc7788ffb006e032409990ff063a110ca0a850d0a164c4218ec4af1ff6433c0319113221604840498789232615cc12941339ff60324867892d2226424401b844f0266265c8854133925a444c848803700d6430c09991172aaa046c18e413380b65592064c92d2226424401b806b2186032488b813321fe5554090811b22160c76a259050826724b4889831d2236185406491170bd6000c8339091066212bc321910b11161e3c099431d80064ed483340c98006419c064892d222601ac861831d0f1e222c19f438b8a1e505219fd1ef0886191a18ec92d222601ac861805b212204ccab2910a826700dc22b81211bea397404b90ff215a07748e790e880d7000c833892d22264244021806b1bf23fec889831d026643fa18ecffb22260cc425f831c8663115c257910a8267113c21c406ba22621848f6888500d604cc19f90fe8267445c88984bf026501ae2f886071d16442c743838f21fd000e49691130006430c2f8806b06623fec232847721fe442c18292bf1d0d0cc603584430006430c49691132122010ca1e891a863b446c30a93ba80d7000c861803f219e24b48899091008601ac147829b22360c7488b92671ff60454198433f8be218643204331925a444c00190c32122010c2fb87d90f1e00fc8678e5d284642b471a90fe863b000c861803f219e24b48899091008601ac14d911b0c660a3c303945b0841094625690fe80d71014828933b00d6445c87f85f70faa47b43f788850582046488584ad0267209488d406b8c3217c499d91172a7217da001c92d222642443078003000200f401b90511ff601ac867931d0fc220dc0f890ff060a442c23b92f280d7183c02d8eef00f20cfc1408dd121fe445c319911b0c3e47bc45184432911000e307805b125a444c77780031ff604cc03c833f1ba243fc319806b223647bc221931f2ade20d4828889d0502187c88b413380063fec4969113219e4c743f0883703e243fc182910b08ee47ba001c60f00b624b48899091022a04cc0ee81d721d242b400190cf263a1f843c791dd2301000e19891cf0106097496e90ff051e184c2278002826747bc221813321fe117c18e910a826747bc22194550f1248f402f931e825f47bc861411da4aa446a073c44d071503269da911a80db00fc86f806d20a2015409780c91ff601d40738443014d039e03a803f21be04bc02a861b0be2190c4419383128a43fa064c06d20a200fc86f827f222e00e422b8df91d5501b60368ffb08ae0474204406d807e437c03a813308f64f2201fc03f21fe09447fd806d21ea) (ReplayFast.packedGroup 6 0x186c2f8866f0c81008e47484d509a60e6c3ac86a9057608bc1638939134e0f945fe881714fe233c2f9858d0e96229430e865325de1ae444784c910ee22141fe83ff0c7e3b7c408401b803653740e4401b8aaa23a401d899d1262006c011802d0aa614fc0528a4d14be072c04694be807700ec2c1859b09ba175201dc55511d2259c498801b004600b42a980a5149a1524046818f20de296201cd185119e56d401bd4bd1c2100161cd85e28007019c0588796800324b4889800321ea0004228910b088e43fc04385ef111a24b4889800321ea000422a8ffb08a2442c22390ff000a430c40390df095a110c01b852f215a2a648678639256e12bc8d2884d2ab100de4969113000643d400084512216111c87f84431166433c25787e2800b00dc87480010886000c87a892d22261144885844721fe021c22a8ffb07f208c4023803903da07cc8569091029248c417987d10fae464c3d393e702da433c1038069095e437c833800500ce41443b68049027202bc06c4039806e43a40008443000643d4496911308a2442c22390ff010e11547fd807b080e414400290df00d204ec8679305014a424400c92310fa2464c9f390ad0a5e12bc45f4005925a444c00190f500021144885844721fe12b488d85ef000900de4969113000643d400084551ff61144885844721fe12b488d807b088617bc0fb8df7080e437c82894652186001612187d50fde551c0534001925a000c00080392216001486f90f51ff6444c01b888523a253549a6911704fe414201cc03908ce000c87a80011ff624b40879112800b000c87a80011ff600ec4969113006e220c445923d0f1e246c8338005096a12bc88d90ff0c2a39aa002c0011ff6000c87a803b006e222c3c7891b20ce22148e88005219e08ec01c892d222617bc885848302424d3425f8093012e414488d8061127642b4874895700bd00fe4148522806f24b43239112800b000c87a80011ff600ec49691130bde018c218887f2216446c0328250800300e40218001222e00dc86f8005219e00fc861892d2226186c00190f524260a048284001925a444c00290cf0c3600dc86f8039000643d42f78643258a2214441906723a24e0c87f846b22164e44000887f04a5001601c892d2226001430c80c8800b001400190f5125a444c2f793ed00ba442c24b9213222e41449df82812185001601c800321ea0104023905121860a0488b8005092e010e23f910a800b000c87a892d222617bc0209051008e430c14091170c86220c91e888523a20114848830b223e001401c83f908223bdc329846f08fe446c87f910b276a01aa01bc00321ea24b488985ef0086445c02e910b092e00dc3729213008e414413d90c2806f24b4889861b0c2a00dc867404381ce446c9b090cf00b600e4237804281cf000c87a827d218624b48898615277d032623790fe80bb11fc01cc92d2226191c07390ff0072000c87a805d1ff600ec49691130bde221444591d10f1e045c82880c922164e4426b911720ce12fc88d827f21be10c449d90ce8193032486f86ab22450326445878f01ce43fc00180c921e9045e4969113000643d402e8ffb110a4744445878f01ce43fc9a69321014e442a073c00321ea01747fd892d2cee444a01cc05d1ff624b4889800321ea039c01c810facee43fa073c92d27b2444a01cc039221643a400190f500ba3fec01d892d222617bc26b951d20ce42b425f911b0c2a0cbc828805d1ff624b4889800321ea14bc56b88b30bba433c4ab895f00bf07748484039a1d2000c87a805d1ff624b488980e71106222c39b919321fe1e3ca8e90ad095a12bc833805f007214bc45940e7800643d449691130bde4a74322808721fd032602e8ffb0076246c053c4af20cd021e49691130c2a04d202ec05d219e01e497c9091010e43fc4969113000643d494d888523a2390c88f871d2245021e02e90cf2602556404390c3256e025607d884c810f0174867807925f24244aac9301116614bc0439051009214b487493e127fd021e4969113000643d4a0d842f08c501b617194fa80d32204aac8271054e0a3c98083190c72098483388b30a2e01e411d892d22264ce42979091215a0524033806921d254b40ec82e3035a00c43d5804d23da48c4861406991024144058800321ea01041fc8eef126e4b2c861810d04621e5a02ec05d2186021c88b827d21be01a487f806d1072419a036c087222e24b4889800321ea17bc02e90c304fa437c03490ff2ae2446c03684b5221501b64969113000643d42f7868c80d301748618087222e09f486f804d125a444c30d800321ea01a4833806d08064144909910a80d3000c87a892d222617bc7418069221621fc09a408780ba430c49691130c36000c87a85ef0c8622148e881f520a2019487f806d925a444c00190f52ca215ac09b812d2216437c741906680cb000c87a892d2702444a02ec92d22260194442805c80cb000c87a8047125a50ec889405d80064edc87a405b800643d449693b92225010e93c90fe8073433c88d89d727f100de9b0911a8007010c001847b1ff5000e001803708f2444a01bc04308e6000c88580370a2250a48614037806e433c02d90ff0c3200e4073906700fe021c20a90de806f02540218443011200dc861850108e6442c0368116806f017401b800280bb010c22190e900ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x478c04082f508f205c40bd815907f20ffc0eb8505109e216406a817d07a210bc0be817102f605641fd87c5032e110c237c4631239075e1e88a891356118c23788c514822a3c37881d688f3035423bc3ad041d11ce09a844085eb0bd4040447188c2107a17acc250b2607f417983d115120bd4517446381e6118a237d5270616118e076803088870ffc4d5903113290cde1e4810e844b0f4c06c822485eb0fe41ff83fd0da60bd2040c081123d016e18583cf0b0a08948c581bb0ade030c02d8416861703cca9042f387fe0ff4138c1fd2755075e2c583ff07f658d4138878106de540a040c30b033e02044a581a112c60f3c7b841878736061a040c51705e6162c18581d7033e0684040833707f20ffc1fe839b2756061c2218ecf03b214447394337832e267c51d83cf278907d61cb834b030f0ffc1fe827306de4eaa040c3a7033e065c04083e90b0a11044d54081832e067c04083a7030e01444d58215079200a2040c197033e0684040936f131902060cb808103ea58844d54081832e0084040807f08c6064c19b8a4088c70fe41fd851121d90c2e17983fb07fe162c290878110da16ba179c1d707a2260c54482f3153e3d8418589b8882f01ac92c42f38b220f4420b82f31371105e2d283d11c7a28bc3a98a47075a0f3c1024315874e0f2410241d787a20c2c20b8463130626e40eb831508de242a18ac3d11c82158c2b48315085f1014517431589fa50a41fc83ff075613ec212842f109e14140ac8315041e0dfc1c380cb28a6238a217c517088610ba237c4fd0a2e0f441fc83ff088602cc2178a2f109e059428241d783ae145c27e83d107f20fec8768ff308de15620ebc1d7082d11ae0598a2e83af13f428b84430b220fe41ff842f065e213c0eb4463882e118c27e85170885075e0eb850488d301ec86a924688cf169407c937688870f441fc83fb1daa110c7674463885e21a455f445f8ece1e12220c3c900524dc220bc30b082e26f41e88a9f0b160ffc1fd840508822afc51a86e710d221642908197034229241e7835327f5105e1e883ff07f6105c4dc858b080a2afc4ca886910b214840cb81a10c7a2662221c4610ab110fe16a91d4882f105c3ed86e7080a10fc220c3ff07f658d48e68abe882f1d7420283f907fe105c282885110d62afc21fc3d1088228ba20bc40507a20ffc1fd83fd087e287c517839b0b1616bc9d5886910ea0dbc42c8821082d10fe220858b087e16ba220c3d1016658ac485443f87fe0fec1fe886910ea216440888210a420dbc1b58197034207641f1863d147510e60cb95ea88630ef4378851f0f02540a217c3ff07fa164440844238dce0aba138c3ff07f609c2179c3c305e623fa210c8e112d2219c4a5432f87fe0fec19744178a4207641f14415876e269a208c3d7021d10263b9942f20a5101e41089f284630eb48bb80cf07d2035c118440587f20ffca6486d324990f462a485530a7e1d941e8427184e250c2201c19713bd0f461fc83fb220243dc1cac41f083a005486a438f82e204da1c5c39906964c94729433f82c62194aa1433185ba3e3a197c27110b61482192c7a129d50c762cd85830b7d0c2e2c981fd07fe0ff4407830a85e71f243c082f28617216c1794307857a4de2182c7c72b090bfe21a897c85eb51cc2b042f387fe0fec0cf8520855f168c3ab42ab85ba0d4c90e808727f50a9e135837705c60a14490805380a600c2140c917179909fe8c288cf1bb909f64ba91cb128109c61fe83ff101d098ea6490311196156c9204261875a0354490425f8102229a02dc0c3271602f2022c04500b5095e2cd81390a4509562c6858f1935094e941820c84a30af4912424b875a0852121c6f10d0d08fe26689dc847b08f411f8b4302d62ec211fc16102ca309a11ecc03171a058c6aa412d825a510200dc01b136908ee00d89128473006c4ab423380361a12118c01b138d08be00d896a840b006c4d641f780360812061c01b0185003600d800c83eb006c21f41f3803624220f8c01b09f1072600d8440835b006c475418f8036237a0b7c01b11b905b600d88868277006c36b4139803621f209bc01b105d04d600d87f48267006c3ee412f8036179208ec01b0ee9045e00d8742821f006c39a40e780361a8206cc01b0ced032600d82f4815f006c1ca40a7803618aa04bc01b0c21024e00d85fa810f006c2f4407d8036179a035c01b0b8901a600d858880cb006c2bc4063803601f2030c01b0ae1017e00d84a28063006c01840438cba1bf2014c5630a45006e00d823f00be018c4e680291d92010c0e4806113ce0ec41d989c9138219f41e84043803600a47648061075e010a030c06300c22732031c01b00be0f242f080291d91017e4c5801b047a08e403189cd00be0e9405f82850cba00a42fa8ec912a2282c06a8a5111d1018e1da80618736006c11c8029134e0f9432e88190dc63e8c1d6895080bf006c11e823925f501761cb8a1c80b738948244047a2ba385c8b48455205d01165968e250f9d006e169801a808707fc1d691b6808319a4a59403b89a6277201bc58f13d900b646791850b2a00dc10f401b85a2006a011d48b2991006e4e6801b004623a415d839b13b2134c4e589dd13de1e344c5401b8036279a011c01b13ce273435586a50d361aa415d823b04720e6c0119103220a441c86590c113ba) (ReplayFast.packedGroup 6 0x135c5e283c909f209c45a444f988c22e4c13e8bb889af2bbc22f876705a209c467a858d09ae133426984d5185634ac1e08ce10ca21adc35a865d0cd246ecabd44d78b1a16c443587a109ae53ac5f644d78f4230ac7298d5c88c31d9c23044ad8ece5862230c2d110c500de01b8cf2823f0d2479d403788c200dc0e8811e892f0ec463a411f96e6118401b8c47023e074c1638cf515de125c1cd85e304d616c44349601079a332a24bc5af08d721a443a918510421f04ac2411f95de118401b8c471b562ea413582c708d6047a239c9751b3911ae8c2960127d60f346b9403788d6125c57784ad09ae0e6c01b8d2b0eb2544c269847289af163c68d8907230a21a42d884c3899a0f4224bcaef1902315c78c881f102a324423ec4d30b650f463ac83d088d72bbc0e9849708d611f2256cba9170a128e1cd803688fb36ac1cd847c88d732bc483834f230a047e2358d9c82270fdc08981118222047cb23449987421afc6ce44979902315c64f839b057a27742698c9088fb34dc4f68daa88c333cc23e846088ff46f4435447d8ece527a23dc3cb0eba53a2238c2dd1c191186ab48aef188e11845c28bc50f0646144348975177111862388aef188e11841688c4708f62d245c28bc50f061f1c3d094eb177111ee623847b1a6e30d448387c70f42394ca658d6888f70f0c3b394cb015a43841ab8747039a42bc0ce8c131ca63502239c9871a1d11c6ab48cf488d721a44ba446185a216342208443230a1f3443488d912ea16c4a7884cd09aa1d9c33486b50ca236c2221c78327d6343a220c2d108630e9c83042578b0651641f48051016f0f3c12b80b7243510be3ae949488430f4c0da8359126a096c19d8405812e0a9a014d451234253b40be8565019e04d4014837f02ae04da1ffc7c70f921fc4401961c87fb1bdc0e443fb86be2802021c33500862ca21fcc75f09ba0f468ec867f0dee1d4404b81c90c9e1ab2191c3c303fa4614467832310190dbe1e3876723a90cbe003859507860e5c1f28817119e1d2c3a4861d17fa269c36686d110f10c1e1e182291bbe597a040c3751045001e00389f11ec2020217fc399258107ce3dc886911821c449ee85b08103263404081f2800f07cc2c6800707fe0ff40fd93aa827704ec397864f2bb6017a17cc35711a10bd61cc81a90b2628120fac3b3060d06ae2c890d2830f0eb406a821681732974b0f40558b1e0e6c1da85b107ca046411040118da62a72004c5a109de16140ff82272316251c03e83850171001e0048011035607cc4f080070a8a0154040891880ab15142d0952b1256015449983c9105a0c54291893f037a10140eb892680ab0ef42c683ff07f60ff49d58625030e3b54190852f1d31001e4f0858d07f20ffc1fd83fd0102001c9d585af06d621ac8c4873b1d9e3b54230831323de3af4a0580551ce60be44ca400783ea101427e858d07fe0ff49d582f502b2001c50f83ab07f20fec7678ed5041e1184a17400787fe0fe42c685af10d62144281887510420ff49d5836f0c4a13f400385c7030e2a2c4568ecf28523af20fac2ff03ea296a17fc9e10b1a07d417f963311ed0bfe2d7886f10760fe41fd83e70a76293a0fac3ff07fa16349d5836b0b5e21ac8c4873b10ea20841b786250b9a171c2e181f515164b6c36a42f587f20ffc40485ae85e722e437a41f387a227a202ac5a107f20fec41683c9251a02dc29181f300aa14bc87641d7a8a2039a0d5c00903560f440eb950d1529075e040950d1ec226ca0d5c00900222a6c54083d1153e075c48784d307f20ff40d580bf0942210c48841ab8356056423b41ab87a22a7c0eb890f09a60fe41ff83fd05e6127c422884710a623242828a8f0356587c53142f387a22a7c1fc83ff0cba0eb412589210b0a285c5478505109e215c8c28821120e26f41388f1914c509c63b382d12c31075e1e88a9f010226f40dbc4e101f20b4c2e041ab835626f42d0831483570f440408a9e82ff13dc0de817526d500461e88983002216341ff83fd02fe06ac0db8271129506de10c8420835705fc4b483d1130600442c6800912fa0fe41ff83fb07fa4eac2d781fd10de252c41d8e1f122a0f9c4b682ff09b23e04269897282ff0f444c180110b1a0bcc4a5800912fa0ffc1fe86872756061c1a1817f122a07d41a4895d0662258a0bfc5a1036e466474c832112c502062c782f280232614004950d12f900264a9808103ae05fc17a842f0b16002417988e52ad623cc1978f61121d00262c581d507f20ff40048a5309a616ac4358843075a53f425040098b161734008800907fe171c2e185cb07f60e6c17985af030e21a4435887510b2462441096350a421cf478c832103561eac3d687af0992227445b86630de6134c3388890885f0f4448583d123c62a241e8840508d50cbe2c883ff07f610c217ac17f07a24a3417a956901ae033c1688a9f08e6235c2c889b9148e07f40d4832e85eb05fc94680bf07f20ff42c582f5120210bc267855711f50bd622182f509aa155c53342f58b160ffc1fe844105ea2692220d3710ac64a341fc83fb08820f248c59453032e06bc05b832f006201547b284af1ebd110e2c5928d017e0fe41fe84d3085f1284421886b0b5505fe0be817f07a210bc0bf817b07f20ffc1fd83fd0b164eac76784711da910be2178a8885eb07f46f441d78102)) (q (ReplayFast.packedGroup 6 0x14f4a958517043a180630d86011a0200ec6ad4601876e16342d78687165221ac43a861d2312208478c860119fd186e5c7803b16f118161cd89dc8c030e6c39d873d15161b3c365865f13ee172a2fac53d2a5602e61cb83b70b1a18143008a731b0234a45db8345153a02e486986d10d9a17d2302c397076e163430285f700222e72300c397076e134c4ba89dd10ea0af44108a19170517de1a58272806714f4a958033175a369c6bb860b0c023542019c0330a7a0eb42fb80d728a2083c6a48d4b1716012c02c85431a8e0234a33461584d60b1c14145f7806614f410e86151a9508762d0817f03ae04cc10e85f68c2b16846a48b8b0a86107c6a3808d08163fcc17dc0a527a601d4113421d8702514c25840d98b420f4c8c58523037a0362019c53d1aa621ac8c487f910d2233c2c6952b075a0e7ca64873b0e7a2e9c6b88d9b14ae1b44366865f068e0ef416c87490dde15e43be821d0066035c17d820e843b354ca9585a110d621b48c487b529922e9c6b883470a86364c046821d03ce065c0ac852302660dfca7d46118c1e317a01dc39b057a00ea307cc7f0c0a31f2306cb131612182e1a38a6a8c0f2e2c5d3860589a61634011460182fe514409980e7038617ee03e84f9896213e22fbc4f900f9075e0bf81d6802b008400a81928bdb14249f88a608a3f1bfc15a42538732094a1fbc0c507ed144e15d86ae847f0aec11f450d833a360a1eec0d700610ace1cc8397180908960b281e284270f741598213044a126615d949688e70e6c3bd953c844b084c11284990a1a2bbc2398cf303a21734623874702221c445f644738426089424c850d15de36a460f81d108e514365778cd7057a2fec69a8c5702220fda24cccf304262bbc2868499044a074415d826b0b9a0e6c6238cf519d225d443488752c0220841e683e32b66332a286c49904d6089410982bb05662bbc6d48c811b3a163c26985b110d221ac0e89185119e46246d5958529e2580451180db022a19a41bf83cd1ae656cca7a850d1a9a53242a88da28a1b13646ca8d9d075a09ac10982bb056605f40ca835f24da496c18691f91b464adc205900c800f17cc003440790d621d43bd84068a0353ac8e58974844b08ac24c403f87a609ac1d685fd007e089406c81352a4a462a01fc1af02e200fa24cc21315de126466b442387921d9ca7043eb873a0832109c21307bb1554159421384260a3c2f683eb15260f7464e81d11b9a17946e043eb8bda0e6c109828f15de0f741f581d30b9a48944d38bfd07ca134c40b8dc3119e17cc452874b0d72187432986711136227c2c4884b046a26bc19186f487d7074410943dd8456084a179c2f30ce1084e1598aef0bda0fac69a83dd0766108c64e80b31ace0ecc5fe86d31b8e0d3c6e682130cfe1d641ba92f487bb0fac2f682b31a6a0ecc57780b31ace0f746e691db10324624a648dc723c6108e61993791b810f7657780b31ace0f5c2d392c92332065c6c5842307b90fae2f682b315de0fac1cd851f07ca205c8c2881f102a11f42fd43eb95de3d8428988190f4246249d8961f0a1a14042fb935107d514061db85008a1b144c40c918927620e6c8f1850d13ba372401486d31ad117f61d696268bf732444838d2a87d70e6c28683ea8bef207c40a8817119e17cc5fd897b1ec230d42c689750e921d2c35c85f58cda19ac003c00725dd0fae4ee8dc2826f033c2b28137026a055a1b0c3a506c20faa2cfc2c30b3d16fe2b785be8be308ac64042ab8f4240a213cc3a904020b740da83cf2a4e3e240d682aa84eb09d413c83928bdb0acca4c8cd68bd35584a7545e7863a166c1eb960d0ea90ace1598b728bcb16541da839b134e2ff41f286610cbe205c46794cf29e2187435c85e28a43031429045e38ce222742e145e1876e0ec46c645dd8be6175636a88ab0ae5173e3999202856700dc3b28aef09ba154c67080ab056633a22e6c3b7076a327a2e5c6f5109615ca24bc3b5092d08c62c18230800f224c2e14003800e000a009c0070025171e0038ef682bb001c0ae45c5800e1db2007c007001d170e003883c8b7f001c4204589800e4b7a2bcc0070b9d15ce003883e8ae3001c43b456f800e1de22b5c26d0271147e1da83b318ad110e1d6825684132dcc28f8cd7006e2fb410482a985960f1c3b5826b0ac2137434186b50c963daa104caef041234ac2ad8c9101c255a46e195850f8e1e847298e0b1c0e35746dd8159074a11841ae82a884132bbca7587b9230a156cab48209088615861d294e48887110c6c68d3707763c22104c549192e08242a98c8a8ab71dac4bc4045808a2cb229dc6d90dbe0472104c0c509a20822095c08d025514b60b1903e8a4345d4388451f806e523c66b450fa85e1dcc10844fb8756095a01bc03719e5135e1d6801a806f00dc26b84fb0456143c57745139e32476c69b450f89a6143c15e8d2a8a1f3d84286c00709a634ac6e18a7707663c642c68833134e205c2f988cf0e961d24336866b25de1ae48bd44fb84563d84577849907362bbc4ee84fb1a6d14161a58cbe8a030ecc69b44fba0663c6226bc4d719ad0bee0ac923905f507c6163826b075a0f4c10081951e96496c04982b71442040c07e81f125cd13e6247952283e315a40f84499857a32ba239cdab09321e84435847289af33cc26b822b006d135eab4803715de) (q (ReplayFast.packedGroup 6 0x1c4c019950d0b3a145c2d48587020a133435586a30d3216cc434886b230a1e848c4965505c60cb429b91610aea036c235828d086911ae17b858f2c76183c6a88a7518450bde17b8c9a865b065c293832c85c7098c17186a0865b0cb4ada843585021844216cb4f26a217d4631432d885a0bdc2c786270c1e382c61142f798d6191c5b141058b52161c04c81910a2e041419684d505ee1bca196c1910a62098c84582e3099e2c7217bc5250a5e145c26a85b321163b6c88490e5215221bc294931105ee076441d843516a617dc5cb41058322188c2be823d0b1a422c2d784d30c5611ac64340538e4e1c4c2a1950d006616a4a95822b0132167428b85870dc60cb435586a30a56148c113853706ea0e0408280ff09ee0a2402982848a5708042ce852b091e12a403e918b06ea0e04ac88288865b1b9419686f3a1f2440c3798447083e43ba196c4d5099e0cb2379d0f92206111c22790ef009e3fda372c1910c4615f411e80b90c56422a371c2010b3a14bc29285f9044d1b6626a823c8d53013c9874529896e14a234dcac32b9e2c12324cacb2bf62c3a311cac5164a57ec583460d8c1a188c2238a968c4743ec22a8ff48c1b43b4878844f1fe517ee101959e885b326c8b88da688570d1453c40018a2e10ac216862300de0002298c649158e2ac40b08b0a80af0a24143805709610e1e5578a8b16250cb6595860d155d075e321820e80ff163cb224033aa1a00ca000c0010a6242ba019c03315e6075c019832d00fe14f428b854505c70edc2c68d530d0e2ca4434886b10ea18748c4882123b60e6c171833527621b5c15d827f04e60c6432985f30d720d0c37a912d115e23b42c4407f8a7a0cb40eb803300fd0b8e1cd83b70b1a354c139869b10ea20842fd407f87360edc2c683ad0a8a354c3438ef9066a09cc43a86e7057619741a188210bf61a6c4e981c51f1e0cf403f838705c6023c144469b962a268c58145fb95160d14554432d8066075c2c68b1d0a862c6c26785b110d6462429e86a083af00cc579803303ae0cb40ff85170a8a17ec18c80af1aa621ac8c483b716521a1c30e93b11df2587c35c86530dea5924458939b2a910cb60eb85430a7a17240198ad516362c741e184cf065a5524322c19701b618ca0ebc0330662075c2a285fb9aa621d441083b707361aa20ebc1d706630d4c19841d78066150c29e85c9163a2c6c2678b110d36259437386690db214bc0eb85fb030a191236cc17f0b421be41d6862d0c6610ec07f80e7020a14dc0b680d728d51b5e56d94c915a11aa61f1963915491a8658f94c916091a6e3128687077a2c42131cab716622c3c0b28b3104c62c3a34ac3b71431172673d85c88d231c7439583108d1b060ca074685a05a1ddc6fd914e8cef0edc1e08b328c87033c321466f8c9a2e841a28b968bf7070c0de85fa8cc713542698db28c9b0d241a58d448c8f059413146458b420eb42659439091e085c321c0d700f918e627a80968c57135434846078c0e2e92300c567017902e605c86008c4313d436345f9a62214da1eec3b72265015646088cb119a461440a882100a909461cb825086270e5c2fc408f819e0f72019c53d0066151404786210c560ed42c785af10d246148b88221032e036c2a183130c671be431687030cf60afa316c0970392193ca3d462b8c2a189e1da858f0c1e16742d7886910de21d48c2883b1042150c8b892271432065c6a28d651ac2356438383e7084e14da307cbbb172e183c5e046218b1e07fc5d68da109a616c4434886b230a462448392271a3e35dc057861f8a7a3544a648da6811f023c01983c30b1e145cb1d85af0c4a2ca4070886b2312187c82e861d2762587c35c88b48c3f163c2d78875104221ac8c483c3165221a4b1d80df0a2e003a30ac3ad0aca13dc12583e901ae064a047c53d0a8a00cc6a98869230a233c48395852b6a3844a7880db0dce19a404780a59aa621a446794f10cd2384430e86e7230a56d40cb958501b621bc41d886b2312145c30a8434811f065c2a2803303fe514437c85430c3e06748b0843d014a1884046808f1ff9188668a80af1ad9187e5be82bf032a072221acd4b171635248b08435084e351c1f3c40b07cd18561cf94c90e761cf45d38d9b14ae17cc366865f033a172a307c4d3004517de2c788910b62591c434886b10ea037c8c48821001f233c708918522e24ec4b0f96730d7217ccad9800e81b3366ca648d48806703642a2803303fe17dc5b18c9509a6183c29e8c9a8c1f16cc435887523122084a648a8b1e3231ac63c80af18b517de29e83b70b1a07fc5a785f50c1e318c1cd85af04e618542fb460f8bea07fc4ba88751042186c307828f12ea21a446788a510ea2084435918909a6224428b82f38c3a587c9d88a8b0cbe1b2c179461b8bee25d230ac349015e31c2307cc65151602bc63945f790ea2084b2491da8beb0edc2c6821d872e17da06cc5450066321429e8c7f0c1e317c2a18c7d16ae0c4c63d808d081602ac7f94033806617d4a95861501b251446b08b971386351206cc0d9043a358468289551e31185629e952b075a11f406c80d7041e015c30a447d9592186c50c881f102a29a423e8dbe8c372e245e08ba1057a230a2fac0330a7a54ac1d685170bea035ca28820f00ae186c11586008c370eb430a80b88beb00cc06c85f501b2) (ReplayFast.packedGroup 6 0x600082d301aa4842098c39922e60764a9e41158a3e54348ab80350a2e16c4434886b10de46144219189107605341e087b1226e19a433686e7022a07f403f95b5244e036c0cb8199002e04c42a1916109c2109c75f84850a7a203c06c82ab0d7a1bd4457884b09da22242058459104a127a0a5c6610d9a172a098c51f2a1a455c08a8017029a16c443491852b6a065c1e087b100fe0a8406d91370dce19a437c8543057e45840a5872b0a7a4cdc3164115829a0f043d886690a3e150c08a853d0209045600084e12a2e0b4c37c80b90cb614f42e480a9022a091c1a98130829b147ca8691570b6221ac8c48869230a32141df807f043e036c0cb861f0a8618cc29e85c882971384aac913081cb103c20685be806b147c01a851702962d3a01ad50d0a3e455c5d2892f175a2d5c1e087b1226e07f42d8807f1c0619a4335866d10d221ac43780db01ca038c55684e10a4e4614421883b098a3afc5d1821f084e1214407814d0d7a14f45d3840b093e128422d8459006a17ac2df414b876a163c2d88869230a087c43a882110d64624b2380e503fa37fc1cd873b2ce60a4c40986bb05de052a200c4e101b613148eb89a9080114a643a8821151630f2293c4db233d146e5e88e5318bd0abe1eb80f9055d0fde27080f90df20fdc262919f0876146a1fbc6f90cf60fdc3168543083d100683d913b098a0a5c8eb912e855f19fc2708401055d147e19380168a37172431644b587520922219c343080b0aec12443f580fa148a078c0f101ea05b2193c9df038606f407c84e100d218da004c5850b420024068894682ff16840bf832701a2032c231807d044d0c9e2d0817f07ce11bc03e846306650a7614e832687cf0eac0c2820e8667462c1c08601128d0b7e37c86df00bd09968eb82650cf61312155cd930c8e351a131c39b04e5005e000801707ea527a012c26b0049005e29e801684bb21ac124d1890491096655b8adf20ba2c6200bc01707ea1d8c000401780020b44a65800107ea0da41e482d1002e02b208ac6f904ba18b432595bc802f00041fa83a505a20fb400b825905be098c15583c10b5e2ca4435866923121b5caa480db0e5a000416886b5099a0ccc08a4303809a04c2155caa715fa191c57a4131809604c49f9425985220002124d4a30555009612c8249004a0e4a124c2e504b61012083c3030505022e5dd8c9520ba361a038ce0d17e101be27a806e808f011c6df406d837e01b2037c7090571011e6b086471775005e00083f5293e00041fa80170e5a0b4405640178a8a150c00083f5002e0b4405687190e4a0d742b0853d05220ccc023808b0b52161c05581910a2e041c037802b011a08046ed8fe11fca3f8c7ec94110c2e09247ee888300e210ca045c00105220b442d4854507ea005c29e854301561ad435b867b0cba025c045858723ea411439985290d0a0f9a23ed5df051111760ed8fd687eb1d9c00043e797ce33742808ce4822b0f0408a401780020b443b38543290a00043b382d1002e02b212ed1d729ee52dc12e94ff262d04562ae87b080df217c82285ad022a21a48c2806f1c06489c652406f988a30ec0378c4285d332b4a648ca2822b0454701905d1a11045663086471911041e65c8ce51346337a023cb6716e2268c5bb4017800216743b382d1292a158413881ff074a026429e801704d60f1c341839305d20fd44f1810725b24c048f38536802f00042b083330ece0b44a4a80ab0b3a09c402390450b6621b43da87250e321cb408a80172b0257f420f83e7096a12bc31d86390a6d0f9e22e916c822b1584199834305a21d9c1f381151faa3ffc81e81e5052e4a1208ac08d022a146c83f43e7a016450c046851a808f00043b382d1292a09c402384cd08f9011e000876705a25254055827107ce107c396804716d911f65b28e03169d1176023851a885b0a243048282883713bc30a42e98aee0ba41c940bd8062023c05e43e781ae005c51e406f82ca1b4c205806f0a12198442988c70e7d01be0b2840b011a142442a885710761edc1f3845d03c21864037954f0c810fde33d811d0c5a106c2e4432d8f6a556a019cc231e9e1c42000c00100650bde92088d8851b16bc8e58e0a85030b1c13583a911320a1436d86af1436091c28f40b98d6a1acc325809680031be429e85450a86172431686130c9610ec05c90f7222a44042f784470c7e4afc000411187620ecc57b40b98156196a052c3b7076231e2029c2bd1c4500ce29e803300a611f401980b92a1a04442938545014a0412088c5450a8616a401980b900a604442c685871de63bd4a86859d0a5613342d8868710d221ac37391850f42462419694110a6e15d4146842d05010446a8685f7058e43842a283f705ee163c1da81110c1e1d1cb2f8a69181114ae0c8910d0db2424a05cc03300a6543429880b90a4e151429581910c0e424c0b18165180114c6029803308fb15140c88531212502e6115803308fa151428b952b017111f6a8685f50a8a54ac23e461189a6380a239c86b10ea208423945f78bee044c64a81f518b517de5ff84a317b917d62fa8c0880a714f402945f59ac207d4682452b9b36140460e43f79b7e326c1fb8c308a4f369c6a895fb1845014e2a2805288d7192459844359e323482171c58d24c5041662f8c7f0c8e2d5a029c0530a860264395871d0e4e)))) (q (q (ReplayFast.packedGroup 6 0x2f547298c62844b0d1c11240418f72163402044ad859612b22aec3cd24ed0006000801689931a0c16680fb099110b616683cd03fe0eb413580d5236a10b42e7809701263e0a298c4e10d6914ae0c180248a4f0d4c0fb451f90d614a43d08bd11426146a098c58f10d221ac43a91850f422084913851f22e204c45f1451f84d635dc605960106ea46f2276c7a11846394c8de83a91aa1000600082cd01f61a0c2708145028613b4a8b8049015113b607d852689931384a7a449f81f61a0ca7a41f3874207ca063c19d0776031a21fc86910d646143d092270873394c6a24107817e041a1e3c3c704d65442148c43f0702532c14843ed874240fc3888159017e0c44aff828885230e9c06a85db2c0e4a320e2c5430df2172405c867b0c59000600b81c5000255a443383ed170234bc1488c5287db0004433956905aa071424f8c95077e1d9c64a808b1e460f141ab83ed0e0e10e224fc0010ece0f0427082d5165219a4246c8710d6911ee1e0858d2c822ca42d780db0cd221a42ae84c50532475a148c29120ba342a148c76705aa0f1414c818b087e1ee467f8e5317ed071600b8291038a133c000847b2ad2150c693447b80020a440e284cf10ce11ec2a18c5088f700040e282d50ece219c26683c308f50a460e2800110ce123414884cf0ac2150c6bf8c8d20ba2ed2246c00110ce0f0400081c50ece0b54266847b88f60e9c8ea94cb070203542ed82892bc6051a23dc001038a11a62c6876705aa133c2d78b2910d221ac33491850e8a264c5e98b430ac24fac60641c5838a005a21ad291041d0e1e1d182bf86ba092214cc3c506ae0fb41bb8822802300445b141c580021d9c53e414b982e41745a64009801201b64d49071053241aa023c1c500da045a008cbdd14ea31aa007cd1320ba316a004d13b225e0a5c83d4001891a052c15f950d001211ec10f80010a2e354c594862510d621d430e918910424ec4b0f8a8b0be61ae437a88af09924bba000cc952c76036c0004009801e0afc246950d0a860024008814b043e354c43a8821143210d4a95838702fe2a2c69f400988d203e40bf8009008d0046246800f02960afc2a18baf09aa2abcb1780f902fe2e740048b8f00222eda246c14b057e0e6c23d950d043e123424f84ed1aa621ac3d0851f17ee250c5ea451f841607647918c4289db30b464a858f1e4616bc250c1d9146d127e1f1881f102a354c64a858f04e512360a582bf08f654ac246848f86923322246c14b057e543410f839b07c6207c40a848d1aa630b2246c14b2a1a290c15f8cec88f70afc5b744698cc62b6205ec4b101791196101961a85eb0eec17a438f82f60e3a1b6c34b06d90c26184868c85e70ef417940a5876a029222cc0170425103e2328468881b0e8c23d412d80ea04b21c6c10d1ba5041e8dc826b078e0b0c1c683a5020d0fde1cc8a2a86570ed450242f383420caa16fc3d3144100ae0ea802a83ef0ea40fb410b8b26042a15fc53d001e052c2a182bf081e0b7c2c684cf2a1a0abc28b83f718a2348c0cd85af23122ca4343887510420bca1fbcd5310ea20844359189165219ac33686870a2e0fdc20642dfaa1a0abc267853d2a1a323416f963b1e461724322440faa1a133c1578b7f16b22ed41fbc39b12850b7e6468d590b1e087215fc543001e052c7b082bf05be005c1db8f6105be133c29e80f913a616341fb926314322a2c69e42df89a6133c2668ad901f2274c1698d7f151620643a285c118510afe26780170a7a03e44e98b9b17620fdc0088b8c855f0ecc1db83b518b50a761d983b71601087e1d983b71a5d05361cc827280870e6c77c82bb0085052e00784cd0a8618ac0a5859d043e345c5d28c7d163a0efca868da1200e2ca40cd95491e46417437386690f42462406d81971ade545c26382bf029a1234247853d183603641d5816d06a60b7ca60421f8296003c2a184cf18f634545d183bf0a7a0aac2e495490c8a3c8a0cdc58f2485052e00785430c56052c5d28b1d055e368407c858d0b5e21ac3d09189029a306c0bf800901b10536705853d1b35052e0078543099e2e8c267862b163603e40a58c1902fe0024155414b899e18ac58d82af1b3216343a29242822b0efc0fe93eb033a0b641a387c70f92460c3f888030539031e0b0903e806b0e84386886a801f147c28b950d006a031c0078c391966452c448861d0b1e16c44349185244e21ac8c485170a7a04545038d292c3e4ec432986cf0d72171c7e64115a296224430e83b50b1e16c44349185043e066443a88211432489c435918903fa145c1cd961f2762197c33086b90dea22bc3f38589046a2032007cb8916a20edc2c688912c8e16c4434886b10ea46148c48821043e019c00740c7806a543428f85171a3e455c68b89fb16fa313c1e187b1226e16c430e886910d646143d09189244e087c683819b0332031c5fa811519f60e7c39e873b0cbe052a08ac3c30b6221a48c2821f032e01fc06d853d06a60b747a2940923f218ca063d34b0d721c44abd80c70182197c33085be806b045401a851f029a163444885b10cd619b4434840f04fe1812207c58d0b6221d4410886b2312452c28b853d081b310c62289892c3e4ec454586cb0cc2172a150c3430491053608a83b3006a543428f8c4b0b1e591c2d880db10d221ac43a91850f42208410f813117e2) (ReplayFast.packedGroup 6 0x47f49d8873d04e60aec364865d0686015c187882b04ee02ecb2442a59aa621d4410886b076e16341558d5310ea208443583b70b1a0e6c8ed827305760a92155d189073647f439e8273057619741a18fcf1575010e0818d5310d646241db86870dce10042c682d30086035402bc3a907364ec439e82730d9219741a194c1004e0a2402b83812692020c9fd42a5868646241d4839b23b61cf412482c10cbe19843f6894f0b11010e16982dd1aa621ac8c486870dce0ea41db858d07364ec439e82730d9219741a195b7061e3f3c5e484e104020f3c7638043054a4802081caef02060b8c1ee83491995040e15582d3057e040c4358d52857f10b465742ab876e0e6cb178943188d079e36493b082070ea45f683530491003e004839b0012003c4ba887510421a5443587a126a2134c000810d0426452c378810b00a62f840818529045633e2081cc3b19460cd4078c65d0049003e0048d5310ea208434a8ae3001200040078d5310ea208434a86870dda1ba408182d31aa621ac8c483b7165219a4000839b066a1cec32e865f0cc2079c27e80f10d621c9c35940f18b5203c20f3c6d5115215c4b198a288207354c43a88210d2a21ac8c483b7102a1a1c37686e90b1a0e6c19a873b0cbe1984081857111521b541468be0820708d411b87e912b1003e1cd800e80c3161406a83ad05a6079a007c3b70b1a14141394009801e336c0008009001e54a415f80010426040c4ba8869119e37c466280610002084c1d681ff08020d4c16e94091e8a30fc1e78f89010e3b1c0e081bb0962023c05d8569049501860008213020625d443488cf1be233140008387075a07fc1e7806104d60b1c07fc0250b9e199c04b809327dd0186000821302060e1c21f83cf12ea21b43da84d3075a16948c5852328a603fc0cb81bb00c2023c107815923fe012c0f0808d0556136488684bd0d4a01121c3c213080230fa081c40115aa040c58281f115f20f042d284690e92235471e8781163e0e1c8d444698dce1bc458882a786a60b741e793fb281207040dd813901ce13e2081c40115aa1d4c2488b11087e2c7a012c2c704d60f3c1d681ff12420a1441580cf004a0e4c1588103054d10fe1e784d6870f065c0d08523079e2c4215fc0010012003c10995290b5e21ac43488cf1be20afc2808be4857f1e845618b111ca62c1412cc3a900230d4c238400f80120afc00782710ac2312c82e8cce801f00042d4800f07921184481400f85a2096422c858b09a61584a65800f002109660008aef15962afc43587a11ca62c3c168845f22fe096215fc009057e09c400082130b1a16bc43488cf1be210042b08c3c857f002415f42cb85960be21b7c5af064a21aa15fc2d1074a0afc1e4948c86cb000410942bf8002084c1d2858d0b5e21a44678df108020b4483085cb0a022b4a0a5cc81130e35ca083c2c52379003e2d7886b0f4227ac2e4814b087e0d940078107041904c611384750279041633d86b4801b03dc34489d080130004004800d011254a408285af10d221ac4679189026216dc2b18e408263022421682610cba1cf41b289eb0971041604485f1011210b482e8d7281130b341b7400d8012000409880890b520eb406a96331c82083c2b18567001a336c33b8b290cd203e427084c6801b0b4c1e7918b0a4603b4006804b028e03c62728558811354a41c380890802138416980d5075a58cc0a1820f01e20412044cc8120ba02246b941e79c32085c0bb81e700d612c4a6141e781ea02740a0408981aa0eb416984e10786346c2d78b292c8221a4436866901b61ed426291e9028201ec10b808902b2079c1a1920f005904c600082d50ece0e9c8ea961920c20ebc0e690af026227ac0d08c3c82631d9c16a83a723aa58641d79061015a17bc594872d0cd214c2004c001001204c41e3822b08f504c61e3822b059a0afc55f886910d604c42348dd709d90afea948dab190207cc8c28dd727d635ca004c00100120afc4338c23183e2fd480386f12c5e302a15fc2bf08f5172e2008df1179d11ee6118c1f08022f4215fc1d3057e16bc43488cf0b9637c42008561179d10061e189ea857f1d9c16a8bd9186a2fec270847a8013000415f800910ce336a004c001057e58bc0048abf10d221ac46787a11be2394c43386771a0e34ec59482d307420cd43a283a90cd21974200824901f21384358872920f900262c68001057e58bc43386771a360a340f98da3119e0b4c3a580f909c219a426291d70012133c2a68d94870f321468f85c91b550afe0e982bf0bee17ac55f886b001e1e842e48e53190a31ac16983868bd7074c6c685eb193d17de2fb8abf10d61e842348e5313d617241d78d1f08c234122fbc5611b550afe15f8abf10d221ac8c288cf0f4225346f88e5308d2317463683a908c20d741bf8e0c88d31e842b085f70a350afe30082bf190235cca3181f2857f0b542d7886b0f42394c15f85af10d2461491384691a1d0afe1d282bf18cd11a61e08b290cd20b54b208469080118062d7886b0f42394c2b08d4d0bef0b4c1a984b48beb1384ab645ef9b1a417464f45eba44e46140f945cb97fe2f742e4c3bf13d5149e05783918722149a2e3c34b197517062c7811e8b7f0ec41da8c708b5b0ed408f4587a0ba35ba250c3990b1e0ed42d7827309423c8a28fce531a9104c6098851e8aef)) (q (ReplayFast.packedGroup 6 0x30b46f88561181d052e7298d611be2158469f413b8a3e306a085c0a7001200046e18d9d00020024615858d2a3e394c22f8d5c814f029c0048abf021621a44359185119e1e84729813b029631f464a83a3002237c4638414b957e21a48c2894d0b9236844248d2e827715dc4a68d60821730b42008bd4814f00040e980091b8630ac6ce8001001232441b2876705aa042c6ae80a707460d744318d8306fe4a4c51f410b8786394c0b087b9207e0a64286410786960e5c1ef40f78f7203dc3de4103a41225fc8fb863c81db1c0444b8f7506a619cc33c813b0ab1029e16a818a80b70c2c02d80ed014e105c035837701a2030c09c84f281ff20148d440f790a607ec15140ef8da6545205dc2c7017503061d680d505a6015c1f3820f1c8205d42b18463026102ee1e783ad040209ac07f40a5875208041e7835305ba5304adb830f1f123d141848087020501ce1688290804b0eb406a8024801b19e402f400980020024006867f00e6162c2d7886910ea4614410901d15163d8444b8c3c80e7084c031c4e107a10036006800909a61d64086910d26ae13640558659011a3ff201dc3af1e7d009e1d383cb0b461d741f79218804b4b2446281cf00c6083a006c03b001a00940048027162241747b08ad4804f00247b080090002531c0134071858a1cc41ea92e704d60ea434594b501de08ec034956711cd009e0e68027014a06843ac90ae804f130c0a54025881a0022006c03b00120004038800d075a009c2c585af10da1ed40128b11160a068482e822515aa2c7c1eb85a70409009603994c70049029668385c918d9009601280d50b1616bc4359189075a0b4c1cf873d0eb21974144838126ad009e0068aef004e01ce06a83ad259258cc0e78434804f35cc82e8c80801b029400680270b160b142d7886b0f4201cc82e851b0d021062052c213158623bc5824027801a3d8401340739a76394c605400d9ae600343dc9185147e3d846404071aad2002201dcf370011009e2c585af10d61e8428d80250b92394c5fa402598be172467d400f8eb2539a006cc1f1ca63532004c009001a0004086821309a616cc43a88210216009c0078025007601c40f880c080e3134c2d988751042042c11580a5143231aa01dc10d0426134c2d98875104200ec1a48f191a2500ee5648072804b00240068001021a084c26985b310d646240858027001e00ec6258a85004900ee004800d09a616cc43a8821001e3c64659400d804e003c0048001007601c400680bb04262c642c580f18692098a05dc3ad01aa02ec2c589eb0b5e21d441080c128a23904107856302ea118c09882bb22de333a060ca8b18f102ee06a83ad1b1a17bc1a49451041e2a2c0ac817510360cb42374071801a1934038400d875e0ec456480a5163209ac162800c80e301c4039c58b04c501c65778d692c660db46e4403b804e003c004800119ea162c2d78869230a407401d8af31896015e06a83ad28a2092c107830b0ad205d425880ba807733d42c585af10d2461480e886b231200ec2168adf161e0e5c078873c807733d42c585af10d2461480e8875104200ec587829d143100ee01d8a19076658cc1b68d32807758bc6354027801e002401384d30b6621ac3d0935117e1009e0008009001e00ec0138cf50b1616bc4348875230a1ffc410901d00e2015c5658bdd17fe305c13583d301ee0b141a483b103420ac4ae5824d06cd015e1cc85af10d60ea402b83b11592041c58c40578b5e21d4410805680e3162c038839917e101c62d7887510420ecc02bc86b07c6488c1a482bb0085009e32680270b1616bc43587a100ae0ec421c8c1680af16bc43a8821143209cc1cc8c08804f1784013403b807633d42c585af10d2461480e805710d6462416e807115962f745ff82c50cfa0e6c39e865d105501c62c585af04b221aa02bc2dd07662fc42d7886b07520e64139834300e100ee18c803b00ae162c2d7886b0f4201cc06082c510d2461480e815b0d0610620adcbdd1ca631aa060cb0f1ca62b2a039cd051ca62ffa02bc0271a6e08ac2e6403b8766009c2c585af10d221ac43a88150f4246244108a19181228cc0fd839922e60834aa083e307ca056c0af81dd03b203049d8873d0cbe198424a93ab09d61b5445485710fca17141b98429049e0a4c03940279ad2263c61a400f801200040078027055625d4269810d0426452c378810b00ae00ec65281f10a51015e086821309a6042c4ba8875104200ec0ff914b0dce0d4c0578c391d8e06ec0e0808f00ad0aae0048027021a25d443587a126a221d44108869119e000410984d322961bc415585cb1e3208ac5f942ab8012009c4ba886b0f424d44007803b17be0a9605782c7072106263c38572820715ac76340579aa621ac8c486870dce0edc2c691db0576015a013c00f00120edc2c680010206009c0c4839b2c7209ca0c4c2d3054a354c4359189076e163406a818905a60e6c9d8873d04e61b2432e83430ede50a42708044854b354c43586870de20edc2c68043a3120e6c39e82730cba0d0c7e78be2804f040c34386ed0dd2100402182a505560b746a98875104221ac8c483b7165219a434386e708020ea42c6839b23b64ec413982bb0d920d0c02b80272b6e0c3c13b8ae105be2b32155cd5310ea208443591890d0e1b9c1db858d051e0b741d483db0736) (q (ReplayFast.packedGroup 6 0x34601b8b388083044407c962f07320ecc16984e1028602fc93d820d008236da065d1a129da034406580f2857f1bc46f8885d1ced0a5e378913682230a5c16b8ca304f20d7c01483a908b20b7c55e811115ee0b8c58082bf1be20aec18742df84f200a422c82e3159232cc1af82df05760ea46528bdf1be20c3e12488d285bf16345fe89a723b618142f9881709aa233c3a588a50ca6187435c86710aae226c4ff858885af116416b82df15c50c2637d95da84bb097455f42d785ae0a5c171830915e50c2e435840524450c2614b835f00520ea422c83b3057e0aec55f886b200e092437386f11b9e2b02179cdf1119e07ca15fc39b057e1162171c0c907f6060420842df87660af42c58e5885af0a5c1cd82bd0766151410982bf8b16488a14bc2bf006e579c14b8b79154e2e2416f897517010a5e14b8aa905ae0b7e435918902964ec216bd5e71aa62ada14bc3b32bce0af478c881f102a0b5c14b8b9685af052c5fe42bf9ec20afc1cd803716f62aac5d082bd13ba0b3e2698b9c857f3d8415f82cd806e2d9215fc03716ee11643789153057a2a9214bc975171d086e0fe819d07fe086c14b829310010ad61da851485634044809845120190ab61bb9374855702140e542a9829e49c2146c47513bd063e07d8093056903c68fa80f082af0b64146411f876a047c50c413585a6093a079c1350aca158c291822706fe03cc231818f02ad0a8e166868311e103fe2c882f30de2068407f410589c2041214eccc105b2333214cc3c303521bc4944874c852b0d6416b945c82d305240b4800285230d24131428d869646b4083424f835e027c127428b852a0f8a0d9c4e10f1502f606a846308de06cc05e426d81ea00c20d7c87313be0e040d781b3026a01a4a614263876e463a127c9df01f206bc0d9813d80d204f20b9c173030200c211bd5d31ad5081613694c2838b08d411b880c814f18bc05341bb8b420fd20adcb7503760aa40ad8b810ab62d6cab48205155e2eec3c18561173a1f1c8c487a10b2a0efc16883a50ed61374a478549168a2edcae78b8f08c20d740e2837f0702084c0d483ec840b156c0ad8b5b05a21dac167836924be2eec1e28343173a532c29f8b8f02ce2ee20adc561040a156c168876b09ba55a4a47854916ee093c59b8aa316aa2d740fd94eb0f72098c0e2854316a606440ad8b5902d613446544263919e13742cb82130b2213a43a688110cd2121427186b50982097c263424f840a1584ab48b77049e098ca7585e90f722dec8c28eff0a7e084a131c2050ab655a45bb8549156214fc2b08aab0786084c55986f107e5093ea4782050ac255a45bb8549168e14fc59f83c304260894538420585a21dac27381c106d2497c39687190e4a0dfc10286b4849b2dec3788b84844b2cfc3788b48840b524cb18811c83772dd40dd820516d5087e04a849e843b47ac5b44205858e09ac63784dd04561a0c3b286b30d6a19743968b772c3e23045a788cf230a58048968a23055a53d20ddc1bb16dd070632786670d6d06ee5b58b7503822d940dd8205154a08740fa876509ba0c7459c421d8eca07d459b83ad09ba15242a98b5d081226fc5ac420596ca07c61a78aa483832dd416994ad0eca139c59c85530a9244340ad859883770fe45bb418b823a02e20afc3b70f721e8413f865482b747d490a86b6818305fc060413b81b6273a08fc27f102d042e26f80f9028503c6a14828a81db08ac5ad40138292004a05dc3432ce5029e3ad92291506160c2d383d70e62231425d8628806f002407680bb0b52000401b80a7157e21d44108cc91516334a076c0a70086002400080bb01da009408f858b021616fc07889eb18e1047e6c18d9d1922125c1cd85c081db03b405d80a700122afc4348875230a208408f8f610085047e085811522e22a2c63840ed8176010c0048001185658ac07641158342067c638410b8b0e31f2061d2c9061623140dd80c307ce118a076cd9d0942324205dd5690085029e79b804281171d6407640898c060a1a021c009000202240458dc3157e0e6c434886b10ea46148c48821203a4ec49608c950d92361c052800907364b046c380431ac2286405d821e8117022400480010116029c6748abf0d0e21ac378918900124ec436480a51991029e04580090002029c2008c42814f0edc2c68c910736047c6c183530b5e4a7c4a18869057644b4695408b876e00240458abf10ea20841cd85c707c5022e0008009076e163410e8d5c811300240448da1008609c43b38043074e00040048dc3192a022c2e483572b9234ba044c0430112002400080a7157e100443488cf1be2042c22f8cd2821731f42b08c70814f084c6558d9c811300240008089157e21a44678df1199211046694089842636746ae82d5074e0e7c044876720c234acb0c8d83022a3242021c0a7001200045f4839b021633b41cd8abf10ea2084960886b0f42394caa191890b160edc343922316521ba437682bb0276010c8c483b71652096409dca27066a1cec32985dc821729dc6e1858d076e2684146810b1b060d245458a9121a60c7c40b85f30ca6233c45286eb0dde1752085c9a11aba16341468dbb0dc212840528c90814f042c55f886b231221a446780a7001204ec22f8da1183637c49a58d6f02971b24052413b82162afc43587a110d2233c004813b0296) (ReplayFast.packedGroup 6 0x369cafd8d5085c7163c03f85b1077e21ac3d082c085bf0f0c1df8d1e858300b4ae78d1885375324608400bac8e49f414d889080070e641da858f2b9e05ac3dc87a102be456c8c2800310d645c41108abf0582019c00587ea835f0d140d7400b8f2a1ea400542d78ef6209a131c39704c50b3615e9222858b276c55f42bf9be245e41894263868a098a153d52b04250a860d482be810302040084235846a35c20d6c1ad1b39004e8c281fd044207140094279846a35da130c7592a0d08d61dd96528007044c1da8003046a0c8a061c3b50742163c0fe85af2c763c8c43587a1121a030c00942538d021d6435942478be609720e9c545042506be0d4832a835b36846f88d6e81172afc274932880e30bac01481a3058a149c0d1803705d600a412382a100e200040e981af04c2197404581ad073611b2045c001011609e45ab41af83460bac0148071048e00040e982a1021a00dc15281ad035e00dc0d182eb005201c40008247054a0a840d6825303a600ec59f41af835e2dca152c00103a62d6c0458b6316aa0bcc59b42a185d6212401441a385d600a4152824705d600a44248459006e074455f8869230a068c13c8eff16d109e65b1824316a909d60e690ae84bb07f42d78869230a21ac1e18b290c4a5614ada890d0ca6187437485190b864eac05a848a831346241d0957b2696243440685f30ca606220c0c037000206040b441ad835a2ea2129c3b507762e62126c1d908b904c60988bac809b0134a1a42499be22aaa123c2eb045600a601b802901e600b4012840d19561d9c1d1947f157e21a48c288cf048e2d546f88b62848f3bfc4838aaa835f0ea41cd94211dfe06a455b8b4d0f8e0cac16982a08053009401680f3006e06bc123802907360ecc4a18b76805316a401484a30766145c79180631565091e01b823f804a2d3a0d7c03716d506b65cc94211759068e5ab8eff173106065ce9421177503ce0c080f31956084a0c0c02d004a03cc1098cd70302311c0d182d30b1e0ecc5f681f300ae034413f85b1098633d20d1cc2500122dca0c0c0f319d105a601b8bb8829b0e842c795491e4616bc8e5801281a30ea41cd886b10ea0c5c124403b829a0d0c01d408b806e2d7a019c037175100b665182cd29320094166803301a206041578169184a068c045835f17fe2fcc2a28bfb157e58ec594886901b619a42fa802c834705a46128bdf0b1e0e6c1d4835f05ee498cb3983e5057609243e3917106421d24659416986be11640b48abf05ba022c435918927621b2472a8bde8303009461c40d1989e455c06883a9030230945fa81a31a0e00444358abf0a8a346a0d1c3190a8a40220c0cd1f078607f44fd83a906be2be422c8017157e13a4804862516523c8caa4886b27560b7437486ed0cae069c0d280dd10a200445fa8e551a2e044636480e581ca140a019c025059a30e401983b5030230942a281110346022c5f941a3876a594c6574181876a04440b4c459076a3c8c0d48ca480670ea41af8033184a2fd42a282d304ba346a019cc3908b205a42a887590066346201dc39b07520c2c2d74033989e00ec0194169832e06a431e8d06822359c431e40d18aa23462061c3b50b1e21a443591850f4245c4110917302d2597a05ed1a10ad205f40ff835b07460f1416e88d704ea4e92045c3a907360ed42c785af253e0534219886a8027019c009820a8007163c8c295b322e2088411487bb0346000a019d36307e5000e01e800280531d64385808a804b009401980bd005203440614029817a00cc0128029293233ea014c45f15f2345c7b08d1f005214045fa40c390ce33ea05ecf610066030c22f80bc818700cc012804316f900ce061962b0065030e0198135018500ce0198ae31ec2005c0888033004a52646a88d4d2a52352426985ab2ad621a4a218d3a822300cc01280c3006e55a45c540c3804a00cc1a68043171500ce7b0811101a2117c01281110302030c22c8207157e21ac3d080328187009408881810b4a0d7c00b83a904f2084c2a880c3163e2c443788df111a623548c48781269639dc364819725ca089c18081ad062106060c083c929f20d6c19b871d25c906060148c230b1a2b0c00b8279183e302c6f888d9102a25bc60d4111804a04440c08867008603045a041818222009422f803716822eb41e0858d155a00041098ba509a6202c37386f1054e2e62088c111004a010c4338b6a826337c45cc4111804a010c08880010426030c22f8aac81870f0459490070cd619b4374858d0b5e21ac3d094eb01850446021845f1759032e2b985c30fee122c9d540c38b1a16bc4359189165207ec1d083350e76243400340a58dc2029205ec04316f1010623c8e410bfa05c42b380bc804b044409a80252c560442012c02500862d9a012c041022203cc01280cb01861544b15813117f62fcc5fc8bff0de237c446a8781080639da098ccaf06be23f41d482d30491009607981310302009401b8b3a8303010c0608b3a826303cc01b81311ec22e22098cb85157e1a1c4358259049903ce2a2800081870f3c16e835128190106088962b0081009606180248083044402080d1875221cc0d7837f0302091c1af830c8083010401b8b7680af0e6412989a709364892020c1110082034402b817f08f20354a288e4102ea11bc2b1846327ee04c41cd823f027d))))) (q (q (q (ReplayFast.packedGroup 6 0x6b40e880d90736068cab48071000605da081c75902050366011802d034655a4038800308b2162c79b875901b221a48c281b7120e31f41b78bd102fa04da0dbd64b15a9068e01181a3035b280c01241a380160744011802d03460e6c0bb41a3804655a45828c5f0986380a011cf610016008c1cb81778eb2476437b87510cfe0f4404b81c902ee1334327851324f9008e0058022830f002c22c417b806e2a8a0bbc4590b1607443ac956926ae0f441d784cd2c9248920b8c53d0425008e011855103a255a40a4c037174a2d5c556861116f9008e01180d9802e2afc10940238b4655a400b831904260bac435918901b21a84269826100460b147018c7e82831a6c58f413787f647643a883fc821f068c55440e7869620843fe82fd020d007e0878171071e039c00f808e821f17f4087837f075a083c09b83e881cf16940bd8171071e039c199413b8b1616345e240d1858e4702058c7fb204d01ae1bb867480c31a0c15180fb200900ee03280d5075a17f409f8387041d00d62c585af10ea208447784010d2a2f42005c0012ad2002a000c06d006a000401b8b72806b002c1e3800b05aa01b403880d1006e00d41d3876720c200ec0564035801603442c7803700da00d45dd8b4d03e6461477f8561174100d6005806d01a200d42b08180806b002c3b3856101a2508400582d500da00dc2c78b3f16f607cc270827f0b5e00d489f403b96ce0d0c8e9816716d1002e031800a806744b41a182728017087c036807101a2000401b80b100162eec5e28b89175a2e5c16283731782133c0308bb4801701b401b80b101a20b7c038800b00662e2c5be82c5174e16140368037174a000470c8061030e2e8c0bb84cf04da00ec3d8400b80da00dc03880d100162e0409d8b8e801702c406882df00da01c4000803700d6002c5c98ca706e653242678bbd00c22eca005c0d105be02c4035806d006e01c42c7810d02820e6c00580e9099e2e440308b8c8283034416f80b1027601ae036803701a200040168923170a0b141978b83057613842c2806d01aa061c70c8177019a0184136814100d62dfc03d84cf13ca1312058c06d006e2ddc068806d0b1e00dc0588ba516fa2d0416981f309c209fc2d7803521b102c603680d1016201c40008037170a2d240b482b307d9050e1cd8336816301b403880d1006e02c40a18b3d07320cda0a1c06d006e0344058813b873e0cda058c02d01622afa068c0d100e60344ab4806d027600dc06887672bae0a9209dc86701a301b409d81b701a201b409dc037169d0346169822b00da00dc11f962b01a103263ac81c1019103461cf806d00e2000401b80f913be21ccb1784e10366050c1d78077017e09940618db70cd203445d68b4d0cde08a2068c001006e25dc46987a1041a2d245a082bf167d030e5c28b7d17120afc5bd40b190ea2084435839f16fa2cec16b8b8880db1e64001c21f000500e601695fb1a31000e2ab80030722154401c806d0a2e03cc03182f280db00e4001839100da018c0588da080db0954001803900da018c13c406d807215441c882550006163c2d8886b06b20b4c03184b505e500e62a28741000609542c7839100da133470288cf007206b4058c4cf0e8a23f46ca403986b200e2036c25507861544001858f072216c417187b110d6036c3d082c1007719a416984e1200a01b201cc3c3230a233c01c822129e222cc09d400380060954147858f0722075408680c30b5d004e1da8abf08e60532001c2550aae154403182d300260ed42c78391040e000c058803b099e358406885ae80770ed42c78207007615f2058c2eb0afa133c3bf8dbe807b00b4afd8d32800715440098391073207540868337005a000c69184cf1a51004e1da83910732163c0fd81d5021a591c70085b110d221ac43a91850f42462441091712cbe45cc80f8067029200f405880c305260dcc9a58013038a2034365856f06360b6a061c3b507ce030a12ac2d3043e093c12a839100c6455c2a88c7f055e317c1af84b524850abe0b587710a8a320212ac5510722093c03182af0b16163412a80f32bf631aa157c24f00c60e442ab82af040e0c8c01683ef07ba14d42678c6287df16c40688c3a8647081cafd832307de133c64742ed873207ec17683a305df1ee4460953122e50bb617682ef259d008e0118d1887df0abc1cc81fb0b624a9c434886b10ea1e8441091732b9e0f8c62a8c9b05da0e8a1f6c00b02be329c9ee965e87cf0e7443595f510e90f761d9803a87230b4c1c883d580ca58f21d1c3c112490e4603185570f322f94169824f043e2fc45f48be7099e2f7c5e4839b0015087e27082d3043d0e1e0b8826d819a09b21b9c3b50b1e07f41cb964724fa16c4149886b10ea1fc48c4882127620bbca9e4033800200ca078d42f01e10da61e6950880c3136c0304169800205a21b3c4df0f1501ce3b38072808f0f3c02342df876a0b7a102c02d1a0500a6175802881e70bac079404383aa010a066c0cd040900de0ea803686b70b1c21043378766250a196c59d0bf10cae26987a2864714745e9432182d61dc218cc58b0b1e320213cc2791b5509ce2c6827281d30ed40fe8abf09d221a440889432c762ca43438f23090e1224033861d01d10c5e32b86710fe6228a187c65126850c2e369883284e70edc13943018da65324925850885e7) (ReplayFast.packedGroup 6 0x362009c0130016015c000802500062be455e8b01076e0f9c55f401b830e015c00d80570116004c0008025004609f41908d28811700040098025000634cc1908bfe80af000c0218013003e002c2d28001004a000c02b8b83062a005c21f80c280af002c22c8013058a0092016c01310ce0004570401b8002004c012800b157a0c8457e40018006010c0458057002600b4012800104fa2dba000c08b0036000402b810d002e00b41e08b4509a644dc2b082248117526400040578002006c016801310ce015c550858d002e2abc57781f3119e158412440578002004c433855108b2004c0128029858a2bb2000c02d00260094000805702ee207c40a89750052006c0b480e31689015e00d8001005200b40098025168209f45d240298002043400d802d07821634009802508b2015c15e8177005220cc4d39153102e134c36686d10dda233c071874b0cd64bbc44789710ae1015e00d8001002600940868459005a0b142a880399b3609f460e4001803600b4009802500720e7c1e0858d000600045578aa1155a07cc02b81fb05da0e8c3dd82f107ed00e62a8806d08b2004c01282c5073e00b41e0858d00722cac56382bf03e6015c0fd95f7162a0e8c3a483cf036a0a5201cc06d08b22b0c1908b1e8037004c1388013003e006c086802d07821634012801704260b1401c843f021a005c10983c10b1a022c15f82cf0051022e086801704262e9405e8b9880732e9c1cb82cc803700e4009800b074e0f2400f801b022100e6009800b003e2ab422c8013003e002c0168025058a2ac415f843f155500b60018043002600941cf802d0006000400b82130b16022c01c83b3059a000c0008af281170d3400940398006000401c8b22807b000c00080170426162c6df846b06de30c201cc0030002308c7a78da106560faa016c013005a478c01280030002005c5dd8ab70276134c0148271175900b600980250006000400b82130b160b145e08dbf1662134c01484231b4d00a61d982508027002c0018013005200b40218b50805b00a40098acf0006316c0168039179609f46294039802600a40168459058a3154567800318b638a4627861b18a500a60098039007a00a40a180b5011605ea05ac0030169050e0018043166d04de5ab88ef18bd022e01b8b5b04fa2d4a01ec039002600f42a8808a81e72f545e780bd89a60a5a045c459017a022a071c3c10b160af43e940bd8b162afc434886b10ea233c4108df11e3202f42b08c7106de2f3a05ec0e317a20964636408b88b2162c55c8adb157e0b1417b886b15a237c41d4801115a500f622c858b0072004c0018adf17ba0dbc64a4039802600e401e808b0179038e62f82c518fd02f61e08459006e2d6c2698975226e21d4378882116aa3c642b08b56811700f401c80130aa211642c680bd157e21d44108f1929322afc435918910d2233c16284e9075a000c25c8c7d18be0d640be94c10d921cec39c808b06d6124a05ec3c1191e134c4ba913710ea1bc44108c731e32158463f403d8026000c01e80b580862d8a01ec4590072004c0018abf10ea208478c9499190900e600980030072010c55140398026000c56f83c10072478c56d403988b2000c56f83ad157e0b14435862515a24624378817d06be526456994c103ce2b52009c039017a004c01e8459035a00b40018bff11de2e2201ec437002702f4009803d016a05c201ec039017a004c0d1845909fa1004550803d155d03660018bff06de34ba05ec551002500f61d083bf0b1e07f40f981c507420efc2c781fd03e6461446795b52b0a1d2c3a48abf066a05340d380e30cda19ac374886b0cc203642bc4039802600e42a880f308b202f401e40f38aa2000c0218aa6817b0f0c01680371702019c4ba40b580062c042008aa680cf0e7c2c781fd10d221ac46781c523121d2c3a483350e761bb437480558ca61b442f1403d800632ca01cc4590026000c01c8e290ac200f43088180807b00e42b080131c5200dc0d19421155500e600980370aa205240f881a2802701540098067007a02d45fc8113007211641d282d12842418468640b588b200b41908022807b000c01e8bfe80cf10dc009c055002600b457e95fb1579004e02a8067016a0444563890503aa1164a108b150ac2004c58f40b580aa019c1e181fd08b22afc150886910d621d4aa48f23200e2ca413f8821034a1bb4374829f058a47f40c48ac10ac22b0a033c58f000611ac56583a901e6546c55f8eff10d6004458c405580ce00dc00b8213086e00b409b9499005a02d41e180bd1a52283468c84d300aa587c9d887b1226e198432f86cd0c3a178a05ec2c5005902d60018437005a0b146994067802e084c05e80b5022252640334111802e084c01b802915620b1455440b5805a0b1457e406780ce050c58f4067875a005c10994210786163c0fe8abf09d221a443593ab2a923c8c8038b2904fe21448c480b50cae019c0d286ed0dd206dc0be84ff163a2c4447a811113f906de27f86a0817b005c109800303462cc458082c5157e0efc1d68b0f10d63c8c0be918903522c6405e89fd03ce2c8a0d6c037005a2e0413e8b3a834700dc0018bbb1712184455b4177872e014a0aec3c30b1e07f427486252a922ca49d586ed01ba0c5a09bc2c5170503663d0839d204e24340ae4023805a0b145fc40038046)) (q (ReplayFast.packedGroup 6 0x3a60008ab481cb000469640e38002347206fc0011b5903760008ca081b300046e240d180022cd2065c0011a71030e0008db8817b00046ab40b5876e08a2059c375279502be15e94ba8117000461b8d8f1ad610ac6e5407f8b063b0a038c5510002155401b806d2bf633ba036c00117dd019e0008cea80af00046af4055800235aca648dca80870004671403f8002365c59382bd1a4900f61d684b1011e0a0a01cc02503a500d600080e1141e34b42f28d38804b0004012950501660004012950515e100962aa8024805b1bec15c4025806e00941b0802d002e0094000839f007e074401c8ca118ee00d48f19614807300041cf8593035e3332016c023004b15540008025005a081457f8033800202ca016c025005a00cc21180011bde00dc059800115ba2c5ca108b34806f00046604035a88a1cea019c01f000200b40128a2500022c346348d4f073658a4009402d888255ac0008025005a0eac0be89fd0d9200cc059800115ba2c8459a839b194e1cea019c3ab02fa0d649d281ff271e09dca76402d80022c346348d4f057a38247874025803e53740008025189100a60008c48804b1544a6e8001004a00a41ed802d1a621b4c0198d391e5620ca019c001004a00b469880010da61d6454e95131a2100b601280290b260e7c4f640298aaa0022012d4dd2932005a00dc0011999005e0008cd880270af41d98f331e1d002e0008cb080130004578400399ee0006000822b001201c400980010752000c163800b002e006c8de88d31be230f200dc017001201c4000801b00da0b1c005800300262f3c55c83bd01e5005e00480710002006c163800b0006004c1d49421033646f45f1400b8012149c0004003801200041d48003006e0b1c8de87c70a4e312c0048071002601b4000859f00063bfc58c81131aed00260058003008600b400b80250a0200a40048b8e804b00a4012402d805200240018043172d005e00b802980020d84014802d0066140400480011a92044c1158c62806700a4009858b001200cc0f98b08806700240168029160a0edc1d080130b160004163826b119e37c4a67897716061b9c33483cd06b200cc1b482b703720154568402d805200040048003161e3544089822b18d500a6004801b17c1009600480030086043a00bc0090036000c0218b3c8013002c00b80090aa200f401480250b1a16bc43587a11ca621a446780030ef6290c09884588053116400b8009007a16342d78869119e154400d8df1167e100402b8bce804b00040148458801300241658000801300f42c68039001216bc203858d0b5e21ac3d08e5323120e7c0008aad066a14049a584590da209741158136801300e401e8025007a00e4016801b0b1a0e7c00b84fd16820cd42d7886b23121cec36886cd006a084c004952b17a1015607e835a807b00dc01c8459000623e201cc551002d00de00d800317e100d600d8001045600d2016c01b004a2b0a014c2c3074a11fc55f4025872e006c139834b1671005e00b82130b1616bc0148025076e0f9c00d82c517d50096000801b002e084c2c585af10d61e84014803710d2233c6f89189005a00941d282c3237a0a6a01bc017042600dc00d82c5168e2ac413e8bb6805b005c10980290036050416280388053006c162803c804b0d54000401b8006010c00d40098b1a16bc43488cf230a075400481fd07865614ada94f11c22071406e81990c3a194c065401b804a01c45b3802d00ce0e5c014802500360434000828f002e084c15f8929173a134c4ba8891229621ac37686e923121cec02a873c80cf00a4033801b09a600940008003030203b2033c02d0b1a009400d810d0b620d9443488cf005200b40128001051e000c6f88131095a2d541e18066805b000c012802d16c6015e1158000805b163c00180250036043400080171776084c26985b110d2461477f80231741009600d8025005a015c000803f0026043403f9643076e44dc3788c3c80ff022c000803f04d60eb461d81ff00fd022e02b8013000200fc15f8029187901fe0be8351274a060c2ae4057800200fc009802906c2000c63e84b9242e25d2016c025000200fc0018c4a804b006c0fe80130b160004147802507865084016807f1122452cb2385b100ae187437480dd10d24614ada81a50a32204432b867111361f9c134839b101901fe0148013004a5084000828f09a613540ae8d790a9e360202bc0130786162c000828f00ce16c2016c02900020b1c0098025033621441e1942103fa162c135828f06c228e46b784d312ea01fc89b87b110d2019c06f80dd0dda1ba48c296011a7656d41bf835f034a14649368e55102208d4364865701c900a60118000804b00040098003004600940d486a709a633b2012c003199d008e1d681ff02021a0c163826b079a173c068825b0a56025c142401b80162a940ff8001002600fc1b0801b004600940148ad1015e090c56940298aa2004c0119421000207fc01f8361003600942c58029015e2c4c58a839b01d100a60cd91890b162c2c1cd873d0e7603a41234025960a2b5405794211621008e00083610036004c01f81ff00062c3c56f8b23015e0ed4b298b1880371544014801380da1162000c18700ae0004009801b004652640d640238036162c011401b805a004e2c5801b0026008c02b80010aa206b2011c0570002) (q (ReplayFast.packedGroup 6 0xcc1a4820d1e6e0d3c09d41158eb6179c2aa862f0a7e35ec13a40f1a95602ca074c8cf1be2074a068c0d102820e6407940d1872e0e7408040bd8302050408086dd035902c600a8212815f034407080ca80ab00cc4a0814080a30b6413494d8808f093c08a8d82807f0b2417c401584560052017c3490696083200acf610a8a150c0588271027a16840ad8051007e16140d8802f097e089c05883ad002a075a017c0b1075a03a42a2815b011a15942a1801504e216840eb81690a6e1c64383810d01560974078869d005d00fe028854502b63d842a18015016209c4074810d027a1684100853d03620eb401f8217008e107c32180cf015e02f42fd857f006213d421e811d0c9e015205ec575096e129c0b480ab047502be0588015075a085c1c2857b015d014602880bc815f005405885a1007e190c232811680a304f407480b104e23d842a2815b0b0a150c0d8808d0ace16840c980af029204ec02b82470736102c26891db00a22074094883b01b6537c22d40af8162161407482711ec2064c05781c503720c2c06c40af8a8a056c0588585027a03a41388f610a8606c40c9834b072e02342b381570b4213440dd81a9057a02bc8fe837100a2207406d812b1076132c24e842708b506ee0b2840b0da617b20c9c13d016209c42a2815b1ec2150c0d88141035a05dc0b2840b0601055e07580e30782037a075c3b70766032a05ec015127a02c202ac0ab01d501463cf881d0f3a46241f283b700a900fe1d69610802b02f41e780b104e204f42a2836300a202f41e983cf0a8a03a4086813d0a7a00542a1930307020dd40ac80b104e200fc078c25d021a0a54800807d853a010a01fc25d01e2056c01f808d05621aac80a4051817a193c028843b06fe1c8438a85250d8e0722028c1570a8a04f405e83750162168403e822302d215940c98051042905a638a853680fb03a405880bd0a8a043409e853d002a150c9818157079e09c41b183d3052a09741ba961326aa01f4028821520aa1a5ca1c41578a8a03a409e853d0a8602f41e783d3016209c40868015260605640ad87730c1a00fa07aca6f02b502f62d080bd231503ae1b1825d01d502f62a180f500b2012c29e8159016209c4074813d0a8a1684084815b2a56148c297803f011a1834396825d1fe100fe08680bd02d2079c01f81fd233a0e5c3698156836302f40b481e714de030a07ac545027a14f4b0981ba816354ac07a80b1043206c2058c0b1043e14f40dc40b181d203d41e482590a8a056c00d8347053e058431a865d04b215140ad801b1ca60b641a3839f02c202c412087b903f603d4ab4854301860ef4133429f818a394c3df879f09a202340928f27282d087e2a282592bf6044c305821e82fb08fc0be81a8853b02340884259827a00da07ac0e9027a1514115952b01ea03cc0a68205041a050412383a107660d241ef88190f424d4402b40f58a8a056ca95822b00da03d412c898e81eb04f429e80f4848f081415e8140838b05dc15e80e482bb058c0a440e9864e54ac123854501d204f40ae860b0a7a0712133c80d074a0b44133413d827a0a6e0198008852f03f49a880d884170e649a8820b00ae05ac0dc429584b6002207ac14101ea04020e1c06d018a019a0dec3752b89062e0e0818a827b033407c82d310e6277c1c081bd038601f49f9813c8527058431a42858a220aa213bc01d256508ee11d86850eee1a4a136cfdb1fbe11447f0413fa8a20ea406a820f02ea09b409f424f822a0674648416d891e334a09fc13f07520334720820f02da01ec99e423b8d0a08ec2298445204908ee80d844d22a108ce2b39372832713bc27b8192814f5414053408186a60b7440b8081103107e63b4878483bb00cc01b41b180da09c4014418381223f9c0ee908082fb0884305820482e7012c024928c82df0f3c09c93c481eb57ec0d6409f82fa00ccafd8186813704440cf802880cb0b4c1ea807109c20ea4169824f00ca1e6414980cd028a051c07d80f501a601a40b9823b0bfe07e4188830d0362060c13b839307b2168c348870f04661d3a032c0cd013e019404d80a105260b4c2708071075205bc2ff8311050a14ec34880b885270b4c1af83d500e10a3e1bb9426800300041cd94ba84670ea41fd8233050b0b841af8894850706dc2158186800f194c003427f8b26067c296427d870257940594001800248fa11bc001046d09e60008c2e84e7000414e415b8002056a135c001178509a6000962884cb0004b164261800257ba12ec0012779096e0008f2a84b300047a942558002362a128c001148909260008b60848f000458b42438002316211fc001170d08d60008a0e844b000454342218002344210fc001182908360008d4283ff00046c241fd800235f20f9c0011ae907c60008d8e83cf00046da41c580022cba0dcc0011b7906de0008c98836b00045df41af800236220d6c0011b4906a60008d30834f00046e541a5800232720d1c0011b51066e0008bda833300046494189800231da0c3c00118d106060008c8282fb000456e417b80022eaa0bbc0011b3d05a60008d9682bb0004586414d80022e520a4c0011ac5050e0008d66828300046a7413b800235aa09bc001173d04c60008bc6822700045a5411180022dd2087c00119e504060008c2081fb000461b40f38002301a076c00119dd) (ReplayFast.packedGroup 6 0x8ac091825b2b06003c0a7810d0eca03cc2a39398801f04340258213001e096c15e804708862f7c09195831c160c843de8ca310a6052ca9d404b801e096c15e804708862f7c09195830a72053c70587c3119a0cc4174400f808e0434153825b008e110c5f281232b06166c1e7800f19b603cc025822d01b6334c2c8825b018a53ac3df879f024a090407b8547029d012e12d81232b0603cc023844317ca065c0258cd3064a1eca079c5530119012e12d804708862f941d081232b06058c0f0814f02c2029465b404780961364023404b81e60aec08c825d0202439402582668233154c0234101821a03f413c404ba08e0464096905e808f03cc11b81fd02b602347f8804704820402023c04701e6056c04681fd19a6012c1cd8de717d10406079823704da056c0468ff68097011c13a81fd0095011e0798363030608dc136810102b60aec13f808d097a3fdc03f853f048208e40238fe684ff1cac18e427581e604342a4827504f30a6c1b1427581e6056c04681fd046e3fc2136c4dd030703cc0ad808d03fa08dc086829b0305099e87281211fe109660298ff283fb03cc0ad81fd046e02343b28ffc836f06dc0fbc1f7036e33141a38cb6846f043407980aa83fb03f412e4101857605e207ec49900ab096c07e805503a2000c1ac810d053608540688123057600a401b806d03fa44b41774055842a0404091818101fa0d6415d81d101be44b43dc805502ed03f60868545042603f409181f3030250840e880de81fb04342a2821302460a6c10a81d103ba03f415f801a81fb08dc07e80dd05ea07c212bc1871dfe0832012c025042507a6881804321dd03ce2aa810d053608542a28551042603cc07686d3006d03ce086829b01e502f605e81f2831b42a408c9058829f335415e8cac8247155415d94970456096a05ac26101fa036411b855e80970af40768cad17d61d940918cf1016a0314673403d8096053c03b81e9007a063205dc7c7230a12d440b80ba849f00942a08212834b16440d2424daa1a084a123c6311f0d03c61c0837501e1010e22a804284831344021423d88a6010a11dc4510085089e227804284471134021421f8896010a10ec4490085086e223804284331114021421788ae010a073c39701cd065616e819480ab4d4402a406189c201820f5c1eb050908560868038840b0b4c2ed41fd87860a2a0fdc3b9043507e61a785e483ef0d2c1a48cb4836f08745b5419b8312004c09b409f8336027c0db415d830e09244c7819a805f00bc0ae41e7822203b41b6803683af4d241be833906ee11f20e2c4e1268506ee2a485b90b6a5072046c08d00850086b0b80428033006401080a883534c440a2413d808604f44538a64833f58bc1468366832b0d4c43d411382f604c405a811282d7030c088415d826e0d140a64115890608ec02140538816010e0298cd10376045402182d5290d04560ca815d022a2f9c0e28e0b164a53ac6d7415d838a010c3b481a9022a05ac02187b9230a067c0ae804303f231020ddc0430ed206a408a816b8a9205ac0c8419f83ae33820aeceff129a05720c8c191212505760ae8cc6832b15240214193ac061b120b4c19f23050456a6e804280a7014c0ca8043032618bc663919d022a2f9c1cc81a902b60d242a4853f042605a45928d2326da36ba08ac1930086155408a815a8363199433986b280a7014c67283d109be010a0cac19318de010a0c9c05319c9060e1b18ff080a7010c0d880531972079c0c98cc7040e0e6c0dd83b700860f6c1d4818307ca0aecb2d8195237a1d944698df104261be40498cdd071a175c32e82808307079c40c87a10305064e0c983a9073602640dd83b707b60d4c008881907ca0aec0fb965a832732e4029c19303ce06ec01c8be705d6014c66e419383f607f45f3815b00860db40c985491911064e1cb81e70376010c2ca89ed0b5a064c6918023198d07f64d0815a83f7010c0dd83b703fa084c15f8cc7088607ea0fec09904020e5c17583b7008607f41028be70b060eb412b8231198e45dc20d815b15160d2416c860b0c86205c691935f06521b9c1964205931e44d20fec539008507ee5f3898f02b5064e1bc819281d303a440b41e795d206ee0dd81d78a7e010a0ddc1a9037633840ad8591008615243b284e71882337c18e839b19ba2f9c88680f72a8106ee0e281bb19c107160d4815a8377010c2a483b719be09fc0d8d4dd17cd06a62aa8042832714e4109405387321afc3d08819076e0f941f1834300a61ee446780c5021a0f6c0c98cc71972263c0ad804305760434a40965b225a31020c9cdf1060e0bfc189821318c2056c6c88cfc83074d4466e416b82b251b411e416382c655d4aa0416983420d24943415d8c5e339209ec26d027a426422b909a827b1154229909e825702441268182822f556419e8339010a054c0e540f3806e01b428380ec8197064401a815b210a030e00b834b006d00d601a8113029a05ac0da403584f205740794013806600dc00981d1021a000c5378379042614f4076401387b6096c009834b072e04341da8107056a205c10991852a1a030c06580352b09030e086834b072e0ad410983b5020e20743cf8817230a03843c185430186023409484d101b1004e1ed8033048e081408b839b01c200cc1da810d00260f7c10988172a1a4614ac2813a822f)))) (q (q (ReplayFast.packedGroup 6 0x15440284027858e138426e800905a2008c07e8027099a0854036802f01b203941a78176805f002429080e1015e08d40fc80e28047008c26e800b09ba009c00184dd00461384004815b053613642668595013e096c01b839f005e158400d402f85b20d1c0fd402389c21374004815b0046053c14d84d9011a02ac7eb819303863f0a011c69f09c21374004815b0536009c0288023005e14f4009821301be07cc0b38140804f074426e80b109c2002426c808f004e0ed4052804d014f15440ad40a5804e0f6c2708009042a029407080a6814b1384004821509b2138400484cd014a056a013c4e10012136426680b9004e038c10a80e102f6029604681290f36461405240b9aad213840368009099a038c070852102ed029e053823e81631384004956904b5029e00980e2814b3994126409f811a1f2a045cf372a1a095202dc2430042088202bc26f010e4d22010cf370ac20082026c06d07160772010c08b00ae0294010800900b601b40ad804d0cba01141498140809b008400484e100420024169809f01a60a1c07c804c813f0084004809f019a04e204fc02108ce0022010c02100ae0294045815b021a015c1e785a5045610fc0ab806d029e07742918e070696065c3de87a10f6a206409681df020e136408d81210245008602b80a5011605ec0a08177087e22f4036814f01b6394c06287bf0f3e027c26684d90041027e08681230a9a0902045c55100ad01760d684910281015e02b810d0ac2014600481dd00a2022c04f800f035a01b4a95832104250146028809f014e06d402e81a71342003c03640a780a2017407a836d0261022e02e809f05360144045822b014e07c40d78a6f026d029e004831302fa205c15e88c3119e069c6f880b08117014404f805d035a037c0f9817b01fe02c2028c0a7001203f414d805d00a204ec0a0820d01d2476a028c29b00120854053806d011606b402881f28117029c14d8009042a01b407e805d011657ec0d7826303a5029e14d8009042a02e40538045028102e602281ac814f002410a80b8813f0a6c00480a7013e01b402e80bd044a069c0d68149134206d407e81f9037102f60ee80b9abf601b2053c0a70012085408c817a814f002410a80a7030e004c0a640a780ba029c622824914de0372053c0090026056a03fc05d028206b40c080df02f625343e3885101dd01767b080632a1a084c053807f004a002479b80b9053601b405b82bb03a202f4141805d006d02f610681af03120884b0595ce81730a6c05e407f816e0aec053807f002d02de7b3808e814f0f2c168876110c64c1c1d3842f006b00d40c8408f80c60024a86808f01fa1562047d50d0ab252a4a8680630ab200940368f610536084c79b808f016e0c840538140816f06b40a4805d035d029e7b0806305365434109800904ae1f1c3d0820a811f3114190818680ff3d84031829b2a1a084c004815b002631140c386d32a2a0594073885680ef07341358363214900360d8800d0171012e0d681f31baa068a020c0870681007e01b8a6f01d9003e00f800f0096010414d404b801e01fc05b800f00fe06140ba84fb075651640ad804b014e023c099823104e208e40418077008e13c482f92e3218d01de03b8fef01e6030a025c04b014f137413f404b8b36003c1d5945900fe05d41388185011e514c13d82bb00ee38f4053804b02b6030c25985530d921094046825919aa20cc67840b785a605fc0cf404ba9ba019a007c15b016e003c079810d00ee09c422180c0801f056c13880b7001e012c0868271002e00dc1cb801b1ec2000c148817103cd012e02580d7019e05ba061d4dd001102de025815b04e2030c004858315ce2b8c08080b715ca0eb406783e9045e0f5c5798a6f15da1d4c0b8410181ae012a061c0d5009503061b181f71fe1012e8bb827101820024007815b01860eb4125820f0ac6005c2c28159045600541098f6102ae040440d87b503c6065c0d08523079e012c24881ae8183058c0204077818201dc2999441042103062cd935f0a4601d41ba944c808309c4b198479008205640ad80c1018658bc01b801b29b603b20a7c14f00d9060e1ba947682c70b4c08541619fe608ec7fc415fa116423410b8fd6824b057c092823d0476404a0afd1472022010c8a64125a01a085c8a44109a16e08f485a40eb879a22cc70a929881773ff487b821d220102560f48ff6810343dc886821922010156092805521e2086487d40558476087c876404580aa011202bd62f00110156b17806d1e6e002445e810901d655ac0ad898f03b901160228f3704ca01b402b800300ce00dc4d0815b00ca002402a937880af0a6c04a800a808b00a40368f3700ae00241698399008a01940ad800302be329c703965f0e7a076405f84e10cba56d48c18147050e02ec33486030d61015e0fa834f01b101160368f3704ca0e641f188190f420114004834f052d011603683991e6e09941f18819063e08a416980651f46056c4c7804501b2020402b40458cba02fc24d84e121ca01141a993cc8287407c40c87a114da394c0a1414f82c207720a5c17b01c605046ec81a2825b02340f240938e2e1c8c3278621012503de360872e805f00bc07b817a824b43e4877821b2205048e84581932095046600b8013005104061cd83de81ef00bc0f983470281012e14d820c801f) (ReplayFast.packedGroup 6 0x4400a8005003e05ac0ad800100da0344005814302b9002e00f801b007e00540a5818080030044002801f0032001c004801b01aa009432e80012c6600ca000c0070012004400f815b003605ac16984e10026003401f80150006002c0178000804b0044003800909c20b4c04486b0803f001c00484e1006100663348005007e006c003800905a61384009800d02ae004400a816b02b600e4001800b073600bc1f08817119e011c0d2874a800b001401f800700121c1c00c868f24ce1cac169833d2692071c0df8069051202cc0284019802200fc0028707000e002416984e10e56006403c92050d62578c00f83ad01aa09f4147833b007a083a00fc0110a8a006c29e80ca803300143838013000e002427082d3067a071c0df80690032025c35880b303ad006600287070c9654fa009c005002200fc00380090bb20b9437d9079004a004c2a2862100321c7c01640198df60b9431084e105a61ad44c987230032012c19e8375038e01a413e4013803e004a018c03b00e1007e0028309005a0d6400f402d805a0044af1801b000e0024002803f0bb241e42e98057040a011400b402d804a00fc2ec9079000a1bec00880070012138416986b10e52075c3018182804b006c003800905a6001418480b7007e176483c80110cd20194012868f006201bc01680390aca390402240318ba61c7c025805703790096003800900ca004400d80250027001c0048065007e176483c80050df60b942ef85d300220054169801301a60074156827d0081004e0038009007e176483c800505ca0c242ef85d3002213841698013006203540788041007a11da00fc0110036005400f807f0345007e00380090022056c16980b7003e000a018c0070012019401a40058036001c0028008801b1d640e0800c8023006c00380090022001603180048023001c00482d306a60c0c01b805301420274008835305ba3d140038009019a00c402e811d0a761bec173405d8ca20d4c16e8f450752001c00484e1002a0b4c3588665010e0cf40939297112a017a008c0070012014c04e801b007e040c1d484e1002a41e48cd949b01b604fc03680450022060418280de80a700dc003800905a60d4c18182dd1e8a019400a8277015201e419e87050df6072201bc00700120b4c1a983030a8a150c05492b100f24bfa00dd5690ece001c00482d300361384246401b8cd200dc2b0805306860d7400a80290036000c1398299021d014e00394e3001101461bb920700d500de01f800700120b4c01b83c520c20d5c383837700d60ce40e3919a806f524400380090f32056c039803700d900fe02e800700120b4c270803f04a6014c00280610c9e1a0c07d856d00a200b40974061800e0024169803f0389014e02e803f000e002427082d30ece1adc35980ad28e20ddc0494037802a00a400d800300a600da02ec007001200fc27082d3061e0182028c0070012138416986b30e361ac201fc0070012132402894d70cba00fc001961f002a2304014800700120b4c896403f800e002401f801680a31cb4395800700121384169933e804b009400b404b8df64d12023d4f111b21f340ad901d021d00e600a818101be05ec0b481a2806705ec02e81a2805f0054014811f006d009629e81e6800b008408880150052006c00b80050005008e16984e103150086003806500110056003800910ce005401780210e4e1cb40114015802a1cac0124015802a1534003800909c20b4c35b9115221a085c11d8ffd0d5243da011c25d21d500560038009026a008c00a85588047001c00482d30046532c27085430aae00e4007806d006603e4713403980420972019c0210742081c7b0822b02ae044c114804a805f00941af8022804b009400a810e804b001c0048021001e01b40118f6105a6006c0018df1096a234a011c023069a001c004815b001e01b4270822b05a603240ab8037131e005a011c00f00e1004ea5295dd0d6d001e003834d000e0b44a4b8029004a01b4003815b021a0f6c16883a50ece0fc41d781dd1ca61ee48c288ff0412008c2a1808d0026019a012c00705a2525c086802f008e00cc01780070ece120416882712b56056c0128039005206742a1801303fd011e2a180aa807304340bc95811fcd00ce0038271013d00be003810d05a21d9c13895ab004a09ac0e68fe7214605cc05580a300ea13640c64013821a02ac1208ff6800f005c0868051000e004c0534007805e00cc01c800701ba003c05a400780ee00bc023839b00b600cc13483df103246243d0810d00fa084c15f915303561bb437482510312003c03693512af6001c9a5407d821a14f40284077805e011c1cd805b006609a41ef8817119e00e40868051027608346f88170805f043401780210232056a01ccf371ec200cc134950d021a01f4036803900ed01f6086950d0426011c1cd805b006609a41ef8817230a014403e8eff10321e849a8819880fb15440cd405b80fa0ed41d983b100b6280ca6b818880fb09940108260804b0b44138807d021a009404d84310399026e04d90a3021a01f4012815b0136048404684d92151026e052810d00fa00941098271013501f62a180a50a8a01f2052c10d01e6093c0ad409f804600a2047c4e9067d014e2ca80c6809b2bac0298aec804f0eec7834023804601340139496809b138426e8023005f)) (q (ReplayFast.packedGroup 5 0x74006815b000e000c00f803702563a6c0048013004e005c0108023094a00ec00081510d8603da00fc003001a00fc00f8003003242e411d90ba803f001c853401d800e000c00e801f002e02ea00fc00d000600fa00ec007000601543938080803705b412084f0800f000c010800d0046502c003801b02b61e44095401b803a107a003c02b004e007c0018007079e148c45d80090952006a003c00d000600ac0038027005a502c0108025039e04ac0ad402d809e0bea015c003004600b40018023242a00340018023004a013c02c802a804b000c011841e803f007c101838307120804010800d005e072c0418025067100be1c18389067600963898ef2803f000c0119415001a4b1c1bd8389061a51f40db8eca801f00247238024800b008400f8247000a4cd4007872b0069003e0118005285e008c0068005001e00c499a84770057056c99b802b02bd007e00c8023000a0e54017801f098100c6a0a81eb048a0eac0ca400f80420014011800d039e107a002c023000a0b4c00781150a5e4b847c392ad1166104c2e89269031e00c4006803d0e56041201ec2d30366045c1c2803d002a06a201ec2d3020900c600781150a5e001416981b30079003e00282d303da4ac4024803103da09dc2978054800b49d408a852f048e4b840028f1d012a0034007802302b6006435a86ad04260aec168865d00820904669841519d901065768ae7009a023c55d4005804604542978085008207bc94b872b2b4604f400280110056056a020c115008601040a9852f048e03acb11801923d20012021c1150a5e00341554041822a14bc01ec00d039900de01b81090086085c8594035808200f401a8223207101068b49163044e40ba01ac21f0079006e00980270afe006c46d85d3083900960098085004a00ec0ea80348077007c252803a804b004c01392ad094a00ec0ad802524d100fe00380aa807b459c10b902a8037006c013850b007700242bf4039a1ca439c11d90e2806f3fac7f4823b1fd900d60aa84af095622fa019c2d326b6097c0a2400183760002018c10b000100be1198000805b143c0004029a5460002013c5b5000100962a580008047152400040218a7e000200fc5970001006e2c0800080331d9400040178b7a000200ac5bb0001004e2dc80008023160c000400d8aaa0002005c4dd0001002600085530131001e26f8000800b4a8400040038aa60006010800700120b4c2708001028e056c00d801501aa01b405f800501b6005c014871100b61ee48c2802711fe56140458002800b0004003800909c20b4c0a24001800e00240098023007e006c003800905a61384009800d02ae) (q (ReplayFast.packedGroup 2 0x60038003001a056c00e80050002002400980150022003c03d92f900720764843911504764432007c12503b605847fb4009803200a2002c003003a0034007920d0009000600080090023000c010801d11661c5419e88a726b600340ad947d0046004400990770066024400d8a2c8013000439380288003) (ReplayFast.packedGroup 1 0x160004395872d000600840118005221a445411d821721ee103c7fe400580160004395872d0006443488a821f2201)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34937 : (runProg 6 (evenMask 217) (s34937,get4 s34937 0) p34937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h56 h62 h64 h80 h84 h86 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s34937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z6818,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4382,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5116,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6016,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3774,(R (R Z7173 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u86 Z1140 86),(R Z4619 u102 102),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u108 Z1864 108),Z5262,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u120 Z2822 120),Z6196,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4015 u102 102),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z342 103)⟩,⟨Z1341,Z4825,Z1341,Z1341⟩,⟨Z2156,Z5514,Z2156,Z2156⟩,⟨(R u124 Z3032 124),Z6366,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z499,Z4170,Z499,Z499⟩,⟨(R u93 Z1490 93),(R Z4970 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z5673 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,Z6569,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R Z6847 u64 64),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z4428,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1761 u102 102),Z5143,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),Z6056,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z185,Z3823,(R Z7291 u64 64),Z185⟩,⟨Z1167,Z4733,Z1167,Z1167⟩,⟨(R Z1946 u46 46),Z5306,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2878 120),Z6242,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z372,(R (R Z4060 u20 20) u84 84),(R (R (R Z7487 u16 16) u64 64) u80 80),Z372⟩,⟨Z1370,Z4854,Z1370,Z1370⟩,⟨(R Z2211 u44 44),(R Z5542 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6432,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z522,Z4212,Z522,Z522⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5001,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2421 109),(R Z5724 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3397,Z6620,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,Z6889,(R u1 Z42 1)⟩,⟨Z883,Z4487,Z883,Z883⟩,⟨Z1815,(R (R Z5198 u20 20) u84 84),Z1815,Z1815⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6102,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z256,Z3873,(R (R Z7403 u16 16) u80 80),Z256⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z4756,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨(R u103 Z2024 103),(R (R Z5347 u20 20) u84 84),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2927 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z402,Z4098,(R Z7684 u64 64),Z402⟩,⟨Z1412,Z4910,Z1412,Z1412⟩,⟨(R u108 Z2275 108),Z5592,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3211,Z6472,Z3211,Z3211⟩⟩,⟨⟨Z555,(R (R Z4258 u20 20) u84 84),Z555,Z555⟩,⟨(R u29 Z1568 29),Z5041,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R Z5802 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,Z6713,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,(R (R Z7074 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z985 u84 84),Z4532,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u108 Z1846 108),Z5237,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2751 62),Z6148,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z308,Z3979,(R (R (R Z7433 u16 16) u64 64) u80 80),Z308⟩,⟨(R u93 Z1287 93),(R (R Z4785 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5376 u20 20) u84 84),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u124 Z2988 124),(R (R Z6326 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,Z4142,Z7770,Z471⟩,⟨(R u124 Z1458 124),Z4932,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z5624 u102 102),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R u120 Z3299 120),Z6534,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4291 u20 20) u84 84),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1628 u64 64),(R (R Z5075 u20 20) u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z6758,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,Z6823,(R u1 Z11 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4386 u102 102),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1712,Z5126,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z6028 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z141,Z3797,(R (R Z7193 u16 16) u80 80),Z141⟩,⟨(R u86 Z1145 86),Z4655,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u45 Z1880 45),Z5270,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2832 103),Z6204,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4028,(R (R Z7465 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1350,(R Z4829 u102 102),Z1350,Z1350⟩,⟨(R (R Z2162 u44 44) u46 46),Z5522,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3041,Z6390,Z3041,Z3041⟩⟩,⟨⟨Z504,(R (R Z4189 u20 20) u84 84),Z504,Z504⟩,⟨(R u93 Z1494 93),Z4978,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z5688,Z2382,Z2382⟩,⟨Z3351,Z6578,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z6852,(R u65 Z29 65)⟩,⟨(R Z773 u80 80),Z4441,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1785,Z5156,Z1785,Z1785⟩,⟨(R u113 Z2602 113),Z6066,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3842,(R (R Z7299 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1180,Z4738,Z1180,Z1180⟩,⟨(R u103 Z2007 103),(R (R Z5330 u20 20) u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2884 120),Z6256,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4073,(R Z7521 u64 64),(R Z378 u16 16)⟩,⟨Z1382,Z4867,Z1382,Z1382⟩,⟨(R u108 Z2220 108),(R Z5552 u102 102),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3096 124),Z6440,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z531,Z4226,Z531,Z531⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5006,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨Z2435,Z5738,Z2435,Z2435⟩,⟨Z3422,(R Z6628 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R (R Z6936 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u86 Z927 86),Z4511,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1822,(R (R Z5203 u20 20) u84 84),Z1822,Z1822⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6112 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z270 u22 22),Z3877,(R (R Z7413 u16 16) u80 80),(R Z270 u22 22)⟩,⟨Z1235,Z4762,Z1235,Z1235⟩,⟨(R u103 Z2028 103),(R (R (R Z5354 u20 20) u84 84) u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2946,(R (R Z6304 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),Z4122,Z7691,(R u1 Z408 1)⟩,⟨Z1419,Z4915,Z1419,Z1419⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z5599 u102 102),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6492 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4266 u20 20) u84 84),Z559,Z559⟩,⟨(R u93 Z1582 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),Z5842,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3463,(R (R Z6733 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R Z1065 u22 22),(R Z4556 u102 102),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1850,Z5242,Z1850,Z1850⟩,⟨Z2787,Z6160,Z2787,Z2787⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z3986 u20 20) u84 84),(R (R Z7442 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1304,(R (R Z4789 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R (R Z5384 u20 20) u84 84) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3011,(R (R Z6334 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z477,Z4147,(R Z7807 u64 64),Z477⟩,⟨(R u29 Z1470 29),(R (R Z4940 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5642,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3309 124),Z6540,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z593,(R (R Z4295 u20 20) u84 84),Z593,Z593⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5079 u20 20) u84 84) u102 102),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2522,Z5984,Z2522,Z2522⟩,⟨Z3540,Z6769,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,Z6831,(R u1 Z16 1)⟩,⟨(R Z719 u80 80),Z4402,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1733,Z5131,Z1733,Z1733⟩,⟨Z2574,Z6038,Z2574,Z2574⟩⟩,⟨⟨Z163,Z3811,(R (R Z7200 u16 16) u80 80),Z163⟩,⟨Z1149,Z4672,Z1149,Z1149⟩,⟨Z1925,(R Z5279 u102 102),Z1925,Z1925⟩,⟨(R u120 Z2869 120),Z6218,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z356,Z4048,(R (R Z7475 u16 16) u80 80),Z356⟩,⟨Z1356,Z4838,Z1356,Z1356⟩,⟨(R u108 Z2177 108),Z5527,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3082 124),Z6410,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z508,Z4198,Z508,Z508⟩,⟨(R u93 Z1498 93),Z4984,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R Z5708 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z6869,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4452,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,Z5177,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6080,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3853,Z7345,(R u1 Z195 1)⟩,⟨Z1195,Z4744,Z1195,Z1195⟩,⟨(R u103 Z2011 103),(R (R Z5335 u20 20) u84 84),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u120 Z2889 120),Z6264,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z383,Z4078,(R Z7611 u64 64),Z383⟩,⟨Z1394,Z4888,Z1394,Z1394⟩,⟨(R u108 Z2225 108),Z5567,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6452,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z541,Z4230,Z541,Z541⟩,⟨(R u29 Z1554 29),Z5014,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5755 u102 102),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3430,Z6664,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R (R Z6944 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z957 u20 20),Z4516,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,Z5225,Z1830,Z1830⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6122,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z284,Z3881,(R (R (R Z7422 u16 16) u64 64) u80 80),Z284⟩,⟨(R u120 (R u86 Z1242 86) 120),Z4771,(R u120 (R u86 Z1242 86) 120),(R u120 (R u86 Z1242 86) 120)⟩,⟨Z2043,(R (R Z5363 u20 20) u84 84),Z2043,Z2043⟩,⟨(R u62 Z2964 62),(R (R Z6310 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4126 u20 20) u84 84),Z7735,(R u65 Z441 65)⟩,⟨Z1442,Z4923,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5607,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3259,Z6500,Z3259,Z3259⟩⟩,⟨⟨Z563,(R (R Z4273 u20 20) u84 84),Z563,Z563⟩,⟨(R u93 Z1592 93),Z5062,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z5914,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,Z6740,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7110,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4588,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,(R Z5249 u102 102),Z1854,Z1854⟩,⟨(R (R Z2810 u39 39) u56 56),Z6170,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u103 Z330 103),Z3996,(R (R Z7447 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1317,(R (R Z4794 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u109 Z2115 109),(R (R Z5402 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3018,(R (R Z6344 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z4153 u102 102),Z486,Z486⟩,⟨(R u29 Z1477 29),(R (R Z4945 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z6554,Z3319,Z3319⟩⟩,⟨⟨Z605,(R (R Z4311 u20 20) u84 84),Z605,Z605⟩,⟨(R Z1656 u80 80),(R (R Z5087 u20 20) u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),Z5994,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3553,(R (R Z6782 u16 16) u80 80),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z6840,(R u65 Z21 65)⟩,⟨Z724,Z4420,Z724,Z724⟩,⟨Z1737,Z5138,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z6046,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3818,Z7249,(R Z167 u20 20)⟩,⟨Z1155,Z4690,Z1155,Z1155⟩,⟨Z1937,Z5293,Z1937,Z1937⟩,⟨(R u120 Z2874 120),(R (R Z6233 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z363,Z4055,(R (R (R Z7482 u16 16) u64 64) u80 80),Z363⟩,⟨Z1360,Z4848,Z1360,Z1360⟩,⟨Z2205,Z5535,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6418,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z513,Z4207,Z513,Z513⟩,⟨(R u29 Z1503 29),Z4991,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z5716,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3390,Z6608,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R Z6873 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4469,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1798 103),(R (R Z5194 u20 20) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),Z6090,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R Z7376 u64 64),(R u65 Z227 65)⟩,⟨Z1199,Z4751,Z1199,Z1199⟩,⟨(R u103 Z2016 103),(R (R Z5342 u20 20) u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2895 49),Z6288,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z392,(R Z4086 u102 102),Z7654,Z392⟩,⟨Z1408,(R (R Z4905 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u108 Z2269 108),Z5580,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),Z6460,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4235,Z546,Z546⟩,⟨(R u29 Z1564 29),(R Z5023 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2472 108),Z5782,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3451,(R Z6688 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R (R Z7053 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z979,Z4526,Z979,Z979⟩,⟨(R Z1839 u44 44),Z5230,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2708 113),Z6134,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R (R Z7426 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R u29 Z1255 29),(R Z4775 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5368 u20 20) u84 84),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u124 Z2976 124),(R (R Z6316 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,Z4137,(R Z7747 u64 64),Z459⟩,⟨(R u124 Z1449 124),Z4927,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2290 108),Z5616,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6516,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z568,(R (R (R Z4278 u20 20) u84 84) u102 102),Z568,Z568⟩,⟨Z1604,Z5067,Z1604,Z1604⟩,⟨(R u113 Z2512 113),Z5960,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z6751,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,Z7139,(R u65 Z117 65)⟩,⟨(R u86 Z1132 86),(R Z4600 u102 102),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u108 Z1858 108),Z5257,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2818 120),Z6180,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4008,(R (R Z7453 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1327,Z4815,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5509,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),Z6354,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z495,Z4164,Z495,Z495⟩,⟨(R u93 Z1486 93),Z4966,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z5663 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3325,Z6562,Z3325,Z3325⟩⟩,⟨⟨(R Z612 u80 80),Z4374,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6006,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3564,(R (R Z6787 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z6819,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4383,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5117,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6020,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3793,Z7180,(R u65 Z128 65)⟩,⟨(R u86 Z1142 86),(R Z4620 u102 102),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1867,Z5263,Z1867,Z1867⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6198,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z343,(R Z4016 u102 102),(R (R Z7462 u16 16) u80 80),Z343⟩,⟨Z1344,Z4826,Z1344,Z1344⟩,⟨(R (R Z2157 u44 44) u46 46),Z5516,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3033 124),Z6368,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z501,Z4171,Z501,Z501⟩,⟨(R u93 Z1491 93),Z4972,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z5674 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,Z6570,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z6848,(R u65 Z26 65)⟩,⟨Z767,Z4430,Z767,Z767⟩,⟨Z1762,Z5147,Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6058,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3824,(R (R Z7295 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1172,Z4734,Z1172,Z1172⟩,⟨(R Z1950 u46 46),(R (R Z5327 u20 20) u84 84),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2880 120),Z6248,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4065,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z374 u16 16)⟩,⟨Z1376,Z4858,Z1376,Z1376⟩,⟨(R Z2212 u44 44),Z5544,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3093 124),Z6434,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z524,Z4216,Z524,Z524⟩,⟨(R u93 Z1527 93),Z5002,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5732,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3399,Z6622,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z6893,(R u1 Z43 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z4488,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1818,(R (R (R Z5199 u20 20) u84 84) u102 102),Z1818,Z1818⟩,⟨(R (R Z2651 u20 20) u56 56),Z6106,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z260,Z3874,(R (R Z7409 u16 16) u80 80),Z260⟩,⟨(R u86 Z1229 86),Z4757,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u103 Z2025 103),(R (R Z5351 u20 20) u84 84),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2933 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4104,(R Z7686 u64 64),(R Z403 u80 80)⟩,⟨Z1413,Z4911,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5593,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3228,Z6476,Z3228,Z3228⟩⟩,⟨⟨Z556,(R (R Z4260 u20 20) u84 84),Z556,Z556⟩,⟨(R u29 Z1569 29),Z5042,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2493 49),(R Z5806 u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,(R (R Z6716 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7076 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z986 u84 84),Z4551,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1847,(R Z5238 u102 102),Z1847,Z1847⟩,⟨(R (R Z2757 u22 22) u56 56),Z6152,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z314,Z3980,(R (R Z7434 u16 16) u80 80),Z314⟩,⟨(R u93 Z1292 93),(R (R Z4786 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2073 120),(R (R Z5377 u20 20) u84 84),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2992,(R (R Z6328 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z472,Z4143,(R Z7775 u64 64),Z472⟩,⟨(R Z1460 u84 84),Z4936,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),Z5633,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3300,Z6536,Z3300,Z3300⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4292 u20 20) u84 84),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5076 u20 20) u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z5974,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,Z6761,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R Z6828 u64 64),(R u1 Z12 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4388 u102 102),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1723,Z5127,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6030,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z148,Z3799,(R (R Z7194 u16 16) u80 80),Z148⟩,⟨(R u86 Z1146 86),Z4656,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R Z1894 u39 39),Z5271,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2833 103),Z6210,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z347,Z4031,(R (R Z7466 u16 16) u80 80),Z347⟩,⟨Z1353,Z4831,Z1353,Z1353⟩,⟨(R u108 Z2164 108),(R Z5523 u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3044,Z6392,Z3044,Z3044⟩⟩,⟨⟨Z505,(R (R Z4190 u20 20) u84 84),Z505,Z505⟩,⟨(R u93 Z1495 93),Z4980,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z5693,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z6855 u64 64),(R u65 Z30 65)⟩,⟨(R Z774 u80 80),Z4442,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1786 u39 39),(R Z5159 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),Z6070,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3847,(R (R Z7301 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1181,Z4739,Z1181,Z1181⟩,⟨(R u103 Z2008 103),(R (R (R Z5331 u20 20) u84 84) u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2886 120),Z6258,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4075,Z7570,(R Z379 u16 16)⟩,⟨Z1383,(R Z4869 u102 102),Z1383,Z1383⟩,⟨(R u108 Z2222 108),(R Z5553 u102 102),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6442,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z533,Z4227,Z533,Z533⟩,⟨(R u93 Z1532 93),Z5007,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5742,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3424,Z6656,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R (R Z6938 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z933 u84 84),Z4512,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1824,(R (R Z5207 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6114,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z275,Z3878,(R (R Z7415 u16 16) u80 80),Z275⟩,⟨(R u120 Z1236 120),Z4767,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2029 103),(R (R Z5357 u20 20) u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u62 Z2952 62),(R (R Z6306 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4123,Z7699,(R u1 Z420 1)⟩,⟨Z1425,Z4916,Z1425,Z1425⟩,⟨(R u108 Z2281 108),Z5601,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6494,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z560,(R (R Z4268 u20 20) u84 84),Z560,Z560⟩,⟨(R u93 Z1583 93),Z5059,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2500 49),Z5846,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3464,Z6736,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,Z7099,(R u1 Z101 1)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4562,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1851,Z5246,Z1851,Z1851⟩,⟨Z2802,Z6162,Z2802,Z2802⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z3988 u20 20) u84 84),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z326 u39 39)⟩,⟨Z1307,(R (R (R Z4790 u20 20) u84 84) u102 102),Z1307,Z1307⟩,⟨(R u45 Z2095 45),(R (R (R Z5385 u20 20) u84 84) u102 102),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3012,(R (R Z6336 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z478,Z4148,(R Z7814 u64 64),Z478⟩,⟨(R u29 Z1471 29),(R (R Z4941 u20 20) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z5646,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3310 120),Z6546,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4296 u20 20) u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1653 u80 80),(R (R Z5081 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2523 49),Z5988,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3545,Z6771,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z6833,(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z4404,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1734,Z5132,Z1734,Z1734⟩,⟨Z2575,Z6040,Z2575,Z2575⟩⟩,⟨⟨(R Z164 u20 20),Z3813,(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z164 u20 20)⟩,⟨Z1151,Z4673,Z1151,Z1151⟩,⟨Z1930,(R Z5280 u102 102),Z1930,Z1930⟩,⟨(R u120 Z2871 120),Z6220,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z357,Z4050,(R (R Z7477 u16 16) u80 80),Z357⟩,⟨Z1357,(R Z4840 u102 102),Z1357,Z1357⟩,⟨Z2182,Z5531,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6412,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z509,Z4200,Z509,Z509⟩,⟨(R u93 Z1499 93),Z4985,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z5710,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z6596,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z6870,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4465,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),Z5178,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z6084,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,Z7354,(R u1 Z200 1)⟩,⟨Z1196,Z4745,Z1196,Z1196⟩,⟨(R u103 Z2012 103),(R (R Z5339 u20 20) u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2890 120),Z6272,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z385,Z4079,Z7635,Z385⟩,⟨Z1395,Z4893,Z1395,Z1395⟩,⟨Z2230,Z5571,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6454,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z543,Z4231,Z543,Z543⟩,⟨(R u29 Z1555 29),Z5015,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z5760 u102 102),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3433,(R Z6672 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z6951,(R u65 Z67 65)⟩,⟨(R Z958 u20 20),(R Z4519 u102 102),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,(R Z5226 u102 102),Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z6126,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3882,(R (R Z7423 u16 16) u80 80),(R u86 Z285 86)⟩,⟨(R u120 (R u86 Z1243 86) 120),Z4772,(R u120 (R u86 Z1243 86) 120),(R u120 (R u86 Z1243 86) 120)⟩,⟨Z2045,(R (R (R Z5364 u20 20) u84 84) u102 102),Z2045,Z2045⟩,⟨(R u62 Z2965 62),(R (R Z6312 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4127 u20 20) u84 84),Z7737,(R u65 Z446 65)⟩,⟨(R u124 Z1443 124),Z4924,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z5608 u102 102),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3260,Z6502,Z3260,Z3260⟩⟩,⟨⟨Z564,(R (R Z4274 u20 20) u84 84),Z564,Z564⟩,⟨(R u93 Z1593 93),Z5063,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z5954,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z6742,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z113,Z3763,(R Z7117 u64 64),Z113⟩,⟨(R u93 Z1083 93),(R Z4593 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1855 108),Z5251,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2815 120),(R (R Z6173 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z331,Z4003,(R (R Z7448 u16 16) u80 80),Z331⟩,⟨Z1321,(R (R Z4798 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R (R Z5403 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3021 u60 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z488,(R Z4155 u102 102),Z488,Z488⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z4946 u20 20) u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z5657,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,Z6556,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4312 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1657 u80 80),Z5103,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2527 49),Z5996,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3555,(R (R Z6783 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z6842,(R u65 Z22 65)⟩,⟨(R Z745 u16 16),Z4424,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1754,(R Z5139 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z6050,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z172,Z3820,Z7251,Z172⟩,⟨Z1158,Z4691,Z1158,Z1158⟩,⟨Z1940,Z5297,Z1940,Z1940⟩,⟨(R u120 Z2875 120),(R (R Z6234 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z365,Z4056,(R (R Z7484 u16 16) u80 80),Z365⟩,⟨Z1363,Z4849,Z1363,Z1363⟩,⟨Z2206,Z5536,Z2206,Z2206⟩,⟨(R u124 Z3089 124),Z6420,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z517,Z4208,Z517,Z517⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4992,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),(R Z5718 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3392,Z6612,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R Z6882 u64 64),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4471,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1808 103),(R (R Z5195 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,Z6092,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7387 u64 64),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z4752 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 Z2019 103),(R (R (R Z5343 u20 20) u84 84) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2902 49),(R Z6292 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z398,(R Z4088 u102 102),Z7663,Z398⟩,⟨Z1409,Z4907,Z1409,Z1409⟩,⟨(R u108 Z2270 108),Z5587,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6462,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z550,Z4250,Z550,Z550⟩,⟨(R u29 Z1565 29),(R Z5028 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2473 108),(R Z5796 u102 102),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3452,Z6696,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R (R Z7069 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z980,Z4527,Z980,Z980⟩,⟨(R Z1840 u44 44),Z5234,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2731,Z6136,Z2731,Z2731⟩⟩,⟨⟨Z300,Z3886,(R (R Z7428 u16 16) u80 80),Z300⟩,⟨Z1278,Z4777,Z1278,Z1278⟩,⟨(R u103 Z2063 103),(R (R Z5372 u20 20) u84 84),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2982,(R (R Z6318 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z460,Z4138,Z7755,Z460⟩,⟨Z1451,(R Z4928 u102 102),Z1451,Z1451⟩,⟨(R u45 Z2302 45),(R Z5618 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3296 124),Z6518,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z573,(R (R (R Z4280 u20 20) u84 84) u102 102),Z573,Z573⟩,⟨Z1606,Z5068,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z5964,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,Z6754,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,Z7148,(R u65 Z118 65)⟩,⟨(R u86 Z1133 86),(R Z4602 u102 102),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u108 Z1859 108),Z5258,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6182,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4011,(R (R Z7455 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1328,(R Z4817 u102 102),Z1328,Z1328⟩,⟨Z2133,Z5510,Z2133,Z2133⟩,⟨(R u124 Z3029 124),Z6358,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z496,Z4165,Z496,Z496⟩,⟨(R u93 Z1487 93),Z4967,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5666,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3327,Z6564,Z3327,Z3327⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4377,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5109,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6008,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3566,(R (R Z6791 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z6820,(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4384,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5121,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6024,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3794,(R (R Z7191 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u86 Z1143 86),Z4652,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1871,Z5267,Z1871,Z1871⟩,⟨(R u103 Z2827 103),Z6200,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4021,(R (R Z7463 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1347,Z4827,Z1347,Z1347⟩,⟨(R (R Z2158 u44 44) u46 46),Z5520,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3034 124),Z6378,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z502,Z4187,Z502,Z502⟩,⟨(R u93 Z1492 93),Z4973,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),(R Z5675 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,Z6572,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,Z6850,(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z4432,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5148 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2590 49),Z6062,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z189,Z3825,(R (R Z7296 u16 16) u80 80),Z189⟩,⟨Z1175,(R (R Z4735 u20 20) u84 84),Z1175,Z1175⟩,⟨(R u103 Z2004 103),(R (R Z5328 u20 20) u84 84),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2881 120),Z6252,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4070,Z7497,(R Z375 u16 16)⟩,⟨Z1380,Z4861,Z1380,Z1380⟩,⟨(R u108 Z2217 108),Z5546,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6436,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z525,(R Z4219 u102 102),Z525,Z525⟩,⟨(R u93 (R u86 Z1528 86) 93),(R Z5003 u102 102),(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5733,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3413,Z6624,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R (R Z6934 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),Z4493,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1819,(R (R Z5201 u20 20) u84 84),Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),Z6108,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z262,Z3875,(R (R Z7411 u16 16) u80 80),Z262⟩,⟨(R u86 Z1230 86),Z4758,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u103 Z2026 103),(R (R Z5352 u20 20) u84 84),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2939 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4118,Z7688,(R Z404 u80 80)⟩,⟨Z1414,(R Z4912 u102 102),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5597,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3229,Z6478,Z3229,Z3229⟩⟩,⟨⟨Z557,(R (R Z4262 u20 20) u84 84),Z557,Z557⟩,⟨(R u93 Z1580 93),Z5046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),(R Z5810 u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,Z6719,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R (R Z7078 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z988,Z4552,Z988,Z988⟩,⟨Z1848,Z5240,Z1848,Z1848⟩,⟨(R u120 (R u86 Z2764 86) 120),Z6154,(R u120 (R u86 Z2764 86) 120),(R u120 (R u86 Z2764 86) 120)⟩⟩,⟨⟨Z317,Z3983,(R (R Z7436 u16 16) u80 80),Z317⟩,⟨(R u93 Z1293 93),(R (R Z4787 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2075 120),(R (R Z5381 u20 20) u84 84),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z2997 u126 126),(R (R Z6330 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z475,Z4144,Z7784,Z475⟩,⟨(R u29 Z1468 29),(R (R Z4938 u20 20) u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5637,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6537,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4293 u20 20) u84 84),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5077 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z5976,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,Z6762,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z6829,(R u1 Z13 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4393,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1729,Z5128,Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z6034,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z159,Z3800,(R (R Z7196 u16 16) u80 80),Z159⟩,⟨(R u86 Z1147 86),Z4670,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5276,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2867 120),Z6212,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z353,Z4032,(R (R (R Z7467 u16 16) u64 64) u80 80),Z353⟩,⟨Z1354,Z4833,Z1354,Z1354⟩,⟨(R u108 Z2173 108),Z5525,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3051,Z6394,Z3051,Z3051⟩⟩,⟨⟨Z506,(R (R Z4191 u20 20) u84 84),Z506,Z506⟩,⟨(R u93 Z1496 93),Z4981,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z5697,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3355,Z6584,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z6857,(R u65 Z31 65)⟩,⟨Z776,Z4448,Z776,Z776⟩,⟨(R Z1787 u39 39),(R Z5164 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),Z6072,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3850,(R (R Z7305 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z1191,Z4740,Z1191,Z1191⟩,⟨(R u103 Z2009 103),(R (R Z5333 u20 20) u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2887 120),Z6260,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z380,Z4076,(R Z7577 u64 64),Z380⟩,⟨Z1388,(R Z4875 u102 102),Z1388,Z1388⟩,⟨(R u108 Z2223 108),(R Z5554 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z6446 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z536,Z4228,Z536,Z536⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5011,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5746,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3425,Z6658,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R (R Z6940 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z936,Z4514,Z936,Z936⟩,⟨Z1825,Z5223,Z1825,Z1825⟩,⟨(R u124 Z2662 124),Z6118,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u86 Z276 86),Z3879,(R (R Z7419 u16 16) u80 80),(R u86 Z276 86)⟩,⟨(R u120 Z1237 120),(R (R Z4768 u20 20) u84 84),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2030,(R (R Z5358 u20 20) u84 84),Z2030,Z2030⟩,⟨(R u62 Z2953 62),(R (R Z6308 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u1 Z421 1),Z4124,Z7706,(R u1 Z421 1)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4920,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5602,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3237 u61 61),Z6496,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z561,(R (R Z4270 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1590 93),Z5060,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),Z5856,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3465,Z6738,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R Z7106 u64 64),(R u1 Z102 1)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4564,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u108 Z1852 108),Z5247,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2805,Z6164,Z2805,Z2805⟩⟩,⟨⟨Z328,Z3993,(R (R Z7444 u16 16) u80 80),Z328⟩,⟨Z1310,(R (R Z4792 u20 20) u84 84),Z1310,Z1310⟩,⟨Z2107,(R (R (R Z5389 u20 20) u84 84) u102 102),Z2107,Z2107⟩,⟨Z3016,(R (R Z6340 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z480,Z4151,(R Z7816 u64 64),Z480⟩,⟨(R u29 Z1473 29),(R (R Z4942 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5653,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z6548,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4309 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1654,(R (R Z5082 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3546,Z6773,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z6838 u64 64),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4418,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1735,Z5133,Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3816,Z7240,(R Z165 u20 20)⟩,⟨Z1152,Z4675,Z1152,Z1152⟩,⟨Z1934,(R Z5284 u102 102),Z1934,Z1934⟩,⟨(R u120 Z2872 120),Z6224,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z359,Z4051,(R (R (R Z7478 u16 16) u64 64) u80 80),Z359⟩,⟨Z1358,Z4842,Z1358,Z1358⟩,⟨Z2187,Z5532,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6414,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z511,Z4203,Z511,Z511⟩,⟨Z1500,Z4986,Z1500,Z1500⟩,⟨(R u45 Z2398 45),Z5711,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,(R Z6600 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z6871,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4467,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1796 103),Z5182,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),Z6086,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3855,Z7356,(R u1 Z207 1)⟩,⟨Z1197,Z4746,Z1197,Z1197⟩,⟨(R u103 Z2013 103),(R (R Z5340 u20 20) u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2891 120),Z6276,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z386,Z4080,Z7643,Z386⟩,⟨Z1406,Z4897,Z1406,Z1406⟩,⟨Z2235,Z5572,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6456,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z544,Z4232,Z544,Z544⟩,⟨(R u29 Z1556 29),Z5020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2466 108),Z5769,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3434,Z6676,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z6971,(R u65 Z68 65)⟩,⟨(R Z959 u20 20),(R Z4520 u102 102),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,Z5228,Z1834,Z1834⟩,⟨(R u49 Z2688 49),Z6130,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3883,(R (R Z7424 u16 16) u80 80),(R u86 Z287 86)⟩,⟨(R u120 Z1247 120),Z4773,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2048,(R (R Z5366 u20 20) u84 84),Z2048,Z2048⟩,⟨(R Z2970 u60 60),(R (R Z6313 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4128 u20 20) u84 84),(R Z7740 u64 64),(R u65 Z447 65)⟩,⟨Z1445,Z4925,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5610,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3261,Z6504,Z3261,Z3261⟩⟩,⟨⟨Z565,(R (R Z4275 u20 20) u84 84),Z565,Z565⟩,⟨(R u93 Z1594 93),(R Z5064 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5956,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z6747 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,Z7128,(R u65 Z115 65)⟩,⟨(R u86 Z1122 86),(R Z4596 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1856,Z5252,Z1856,Z1856⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6176 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4005,(R (R Z7451 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1322,Z4813,Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R Z5407 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3023 u60 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z491,(R Z4156 u102 102),Z491,Z491⟩,⟨(R u93 Z1484 93),(R (R Z4947 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5658,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3321,Z6558,Z3321,Z3321⟩⟩,⟨⟨(R u108 Z607 108),Z4370,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1658 u80 80),Z5104,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2528 49),Z5998,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3559,(R (R Z6784 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z6843,(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z4426,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1759 u102 102),Z5141,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),Z6052,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z174,Z3821,Z7257,Z174⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨Z1943,Z5298,Z1943,Z1943⟩,⟨(R u120 Z2876 120),(R (R Z6236 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z366,(R (R Z4058 u20 20) u84 84),(R (R (R Z7485 u16 16) u64 64) u80 80),Z366⟩,⟨Z1368,(R Z4850 u102 102),Z1368,Z1368⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6426,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z518,Z4210,Z518,Z518⟩,⟨(R u29 Z1506 29),(R Z4993 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5719 u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3393,Z6614,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R Z6883 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4476,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1809 103),(R (R Z5196 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,Z6094,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3866,(R (R Z7398 u16 16) u80 80),Z244⟩,⟨Z1209,Z4754,Z1209,Z1209⟩,⟨(R u103 Z2021 103),(R (R Z5345 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2907 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z400 u80 80),Z4094,Z7665,(R Z400 u80 80)⟩,⟨Z1410,Z4908,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5588,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6464,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z551,Z4251,Z551,Z551⟩,⟨(R u29 Z1566 29),Z5036,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u108 Z2478 108),(R Z5797 u102 102),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3454,(R Z6700 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R (R Z7070 u16 16) u80 80),Z88⟩,⟨(R Z983 u84 84),Z4528,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1844 u44 44),Z5235,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2734,Z6138,Z2734,Z2734⟩⟩,⟨⟨Z302,Z3894,(R (R Z7430 u16 16) u80 80),Z302⟩,⟨(R u93 Z1281 93),Z4779,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R (R Z5373 u20 20) u84 84) u102 102),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u124 Z2986 124),(R (R Z6320 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z465,Z4139,(R Z7758 u64 64),Z465⟩,⟨(R u124 Z1452 124),Z4930,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2305 45),(R Z5619 u102 102),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3297 124),Z6524,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z579,(R (R Z4286 u20 20) u84 84),Z579,Z579⟩,⟨Z1611,Z5072,Z1611,Z1611⟩,⟨(R u113 Z2514 113),Z5968,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z6755,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R Z7151 u64 64),(R u65 Z125 65)⟩,⟨(R u86 Z1134 86),(R Z4604 u102 102),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1860,(R Z5259 u102 102),Z1860,Z1860⟩,⟨(R u120 Z2820 120),Z6192,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z340,Z4012,(R (R Z7458 u16 16) u80 80),Z340⟩,⟨Z1330,Z4819,Z1330,Z1330⟩,⟨Z2136,Z5511,Z2136,Z2136⟩,⟨(R u124 Z3030 124),Z6360,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,⟨(R u93 Z1488 93),Z4968,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5667,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3328,(R Z6566 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4380,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5110,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6012,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3570,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,Z6821,(R u1 Z7 1)⟩,⟨Z671,(R Z4385 u102 102),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5122,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6026 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3795,(R (R Z7192 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u86 Z1144 86),Z4653,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u45 Z1879 45),(R Z5268 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2830 103),Z6202,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4024,(R (R Z7464 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1348,Z4828,Z1348,Z1348⟩,⟨(R (R Z2159 u44 44) u46 46),Z5521,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3035 124),Z6386,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z503,Z4188,Z503,Z503⟩,⟨(R u93 Z1493 93),Z4974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z5679 u102 102),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3340,Z6577,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z6851,(R u65 Z28 65)⟩,⟨(R Z772 u80 80),(R Z4433 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z5150,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6064,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R (R Z7297 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1179,Z4737,Z1179,Z1179⟩,⟨(R u103 Z2006 103),(R (R Z5329 u20 20) u84 84),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2883 120),Z6254,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4071,(R Z7500 u64 64),(R Z377 u16 16)⟩,⟨Z1381,Z4863,Z1381,Z1381⟩,⟨(R u108 Z2219 108),Z5550,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6438,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z530,(R Z4220 u102 102),Z530,Z530⟩,⟨(R u93 Z1529 93),Z5005,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),Z5737,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3417,(R Z6626 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R (R Z6935 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u86 Z926 86),Z4495,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1821,(R (R Z5202 u20 20) u84 84),Z1821,Z1821⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6110 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z265,Z3876,(R (R Z7412 u16 16) u80 80),Z265⟩,⟨(R u120 (R u86 Z1231 86) 120),Z4761,(R u120 (R u86 Z1231 86) 120),(R u120 (R u86 Z1231 86) 120)⟩,⟨(R u103 Z2027 103),(R (R Z5353 u20 20) u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2942,(R (R Z6302 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z405 u80 80),Z4120,Z7689,(R Z405 u80 80)⟩,⟨Z1416,Z4914,Z1416,Z1416⟩,⟨(R u108 Z2279 108),Z5598,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6488,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z558,(R (R Z4264 u20 20) u84 84),Z558,Z558⟩,⟨(R u93 Z1581 93),Z5050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z5838,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,Z6723,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R (R Z7080 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1042,(R Z4555 u102 102),Z1042,Z1042⟩,⟨(R u108 Z1849 108),Z5241,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 (R u86 Z2773 86) 120),Z6156,(R u120 (R u86 Z2773 86) 120),(R u120 (R u86 Z2773 86) 120)⟩⟩,⟨⟨Z321,Z3984,(R (R Z7438 u16 16) u80 80),Z321⟩,⟨(R u93 Z1299 93),(R (R Z4788 u20 20) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2076 120),(R (R (R Z5383 u20 20) u84 84) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2999,(R (R Z6332 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z476,Z4146,(R Z7786 u64 64),Z476⟩,⟨(R u29 Z1469 29),(R (R Z4939 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5638,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6538,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4294 u20 20) u84 84),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5078 u20 20) u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z5980,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3525,(R (R Z6764 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z6830,(R u1 Z15 1)⟩,⟨(R Z718 u80 80),Z4401,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1730,(R Z5129 u102 102),Z1730,Z1730⟩,⟨(R u113 Z2558 113),Z6036,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3810,(R (R Z7199 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z1148,Z4671,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5278 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2868 120),Z6216,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z354,Z4047,(R (R Z7474 u16 16) u80 80),Z354⟩,⟨Z1355,Z4837,Z1355,Z1355⟩,⟨(R u108 Z2176 108),Z5526,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6402,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z507,(R (R Z4192 u20 20) u84 84),Z507,Z507⟩,⟨(R u93 Z1497 93),(R Z4982 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z5701,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3357,Z6586,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z6862 u64 64),(R u65 Z32 65)⟩,⟨Z830,Z4451,Z830,Z830⟩,⟨(R Z1788 u39 39),Z5173,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),Z6078,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3852,(R (R (R Z7306 u16 16) u64 64) u80 80),Z194⟩,⟨Z1193,(R Z4742 u102 102),Z1193,Z1193⟩,⟨(R u103 Z2010 103),(R (R Z5334 u20 20) u84 84),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2888 120),Z6262,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z382,Z4077,Z7608,Z382⟩,⟨Z1391,Z4884,Z1391,Z1391⟩,⟨(R u108 Z2224 108),(R Z5558 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3100 124),(R Z6448 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z539,Z4229,Z539,Z539⟩,⟨Z1553,(R Z5012 u102 102),Z1553,Z1553⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5754 u102 102),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3428,Z6660,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R (R Z6941 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z955,Z4515,Z955,Z955⟩,⟨Z1828,Z5224,Z1828,Z1828⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6120,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u86 Z281 86),Z3880,(R (R Z7421 u16 16) u80 80),(R u86 Z281 86)⟩,⟨(R u86 Z1241 86),Z4770,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2041,(R (R Z5362 u20 20) u84 84),Z2041,Z2041⟩,⟨(R u62 Z2963 62),(R (R Z6309 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4125 u20 20) u84 84),Z7733,(R u65 Z434 65)⟩,⟨Z1440,(R (R Z4921 u20 20) u84 84),Z1440,Z1440⟩,⟨(R u108 Z2283 108),Z5603,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3258,Z6498,Z3258,Z3258⟩⟩,⟨⟨Z562,(R (R Z4272 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1591 93),Z5061,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z5874,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3467,Z6739,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z7107,(R u1 Z103 1)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4568,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨(R u108 Z1853 108),Z5248,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6168 u64 64),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z329,Z3994,(R (R Z7445 u16 16) u80 80),Z329⟩,⟨Z1311,(R (R Z4793 u20 20) u84 84),Z1311,Z1311⟩,⟨(R u109 Z2110 109),(R (R Z5398 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3017,(R (R Z6342 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z483,Z4152,Z483,Z483⟩,⟨(R u29 Z1475 29),(R (R (R Z4943 u20 20) u84 84) u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2319 109),(R Z5654 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z6552,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4310 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1655 u80 80),(R (R Z5083 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z5992,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3547,(R (R Z6781 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z6839,(R u65 Z20 65)⟩,⟨Z722,Z4419,Z722,Z722⟩,⟨Z1736,Z5137,Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3817,Z7248,(R Z166 u20 20)⟩,⟨Z1154,Z4676,Z1154,Z1154⟩,⟨Z1936,Z5292,Z1936,Z1936⟩,⟨(R u120 Z2873 120),(R Z6232 u64 64),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z360,Z4054,(R (R Z7481 u16 16) u80 80),Z360⟩,⟨Z1359,Z4844,Z1359,Z1359⟩,⟨Z2189,(R Z5533 u102 102),Z2189,Z2189⟩,⟨(R u124 Z3087 124),Z6416,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨(R u29 Z1501 29),Z4990,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5712,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3385,Z6606,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z6872,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4468,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1797 103),Z5186,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),Z6088,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3856,Z7371,(R u65 Z221 65)⟩,⟨Z1198,Z4750,Z1198,Z1198⟩,⟨(R u103 Z2015 103),(R (R Z5341 u20 20) u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u120 Z2892 120),Z6278,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z391,Z4082,Z7646,Z391⟩,⟨Z1407,Z4904,Z1407,Z1407⟩,⟨Z2241,Z5576,Z2241,Z2241⟩,⟨(R u62 Z3176 62),Z6458,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z545,Z4234,Z545,Z545⟩,⟨(R u29 Z1557 29),(R Z5022 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2467 108),Z5773,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3439,Z6680,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z6974,(R u65 Z69 65)⟩,⟨(R Z960 u20 20),Z4525,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z5229,Z1837,Z1837⟩,⟨(R u49 Z2693 49),Z6132,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3884,(R (R Z7425 u16 16) u80 80),(R u86 Z290 86)⟩,⟨Z1254,Z4774,Z1254,Z1254⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5367 u20 20) u84 84),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 Z2975 124),(R (R Z6314 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z455,Z4136,Z7742,Z455⟩,⟨(R u124 Z1446 124),Z4926,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5612,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3263,Z6512,Z3263,Z3263⟩⟩,⟨⟨Z567,(R (R Z4276 u20 20) u84 84),Z567,Z567⟩,⟨(R u93 Z1595 93),Z5066,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z5958,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,(R (R Z6749 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,Z7131,(R u65 Z116 65)⟩,⟨(R u86 Z1127 86),(R Z4597 u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1857,Z5253,Z1857,Z1857⟩,⟨(R u120 Z2817 120),Z6178,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z334,Z4007,(R (R (R Z7452 u16 16) u64 64) u80 80),Z334⟩,⟨Z1323,Z4814,Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R Z5411 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),Z6350,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z492,Z4162,Z492,Z492⟩,⟨(R u93 Z1485 93),(R (R Z4951 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5662,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3323,Z6560,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z611 108),Z4373,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1659,(R Z5106 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6000,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3560,(R (R Z6785 u16 16) u80 80),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z6844,(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z4427,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1760 u102 102),Z5142,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2587 49),Z6054,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,Z3822,Z7266,Z178⟩,⟨Z1164,Z4707,Z1164,Z1164⟩,⟨(R Z1945 u46 46),Z5302,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2877 120),Z6238,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z369,(R (R Z4059 u20 20) u84 84),(R (R Z7486 u16 16) u80 80),Z369⟩,⟨Z1369,Z4852,Z1369,Z1369⟩,⟨(R Z2210 u44 44),Z5541,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3091 124),Z6428,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z519,Z4211,Z519,Z519⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4997,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2420 109),(R Z5720 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3395,Z6616,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R (R Z6886 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4486,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1810 103),(R (R Z5197 u20 20) u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6100 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z247,Z3868,(R (R Z7401 u16 16) u80 80),Z247⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z4755,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨(R u103 Z2022 103),(R (R Z5346 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4095,(R Z7666 u64 64),(R Z401 u80 80)⟩,⟨Z1411,Z4909,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z5589 u102 102),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6470,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z554,Z4252,Z554,Z554⟩,⟨(R u29 Z1567 29),Z5037,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2485 u80 80),(R Z5801 u102 102),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3455,Z6704,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R (R Z7071 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z984 u84 84),Z4530,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1845,Z5236,Z1845,Z1845⟩,⟨(R u62 Z2742 62),Z6146,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z305,Z3950,(R (R Z7432 u16 16) u80 80),Z305⟩,⟨(R u93 Z1286 93),Z4783,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2065 103),(R (R Z5375 u20 20) u84 84),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z2987 124),(R (R Z6325 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z470,Z4140,(R Z7767 u64 64),Z470⟩,⟨(R u124 Z1455 124),Z4931,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),(R Z5620 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3298 120),Z6533,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4288 u20 20) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z5074 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z6756,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7171 u64 64),(R u65 Z126 65)⟩,⟨(R u86 Z1137 86),(R Z4618 u102 102),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u108 Z1862 108),Z5261,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z6194,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4013 u102 102),(R (R Z7459 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1335,Z4821,Z1335,Z1335⟩,⟨Z2144,(R Z5512 u102 102),Z2144,Z2144⟩,⟨(R u124 Z3031 124),Z6362,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z498,Z4168,Z498,Z498⟩,⟨(R u93 Z1489 93),Z4969,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5671,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R Z6568 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4381,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6014,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,(R Z6817 u64 64),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34937 ok34937)
