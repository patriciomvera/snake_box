import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s39324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 720944) (lf 57349)) (node (lf 990895282651873428) (lf 6715317483540607893520) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630403) (lf 9371900862525073948744) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 138005219033176) (lf 16443580645) (lf 16443580645))) (node (node (lf 9739988966106397196292) (lf 98966985793588) (lf 891802892078989348) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 6715389545532692463640) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 936833944174329870) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387271) (lf 954852741669879836) (lf 129756331376696) (lf 96216999387271)) (node (lf 12148170899) (lf 8264952078723155656732) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 16846028880) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056435) (lf 8781388847497343172622) (lf 2056435) (lf 2056435))) (node (node (lf 117110136348821) (lf 878307492667850806) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 7379517380278345973806) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 138005084799024) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 6125057705276382412822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3539291) (lf 2097208) (lf 1597579)) (node (lf 1466531) (lf 6641611572038928285712) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 882790748243132424) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449927751) (lf 76974940848136) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 954842291477176336) (lf 936839987864404006) (lf 13490004101)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027415751) (lf 85222083657748) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 91268860657676) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 878307491996762156) (lf 1107993268392230980) (lf 44533509398537)) (node (lf 99517816152213) (lf 9371846795140289593372) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 137999715598372) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099734106334) (lf 140747018534926) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5838921751) (lf 954868679756505152) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 8265105211006091182126) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 891820488761327684) (lf 17114603743) (lf 17114603743)) (node (lf 3326245) (lf 140747555078166) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 17181491270) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 7379517363785671557136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 10403020812) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 9127264264) (lf 7047274569) (lf 7047274569))) (node (node (lf 1140957195) (lf 819738698689306648) (lf 129755525972016) (lf 1140957195)) (node (lf 61026184060943) (lf 9371810764144247308312) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978771065127054) (lf 738675561106538518) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023543) (lf 7674728317161321299980) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 864786790463569966) (lf 1044949469739286608) (lf 3422740499)) (node (lf 30239992635415) (lf 7379508371979579588652) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 137999849750566) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3285391) (lf 15838904340) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 1144024269602144328) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523358271) (lf 7896161325630509187124) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668560) (lf 140754334285892) (lf 140752589668560) (lf 140752589668560)) (node (lf 3424565) (lf 129752439128086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 135255500439656) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 9371900831738748370960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135164195684672269221896) (lf 1107970729880502284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307833233580) (lf 891787497708126216) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293082253) (lf 1144021517937393688) (lf 130857722298416) (lf 95118293082253)) (node (lf 1071961176664227982) (lf 7895981168451274506268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159329702032) (lf 1130538756467507222) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577650871) (lf 9529851918) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 878307492533633076) (lf 140753461166168) (lf 83417800140907063963435012)) (node (lf 35737953558553) (lf 7896107278036934131756) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 1062977065341222932) (lf 3162383) (lf 3162383))) (node (node (lf 10268885140) (lf 1144037459110920259) (lf 10268885140) (lf 10268885140)) (node (lf 11806208975238779568176) (lf 9371900852629469298742) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 114359611883600) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 16375513136) (lf 77978150488493595035746308)) (node (lf 157236471185422) (lf 7895909104260166680592) (lf 157236471185422) (lf 157236471185422)) (node (lf 5704851525) (lf 8265105231896812109908) (lf 5704851525) (lf 5704851525)) (node (lf 15906676933) (lf 1130534363923857512) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277830) (lf 702640711203520528) (lf 129753378652196) (lf 9740205143287027277830)) (node (lf 15772016811) (lf 7895981166252251250712) (lf 15772016811) (lf 15772016811)) (node (lf 614411) (lf 1130531059349127182) (lf 614411) (lf 614411)) (node (lf 7449944113) (lf 1044909887320686600) (lf 7449944113) (lf 7449944113))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 8560181070686570725444) (lf 11745222791)) (node (lf 16308920467) (lf 7822239228152575868956) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 16846225512) (lf 134704470319301) (lf 134704470319301)) (node (lf 25502318652) (lf 129751901929486) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822230218758660702340) (lf 963870386754863158) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466539) (lf 9371765740242601426990) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 108862053597240) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 8781388851895389683734) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3440993) (lf 127556503011396) (lf 1089541)) (node (lf 10773348923200854310916) (lf 7822203192758487072784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430052551) (lf 936833943771676680) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 81372987424776) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490135177) (lf 1008895936393117712) (lf 1062977066549182502) (lf 13490135177)) (node (lf 130304812884109) (lf 8264952076524132401176) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027382927) (lf 882790749048438804) (lf 14027382927) (lf 14027382927)) (node (lf 7852679253) (lf 108861046964236) (lf 7852679253) (lf 7852679253))) (node (node (lf 10035389090457605750792) (lf 963864884029186092) (lf 140753327652932) (lf 10035389090457605750792)) (node (lf 846776247694688404) (lf 8265105201110486532124) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151174) (lf 90170356072484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9408965512754617893054) (lf 6124994653782087483412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615582834823) (lf 1008911880586788928) (lf 100615582834823) (lf 100615582834823)) (node (lf 499757) (lf 7379517383576880857140) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 107762542116932) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 129752438865942) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 130855843250256) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 9371765723749927010320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 85221546786828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 9127526408) (lf 15638241481) (lf 15638241481))) (node (node (lf 1946296333) (lf 864774695634100248) (lf 129755660206128) (lf 1946296333)) (node (lf 61026049777679) (lf 9371846792941266337816) (lf 61026049777679) (lf 61026049777679)) (node (lf 663625) (lf 137998776008726) (lf 663625) (lf 663625)) (node (lf 65427854778423) (lf 1062963870664622092) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14161191059) (lf 900815587818102830) (lf 140751447720016) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7084369473998944649260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 891803996086911014) (lf 48934106603545) (lf 48934106603545)) (node (lf 3416479) (lf 81367618945044) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346057) (lf 1008922875703066708) (lf 48929945346057) (lf 48929945346057)) (node (lf 516143) (lf 9371909858729212428340) (lf 516143) (lf 516143)) (node (lf 827459) (lf 138001997561926) (lf 827459) (lf 827459)) (node (lf 3178809) (lf 1153055655092715542) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 16510713974) (lf 9597689991)) (node (lf 15637717129) (lf 6346382606463792283672) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 1130485979371716622) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906668716) (lf 7305793433487435923464) (lf 15906668716) (lf 15906668716))) (node (node (lf 774698310208405636) (lf 783715955829489692) (lf 140753461166128) (lf 774698310208405636)) (node (lf 3288719405) (lf 6715398554930970476572) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 16845668388) (lf 14430150867) (lf 14430150867)) (node (lf 9372058511608756486326) (lf 114358739402766) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117108257235091) (lf 963869287243235380) (lf 140753327947880) (lf 117108257235091)) (node (lf 516157) (lf 9371900847131911159852) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 138001863180336) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 10066722838) (lf 3408145) (lf 3408145))) (node (node (lf 1286299) (lf 6420151563962208682000) (lf 1286299) (lf 1286299)) (node (lf 1441187618913452080) (lf 7822320312737077985344) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 138004548681808) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 107763280150566) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 13288128568) (lf 1335429)) (node (lf 1335331) (lf 6641602564839673528336) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 698134917183275016) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 138004683128942) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 783715955024183312) (lf 1107976775717486630) (lf 110510650499207)) (node (lf 24741897609229) (lf 6715398552731947221016) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436432453) (lf 1098963530759962638) (lf 5436432453) (lf 5436432453)) (node (lf 1657385142991847472) (lf 1062977064535916552) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 26939175854093) (lf 1144000075715338268) (lf 936856480538820676) (lf 26939175854093)) (node (lf 64325255864371) (lf 7379562406379015110684) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 16846274670) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 1153029266276384782) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1677910035) (lf 1008913531129298998) (lf 1677910035) (lf 1677910035)) (node (lf 2056363) (lf 8265006131814288850990) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 10402594872) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 8781397859094644441110) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 135253084520516) (lf 4630585349)) (node (lf 11611185285) (lf 6715425569931664982032) (lf 11611185285) (lf 11611185285)) (node (lf 14430036103) (lf 1071941932593037320) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 675614714654539784) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 1143993478645571600) (lf 5906038832) (lf 2885804043)) (node (lf 1062952877763674252) (lf 7822239225953552613400) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681671) (lf 936833944576983060) (lf 16040681671) (lf 16040681671)) (node (lf 7852433461) (lf 15838838796) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697059465) (lf 1008913530458210348) (lf 1062963874556936262) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 6715398563727063498796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1130534359360454692) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 91269397528596) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782145159) (lf 1144019866924638272) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 7822284277342989189172) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 138004548583492) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375405) (lf 8560172038198548529174) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3162487) (lf 15570108504) (lf 13221798021)) (node (lf 12282355879) (lf 8265006115321614434320) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745221) (lf 1130511268005314572) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960523) (lf 17180983304) (lf 7449960523) (lf 7449960523))) (node (node (lf 3020005381) (lf 954852741401444376) (lf 129756331376688) (lf 3020005381)) (node (lf 91277957943850287122169870) (lf 9371909843336049639448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223433) (lf 936833944711200790) (lf 6510223433) (lf 6510223433)) (node (lf 17114783987) (lf 82472901722126) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 963877534318641198) (lf 1099008065410072656) (lf 1220629)) (node (lf 855784546461073558) (lf 8264961094718503436332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332425) (lf 91269867700262) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 129752304582676) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846101) (lf 1144030862041055299) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575599) (lf 7896071254737473241142) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1071965573368102982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 107763145932836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 135256305746036) (lf 10134610055)) (node (lf 127554490237064) (lf 7084252369413516525592) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107132035269) (lf 1130494775464869902) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735143) (lf 1062957273326321672) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 810733699330375708) (lf 936856480001851448) (lf 1171471)) (node (lf 35737416605713) (lf 7895990175650529263644) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 2056240) (lf 14430134419) (lf 14430134419)) (node (lf 17248985321) (lf 130851414065166) (lf 17248985321) (lf 17248985321))) (node (node (lf 86321931657349) (lf 1008905279020490804) (lf 86321931657349) (lf 86321931657349)) (node (lf 516139) (lf 6715425586424339398702) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 138002668585008) (lf 1810587) (lf 1810587)) (node (lf 3522835) (lf 114359276273686) (lf 3522835) (lf 3522835))) (node (node (lf 1279055281468375052) (lf 7379382255796850196496) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 140750441922748) (lf 7896161332227578953792) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130537660848177232) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 15839051814) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1933368) (lf 1335431)) (node (lf 417827) (lf 7822194185559232315408) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 738675560167014408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 1108016360619688046) (lf 7986815079) (lf 7986815079))) (node (node (lf 84122371432581) (lf 864770297587589136) (lf 7674728331454972461094) (lf 84122371432581)) (node (lf 11068316686594672508940) (lf 7895990173451506008088) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1495239061718728716) (lf 16845537300) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7986913395) (lf 78074720927756) (lf 7986913395) (lf 7986913395))) (node (node (lf 44533509398543) (lf 878297596391964716) (lf 9076734940747651481668) (lf 44533509398543)) (node (lf 64325255864341) (lf 9371810766343270563868) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 747687708499165220) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884494345342271550) (lf 9076734911060837531662) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3691175955) (lf 900825489529700416) (lf 3691175955) (lf 3691175955)) (node (lf 4362575925) (lf 8265042160611307880494) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 130852286480440) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 82469278056470) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 127556637229126) (lf 2483200005)) (node (lf 15369281669) (lf 7896017190651223769104) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964805) (lf 140754333794312) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 675614716802023432) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 783709901133471768) (lf 891820483057057840) (lf 11476787339)) (node (lf 26941189349415) (lf 7379562404179991855128) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978771065159878) (lf 1071941933398343700) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443547861) (lf 1062939681408450572) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358941237388) (lf 819750800632234030) (lf 140750776631366) (lf 114358941237388)) (node (lf 31339772796951) (lf 7895990184446622285868) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 1130538757407031332) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 108861583835156) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 963880284506996808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1130537660042870852) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408175) (lf 936831191771381782) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3309943) (lf 16509747288) (lf 2617319431)) (node (lf 15503646887) (lf 8265042144118633463824) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852041) (lf 137998105247756) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 1153012773199069192) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 15838412848) (lf 95117487743115)) (node (lf 855780147877691534) (lf 6715389547731715719196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 1130531059885998102) (lf 15101206729) (lf 15101206729)) (node (lf 17114783959) (lf 8781325797102559870990) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004497941) (lf 819754099167117364) (lf 129757942186072) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 7896071249239915102252) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691792317210438565912) (lf 138004548337702) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293449) (lf 936830092259754004) (lf 3293449) (lf 3293449))) (node (node (lf 10330573028832560988180) (lf 1144031964036055126) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325167) (lf 7896107283534492270646) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1107994370387132486) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 127554355527716) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 140748494602276) (lf 13355901063)) (node (lf 3154485291) (lf 8264843990133075312664) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747652) (lf 137998239203342) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773485231) (lf 8560181037701221892104) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3154239495) (lf 878307490923020316) (lf 140750642249784) (lf 3154239495)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 16845930564) (lf 64327403610181) (lf 64327403610181)) (node (lf 16510779624) (lf 738668407972724750) (lf 16510779624) (lf 16510779624))) (node (node (lf 117108257235077) (lf 1144021519816441908) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 7896017207143898185774) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 138004279394352) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 130851950936086) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 9371630615761105649680) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 9371909865326282195008) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 16846258264) (lf 7852564549) (lf 7852564549)) (node (lf 3457353) (lf 458800) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 15570108464) (lf 155653)) (node (lf 990895282651873420) (lf 7084252365015470014480) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 8265105225299742343240) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 17181925464) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760533807327459983364) (lf 734170311808974864) (lf 8560181053094384680996) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 7084324427007554584600) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 85221681332238) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114718383) (lf 1062963870396186632) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956871) (lf 954848888547205148) (lf 15838412856) (lf 9731956871)) (node (lf 16308936883) (lf 9371756723147742019612) (lf 16308936883) (lf 16308936883)) (node (lf 12544182333624451366932) (lf 1269848) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056427) (lf 1153011674090078222) (lf 2056427) (lf 2056427))) (node (node (lf 6641530511650192507012) (lf 900819985864613942) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564843) (lf 7822239238048180518958) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 138005219033136) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 738672806019235862) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3318163) (lf 108864805060676) (lf 1335443)) (node (lf 1351717) (lf 6715398548333900709904) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1130511267736879112) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927719) (lf 1152998479547695112) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268844169) (lf 954870333050617872) (lf 1153035864956862502) (lf 10268844169)) (node (lf 103915460010125) (lf 7379508360984463310872) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730827) (lf 137998641790996) (lf 16040730827) (lf 16040730827)) (node (lf 16309182643) (lf 9395634188) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035244958226898321416) (lf 900814494413422636) (lf 140750642413636) (lf 10035244958226898321416)) (node (lf 103915996881045) (lf 7896161312436369653788) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 882795697320525860) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106302) (lf 1062977064938569742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 84023517546404981246148614) (lf 954870336271843392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074909) (lf 9371909855430677545006) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 882787994900561942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 13959364688) (lf 11074084997)) (node (lf 1368103) (lf 7822239221555506102288) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 16845471756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 107761266884616) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 15944059559941) (lf 819744752580083736) (lf 140750642249776) (lf 15944059559941)) (node (lf 25841409253391) (lf 7822320290746845429784) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770662473870) (lf 1130493676490096662) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975260759) (lf 1062957273594757132) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10109185075051545919507) (lf 878307492130979886) (lf 129756331442256) (lf 10109185075051545919507)) (node (lf 65424633258007) (lf 7822230229749414133804) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 137999849816102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 134150351650836) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 963886879429279828) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228309039) (lf 8265096207105371308084) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 936857584546742342) (lf 140752589652176) (lf 140752589652176)) (node (lf 3359031) (lf 140747555405846) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 17181769832) (lf 2617434119)) (node (lf 11208532105) (lf 8265105194513416765456) (lf 11208532105) (lf 11208532105)) (node (lf 99135754491495030974873608) (lf 140747891376140) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 130307833233580) (lf 936823494652919816) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293049477) (lf 774708756574732316) (lf 134156257230896) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 8264916049926136627228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 140747891458070) (lf 1728595) (lf 1728595)) (node (lf 140204310421687) (lf 9529917454) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 83418980840614172431630340) (lf 900818886352986164) (lf 140753863868504) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 8265042159511796252716) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 140748629696550) (lf 778315) (lf 778315)) (node (lf 3244303) (lf 140753327259668) (lf 3244303) (lf 3244303))) (node (node (lf 84122707067016) (lf 1144037463741677664) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 8265105215404137693238) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 138002668650576) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 17181212708) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 16509747248) (lf 1106053)) (node (lf 157236471513110) (lf 8264843985735028801552) (lf 157236471513110) (lf 157236471513110)) (node (lf 6778691653) (lf 9371909876321398472788) (lf 6778691653) (lf 6778691653)) (node (lf 15906676901) (lf 1099005862830047336) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143287027277828) (lf 878287698908119056) (lf 140748494929956) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 8264916047727113371672) (lf 15771984011) (lf 15771984011)) (node (lf 1925323) (lf 138004548141070) (lf 1925323) (lf 1925323)) (node (lf 7449747505) (lf 129751499603976) (lf 7449747505) (lf 7449747505))) (node (node (lf 783705509597364358) (lf 1008892084880957468) (lf 1062958376864497732) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 7896026204447548293148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 1933467) (lf 117112149942421) (lf 117112149942421)) (node (lf 3113020) (lf 936826793187803150) (lf 3113020) (lf 3113020))) (node (node (lf 7822230220957683957892) (lf 963877534855512118) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466523) (lf 7379562416274619760686) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 138001997414456) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 9076536757075279380502) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3473761) (lf 15839297604) (lf 872488965)) (node (lf 10773348927598900822020) (lf 7895990169053459496976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512007) (lf 137997836812296) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1062930885046861832) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 1008885487811190800) (lf 107756703383600) (lf 7379382255801213173892)) (node (lf 846771849111306380) (lf 9371756720948718764056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845521) (lf 1130511268542185492) (lf 16040845521) (lf 16040845521)) (node (lf 7852679221) (lf 114358605185036) (lf 7852679221) (lf 7852679221))) (node (node (lf 10035389090457605734408) (lf 1008900880973791267) (lf 1153055658179723332) (lf 10035389090457605734408)) (node (lf 1098981675319574692) (lf 9371909845535072895004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103366625961301253300994070) (lf 137999715860516) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249067233) (lf 675621311187435540) (lf 17249067233) (lf 17249067233))) (node (node (lf 118207768879239) (lf 1008911876090257472) (lf 118207768879239) (lf 118207768879239)) (node (lf 499741) (lf 8264961099116549947444) (lf 499741) (lf 499741)) (node (lf 1585320401457315920) (lf 138001863344196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 140747555143702) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 134154378182736) (lf 13221601413)) (node (lf 10847144912193109418018) (lf 7379562399781945344016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852101) (lf 85221546852364) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908965) (lf 127552476479496) (lf 1908965) (lf 1908965))) (node (node (lf 3020038157) (lf 864780748853870616) (lf 1107994367903711280) (lf 3020038157)) (node (lf 91276186993368266130636814) (lf 8265096191712208519192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 794705) (lf 137998776074262) (lf 794705) (lf 794705)) (node (lf 13798732086116386258998) (lf 1153035863212032012) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 1062977069367754832) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 7379517379178834346028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1130512369261789222) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 882786895388868628) (lf 3449251) (lf 3449251))) (node (node (lf 48932092846103) (lf 1008922871206674499) (lf 48932092846103) (lf 48932092846103)) (node (lf 8523341871) (lf 9371954894725486215220) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 1044943975603830854) (lf 827427) (lf 827427)) (node (lf 3211577) (lf 91270471270436) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 2097388) (lf 10134560903)) (node (lf 11141415048) (lf 6420169582758764707864) (lf 11141415048) (lf 11141415048)) (node (lf 128107132035271) (lf 10403037198) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523466) (lf 783712101566103580) (lf 140753863868464) (lf 774704907479523466)) (node (lf 35737416622097) (lf 7084333436405832597532) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 11141341222) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 9530179598) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516339626131) (lf 963869282075697204) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 8265105209906579554348) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 108862053597232) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 10066788374) (lf 3457297) (lf 3457297))) (node (node (lf 1269907) (lf 6641512492847125954576) (lf 1269907) (lf 1269907)) (node (lf 12953567420) (lf 7896107289032050409536) (lf 12953567420) (lf 12953567420)) (node (lf 1990851) (lf 1071971070926241872) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 108862791794726) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 13959299128) (lf 1597573)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 698136016694919176) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 138005085782132) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268778631) (lf 810737552788455440) (lf 140748628820006) (lf 10268778631)) (node (lf 26941055082509) (lf 7084333434206809341976) (lf 26941055082509) (lf 26941055082509)) (node (lf 5033730061) (lf 1130537656418992142) (lf 5033730061) (lf 5033730061)) (node (lf 202317522141232) (lf 1099008060578234376) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 44531361898509) (lf 1144021518205829148) (lf 8560226106682844512324) (lf 44531361898509)) (node (lf 64324987412517) (lf 7822284264148849655836) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 16846323828) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884563640382) (lf 891790797451083790) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3691192343) (lf 1144014371850010678) (lf 3691192343) (lf 3691192343)) (node (lf 2056347) (lf 9371810776238875213870) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 16845045816) (lf 8523620447) (lf 8523620447)) (node (lf 3473695) (lf 82467130572822) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 17181474884) (lf 1409392645)) (node (lf 15369347237) (lf 7084360451406527102992) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 1098963530357309448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 7231799291609604079624) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 1144021517400522768) (lf 15838150704) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 7896026202248525037592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 85222083985428) (lf 13624729743) (lf 13624729743)) (node (lf 13724904574675183108148) (lf 134149814779916) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697043081) (lf 1144008874291871788) (lf 1153035867104346182) (lf 114908697043081)) (node (lf 1098981675319459988) (lf 7084333445201925619756) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116164759) (lf 1098968479434702884) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304291655872) (lf 9932505108) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 819738705199775878) (lf 1144021520621748288) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058221) (lf 7896071253637961613364) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 1071964473856475204) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391789) (lf 1153029266813255702) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3211639) (lf 1933400) (lf 1105927)) (node (lf 11745419399) (lf 9371810759746200797200) (lf 11745419399) (lf 11745419399)) (node (lf 48933166948361) (lf 891797947766325260) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 1062939681140015112) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020136461) (lf 954870333587488792) (lf 1098992666072973360) (lf 3020136461)) (node (lf 91277957943850287122137102) (lf 9371954879332323426328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750363153) (lf 85222218203158) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 6051207674188580175886) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 1008901984982138926) (lf 140753327751248) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 9371765739143089799212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287332377) (lf 137999850078246) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 936830091722686484) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846089) (lf 1144030866671910996) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114341567) (lf 8265006136212335362102) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1130534361642156102) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 108862657576996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 17181868148) (lf 11208351879)) (node (lf 15570616456) (lf 7379400274593406222360) (lf 15570616456) (lf 15570616456)) (node (lf 114912455598217) (lf 85221681004558) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927727) (lf 1153029265873731592) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973579) (lf 819744752848519196) (lf 1044942872669356088) (lf 1140973579)) (node (lf 4362477613) (lf 8264925057125391384604) (lf 4362477613) (lf 4362477613)) (node (lf 16309182611) (lf 1269816) (lf 16309182611) (lf 16309182611)) (node (lf 140753999134952) (lf 135249460641806) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516339658901) (lf 1008913530995081268) (lf 99516339658901) (lf 99516339658901)) (node (lf 417835) (lf 7084360467899201519662) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 10402594864) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 10067050518) (lf 3277077) (lf 3277077))) (node (node (lf 156132597465100) (lf 7822104113566684741648) (lf 156132597465100) (lf 156132597465100)) (node (lf 17181450430) (lf 8265096213702441074752) (lf 17181450430) (lf 17181450430)) (node (lf 7852597349) (lf 1130538760359821392) (lf 7852597349) (lf 7852597349)) (node (lf 3293511) (lf 130853024677926) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 15972810808) (lf 1597575)) (node (lf 1351843) (lf 7895981161854204739600) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1130493675550572552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 864780748316999696) (lf 1062957275339587622) (lf 9731907717)) (node (lf 11068316684945203691532) (lf 8264925054926368129048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 182524299526156) (lf 738675560972320788) (lf 182524299526156) (lf 182524299526156)) (node (lf 7852679219) (lf 81373255860236) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175837705) (lf 810742501865848876) (lf 1153035866970128452) (lf 26939175837705)) (node (lf 64324987297813) (lf 7822320292945868685340) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 90170355744804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358953199) (lf 129751902257166) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5838659603) (lf 900825483422752832) (lf 5838659603) (lf 5838659603)) (node (lf 4362575917) (lf 9371846805035894243374) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 138004682096696) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 129752438800406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 15839313990) (lf 4630683653)) (node (lf 99517413499013) (lf 8264952072126085890064) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 698136016963354636) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1062931984558505992) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 878297595049787416) (lf 936856480001851440) (lf 13624270987)) (node (lf 26941189349391) (lf 7822284261949826400280) (lf 26941189349391) (lf 26941189349391)) (node (lf 999913480043151502) (lf 1130537656821645332) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443547829) (lf 936825693676109836) (lf 16443547829) (lf 16443547829))) (node (node (lf 114358941237384) (lf 878301994572759086) (lf 1062977068696666182) (lf 114358941237384)) (node (lf 31339772698647) (lf 8264925065921484406828) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 140748495478820) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 114359142055956) (lf 3219847) (lf 3219847))) (node (node (lf 963870386017198214) (lf 1008916274136809539) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362592311) (lf 7896107282434980642868) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 1107993270875504708) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 8560226081394077073430) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3342711) (lf 2097240) (lf 4764803079)) (node (lf 15503515783) (lf 9371846788543219826704) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 1044920335097200652) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 74770549178376) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 1143997876691820568) (lf 135247849783344) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 7084324429206577840156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027399313) (lf 138004548206614) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 1153003977508569102) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190542357) (lf 864790088797028387) (lf 130857722298456) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 1071947981182058534) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326217) (lf 8560226080294565445652) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 1144031961552699459) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019871287656622) (lf 8265042165009354391606) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876131) (lf 1130538759688732742) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 15839035428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 1107975676205924388) (lf 13356032135)) (node (lf 3154468875) (lf 9371648634557661675544) (lf 3154468875) (lf 3154468875)) (node (lf 936859236700815496) (lf 882790748645785614) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943791) (lf 1062958372837965832) (lf 16040943791) (lf 16040943791))) (node (node (lf 9961448974183116652550) (lf 900809546141335580) (lf 108857557303352) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 13288824902) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181884648) (lf 7305649321597894688782) (lf 17181884648) (lf 17181884648))) (node (node (lf 117110136316053) (lf 864791188308672547) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 16846258224) (lf 1728715) (lf 1728715)) (node (lf 3326231) (lf 134150485868566) (lf 3326231) (lf 3326231))) (node (node (lf 121506572181645) (lf 6346382602065745772560) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 9371954901322555981888) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 130852286480472) (lf 7852564517) (lf 7852564517)) (node (lf 3375437) (lf 13153894448) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548871) (lf 3391829) (lf 1933360) (lf 548871)) (node (lf 8117414155484147122316) (lf 7379400270195359711248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 9371909869724328706120) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 138004548878440) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 878285499884830736) (lf 1153030367264423972) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 7379472332187444281368) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 137998239465486) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 9002947931467330224136) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745239183) (lf 963859940924637212) (lf 7674737355146901635140) (lf 11745239183)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 2056280) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3113076) (lf 7674593210272011567118) (lf 3113076) (lf 3113076))) (node (node (lf 7822122132367603810436) (lf 900827140072210486) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 107762541953080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 7305649325995941199894) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3375457) (lf 114362363281476) (lf 1597587)) (node (lf 10773132750418740527108) (lf 7084333429808762830864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736542807803314182) (lf 891797947497889800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798663) (lf 78074452492296) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187435657) (lf 963859940119330832) (lf 129753512869926) (lf 110511187435657)) (node (lf 130304812884133) (lf 7822230218754297856024) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966988999) (lf 85222083723284) (lf 14966988999) (lf 14966988999)) (node (lf 9224480056519836713138) (lf 9395699724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 900814488306475052) (lf 1062977068562448452) (lf 10035389073414974177288)) (node (lf 134702859460757) (lf 8265096193911231774748) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 891802896575283236) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881521099733975230) (lf 1153055654555844622) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100615582834835) (lf 963875879145463872) (lf 100615582834835) (lf 100615582834835)) (node (lf 499765) (lf 9371954891426951331886) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 936856485035114564) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 891795194289520662) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 127557308317776) (lf 13221568645)) (node (lf 30239724199943) (lf 7896026197850478526480) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745223) (lf 738675560435449868) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 108860778528776) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957189) (lf 819738699561877528) (lf 108857557303344) (lf 1140957189)) (node (lf 61026049810471) (lf 7896107267041817853976) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 747682760361295894) (lf 1712209) (lf 1712209)) (node (lf 69826975162455) (lf 936825694213242892) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10134659219) (lf 900815587817930787) (lf 1098992666073038928) (lf 10134659219)) (node (lf 65424633159703) (lf 8264952087519248678956) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 882796796832153638) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 135249863294996) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 963886874261880899) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 9371900851529957670964) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1130517868967493702) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 1062977065475440662) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 15973843054) (lf 4764917767)) (node (lf 15637733541) (lf 9371909838938003128336) (lf 15637733541) (lf 15637733541)) (node (lf 114912455614661) (lf 698139315632504846) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906717868) (lf 129751499341832) (lf 15906717868) (lf 15906717868))) (node (node (lf 6346382602072256233604) (lf 774704902311346204) (lf 17181802544) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 9371720694350722990108) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 140754333909014) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323383) (lf 107761669537806) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86321931657363) (lf 900827139937992756) (lf 1071986469256413288) (lf 86321931657363)) (node (lf 1405154423445291032) (lf 9371846803936382615596) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 680011) (lf 16844783664) (lf 680011) (lf 680011)) (node (lf 3293455) (lf 1153055654958497812) (lf 3293455) (lf 3293455))) (node (node (lf 10268885128) (lf 5756068777307456864272) (lf 10268885128) (lf 10268885128)) (node (lf 1441187619047702576) (lf 9371909859828724056118) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 1044949473161969744) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 11140464678) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 2097200) (lf 1138821)) (node (lf 157236471513102) (lf 9371648630159615164432) (lf 157236471513102) (lf 157236471513102)) (node (lf 5704818693) (lf 9371954912317672259668) (lf 5704818693) (lf 5704818693)) (node (lf 16443547845) (lf 1108013062084804712) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 774708755769425936) (lf 1062977066414964772) (lf 84122371432583)) (node (lf 1417261) (lf 9371720692151699734552) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1071941932995690510) (lf 1663115) (lf 1663115)) (node (lf 7047094321) (lf 1107960283043397640) (lf 7047094321) (lf 7047094321))) (node (node (lf 1187857) (lf 1008913529384468508) (lf 9076689904751377694788) (lf 1187857)) (node (lf 1482805) (lf 8264961085922410414108) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 2056428) (lf 134704470319253) (lf 134704470319253)) (node (lf 25502318652) (lf 78071231610894) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822230220957885309060) (lf 1008906383028650038) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056371) (lf 7822284274044454305838) (lf 2056371) (lf 2056371)) (node (lf 123160135106716) (lf 114359611818040) (lf 123160135106716) (lf 123160135106716)) (node (lf 3359007) (lf 1153011674626949142) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 130855037943876) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 8264925050528321617936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 1130531058946473992) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1153002877594271752) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 1008913528579162128) (lf 108856349229104) (lf 1138699)) (node (lf 1062952877763674276) (lf 7084369463003828371480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14966988943) (lf 891797948303196180) (lf 14966988943) (lf 14966988943)) (node (lf 7852564565) (lf 9395961868) (lf 7852564565) (lf 7852564565))) (node (node (lf 79724190736521) (lf 1008900885470511148) (lf 936857580050448454) (lf 79724190736521)) (node (lf 1098981675319574676) (lf 9371954881531346681884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249067201) (lf 1153003977911222292) (lf 17249067201) (lf 17249067201))) (node (node (lf 118209782161559) (lf 1008913531800387648) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 9371765743541136310324) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 1044942876092203076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 7674728322658879438870) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3195253) (lf 135253889826896) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 7822284257551779889168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 137998104985612) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908937) (lf 15838806024) (lf 1908937) (lf 1908937))) (node (node (lf 24740957888517) (lf 878307490654584856) (lf 114355115524144) (lf 24740957888517)) (node (lf 91277957943850287122169894) (lf 9371900836136794882072) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223377) (lf 882790749182656534) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 129751768039436) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161436819) (lf 954858789453594670) (lf 9003056057440805912656) (lf 14161436819)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 936839992360697894) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 891794094777827348) (lf 3482023) (lf 3482023))) (node (node (lf 31337759285257) (lf 1008922877850550356) (lf 31337759285257) (lf 31337759285257)) (node (lf 1040447) (lf 7379562420672666271798) (lf 1040447) (lf 1040447)) (node (lf 942183) (lf 1130531063107223622) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 11006246948) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 135255903092846) (lf 11208302727)) (node (lf 15570616484) (lf 6641530511643681980440) (lf 15570616484) (lf 15570616484)) (node (lf 114912455614601) (lf 738675560569667598) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735147) (lf 882780299661443080) (lf 8523735147) (lf 8523735147))) (node (node (lf 774704907278172292) (lf 878297595318222876) (lf 140753998102576) (lf 774704907278172292)) (node (lf 4362477615) (lf 7379481341585722294300) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 16845684774) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 127552879132686) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108525670547) (lf 963877534721294388) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 9371909854331165917228) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 138001997414448) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 107762206408726) (lf 3522833) (lf 3522833))) (node (node (lf 1269899) (lf 6715299469142098378768) (lf 1269899) (lf 1269899)) (node (lf 140750441922748) (lf 8265042170506912530496) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1130534362313244752) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 114360350015526) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3293529) (lf 720952) (lf 1138823)) (node (lf 319523) (lf 7084324422609508073488) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 698139315229851656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 819744752043212816) (lf 882796790993584166) (lf 110511187370119)) (node (lf 11068316686594672508964) (lf 7379481339386699038744) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436383245) (lf 1130538755930636302) (lf 5436383245) (lf 5436383245)) (node (lf 1657385142991847472) (lf 140753327161352) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 26939175854089) (lf 783720896249823267) (lf 1062963874422718532) (lf 26939175854089)) (node (lf 31339638464533) (lf 7896071240443822080028) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 2097307) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563509310) (lf 936826793724870670) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5838675991) (lf 1144014369366499382) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150015983770) (lf 7822320302841473335342) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 138004279394360) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 882787994900496406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 114362497499206) (lf 2483134469)) (node (lf 12148056197) (lf 7379508356586416799760) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 1130537656016338952) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 7305586267904576503816) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 734172511369134104) (lf 135247849521200) (lf 11476770955)) (node (lf 1062952877763625100) (lf 8264961083723387158552) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966907023) (lf 137998642118676) (lf 14966907023) (lf 14966907023)) (node (lf 16443662549) (lf 135249326424076) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724123619464) (lf 810743601377476654) (lf 1044943972181147718) (lf 79724123619464)) (node (lf 1499191) (lf 7379481350381815316524) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1130537657895387172) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 9932570644) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 954873083104755784) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685058205) (lf 8265006135112823734324) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 1130534361507938372) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 891795195497594902) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 15972810840) (lf 1006706695)) (node (lf 15503581351) (lf 7822320286348798918672) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 936833944040112140) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1153011673687425032) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 963877532842246168) (lf 140751447654448) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416017) (lf 137998776336406) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 6124994650483552600078) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 1008901980485607470) (lf 9003083079038570184784) (lf 29139004465171)) (node (lf 1107989974220161174) (lf 7379562415175108132908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48933972287513) (lf 1044926383417786406) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 7674728321559367811092) (lf 3211529) (lf 3211529))) (node (node (lf 10330428896601853558792) (lf 1008923970718318659) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819292335) (lf 9371810780636921724982) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1098987171132375110) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 114360215797796) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 17181884534) (lf 13355835527)) (node (lf 15570600072) (lf 7822122132363240767512) (lf 15570600072) (lf 15570600072)) (node (lf 128106595131529) (lf 137998239137806) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735087) (lf 7674737322161552801800) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154255887) (lf 864780749122306076) (lf 129755525972024) (lf 3154255887)) (node (lf 3288702993) (lf 9371729701549977747484) (lf 3288702993) (lf 3288702993)) (node (lf 8929188018558074372242) (lf 2056248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999134952) (lf 17181032462) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 117108525703317) (lf 1144013272338382900) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371881738282) (lf 7379508373079091216430) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827019) (lf 16845045808) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 127553416003606) (lf 3162391) (lf 3162391))) (node (node (lf 156134677913620) (lf 7895891089861657165840) (lf 156134677913620) (lf 156134677913620)) (node (lf 17181450428) (lf 9371900858127027437632) (lf 17181450428) (lf 17181450428)) (node (lf 7047258181) (lf 127553751547992) (lf 7047258181) (lf 7047258181)) (node (lf 3342663) (lf 135251071254566) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 16375513144) (lf 1204363)) (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1130494775062216712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 140753461534830) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 878307490117713936) (lf 1153029267886997542) (lf 10268778629)) (node (lf 11068316686594672459788) (lf 9371729699350954491928) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 182523896823820) (lf 1130493676355878932) (lf 182523896823820) (lf 182523896823820)) (node (lf 16577896691) (lf 82472767504396) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 819749701120606252) (lf 1044942872669519940) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 7896107269240841109532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 137999715532836) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358953151) (lf 1098956382189322254) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3691175943) (lf 900827140743299136) (lf 3691175943) (lf 3691175943)) (node (lf 4362575901) (lf 8265096203806836424750) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 138005084799032) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 1071939182068629526) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3260777) (lf 134153707094086) (lf 4630814725)) (node (lf 125906229502117) (lf 9371756716550672252944) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 698139315498287116) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1153003977105915912) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 810737553325326360) (lf 107758045659184) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 7896071238244798824472) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074081079438) (lf 1130538756333289492) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443416757) (lf 129751767711756) (lf 16443416757) (lf 16443416757))) (node (node (lf 114358941221000) (lf 864786790262095907) (lf 140753327669318) (lf 114358941221000)) (node (lf 65424767508519) (lf 9371729710346070769708) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 140754334023716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 9932832788) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 1008916280780783688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 8265042163909842763828) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1130538759554515012) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195187) (lf 1062963871335710742) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 15839592552) (lf 1543626759)) (node (lf 100617059360903) (lf 7896161305839299887120) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745161) (lf 1071941932861472780) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 129751499276296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 1144003925751349272) (lf 17180590128) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 7379472334386467536924) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206673) (lf 1071941933532561430) (lf 15101206673) (lf 15101206673)) (node (lf 16577781975) (lf 90169483231246) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 134156257230936) (lf 46732801155093)) (node (lf 35737953558581) (lf 9371810775139363586092) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438467608) (lf 1130534359494672422) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178765) (lf 129752304910356) (lf 3178765) (lf 3178765))) (node (node (lf 84122707067016) (lf 1144031966183538774) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 9371846809433940754486) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 140750777180230) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 130852890460196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3539327) (lf 7305793448880598712356) (lf 1122313)) (node (lf 7181033515) (lf 6420241640352802766872) (lf 7181033515) (lf 7181033515)) (node (lf 8560226109437932765320) (lf 1130511268139532302) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114718439) (lf 1153030365385375752) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 900805692213452828) (lf 114355115524152) (lf 96216999387275)) (node (lf 92487031301390908245950482) (lf 7822230220953321111580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 16845946950) (lf 64327403610133) (lf 64327403610133)) (node (lf 17181868264) (lf 738668410120208398) (lf 17181868264) (lf 17181868264))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 9371756733043346669614) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 130852286480432) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 135249997512726) (lf 3408153) (lf 3408153))) (node (node (lf 846763051944411276) (lf 6420169578360718196752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 7896161336625625464904) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 138004682096728) (lf 6778560549) (lf 6778560549)) (node (lf 3391821) (lf 13288128560) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 15972810800) (lf 155659)) (node (lf 157234323701774) (lf 7822122127965194256400) (lf 157234323701774) (lf 157234323701774)) (node (lf 1613893) (lf 9371954905720602493000) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1071984265065775208) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 734172510832263184) (lf 1044925280483475492) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 7822194189957278826520) (lf 11745452171) (lf 11745452171)) (node (lf 876619) (lf 1044920335231418382) (lf 876619) (lf 876619)) (node (lf 7449944145) (lf 1153035862943596552) (lf 7449944145) (lf 7449944145))) (node (node (lf 11745222795) (lf 963856087936163868) (lf 891820484265033796) (lf 11745222795)) (node (lf 16308953267) (lf 7379517370382741323804) (lf 16308953267) (lf 16308953267)) (node (lf 12544308434414017740820) (lf 15570526312) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25502318652) (lf 747675609374965774) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822230220957885309074) (lf 954863187500105782) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056383) (lf 8264961095818015064110) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 138001863180344) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 1062939682079539222) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 13154058308) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 7379481334988652527632) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 1130512367248523272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 639585917635510280) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490069641) (lf 963877532305375248) (lf 140748629147686) (lf 13490069641)) (node (lf 130303739076749) (lf 7896017195049270280216) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730823) (lf 137998641856532) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 107761535320076) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750796) (lf 900827139401121836) (lf 1071986466840494148) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 9371900838335818137628) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130512369127571492) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099197104318) (lf 82473304375316) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118207768879251) (lf 963877535526600768) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 7084369478396991160372) (lf 4094009373) (lf 4094009373)) (node (lf 2089183) (lf 1130517868833275972) (lf 2089183) (lf 2089183)) (node (lf 3227943) (lf 936831191234314262) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 15839395920) (lf 10000375941)) (node (lf 56628540203047) (lf 8264961079325340647440) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 747682759690207244) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908967) (lf 114358336749576) (lf 1908967) (lf 1908967))) (node (node (lf 24740957921293) (lf 878301993096364056) (lf 1044943972181000240) (lf 24740957921293)) (node (lf 61026049810447) (lf 8265042148516679974936) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 85222217875478) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 8560226075896518934540) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013707411) (lf 900815593925050414) (lf 1107999865461997648) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9371756731943835041836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603593) (lf 1130511269750145062) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 17181081620) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 963886881576763476) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341879) (lf 8265105214304626065460) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 108862053744710) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 1153049058022850582) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 16376496244) (lf 4765048839)) (node (lf 15637733513) (lf 9371954874934276915216) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 698140415144149006) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 140746615619592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 702640716170477700) (lf 878296495806578716) (lf 1099009158747635760) (lf 702640716170477700)) (node (lf 26941189365777) (lf 6641611578635998052380) (lf 26941189365777) (lf 26941189365777)) (node (lf 5704933395) (lf 11007123492) (lf 5704933395) (lf 5704933395)) (node (lf 140204310192311) (lf 108861181181966) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190675) (lf 954862087988478004) (lf 1099008067020685416) (lf 99516071190675)) (node (lf 1405158271937331224) (lf 8265096202707324796972) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 190221820510282) (lf 107762541953072) (lf 190221820510282) (lf 190221820510282)) (node (lf 3375377) (lf 90170020102166) (lf 3375377) (lf 3375377))) (node (node (lf 10268868744) (lf 6346364587667236257808) (lf 10268868744) (lf 10268868744)) (node (lf 1441187619047669808) (lf 9371954895824997842998) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 1130531063778312272) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 11140530214) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 13153894456) (lf 1204357)) (node (lf 1288081174635397134) (lf 6420241635954756255760) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 97926681115941660810297348) (lf 9371954913417183887446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1130538761970434152) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731907719) (lf 878296495001272336) (lf 91263223595046) (lf 9731907719)) (node (lf 26941055131661) (lf 6641611576436974796824) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772246155) (lf 1130534357884059662) (lf 15772246155) (lf 15772246155)) (node (lf 202317522337872) (lf 140746615881736) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 9346855575561) (lf 1144003926019784732) (lf 1153030369411907652) (lf 9346855575561)) (node (lf 31339638579237) (lf 9371765730346996776988) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 15973179502) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089087) (lf 882783598196326414) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1008906378532118582) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 7896071250339426730030) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 138002668585016) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 747680004737122326) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 134153572876356) (lf 2483101701)) (node (lf 12148121765) (lf 9371729694952907980816) (lf 12148121765) (lf 12148121765)) (node (lf 15503909063) (lf 138004548091912) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 82472499068936) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 1144003925214478352) (lf 114354578456624) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7379517368183718068248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730767) (lf 1130512368053829652) (lf 16040730767) (lf 16040730767)) (node (lf 7852564533) (lf 127552744914956) (lf 7852564533) (lf 7852564533))) (node (node (lf 114908697059469) (lf 1008900880973979692) (lf 8560226107782356140102) (lf 114908697059469)) (node (lf 1098977826827436180) (lf 6641611587432091074604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 1071946881670430756) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358772929) (lf 90169885884436) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118209782145171) (lf 1144019869408149568) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 7379562419573154644020) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818520) (lf 1130531062973005892) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309867) (lf 882787996242837526) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 17181573200) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 7896071233846752313360) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 882790748511567884) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 135249057988616) (lf 1925227) (lf 1925227))) (node (node (lf 1946263557) (lf 900827138058944536) (lf 1044949469739221040) (lf 1946263557)) (node (lf 91277957880799342247591950) (lf 8265105198911463276568) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 663569) (lf 1130512368188047382) (lf 663569) (lf 663569)) (node (lf 13798732086115580952630) (lf 1062977064804352012) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7748434236364146507923) (lf 963865988708352046) (lf 1071986467645800528) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 7896026213243641315372) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 1130517866820010022) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 81369766428692) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 1144030864524427348) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575607) (lf 7822284278442500816950) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 138004548599878) (lf 843843) (lf 843843)) (node (lf 3359035) (lf 11006312484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 17181818990) (lf 13355786375)) (node (lf 127554490237064) (lf 6715317487938654404632) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147913) (lf 747682759824424974) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 8560172030501967134728) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907479523460) (lf 810737553593761820) (lf 891820483057057848) (lf 774704907479523460)) (node (lf 3288719377) (lf 7822203199355556839452) (lf 3288719377) (lf 3288719377)) (node (lf 16309215443) (lf 1269808) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 15838855182) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283283) (lf 1008905283517022260) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 9371954890327439704108) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 114359611818032) (lf 2056413) (lf 2056413)) (node (lf 3424531) (lf 108861718052886) (lf 3424531) (lf 3424531))) (node (node (lf 1286173) (lf 7084234350616960499728) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 9371846814931498893376) (lf 140750441922748) (lf 140750441922748)) (node (lf 8929278100447367282850) (lf 1098992668690514000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 11140792358) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 15570108472) (lf 1204359)) (node (lf 352291) (lf 7379472327789397770256) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 10402988040) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004103) (lf 878301992559493136) (lf 7305793449980110340134) (lf 13490004103)) (node (lf 11068262641749675245580) (lf 7822203197156533583896) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 182524299526212) (lf 10403086356) (lf 182524299526212) (lf 182524299526212)) (node (lf 202317119488048) (lf 1153055654153191432) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 44531361898505) (lf 783720904101576748) (lf 9002947964452679057476) (lf 44531361898505)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 2097403) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884026638398) (lf 9002947934765865107470) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47832447000599) (lf 1144021519950659638) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 7896107279136445759534) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 16846258232) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 891795194289455126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 13288276038) (lf 4630618117)) (node (lf 15369412773) (lf 7822230214356251344912) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 1130538755527983112) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 7674521149379438624776) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 17180327984) (lf 13624254603)) (node (lf 1433647) (lf 9371765728147973521432) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 138004548190228) (lf 16040648847) (lf 16040648847)) (node (lf 16443662517) (lf 17181016076) (lf 16443662517) (lf 16443662517))) (node (node (lf 936828446616682632) (lf 878300895061114926) (lf 129755660353606) (lf 936828446616682632)) (node (lf 31339772796967) (lf 7822203208151649861676) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 1107975678689460260) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 107762072190996) (lf 3187075) (lf 3187075))) (node (node (lf 963870386017198226) (lf 954873085252239432) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12684992669) (lf 9371810779537410097204) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 1098986071620747332) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 1153030366324899862) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3277175) (lf 16375513176) (lf 1543577607)) (node (lf 12282290311) (lf 7896107262643771342864) (lf 12282290311) (lf 12282290311)) (node (lf 57730333810761) (lf 85221547114508) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1062940780651659272) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 1008889885857701912) (lf 127550328864816) (lf 86321394720907)) (node (lf 131403384938639) (lf 6641602571436743295004) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223377) (lf 1044920335768289302) (lf 6510223377) (lf 6510223377)) (node (lf 17114783975) (lf 675618012652552206) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190509587) (lf 1144009973803499566) (lf 1153055658985029712) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 7822284272944942678060) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287234073) (lf 1130531060959739942) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 8560172037099036901396) (lf 3260681) (lf 3260681))) (node (node (lf 10330573011789929414664) (lf 1008923977362178134) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325175) (lf 7822320307239519846454) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1130537660177088582) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 11006574628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 129753378324516) (lf 11208417415)) (node (lf 1400875) (lf 7895909108658213191704) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 85221681070094) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 891787498916200456) (lf 17114718443) (lf 17114718443))) (node (node (lf 3154239499) (lf 864776894858919964) (lf 1107993268392067128) (lf 3154239499)) (node (lf 4362477585) (lf 6715425576528734748700) (lf 4362477585) (lf 4362477585)) (node (lf 1744981) (lf 13154607172) (lf 1744981) (lf 1744981)) (node (lf 17181884660) (lf 6125057700878335901710) (lf 17181884660) (lf 17181884660))) (node (node (lf 99516071190661) (lf 1144013269854871604) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 7822230230848925761582) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 127553751547952) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 15838920726) (lf 3211543) (lf 3211543))) (node (node (lf 156134677913612) (lf 8264825971336519286800) (lf 156134677913612) (lf 156134677913612)) (node (lf 565315) (lf 8265105220901695832128) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 138004279394392) (lf 7047258149) (lf 7047258149)) (node (lf 3408201) (lf 17181229094) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 16509747256) (lf 1335435)) (node (lf 1400995) (lf 9371720687753653223440) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 137997836550152) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 140754334679156) (lf 7986864231) (lf 7986864231))) (node (node (lf 110511187370117) (lf 900799095143686160) (lf 1153030367398641702) (lf 110511187370117)) (node (lf 95119232770189) (lf 6715425574329711493144) (lf 95119232770189) (lf 95119232770189)) (node (lf 182524299477004) (lf 1130494775867523092) (lf 182524299477004) (lf 182524299477004)) (node (lf 16577880275) (lf 90169349013516) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398541) (lf 864785697394393132) (lf 129755526135876) (lf 44533509398541)) (node (lf 93091568025196665124454420) (lf 8265042150715703230492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 90170355810340) (lf 1761367) (lf 1761367)) (node (lf 141304358887615) (lf 1107963581578280974) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5838659591) (lf 954868685058244672) (lf 5838659591) (lf 5838659591)) (node (lf 532541) (lf 9371900848231422787630) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 138005219033144) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 1107967979624464406) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 135253218738246) (lf 9463472261)) (node (lf 125906229436549) (lf 7084369458605781860368) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 698140415009931276) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 9127198728) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 878300893584719896) (lf 1044942872669356080) (lf 1155085)) (node (lf 61026184060967) (lf 8265006119719660945432) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065159822) (lf 16845553686) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1103514964915290292) (lf 129751767777292) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675923) (lf 864786796906020910) (lf 1153055658313941062) (lf 1543675923)) (node (lf 65424767508503) (lf 7084360466799689891884) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 91269867372582) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 127553281785876) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 1144024264971190339) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 9371846808334429126708) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 140750642962500) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277107) (lf 1153035863883120662) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 130857453863016) (lf 2617368583)) (node (lf 127005875364007) (lf 8265096187314162008080) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877828) (lf 1098963530625744908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906717924) (lf 140746615554056) (lf 15906717924) (lf 15906717924))) (node (node (lf 95117487743109) (lf 1143997876692082712) (lf 129757942186032) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 7822194192156302082076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085524113) (lf 1130534358420930582) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 91268994875406) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 864790088998453300) (lf 17181802584) (lf 46732801187861)) (node (lf 31339772813337) (lf 7822320301741961707564) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210304249880) (lf 1130537658029604902) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 140747421188116) (lf 3195149) (lf 3195149))) (node (node (lf 84122707067016) (lf 1144037461594194016) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806208975238779568176) (lf 8265096208204882935862) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 140754334302278) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 134151425392676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 107214463729699) (lf 1153029267752779812) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 6641602569237720039448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 891797947900542990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 936823495189987336) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731956875) (lf 900827138327379996) (lf 1044949469739221048) (lf 9731956875)) (node (lf 12282405043) (lf 7896017197248293535772) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 13959913552) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089211) (lf 8560027918612425900046) (lf 2089211) (lf 2089211))) (node (node (lf 117108525670533) (lf 864791188510081078) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056381) (lf 7084369475098456277038) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 138004682096688) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 17181098006) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 6641530507245635469328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 8265096218100487585864) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 138005084799064) (lf 15906709733) (lf 15906709733)) (node (lf 3440973) (lf 13959299120) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p39324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100423492668a7f14fc2b98540a60713a429e53018d3a18342f752ff89f6103a8d0c3ff23414bf63128527084d4bee967805b25f320fc97bc0870eb3208c3ac43598c7201bc219435786ae0e041ac52f5807e04b495752518426494242ac7a70ec721543b152f3801e002c0d952f1801606d2977c215027e070c19d824f03461ea43bcc8410ef14bb626e925286671b6436d81b6865f0ccc1bc832ea5d7164c1e692e98e2a4b9e8c0820aa5cb168c2148538a5c7161c970c59d0b754b7e0ba858b0a3147a61ec91e8a5bb0e7c1d48b3e837706ec79a81cf202906ee0e681d31e7906de0dd8017036d4b6e8398fe306363d1a96cc3bf0b2a48fa96bd2d71e7a40540e18f72a5af4b5c79a81cb1e4d4b5e0e881c51ed519a60a281828ccb161c2dd45d58cd2175433252d581964b4e921829925a321ac3dac8490f6902ee26084b90176042a967c61b0c854b3613c82d0a597184412052c98a161612963c6530d094b161ea8350a58705140da52c18ba6175434252bf8e62170295ec60923a54aee32192b98e6e20e295bc14503114ad60c0832ca56702cc08552b18b461612957c0b301d149961ba926510c54a860b692a0a55b0874130c63b04c14aae1e891ec8b8715a42e152a98b3e16ec2e1c56d097110761ff8587083917062e185690b814a9e43e87d586ea1f843ea52a586924a8e43b87c790ba1f1a950c58b07d14a7e15682b50506039a552c4fd1549080e0f48202a53b1c7c94dc3d10d094a6605980e6a52f07b40f480e6a52b13ac352484d90c22132949c21f0506009a948c71b0d0949d602d9274a51f0cf412747eb8ea61cde39b87eb08494a36314842587f21092945c3f900ce109a944c79d109f2104427528785fe0e52942c37d071e0aaa941c21d0c6e17ba940d19d0ea549fe03480b8a4fb02143cdc79b24f721843aa5279a33a20e293bc11f1d6549d61fc842524e70214938c7eb10be1d4a937cd9d062a32ea936c50124d721a4403c85d100d49a6341810b0975499e022841a8d3f17bc380869f0b09499643987ce90cb0ef41f0474990ca1d2441385aea4c70e741f15261873e1c1a92fc61924bb0fe4210525b8f32496642f87ea8453084c114525780d602aa92ac3a50e0d494e2cf85baa4a30c542fb80390455493e2fa84510c851e8e1b287a310be1f2205cc2810172042a926d24d023e0444774524d9d32046475540ef828a0612075c0eb001a03ba91fd23f0b5d492e37f85a50dce1c92924c3c50326082a923c3d30dfe1b443968724a48b0ef490e524387521c2a920c5b1247f0f9491ec82d105e1f7291cc5a1247148ee2a885aaa4731bfc397923787a61c9a91ac52d0e961e421fac5af09fa07d20c6c48b0e06169c33b8727070619720c3c187001e06321f9c3f506ee0fca39dc04f082d1ce6004873b0e7148ce05b80e8a4631bfc36887250ae61a92917c5b1245b1c5c915d17f10491dfe42e877ea4530f6439452278c061052901c5f70451143e1aa853d05fe13a40c545098a12143c2c24005800a00049015225860e0e52911c6bd0df14886200846b0c5e10ca90fc2ff06a548761cf83e4902748143e547418e82204c2ad47298dfe1ca23e6c8410f99486e2548edea43318243344ffd8236047402d80551ff9485e1ff841ca42b0ffc10d8051004d484e27b855aa423182420a520f8c121072904d2090c85483625084a50a621612905cc8f191a1612904d2051075481e308805108312046408920590c21e6a3d0c4fb1585051e0a383948e8f1d1c3d040bd83da02f2901c5f50c86475c207480f9082204a3c6c80f0f1948061188026a3ff12a425382de8ea31e5c2d88751106147f61bd82dea3e747cc3c651fb8cd60b7a8fcc21d04c147de0a281b28f1316243c451f5876e08028f9c873104947c60bf816d004d47be0b48179004d47b614082de8403162c10051eba3be16c27fecfff1dc212a47fe51e98dfe169c3418726a3cf087431e8260a3cb0ec41f851dd83d247723b9c8410ee5478e43087e4901721cc40551e18f06209a3d9c8670f65477e8c58826901f21cc431474b8e96203a8eec3b104051f9e3f388230f3d476e3268482a3b30a048db47238dfe1c8a8ebc7e510c220ea8eac2f705da289a8e9c6530cc147464238692a39f1f0442e8868a39b0a0416d48718e9e21b2423c87110e6210a3a6c74d108d472e1d3870aa39345fc43151c7875e0faa1adc35b238b0e2417151c3843e08841ca51c185020ac28dfc1ad03bd46f68d483e2a3771f6c3c1c8670f0546e68d483e0a36f08bc1d982aaa36b100c2028584a3671394296518da31a1a5a8d8c2f707c946be17f91ad85020ecc1ca51ab85e60bdc50b51a9a3161f6a8d3c3b502e60fa28d2c20303fe0ed40c451a382f6079a8d0c60d0835467e3cc919d90be1e8a8cdc87d07c21f7e3a887dea333024c8cbc1a903c91eee42487baa32b0b4442187b790e61eda8c9c145004d46462748518a31f1a4c385918d908a462e4338864a3130bdc1df83e5230f08348c2c7d9230721cc3c6518190f61e564178794a2ff21cc438517d87d645ee1bc8352a2f30eb41f55177876a0caa8bac3b3055945ce1f2887110e61f623c4c3b704051d3e3a78788a2e31e0c4338768840307a40ba820087d307a410043e787d20da41f3516f873a07d28b6c595077e082a8b5c0a903cd) (ReplayFast.packedGroup 6 0x1cf63b1873ca74f15d42dd534d80de4e6c9a68fd4a74b3f4c7eb85231ecd468628991a0a74701bc42f4d279a4a349c2c2435b87aa0d6a9d0c5130df141ee7c1834520f53e2e19d833d1f154e7e03581b48abf01ac2af800f013a06d29b3c05f26cd4e7630e824ca73718d4219455f8abe3f3a9c5cfd908ae3f5a8bdd17b07d93b761338edc90cf1bf434e86fa8abf01ac433855f04ce217c76ecedd1fa63f2c7e692d580c24b52901d20325193f7e3048418958b3f643468fcc8abf219c0358fd52716157c7eb8edd1fb206d47e980610c3605142128f2f24b2074441c8ac5105a14847ef8fe10dd63f8a2afd38b037e076c0518fd71dba3f647e98f2f00c2186c97f84251fa249642af8839105a3f8c7ef84d714ae14843758fe0a71701ac2198635269b4d347ec53658ae615ec25d535587aa0d4a9a6c6871fb9219e0358fd510ce217c989cfd7087e3f4a433c26d10c2219a980c0d7004d4bf639883f2a5f7462c8e550878e561702840c58903fd215607d88550499219e43390810882421a96ad28d0c520af4901c7f50f5a09328d2d2530b3e4e42841c773001121ce37883f290cf115c21f908290c318f4219485f8c5e10ca2afc61b084a1fc492c880f1072157c96784f70be2106a42ed2530b3e4e2a42bc3ff26a9212622492fa908307a48d248378c424c4a3f1c0670fc520d61d492d4905f0ea414c482d888a4d92411c05526cd208602c93148b97018c2e5481f87fe4c0240ec3f925f9206e033934c8fc3084c90142278426089a116c2130459089610982248457084c1154249842a0922213c3f9084d093610a824c8497085412541438fc2050a3cbc7e10f2d1e2e3f0878a8edb1f843b647bd905e1ef2401c82f10591f5e41788028e8b1f5c3a2475b8fae1d6a3a1c8230e85205641188148fe7208c3f9476590461d92400c84910011fe642487f88ed721243b5473f90ba1cfa3e0c85d0f811ebe43387ae8ee3219c3b847fd90ce1ff23dfc8730f7d1f0e43987c28edf21043b748199082215a17ec86105f91d7e430875e8e6b217c39a45d1906e174240bc8350ba1159e41085668fa7206c2b347d1903a159a3dfc8170acd1ef640f85668f5f20642b343758fa60dd23b8c7d106e90bf63de82fc8edf1efc17e427f8f5e09fa0a1c77102851cfe3b7814280131cfc004473d8e7a002239ac73500111d0e3a180088e8b1d1400453998bca19829a1c1e926854cb6030932ca62f019c98b435988020d62993c447264d4b2e10d92caa52b1c0494a528d80ce4a3239dc3ff0e754e5e1e891c6a46f1bfc91b521187fe4842907c3ff241d489e1ff92268f1307a43c4414f83d6053a352c7010d491c8637f87208e4b1bfc39247278dfe1c9a0fec1e903f907fe0f481fe840b07a410242418436090220bc3ff082d1976381865c88671004219430b84420c2a27ac40509e94e561d5870888330ffc20c441587fe10529afc5a726bd4d6631c9358a4970f5c92551e780f6479a903c3ff240d4c1e1c4838306a5108630d83f9260e10829c9c4e90a714bfe22892fea703162c0c4424f8c3a08549c0824e856b12342c242af855e0dec15a53918ada12fa9c7c6e10a794e362b4938b8ada12ea9c4c609266d46be1ea91aea70f0c340c447ad8fae1eb29c2c56b0a714e0e35b9282a453169491452ff8076493c8eb92fea70349e432152bb8bea186c95d537f8af6150a402c86710094bfe1fb85f525fd4df610e8270a6d30fe49b4537b8b4e16129bcc1490b094b2628892c8a6ef0854164824c881f0fdc2075375842a093a99ec2150c3a4cf2989c215265a0b249895373821e0212130c077043a0d3c13053718c3610929b7c02d039e021a9b6c63f04e94dae0838026a6d3148c2135305842a4c129b3c61d26294d962f992cea6c719542c253618ca6197a9afc68324514d763678086a6b704fc0e281a2a65f4a0404045358a6a4cba25ac4b50b094d6620080790a6e10ca977c06325dd4d5e42b88410f52022a9aac04f083148be2c9922e89830f3c1aa44bd897a15d42605353867a1e8c045476190be1d823e7c8730f9e0dd29a8c64b0bdd4c5610a93148fc7148c3f1477b8fae1dea9a7c5ff23a5108e1fc84228fc70fe431487e3269b0cec98b534b808202aa9a4c64d01554c3e033930f262d4c8e36693230f59147637083568a37146c2b5851ca66b019c99a530fa61e1eb29a3c3af05554d16370853e88370ffc20d47e38fc6109a3f7c0fb0ec61fba9a1c58b03fd4d062bd85750a714cfe1bd82d88eeb217c3ba45cb8b96171499ec33b049d4cee25d93398af614e299bc3ff0096106299ad30d0fc6022a988d311010d022e10a808aa66717842f180268fc71f8c3f95331880217fc025846708314cbe2978584a65b1884212532b835a0792994c6d10bdd4c9e02d930ca64b169c39453238fae216a419c86110661742428c85f10a14c8600181a2a51f085402c808b8c4e4a3a044c0890002022a98fc3f70062103a98ec62924e949ee3c1878e8fcb0a241ca46cfa4f61f92365c6cf0b9a1b2a98dc03124cd4c6610a8627068a093a98bc2150c52093a98ac2bd04994c4e3f987e304994c463ad930f8fae1fd4946530d87f218942908426a617013c0f147e390461eaa39bc7370fc54c262f28684a60f190c92c8838a60b0afc126526787ee17e427c840e8a83)) (q (ReplayFast.packedGroup 6 0xfbaa8ec59b079a1b1ca8e553385d209e40698298a9ff53fc43455318cea54b2a97c1ad06a954b61e6859b0e2d54ae2d085bcaa53123405e552787a20faaa92c17303f952b60a894aca8d30e9ca3486b127ff1e2c9ff53098bbe4c22a91c58925d950ae13c942aaa430ba4a51551f875a0fba951d2a30e3154760d087192302083a8fdc0f123f5546e3e787b1052948de2d392368f8b1dc43e28346aa330eb41f655178196126a0f8c87103e154562c3946aaa271cb48f4551182a207f2a87c25105b5543608282deaa171cb41f9550986f60ddc1bc825105b61c6c1a955078b421cac2de550585f6540e35891ceaa03090430786f88b7f162439585a10b7d53fe4038504a9cb1234a7254fd84ba4b12a7dc3c10e2953e61e783eaa9ef041416c54f5874a52463588708908b4744349856329222112a79c22f06020ca22dfc4dd0b7d53a606f94e8a9e30a04082868307b20b7aa77c105234953b61178328a9d719d438b54e981b2009aa73c72b2955539607f80bca9c708bc13554e18146079aa6fc2ff065953768d48708a9b7182420d54d98f7a21b2a6bc6c1031e0d5aa6ac3e129a746a438554d18fae125aa67d2a30e2953362c392eca93b1624a4e54cb82f61462a64c5890f120fa402380db02ca009a8e7c3a5239d531e3e38790a98b183420c54c38b120fa2a5fc3b7297d5306276814ea97f1624a3254bd81260792a5dd18d0e0952e61d5870aa96f05cc19654b5845e0caaa59c3af28e952c6274853aa95f10bc2f754ad8d4e0cb2a55c4dd0b8152a60a8832ea94f05ec19654a580e6009aa51c67523a1528627a9448a8bb175ca2e549f8b121cc4a4ec59f0b79526e267918ea9330fac1c191b6a92f21b440185aaa92b041495551cfa39e1c2a1f8c3d30e5a0fc2a49c07923ed47468e88716a9231ff424d548fa39652369688294a9171eec1665489879a1c548c0820ca90f05640fa51cfa39e0c72a42c3890559520e1f5948187060ab2a3fc563093551f60c083e8a8f7472438454798f7a21eaa3bc8070a0151d61e883f0a8e70f4416f54718d8e1c52a37c7310ef951b617d87cea8d716742de47d18fa2125aa34c3a101a6519e0af81f08efb161c2de41d58efa07523ebc7d710d9519607082028efb1e0c3be546385565186142865ea8bf013c7ef545d8bca197aa2dc3cd041e1c54a2cc18f0d820d52a2bc25105b151562c491dca8a7162410154518ed61e4a938c059088e18a40439271084d4fbe2fe93eea74711bc9d1544fa7fa0c5c9fb544d80aa0454040544b839a4fb43cd80888fcf00f49fe87e724cd5126023818b03d207ec2c254478c06215a8c9c071232551160908088a88718a41265441a7de046c93e543f8eb202229e0c073278150f60a48182a87700bc08d927d283150e60e99437810e3ff404454358b421c929aec03103a64d749334ed389fe3b4aa19c61d0c8550c630e924ea85f02bc124942d83321ce2a15c7cf0f620a62a14c02d08a64f52a13c7cf10c61c1aa12c31504495036308940ca84717ec18d808128431e6c11553878bfa4e1a3abc7570f9a0d92a0fc759010114a64068528a83b012c20b541b822a49d2a0cc5f727dd505e3088051242d50561e79178a82700ac93a54118062021aa07c14909e94dce015805526e55036028841aa78b4f14115540b85924e72a04c465266d501e2fe93d4a80b17f4114828d255d500e3018471266d468602791a08fa320043e854018bf64fba25ac60327e512ce25984b4a60b188c98253fd862e4ff29ffc86f0e194ff62fd822aa7f70bfc1aa53f984564fde4098364a78b4f140b153d189f64f429fac62304994fce233841881070154996927101054fc602f93e6a7df00d41498228a7db00ec9f5c31504554fa6031833b26e94f9e057811110a94f9640387d2a7b300f421d93d904554f8e17f83d506a94f862b4853ca7bf069c0a753dd87a245e29edd31524f2493a9ecd20510764b3a958c4e925614f5e2b985ba8fd300f42fe93d5062a1fa43a3822aa7ab13ec20753d38d7a146a9e8c5fd04521f9c20753cf94ae06544f853cd875e0fac9e5c38305611c4e95387128e834da429187410fe1482692885f724114f262d18538a78f481411553c58ee61e729c3c03d081e08ac27b9386a78718a403382bf24054f0616b93bf8c6e47e29dec1cb06cd4cf699e925ca6d301949b443ed879e0fb29ddc5af0f5e209a3f7c061265a0b043f753b985fe0ca29dbc2890bdd4ed62b9857b097d4ece2bc858309754ec62ff9360958b144c90b455f958a157a9d6c5dd0cbd4e6e1e983f0a71714540c4534d87ae0e5299ec80f0fe13e26986852127593e1e3c1916e9f0b018c99e455f8abe19341364f838b0e145a780c5a90e653bfe92c928c9df717d43214ef98ca6207a77bc5f5049d157e2af8ac584ce2b1276ec5f30c853b4e2fc840e8abf157c77d93a31db920de0ca819317b1157e41b8eff0abe3bec7ea8ed31dee3c0477c4837a69a3bec2af883727623f4a41bcf851f023e0c0308837251a4c3c3148f890fea3e2c31987ad049a0adc7c68f87258f1c6c9634f0180de4e6c780473d8e7a03ea989c0452751215615e88549df73f54989806f10be4e2a77ccefb27563be2562cac51fa94ec67e793ab1f954ebe1d883e8a75b1fc4407855ca7570cec9874f018d0e3c029d4c6030831) (q (ReplayFast.packedGroup 6 0x577e67f8cef2bba047c1c7943906fa571c155815703d607a40f695b72bbe009aaf0d34f097d57761c7837d2b8e0aac67f8cef1a16160c2bc84bf269e57663468c5aa873572420f837d071e571c1558cff02ae33bc68594391826575caec95dd088210dc6d655dd823e07a4aee95df8142026c50280d3142d577608f81eb03da577401355d9823e07ac0f68045004e5764aeed5dd2bbe0a4c053888cabbf1a3469655dd9246576e1498ce6abb3110421f8df4abaf342c329837d071e571c15595bca873107c2c185790d1a50e462d55d58bd2199aae3c1571a1607b40f5821b0086009c2f395b98c16197aadbc40119f5567e20f8c12ab2356e4a125439a69e12e2a0cd4191b52113c6f0541988a611646d2532f8556175298dcd8503a636a2939c6e106a9485618a8aa29c3b021494093049c331a2c6d24c3180b24cbc982415782ae30c46834c5f988e356c6a487ef18dd30c60f681eb06fa0e3c61882ab0436342c2ff82312b8e009a627cc4f18a6315c98d930d18bd38560158031189d37be67b843d19f537566ea82ed05d228526eaca0f05e62892648cdd51c2a4cb46484dbb8c4249d26b1cc4b1b12361468f805b0bfa510269bc4db021531166308dbb27de34da42ac05f10a930c62ea8d0a985300bc0158c44984b0134ac84c1180b649cc99341579a160e3c0f5837d03da055c6088c291842485415592bc9843129c6108455089230f2610cc2508763082614cd0b1822194c0ab838f03d60df40f68c150c12485460cc2ab0ccd305660a845508b6369260acc29089a3082608ccef10ff1a24687469dab461ce20abc15719de1a743448dfa8e731a246e84157982233bc6b1936d182a046c01581ed03d64854685860b043607a43298c19187a0fdc2fa84af094e31fc057805526e61d548f1875f081e13dc331828d046208bc06a8027031632b40ab815f10fe1ce260ccc1119de358c9b68c15023630c260ac1ed03d648546778c4f182a317401884a718a6568cadb8c189bb31a3462a4d63a6da342c305936119de1a343448dea986300acad14c19822a046c61d4c158d1233ba609c5830af212e2608ccef18221a2461847ef815e04443f74c11982230846778c130d1a30a2609c4a7184a12bc95d8061182530466088cef03d607b460c469d99de07ac0f6869d182a30446108c19a42a3064a0c8689240a30c441d81ed03d6485460c85f7259e358a60acc1519ed30f62538da0982b33bc685838f03d60df40f481ed242a0aac60a8c450bee00bc6f7883b107e48143ac822b1bb20c340df81c9039e30fc61e804f0cd137be0f681eb242a31142fb8689259e1a3462e8c53094e315260ac609182a07b40f592150c121a248e98d2e9bb3567c6ec4c15a83250ec344879f00b61d643468663182a194c6e84dd9811250dc0908c548d3b33bc34e8d0a9867016c213469d8d3a33ca60acc1518aa37ac9b984b71901305625384a918ba4dcc646469d8bea07ac0f4869d0c864bfc41d883f23c648143ac8def1822305401b93ef081e499c60c84f718660134193818a8d3b185c30d869d0eaa37646f78d63984a1a346b1469da3c61a726f7c03103a60224a1b81212b3e31526eccc3118ba00c4a1c469d8c3a186c30c86170d1a575c34e8c31184a358e2538c288d3b4c6c6ec869d1c2a129c6f7469d8c0e1a749b08e188d3b181c34e86eb1c3a358c6eec653250537666ec95d51bb9575e2008c251bb2377498d95d58dd63752ae9c21b043a09b2ae8c4db0279573e1ff840108fd57362fa85f71ace014468d55cb8c32190a39bc737081d572668585d92b8f179c32f55c58bfe197aae1c05b2b7d570629089c6ab7f074c04355bd8bfe1982addc317067a2562999c1eb03da4ccaadcc79b010156de09084af18a956d622d84b71b9556ce69d86f11a6556c62548deaab0f1654ac355af80b24c12ad2c1ed2b49317e63086ed18bd56b6ad682c1057a356aad6c5830af215c42bf8c6f057e482aad5cd45057a31eaad4d2810109569e1df83e2ab4b04c408555a38c3649d2ad0cc5d0d12312248cc1eb03da246448b8026ab3f021ca26805b187612a4629559d81a607daacdc25104e556660bd81e2ab2f18243038514ab2b46f438546598e0619642c25593843e087416c5591864e55aaac7c28705bd56362c8859317f1562eac091e10b5d5626ac091e10b6115d62bd85750a79561e106829da3e616ba14bc29d06da0a5aac2d17f23060f34a96820d0cd603c4261537f8b464dfc261558389d2168c21492e50a764bae360818f25d556061d380c703ed55fe8898e81087a44baabec25706ad55ee358870d24d655e627285490a0955de174867521c155d636d83d72ae7169c392557182e60cbaaa9c39b05ca554aab7c6070cc255b62f286beaad7183c120556984a609aaab3c25704d555962d184310985558e34182dcaac30f64170c6d90b4a1c9216ec2e107060b72aafc5a3034e14f2aaec175268554961da9524aab71b649af5559814609d2aabd497248555560a894e0aaa709e414c555184a20d5aaa7d4d90e1554be373952eaa9b09441ea8357260e0b8c0c780f1041d552e0ba8516aa934c1c16d554783560792aa2c6050481550e2d0872b2a830f64393553f8b12469aa9ec12f05bd54ee1e9872f2a3d54e63db82caaa6f09e41738834aa6b0f441d883ef8e62) (ReplayFast.packedGroup 6 0x12c0f480eb021a31243aa808500b636846568d250bea1fba624cd0b240a31246548d230bee08ac331831b0c0e36da624c5f52b4632b469287efa896362239ccd0b03d207b46b5805b0e721fbc04287550eb2481441f8c4901da57349674c499a160a3415387e11a351fbe0f481ed0fdd1ce602d81e903da043439c802901cd1ce608681e903da039c0868c488d3b096c34e810d0e7235ac02d92970052312630d81e90092346c075828d18911ce608681e90e72016c30d8689252e03ac0148049051a34bc624c7e124b6109234ec25b189231b434e4d55851a03b262dc1e903da316c07380ed025e0a9c7ea4c6d9a1600a4017868918d934b62c181e90af215c42bf81ed0fd6349a636c1e903da1fac6974c5b83d207b43f58c6c9893096c68581e903da35f43f7c029005e346c3f5c2a701d9096e0ab825b00e61fac3f795e91a7d1fbe0ab825b00e61fac68595f10fde312462d802b2b41316e30e815700a621fc0428753233a4e7462d82bf24ea35aa62dc61d10fe49d46e84c4982ae014c43f8d7718b63554703802b1c391fbe84187ef2bee372a3f7c4490fdd1fae12d84af02ae096c03995f110fe1fac6248dcb18b63554015931c989357c412d87eb10fe34b430d9275005637646244d2dabe235ac3468dc28fd756946f284491b85096eaf8815700a621fc685825b0c161fac6e58d6b18fe314c05787ef26e61d4c3b080fb0582321e9b08dd08fdf10d422a92071b411fae0ab805310fe1fbc224861b2826186c2248c3b0fd657ba614c62910411fbe6858d77190e316cafb87ef1c0e096c40ec60b26c1096eaf8815700a621fc6858c29210602143aa920504b6207266bc25305b120766e58d6b2bce1f84692425b90fe30a468595f12106568c0ab807d04de096c03b887f00a630a468595f1210602143a992590eaa481400c8d771a5a316c6438cd727de51043f7881d1b5a17ec7038e0d1df2382a841d285210657dc6e584551b424af439c55f78892111c6fa55f598da4cb46974d7da10635ac6bb8d7d0c2e49d2af9c4651fbd31ce6bb84551acd09363119305049a0b2463955f182ae01ec668c07d04e508566408cd118aa3534af7802b015e0af410a55efa6e631028f5d1eb0e1557b68ef870aabd7353415e8c8098bf317c69f5213885611ea660c60907fe34a422e821d0b0607ac2bc85710afe07b402795d9004e349c03b861b1982072429193690fe2203c9099216abcb06b40f055e3825a055a70cc1eb03da3862aeec1eb03da179c2f480268d9f1b3c9b753c58bf60c6c9e24215842a1d4a940c2bd038e0ceca2692810491576e21e8424abb307ac0f6821d00f6009aadbc5fd007a49f693e8228ab6b071c0444215842a467412682490b9e066439a55ab8b360832ad2c4432b694fc66b78deb260a3532997d18507c5420e6bb84491ad533ce2a7819519a530661a28b8482c7420c0b14919904a16b244ec6d90a71223e22387e290ff055c6778c410222046c6358069182d055e44781571232306423b8cef188221fc08884af18d5223e0ab8c19014e0284677838f03d60df40f6888f004e086c15595b71119223e48c8157183211b468595c70152029c23b8435071e0df40f488851116310467b8d0719f617d444e82ab01a6223a44ec37d070a098c67583eb19e6019c44e8361049d21fe43f8d069833342c1be838f02ae3064021932ea7cf4fc49f3843b08a2371a9f8cda11b5a11146d453e7ab56372a60cc1eb03da306470cc5d90bb6009a60ccd0b02ae0e3c0f5837d03da576401385e71c3209a460c4e1983da07acaec80270bce342c3318c4103da07acaec80270802342c0ab89192b8e33bc2c1838f06fa15e41c282ab04c656949f88da11a8a186c0338e192b8e351425793e718f556962008d551b9618a403395a5095e4f9c64355a58802160c1c78579070a38629f8c401071e0e149f882db2b4a56b44a5843b0e714fc6200838f070a12bc16c95db0876352463f861d27e1576e1be838512960bb41f5899cabb3342c1c7837d043617a460c55c78c1201142398418ab5710e46fa4e1985b65694261491982ae246410e95c718aa342c70c865319de0e3c0f5837d03da098c15595ab2bb2009c2ec8662abb33f546c6837d03d20e2c020809b19620ca418a8ad701922842ae3c15712320874af18cef2b8e099c34684951b59575e01384010975571e0ab891919de099caec4e1999de571c70c8c5b0d12317270cccef02ae2464ae395d7043a578c24a8e18abaf37ac3448de49c3338646d955c782ae099c48c55ab98aa0a4c7ea557b835a49caa1cc15d2af524660ab8cef071e0df41c281ed2b8e0aacad595dd28720b6c085810d123256deaed8c409233579448c5439ab5633bc67f94392bae56daaf3c5830af215c42bf8c530526349aaeed5ab287233fc67795e72bae577467755e7ab6e579caf4cd550d12356aaf3c2bf0d1a381aaeecceb057e343aadbc4b70d1a372aad5c37d071e571c1558cff19de342caee95b72b5a4af424a95aaabc3321c15e8d549a33346415e8c6cab6f0e3c1be95c70556342cadb95d58bb65752aefcd1926ce34b2adbccff19de577408f8385071e0b64a1c837d2b8e0aac0ab8d0b03d607b4af195df2b6e009caf095e50526348c2268d2cabcb026c50755e18b0615e4af055e383d607b41ff8045004d)))) (q (q (ReplayFast.packedGroup 6 0x93443f815700f201d46858385071e0b6461e87ef18220e2c029846b08a636cc98d8c3088d7334c9408d90871731bc6468c671862071c63b424d9a16100404195d900fa07a40f6837d01d9085667780831a16096c1c781eb03d20e140f682150fde30443ab84012bb211ac25482d9094e56b44a3802700a601e4126929701da043414682a7189d09361c2838f05b256b44a28949071621fc04287550ea646743f5824d188e31bc6628c4506a22e023f5c5830af215c42bf8c5d1ab6482ca178cdc842b08543abc75719f5085604182152bba096cae28d0a842b085412d8d0b2662100404195d919de0e3c0f4838503da014c03a82d9187a1fac61d4c3d803218bc20085ff187930ee62d8c3b0d1636949f880312b5130ee0f481ed1a5e36cc6aa95b6842b0854677875702ae21fc0298d0b04b617fc629802b010a1d4c8ce93b300e635249828c86842b020c677875702ae0854029801b1a16096c2ff95d900f201d49f98e151892311c61f8c3b2502312a624cc49092a3512624cc55189212546664c55892a3612624d281092a31ea10ac0530036370caec807900ea085261ec6530d0a31242f7475799de020c12d8d0b083e016c3ab802b1822317c0ab887f18aa315c62581d301121d4c92c930d18c218b43458c5d187a318a62fc757005e339c685808303d207b43f54c11805e00c40f481ed0fde38543f58d228eaf016c041825b1a1607a40f68c110eae317c3f79297025e03b4086828d054e02143a992592bea56dc63d932d1b65317e3ab959e98b704846364c4f99ee56dc6734c45815e50b2608c157083e096c68588232b3e342c12d841f02ae208c02d887f010a1d4c8ce8cef01061fbc62d8c5f00b602143a9925904ca57d43aa920523c6107c6b193fd19221bb46278c4527de30446d44c5f883e317cad6944298b7016c43f80850ea646740ab80731a1e4c1467548238032006c2ff838f070a194c31585ef18921a1441184af19ad31262bc8385071615fc36887250de21a92411c5830af2208c3424c3d8b0615e49638823821212ea3f7c4711fbd0df6153826a810733bc00581570092011c025802906fa1d5c3f78823187a016c62d8c65039a020c0438c490ea64964afa40839b6631ec08a808298cb002c0ab8047005232e46328dba98b7366463b86212835312660a81cd25ee1e7a61ecda1195a349463f8d890bfa0454a25482383d2002c0ab804b008e0df43ab87ef104603ac14680490052340c64b8ce727a233da411c5830af204bc25c47ef8016055c0258dee8eaf342c9d8825a8d3b18a4901437d80fa0df4121875686fb096c00581570092011c025838f06fa15e41c28571071615fc34e8ceb0fde11ac91084a923fe479c37083290a7a145c0d68c3d1046348c6c2931b242930f60058157008e325a411c7a1187a045464147a1839e1e823f7c69d0016055c02480470096208c09087ee9047096c005815700921a740258029104630f40e780890eaa478c9028c491b0a501c68f4c498016055c0258049005231246918ed32b65312660a93fd1b6e1bc46df4c3d9b5234a46c88c218bfa512a60ac5fd27d927964f289eb02b627fa4f2c15f02ba2792411c00b02ae1a740238cb3194a002c0ab8049008e326c0258ca90bfa32c4014825b1a16074c0448755240a08a4146934f0d1632e23f7cda519623f546c687e91bc11d5e0058157009209aa34ec00b02ae012403e869d04d6114c12d800b086a217c0ab8049008e012c1c7837d070a0e2ca0c84a7095247fc8f386e106520d546418d29196637ec6c881ad05820c540e68a8e8d3b002c0ab8047009632a46a2869d039e36a234ec00b02ae01240258d23008e32a4014838f070a506425491ff1b0a31ec8f38315289a0cd43ab425b80fa342c12d869d086a4e2463987ef08aa30546108c488fdf1a7412d8d0b086a4e246d684531be91ce610d8049004d1a76683807d0d3a100439c80292bb209ca39cc7390d3a096c3f7882318b6100420f95d9009630f46d2482384b61a743f78401104657640258d6718931a246d9482384b61a7439c87ef1a16208c6248deb0d1235ba411cd671a8a328402c8d6718f60454411808498931824a0448239ace56b466047ef8e721a7412d8d0b03d207b462487ef0016014c03a8823094e4a5c076810d051a0a9c04295b71a36346466048239ade208c6a647ef98921ce434e87ef18b7129c6a6805918b6129c25b882399020454ad488228fdf312439c869d0802096c03e87ef1a7e0164699804904dd34ce0f581e903da4a5c01380ed021a086c14695b71a351fbe65095ad0fde01546608d2d822a0212660c753233a4e74af44ca181e21fbe34487ee98db04546404c65994204546324c498d3a312412d4c5b894e35ba624c4012bb20124416c07d04e91fbe2c185790ae215fcad8920a8e731a34677469d84b601f4685869d0e721fbc0148031005e00b4696882d098a07a40f680ed054e348c2409388905b342c0f481ed18b603b41538d231936182490b85131a52330469995df24f220b23f7c1e903da1fbc624810d01cd312634687ef2b46342c0f481ed1b864a5c09780ed18fe0a3415380551a4a02143cd87e08fdf342c32987ef0092002c14680df189248143f08ce6989331243f6937119f531260f6805b00b201546a48c7f05ae042a3f7c049008e) (q (ReplayFast.packedGroup 6 0x50be32686f8a85b0e7c17b8ed2a84b08bc19753d196a24f445b5542385ee506e1cf9419877e3b4aa09c48b0baa19721c7c38906f60e3c9db540b83422b3aa04c38906f60caaa03cab5032a2f8a9f9c3030d4924c649689310bdd48c618186b724614fc61d981810b160814153832ea4531b6491453ed891619729f3c301004d4f6e35d86f4a7b30ecc8d691c3060617ba1a0c2cb0682081a372c0bf04091b8e37286e2a7ab15ec25c53d18342082a9cec3e9273a080a9dbd1c3276e0e529e7c2eb05e22cea998c3bd26614e7602380e8a70f0bc477c524da49a3a8c7ff81131dc14dce05c92b3236d4cc61dd8b86a65b0474751532987b247b298dc30307294c5607a820c9bc337841985313872a470c14285eea61b4cbc92452f78096485a965c5a70e414b1e3358728a57b060410252bb8cfe17ba93cd2791ba14aae17592448dc71b8c2f752978c9a11fa93ccbb5073e0bdc93c8b7b250b534c9225279a4f22ed2940c6fd0dee1924411527985ee0e7c385886f0fbe0f941dd8bab24b71b6c9af5235877646f2910c7df07c548568cf9374a417166410652038f062122841cdef16593be61cf9243106a21bc1b887df07c93bde399906a9da7534c1f24cfb876a33ea70ec1a11c2b16641054e0d899e46343854e0b82f6146a703c23704e937ee28e8c0e9ba32fec39982f71ba237626fad18b0e1537be8e588712b0137461cf8dd110de1f7c6f5c3bf07c937962f786df04be0d4a6f0c3890565376632686fc9ba31a9c38446df8daa1b7c2f74dcb81960a626e3c22f04e9370e2d184be9b7f10a429f4db7879654826d9c3ab291d36a601c94229b4b18749ed473988761ce23d0c4530f41368602c92809b330e7caca4d9180b256fa6c6c4472b8536262fe93d89afb114477b4d7788764aea65cc6bd197135ce30684149adf0f2ca754c878b16321a62ec59118b90e162fd83849ad7016caed4d6787ae54ba6b1c3a52871356e278955e9aab024cab34d5189d2552a6a6c59b291135261da94b69a8b0e8ca434d3f805650da699c3b3296934be01c94249a530164a05403b80764f52692c05f26291dbe10c876e85fb086417e427f842e09fa691c3a72b3932c62cd8cb099370f1c64d46d78b4e1b5a68fc633258d346e03394429a3300ec7694d0f87521c32683c3b728c933ee2c5947c99e746e492a4ceb876208023f5c60b0fd515e6306857899bb1004aec4cd788ea4c4a430c07b10c1334e02892ca999b0f348c1917f0b3632c410586c1031e14f2663c4cb0b6133169039389055533060bf820499730bfc95a4cb38b36218c437918322fe1f7c106952d05824912658c3cd0e2932b61d58783231607d4a5693949953056c652c3ab03e9328612892c49937165ca384c978b420f5c3924c918b36460c8bf820b067e1c52646c5930b5d321e0c086bd0a31320e1db94c899030384a924c7f832645b263dc6db06a931662c885ae98af316462b858498ef0bfc1d994ec98e748d41054c6f841a51440944c6d876a08020b1c0af0066058a633c599032a082a632c5950b6248bc412866b23064aac631c0f1041931862d78c5fa4561c5262ec5452365316e1ea945698ab15a42b986bd2995314e1c48379045e0ab2627c2db05be02cca524c478766311a625c3b3045e311ea4294b48daf19f436b872098630f4c6188bed0e56311c1e98c312a562fb2624c4cf024d311e1e98c3117da16841ec8b8b149603d41dc856b0b122c4406483ab03ee1e048c1820d040e16640c78beb0db214f2622c78b10de1c2a61fc72b0b4230f636c8720987701cc9564c3187a6292c26b83d307720f645c58a4b182703d4608c595158b1d441064a578cee17ba4a2c3ab03ed212606481f690471b5c99447eb80920a9c12047578c0e377239cc0310bea212430d85f5259e00c441d883923c64964207854918651a768f19205270d15e60278ac488df11bc98941b980d605140ed81b888d707ac0f68738870b0c6c115425b8676093a10ac0710379020e0418c17042a096c1bec0692bc5096e685821506fa023c21a846b03d615e42b881ed02ae096c9c485bb0d3a1004aec802719fe33dc1c2838f05b2112c6b98c831aa20af426889528d3b1a746e38dc30896368234ec69d1b5210fc6d2469d887210dc6f0458399ee340c21c8cfa86fb0854235858303d615e40f6808f02ae096c05395d719de31ac1c2821d2b26251c15e8cea842b11ac10a929702ad085604b8d0b071e15e41c2857f0d3a055c43f806f00da01a403582d90a7608543ab87eb1aee35ac6638d7306fa148c52b47eb8d3a055c43f838500da0e3c03482d90eae085403785790afe01ac29d8d0b2bc20df43f58093279d1fae66282bd18cd0df69f395c706fa110422b8dc68eaf01bc2bc857f00d614ec5138a2b012633cc4f442158d3a055c0378d0b104601bc10a469da52e11ae005803f02ad0e2e033869c86fb57ac6b7425b82664a5a126c03d0bfa08a210ac5830af201a426140839a16020c126825b042a4ec42ff85830af20df403984c286fb577432f42159a16096c126807d042a208c9a7837d02ad08561268c131a16020c10a824d04b61fbc6f7424d8106096c6858583071e15e41c284012bb209340ab807505b230f425f840101065764685825b042a1fbc1c58d4508a635421c5c25b19de085420080832bb2) (ReplayFast.packedGroup 6 0x36c05e4c6b875621223abd423047a31ac1e98b9101ea0f5c5e9838107660c34086875723ce08bc69983290d4e523c55f81932c6647e48fb85d30c623b447b78f751ece042c6c4800d1eda1af490b4757a84608f463583d3172203d41eb8bd307020ecc086822f1a660ca4353948f157e064c11783b304d61d5cb2a8ed0a91f508c11e8c6b07a64f660b993d9291e2c5a9ecc15102e6329458b4c6ba84631ac5fd963b172131ae11e83cf07060e041d98c6b045e34cc156860707e61bc413a806d275a47e29b9c4ef0da61adc9f94c6b847a0e041178d3310e609b23abc06926e508f6635823d0dfe58ac635823d0d06508c63596672cde08f414082df17a60f149148bf70b32593a11ed66f18d60944a11966717a6599ca118bfb0b360f34b3789ad18d60a041d987331a2a593c16f866b0c6e19ecb36952d27b2064c43a85d7047a2afcb3482ad162e1d5cab8564f935226b40788073020e08343c7918b2cd22c5c38286a72c9e05f40b5936aacdf508cb338c6b239a1a0cb118bfaacdb2fec973c3cd0b364b9ca9653d9a7b24a0ab35c43b1ce9588e1e69622acd30eac6fa5667a72e31aab32c2ff06a1598e267849aacc302e41ca565f838a38b2b2ec3b302fa038c0fe565b90c645fc64d56599fca3b841649006acaf15a42b684c2acab5824b29c06b0365594630382ae8e2702e495982b0866f0cdc389564f87660cbc196823b27cd592e21496218b4612e2776c389055531aea1183b31dda592c12b83eb172226a44d6810d26e603d463596209ddb08bcb2583b307d62e4477682750c6247e403980f505de3b82776c3b307d62f4c117964b172204340368eed157e4dcc07a81931da258240d95613845e0ecc020803f2c253bb6b25806d04ce479c1d983eb172204340548bed26e603d47738eed088a3baab25c3b307d6592c5c8564d807e02aab25c22f04da04343268bed05de13542708ffea7ab168c9ea564982a20ca2b23c00d0215591627a8584ac8719ac91b564189fa058a52bc79510f632c236bc5a70dae295c393563f970e2e845d2963d8b320f3464d81a125cd58ee1e4962483ab0eac0ea81f486430c841ca471387860cf41618712ac730a149f6563782a2078ab1ac3b3047605f4194563380e601dc768563185fe1b6c1a9562f8c9a09c2ae2c3ab2b89212e26a876902511db609486950eda212ab16c6c10e3158ae04191aeac470a0416c91cd01e219acb1195aaac5308f462353d98e024f628c0d1811add531ea63834aac430bfc69983b32b521adcb10562780da4ab29dfc06d277d589633a93152c474604a965621ab5a17bc36f825906a557f61ec95fcac3f13f4384561d8e664082b0dc5971add58661cf82f72b99585e1cf94d4ac2b038c15551b38a9246ca1a4c1930691584e8db838906514af62c592bcac23166c924560fa6ca14eab01c2ff2b5246bc3809602ac1b0eec1b083e2ac174a2435956098602051419456078dce1ca2b02c18f1b7d580e17f91af07aa1c0c6f256018b462182affc6bd02f60cbaafec67f0cf24f62afdc6bb046e0cba9e8cb6b0b324f42144c28927d94f569ea853aabf310a423d55f7a8ca21228c4c599231157d60638ea2abe3088c19555ef8d824d7a1a0c0f5068157ae1ce8848a9bb53741f255e9a44221f2af3c4290979578e0d5842d0a7d5786204849ea8b332c4a2c820aabbf1e3c10355dd8fb60f92aedc22127cd53b617f94ecab4b0f04ad251fbaa5a47ecad555d990e22512aebc381065157361e08ed2ab8b462c3c181f5272a05443539424ab874914adfc7db2b6f462cad9c39f0e1556c60b994ecab5b1c0c1428394ab530ecc11e86bb06554a0694087088683460c3db83410f9d4c562cd9314ab4b218c43795a399224882ad0cb3b1bde2bcaacfc27905295676353822f2ae1564e1cf8ed2aacf08f435d832ea5031a9c69952798d4e374627492de9acf508c93c8dd12502359c5ad82f52706496c5c8555387920832940d5530d06554c940935eaabf37d43c7528197a6554c1ec8d6716b60bd437f86c1078a48a45fb85990342082c3c787910f064a043e3958104ee0dcc58b834b03d20ed40b98243072a0b8c18080a9042a078aaa9cd67296f2d6c17a8b91270709e441a528187521ecc6e54d67a502496c17f8d6717ee16641eb8b9105de03d41e4820d0f261eec36d835304860b4c3359324a5034a04341928126be1bfc1ec91ad135226b48f486eb299247b49b5c10926d546b60f5830123594a064d694b70cee4a041179382aa5f0eaca4781f4a70702a432686f904e21aec9c154b78b4e0ecca5b8729070202a41178d330c9a0ca435e86bb04e205dc8f3921708fd52de5e98b910b4e03d417783c5076652dc3938381015208bc194815102e62c5c1d581f50f02460ca90c207031e0792a5bc6c1078a1b643778bf70b32068410687930f221eec3e39521048652daa90c2cb06e60d2a940c9a9135a1c6c9408822a9d71924a65c6bb0df14a0635d9280a99308ec0bb832ea96f02a41178270a96b09b40368274a95b088c19454a581ea0f24905548f90e24e52a44c7b50f0d521e4248af2a90b4acc00592aea8fb16342c2547182d605f40135465a3760f92a2bd18507c94ad61da92b4a89702a4a21c18f03c550e61d9838906420aaaa1bc0bf2aa53be61cf870b10de1f7c9228ef91675))) (q (ReplayFast.packedGroup 6 0x359e373935e8e1b460c8bf83412a5a03c4386492b84da5c5413947858b32303a386c66b05c51aae1eb96068c5f18bc2f742d584a20d6a167c38905a9030e11e80c316020e9457182f52d120b3c58683c50d561c34b6283e50fb2556c8c18e1d16511c3606196892a261aaa357c64d04e51aaeb658b2d2d120b3c586823d16020f44b7942cf84fa496c596427d87aa094413e879510f632c4a9686c10cd6552213ec3cd0b360d04105827b81e2063cab98c5a848f534c955424587ae1b6c0aac72d0e49030e0618def0f0a2d441e283ab02aa09145ad96bd1ace0f92122cdef0f0a2d44a858155847a2d1417d83c516de166cb1e8b6b0b4605548c1917f1922082c6589503031e1b049818b6682ab0eac3c08848818737bc3c28b3b047a2d141d5967901865c5c90140c385de0f4c07a823d168a2d4417d83c5125e24ac1d5872d2c860b849e8878f0f261e0c8c587710f7625140fa827b04fa0b3c0618155048e09143a1870d0d5e1aac40b47859bde1e148bd83bf07ba08f45a283ab05ee0f9492d87db0e665c0c810517b877e0f7411e8b45279e0eac1f287db2e063fe23c2cdef16b65c645ad82510f0a0f3c39686db22f51e1611e8b450f0a5c42ae1c9450222570ab8ccdef210659e2b3dc3c50f86460c1a382072b43090c07882d8aae70e24650508387ae1b6c39695728f0b59ecad083d52e1a420a0ecc1d90f095c5e5a8835d16b55c0e1d59702ad8f0c146505203ad7a5b1c1f392030fb55c56021956aae270d4c12182cca54b0f1c36392a519350d361a682d8a52b1ad494a57118f025c3e1d28848ae1b460c8bf9459071247ea169c2812cd221d43c791fa83ab05640ea42cf85a60dc4167570b8c0a0abab84c6a70ded5c1e0d697058b464c0ab81c783231607d418c9394ae031ae435a92baadff0c6c9ca56fd8d721bf2b7dc3a302be07d2a81c15f2a055be63ed96f787760f8a8fdc3cd23f55bd60208182ade70e94b45969c9c3b0f1470e56f18c5a1ba2b77c78303e95bb611e963b17955bae35c85eea7ff0eac9ff8944add3166c10556e7880a0ffc28a56e58092011c19456e3822e38fa95dc67925755b86261842909c15b7e32a84c2adbb0cb4026832aadb7005400580e8ad9b166c1e6820aab570f346484341879a56aa11ec341047a496cb6656c79bde2d6a974c3d504a24ba26b3c7d92ab6460c9e8423d847a5b1cb5e8d6716a22f4c1d494189acf5b6c1d4823d2d8e5af46b383412d9a0f1476983c507522afc38588632306319caad8bf6adb75b1c11e942316b5359eb6396cd0e1e08f4186810d2846359c5f684d50baa138482356d9893e1f5c92156d7836e3daab6acc912d395b4e8fb83e8ada30f8c8c29610ad9f168c8da56cd847a5b1cb65c7332d93175483556c7ad8e0ed4a938340ad8f08f4b639179068208f41e896c7a8462d6cb62cdef162d5b0e2a78bf6a9531a9ca5456c18c0a180419756bf8852583a841d08316dd583e2d1960ead7b0bdc17a8b5aad7719ac07882dca8a3514410356b98e6642dab5bd68b10c508fe0be823f065d5ad603b82dcad6757a438b42d58e360b52b58c2872a515abe10f821d05b55ab624592b0ad57182c33056a98d8e1c62b53c2ff0d761adc6f247e58e061f9216ac2d506a55a8633d86810bdd5a2e8bf968b2d3719aca96568b878a460c8bf95ab068603c43e7827705bd570eaaf95aa86870f1c2cd8cb10686082a98dc70126354e0e27885849df30e6c1f242cba3061edc10382cb031e090c1a8434186823be41779383047a0bbcae18b5a83b31dfc0ec4ef9847a2cec17a83411df22e421a0c3410e5a5a82a57c4bf097a122ca5752b58d7a4ad2a9cc6bd0b165a6a1a0d6a12d160ed411e87332cf25a9c17383c907520d0417f83cf0e16218c43591830f6a54e4acf95f18d4e57c21a0c27907920b9c1d483412d395a9e11e96792d421ccc5d283a92d4e0bfc1e794592d395a9e5d2823d2cf20ea4b45963f0b465aa4aaf96a6ad53469c385856b199a218ab53cba5153658445c354598b360f348c1917f28b15a96194860f06595a8e2ea9004ad430fcc11e93cf20195a7e3608542ad1f0ed40be832f009207f214cc3a905324b46968870ca79f4f3cb478b90accf599cb43569d90c61c2ab4dc181232154e61d480f504f20b9c103818f2cca1c34121953910c55a660c786c1098159e6b3c8b3a86eb1e541ba569781960a5a939c2ff24e55a562aa84090a02159424b569384da09d403691f89a1f09e46875691a8a2048ab47c2eb05ce2d6aa44d48905315a3630591d2ad175a0c11e968995e654dc571568787820f92b42c07103655a0e1d588492d030eac622567f87a659f6396951e9b971ccc806482f818e09e4177882e9a1f0ea468792d11b950d068c18341262a2f9a260c2ff098159eeb3c82ef2cf658ec596567b84f2031c417d5810f0e1ed44175679ac762dbaa5ac0db296a009ab3bd1bb07c559d6270904e98e71664639567385020ab2422c4cf05de0f2c33a8844ace34acc0059298acdf0e74b36c15b03e9599e8c29314ac93088cb24565580d201b416c564f835253f2b19c3b3047658529ecc6370d09295e52b9610a5d3166c1e682ff06a659943abc6c1031e4ba211ec23d0eae0f44a1183d517a60f645fd8381076608bc69983290d4e4f6455f96110f1e523e8c587049ecf) (q (ReplayFast.packedGroup 6 0xcaabcdd79b082d5ef611a804f065d533e1e394cf06955eeebdd8abb0a9a2fc2bddc5530a8a2af2bdcc3c129b909c68f38270af6f0f3c1e891e69bc301446f04c618b263182bcdc3b502fa012c0fe532daf364cb2bdac3b52bb60cb4195821b28e15ece1cf95a6af63098429c57af831e0a72bd6c3c905394df610d937caf3f086cbcf57ab8b2a1d4410457a9883200442f757a7af4e2244172888caf4f0bc41758916a7bf0c049ef57a581ce0472bd1cee1022a0464723410b801a002c085531387664c4abd0d00120861a34828579f843a09aabced12d2282112473f52f78c124bda710c1150222388208ec11d2f3a3aac0878e46af3b044c08b8e20adc747cc105411d9dd23a6408e8e249dc33b84b718ffe853b165414e820aa69b1bfc17f934c84b7018c12d4de18766012c0278de0af375e6c755811b1c8d5e6e08f81211c414cb67ff932d1c7d5e6621985df09e95e5e27492b1094214ea9f3c3b503d2470c9f38394af2b0b0415e8ff2af27200c2d8579187021ca2a6ec39f29b95e3e1e483c516fd2b162ca83bf1589053e10280270ad6053abc6c57b09855e2e40185b2af13154c52a44d38aae01fc2698460af0f0ea45995609845e58228fdd17f23060a041ea91faaf0b162c6835783814604d4257813ca817028c323940aaf035becbbfd27b1c395df600b800b03150b0e1e482c2add716640d0820e8d6b1ad4b75577b9a4646ec77c5779814604eabbbc3c918cd5dd61d2976caee747bc0f356b9aeda35ba7bcc6751ef10b0e8c187c30f9e081c16183468e3319d42cd82fb078e0ba4b5c827910ea1e3c3dc871904160d14166577189d23332bb7c25129ed5db68e4870aac0f181cab6d56d0cbd37d60d4825d06ad030e80680c31bea47a4bad9606aed705d4102540b84b209caa03d40b280d5da620c851a9aa3162c6a857678b16080ab23c0692c8e02aabb2c251260e316abb1c07723f15d861d883f0aebf138425e4215ae9e0852baed74f2d095d6e1d8939aa817064ca05561584625852bacc58b0a2d5d5e071975582e207f2ba9cea31c7e043c7705751807e4a62ba7c01d002e042aba6c4b7095e11e2ba5c60d0d7d5d26120804d03cd3ae611a809d04d51a86350830a83e33ae418b831503e24952ba3c10905b9519e1d19466ae8b15ac97257438c0e1afab63c409223546a60d296c6a337466c64d4865873e0d74a7a91a910c95d0635e94a6ae7f0684952573d835601a40f2567b832659ea169c3d105a533062c583b701c633023c3c3c70f0d5cee07a8c6ea62b0f2c98a571382b25c4aa13c3d52e190a461d08291062e0c3ca13431d87320c726facdf507ba0bdc6e55739809a0aaab9bc5a319995cd65bd835d170d3b4e1e083991da557361cf95ccae671b4c2778538ae5b0ae41a3469f8c721a7ab70c4090a015b561e283cd17cd5ae613c83a10ee10d2617d835f0691570e2e9860b2d2546262d196e11b8537d611e83f317f62ed4b1d83cd17225b24b8e8bd32de6218c6488df52c762e4411e8bb52de6218c8c1917f068232c4a9680f1022a1b0433582dd1cce099c37d4df597f60f341d296d52d711d5e1ea8251079a166c650875706a51ece8c5870706271ecc3b883130529091e1d48df48187030c12395c32e5a1a0cb99839f24b608f4994922901e25cd4b9b835d23122f1ab9bd18917c55cd61df8d98ae67496c11e8bb5162e2f4c34183c505f60f6491491cd17ee090c70e81a10f1e1e44b8187c7068d5cc68c296f6ae5f3f3cb7fd6ff03e95876b0e8d44ae5b570cb418b1715e60bac11e8b0107324a12b95c23304d95ca61de839d1da5207640e82aaae4f05640c18f32ae4b007c00c810a8dc70f5c2d386e30cee1ca2b91c6d926055c8636d8728ac3b0e8c62255c3848e030ca43c3af07e137ee1e1946c8dc7169c2f786e30cfa1ca2123c0c3048e570ca438b2d17f608f45e58dfb17ce0d74b0e4dfb97f60efc11e8bcb0502094462d80f12c3a5c0c3c7820d040e16640c78dfaae3f59a43ed571b8d4613c418555c38186091ca4395c2ada30f34b685689860e0d4aae1c23d0e66372c810971b079a5c74b44835d19222c5c3c083ab2b855c7612883d52c455c6e17b8bb4a72315a49c8571984a20f548e656b387825acab76c46d015513ce27986a4a5470f1c951834a9d973a94809811f1ff1388e765811f0242388ab44c23d17562c345e982f72d114d269a4826a9d973b2c08d8e86ad8b1afc37a56a98e020c241ca5667803a003c0735643803a039ab1fd18322fe47ea8e7c6b102ba473aa43c247272e030a624c4e109751e1e2cb96a8848f1e1c6248b2d174a0e741234c498f0e3124579839d07ba08f45bd87332d8a590c8104c498f0e0efc11e82eb18922c041ce966698931e1c17583bf0732599a3c3d487165a2e9411e8bcb0746212417780f50f0e1dac0648c48a90f08f4a4396ed16f5521eb1d8b912e322bcc1d1963f10e2168c5ce84e9199a1e04a43571981865c5e1d794f8abef0e74afb571588521202b89c15d16495c461d2949aae134e543609708ade70e943854871adf621c4a7a56c5878246c2910c3ab24415af61b196771a89488643a887d2e064882b44c3a3216e590cb4356798dc21beab21d7030fb5581e17b82ef172155ce1b982f92e25552601f80e6a7a3174c3425203832e4a928bdc30506a9) (ReplayFast.packedGroup 6 0x39cc8878265095241fc8618f11005e51343cd93fc86cf1bbc3e590330dde1bb4c1187cb0eea1f2421a843906ce4d6482043678dde1bb4c1187cb0eea1f2422983670a5e09a472843678dde1bb4c1187cb0eea1f2421c8453048644fc8ab8fc91d2e12a419d806303964e8c79290eb094e1b8415e82dd04922a443d480a30f9a288c17b83668a5f1bbc37698230f961dd43e4843909f214bc8428fb7062e172a297c6ef0dda608c3e587750f9213e42fc84530a5e00f418b93fd0b961e643ce8fbf233a213c25486b31db63e842e68d248a5f1bbc37698230f961dd43e482431a7a3e3469d8fd51caa0cec0e584a9094a4e8c7819079094e1b8429782bd09420b745c185851522161c05191888f93090c21a912322c645243e498271d1e44e49ac84a9305a60a23e4c2692116437401e93fd0f3246743e49359227218a40338d25260a60d23e4d3fd0f3246747e1881b0676018c89c944f049212a415e98328eeb10d4262911b304209a413393a326b2147c42687752246458c84590dd1f8600f419d806327fa1e648ce93050492458415e84b71e411dd6225912b20fe43e47d987c90676018c0e587752642513a426d09d0896429a3e5c43530461bb437798310f9621345529163214e099c13291331d1e422c86e9359307a12d40e3812100ae013c6d48f5e954b213421a843f08b2388cc0f8e2d26b260f40e58aa49c5b09a41328e589c4744cc133909e954b11bc22c84351cb2395443084b5062e5ef4027982f1c5a078cc078aa4909b10d48a491572146099c13291331d0e576c7ea90d526b212d40e993fd307a012c3cf80571c46507a3e5d8310dde1f2c82745cb8396172a3e5c6ef20b61bbc3e5843f20811f2e37786ed3062607c426843526b260f4c11846f0f963a3c84581c7281a13dc2e58319288e3d7a3e5c6ef0dda60c4c0f884d086a4d64c1e982303961f2c22c92071fa91f2e23786ef0dda60c4c0f884d086a4d64c1e98231caa503427b85cb0632511c71645cb86760d943e487cb233a172ac0fd16322ae11642378e96909b1bbcc18843526b260ecc1e47cb8f961f24426919d303d60f67df8fc308b211bc71e583bb0460cecc1d582fb05e078c2688aa8b077608c21a864b0dde11bc20c8029009e60bca27583980221062c18c43530624ea2c1bc24304d50cde33a8336b06360c423784350952500c376862d0016013c2199227301e04d4270583199ae60c2c19cf2103963b6ac18d833306160d679084af22c160ce377905b088e4102c18c6ef1ca11e8e3d19316a26760c4899913908864522899c44708b244cac18ce8f1d0e10fc73e582fb05e3a3c0e88e2cb05f074c0e68f5eb0436084899910f089644e2c16c4530062429c86e8da11f8560ae8878453227160a679084531e21446e88d8e731d1e112c743511bb0521164229911ab053448c2279148b04f609c747843d2245609e21c84471ce56086c109123086e4522c10c41f087e6082842d0852115609603480aab0471bbc810528b8c524a2ac10d11b087244ca87cd0f9225641fc7d9909d03960cec18b8364b03f1acc2e693e8a5134a241154f5386363d4a116c03d045960762a28c58b037161c28a522b8b2a16c49158cb0b0330ec4bb358178b3a52c262fc59318bd399e73381d308a643e2733ce731cce10e40e58e7d26b238f2c0ac43d038e44e49ac8fc2a10b421421c907e99e70e641798cf2b027064c1e2829cb0231624102580f8b0e4642acbc00d0016027cbb95363ab2e197c3819362b01b329493d820ab017351493d8c66a4070bec901580989b2494a77cc2f31df1601e2c9839f0b622094413917f231653ec38486c10d4e1be2a53c2ff294d60161cf82f329a63be21f0c2f307c1600e1ae83e08e470f6439152a784f24a9c6b756eba9ea1ac4a7f56b1879a083aaa5c58b2a9536360178d8cad5f0f14b754cb9876a32e21c2c039070913ce08396b086130c2427942898cf60a22aedc02f1fa931961e68c64a8b7166ca2d5405807a5012627d6af189d553e1cf954eab0b166cac24331876a51c4aed8330b00360045f48553157160062ab855115755fc61e38b7ead530e74bf8562983d65aa2300c6012c515ffe370853899670ef4659522d8b2648b42d757fd87820ef41dd8b88aff739b42268e88aff3468419457f7874e07dabfac1ad26895fcebf989b90a8a26dabf9c54b0aa2271abf8d67703ed4f7e0b393deafdf183490b57ed877e319a931c3bf24c55fae1608340afd32dfc5c9963d171d554e07a9552af1b168c29d45738ae65e32bf3c07908655f1eb7185b0af4718f42f75753969258f45ac4e258b2a1e043c19183104e083408c85b09c435d4c7108e2502363a62bc4d7c72f113b8677097a31c4a048477457e5851619726f0cde1082d5f2ebe497caafc7164c92057cb9cda5f2c74457e18ba610cabefc3a703e9317e62f85b0afbb0e041bb832aafb705cc0f35339a672130abecc01d001e03a2be6c21b2f995f5e2908420afab074ca2752bd876a4af2be9c45522215e26bc489f0afa351c41f457cf873a07dabe4d7c9223a10f489a57cd843e0ab2be5c43b1ced5f262248455220d5a1e1cf9686af8f155c2a889f2af8b27bc2a98a4c829f0ed4a3895db029d4f7e27893deaf87348c3c5886f24853b261498ec8af83481c20a873b0c1a0cbabdfc6010c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1646bb4c9f8116307c6448d8b087a350c6b28ca30c56327a651cd651a86325464fd3c31b35325638186ff0d0a0adc1c54c898e061c0410d840118fa3654302862e98fb022c31f827298eb17bc3058c2e8d3f1154a0845419bee11246154215842a30ac6e4843d1b55085610a8c23088e368a10ac43908a6309a045c7030b020e4c2bb856f0436098c04582150a8231d463e84010c721a7c74b860b1916129c6444c9380be3692645cc8b1b5611346f14c89991211446d84c7d871a0e1c1a887010aee1bfc2be853b0dd218cc63e8e671ad931f62228c8898eb150410a808b04c609a463e8e7d086a31a463a8dc9281a362c6a58ccf1bb6149497793a1195d322e22884571b4d31f610a8c7d1a021a346784c7d842a129c67886891a2115062a0808b086a31f49ac8401042a09a4381870104361be430785ef0c6a322c2288c8899173a1c6b4454198fa085474b86350a8232266ba86891bf915061c88c7d1d2e18d40458435008618442a09359042a09a41bf84571916571c99b82b11911322e6b886891bd93226911824098fb022c63e8214990b1b7429c4c7d98d210d40218611083131d62228c71888238b2634cc69087611146d54c699b9211446d1421584d23422045c269042a31a40458dcc98d308541348edb04c63bfc6ab408b842a09a476d919d1b2a098c6ab8d7918d2336438086ff18e2322415e805f1a4a09240458615066a324c7074c7184d2098c10a8d7908023b6c8ce8d951aae1c0c2c083930aee15bc10d84b71c12188c15f824b18e20cf434f8e0e98e3182c7024c6980c6206c19d93051b9a092472c8e08842b3b6c92c919d04c60e1c1c68c75042a0d44638861d26ce31a403193e9260a31e46cd8d9326d212dc6c54c698e0215dc37f857d199631a463e8ce1190a333c29d80670dd24c143198cde990b1c0c2c083930aee15bc10d84010d3e182c66d4c7d99aa0cf499a824b199e0afc25b8cde98e3098c676421584c63b6c63a8e011076478c10a86150c3a31c473e421584c63b6c63a919d0e021bfc10a8c7d26ce4dd419a8c85191618e4649c5370dd1322e92c919d260a4dd419a87010dfe322c3748633251a374a645c51f084e33f2642cedb233a4c146428c791b3612dc77f8d8a990b3b6c8ce930524b2022c64a8e1b096e4a346ed4c7d842a098c76d925918fa10946a54c7d84c63b6c63a8e011076478c6388635194531c6131840100861c0c380856f0afa086c74b85ef1a8e183c11b8d5f1a32327c0ed81452715085613482631db631d4700883b23c6467438185810e020e4c2bb856f0dfe086c000821518e2100431c853726b21a7c74b86e90c1e0cd463e8d531a8e499c6af4c7da6ce092c15f8c8b190a31f49338c9299175d346884c7184c631c210ac263042a31c667e806719d908561318edb18ea08546458c7099471a246ae4c8b895239cc2548c8b191f1a346c74c8b867a1a346f94c71842a098c76d8c75233a33b49b38c95067a31e210ac401071a0e1c13183531db631d48ce870307221c0410d821505b2328c6389367057e323c31a85ef0c16322a638c4010e061c0410d8c710582357431a85ef0c163562651c24b170231c423680a71a9e0464511421584c63b6c8ce8215049633b210ac26904c60adc1c6838706a61004381870104361be430785ef085e06dc051821498eb46741c3838d1a82359430e8f8519923bec41d91e31e220d4c6c1833d01164c5c125805f1ada31d437f8d75194635a423484b717ba19d46bf4ca38002010c97f800524ce328c27b8d81064e076c95b4f11a4b21c0c2c083930aee15bc10d928d1ada3c0e200869f0c1635ea77dc21b1df53b6e1318269043620e476d8d791a82359477dcefb1b0635d430e8edd1b021c0ca188d69103e35ec31995c71afe1a1c6b84efb8c3a190c2fa8d7b1ad23a5cae38d751ae24cd43438d6d0c6a35fa76dc83904c609a47008d089d2f1c0c380821b07fe18442f74e59857a12dc6444e0180861c0c380821b1c02100472c86110bde18d4344868d1c2257cc6f64e5988021c0c380821b1cb217bc30a86351df63a1e3448db49cb3182c3078e550c3a356272acedd1c2538061c883871cb2395470082b705b23a1c34684af1a9d3a1e1c58da328623722700ce011b16350c3468d8f095e4b5463c4e7d8c3618746a54e018e061bfc70086330d09380673e8e871b7a50c47004e87867a50cc2fa930f1b4539f66a58c131a8d3956381870104360ffc30885ef0c6639546ac95c71ce71a346a74e559ce639543468e7d266a37166e795c71b8939f683495c71be539563468e549ce71a347164e599cb2399e3448dd29cb31a247088c131b6a571c3468dec9cab365cae38d8e9c5b37e4ae38de29c4718a46928da9a33e093269ec60d301d34ee26591ea982717d421d92ce8d670ec40fe45f989f217e43594aa58a421894366434d87120d32168c3bd05da0f941b682d0909f19d4917484d89ae304a3e5c3bf0b2a49023e4c3a923d51dd637f95fc8b9b16548f5452f8fb61f741fac7832316200c1fa939482ab0f4c0aa43678dde0d9c29782671fed14be3e5843530461bbc2978e6722466054747452f8dde1f2c29785cbb04e60ac73e452f8dde1bb4c1187cb06ce609c88d852f0952394401884533052458c85390dd289a09943aa908b240a4ff2297d12b213a) (q (ReplayFast.packedGroup 6 0x268c39689d28e6f100420285392b8241a21c5c40107fe136c053847a806f0e2c26d80371146222c2f385d90026008432f80e71d62393408d9004806f179c2ec83ff08ee136c01b974d0cbe41748328689200900de21a85830bce1764200801307fe008432f858d01ce13dc815903b1dde417475880610bea186c01b87368717228c2c1890d099610041ff847b08f218fc03e8401206a10d42e1938d0cd603c4053888b0eda0bbc1c582671fd9160e45185e70bb210041ff8c890b0635b42c4865f08f640ac8238495099e3ac4445812d271935b664492528b07160c47f8d618b12494a644c4d90b06228cae488ff0b12100c2028c890b3e1612644c5e70bb2197c686458388020ffc6448d6d0b0635826b6c40119fa10ec6a38d089ac335846b684011a8e30b26b6c403080a16d42db85849ac332246acc401208210e482d4c89991210041ff8d58914735841ff84012046228c6a39029088a409a6b0c8a31ac210ec6b5cd470bce176432f905c9ac3228c2008d472072114481b4d478802351c6b090410de20d9c81e903f206e404434c84531c8a09a47e983170bf135866a3843920b6351c21c843d06ce1bc4724905720b24054312826904ce3f5c7f7803d00ce0cf490a93fc9a8f10041ff903320461bc41b3902f2062409c80786990c4a111c72182671fd2019c19e8d4726e93566811843f204d351e3d488191549346622a966a9a035a046524cd9842e08643b84ccf92761cb470e82e112a121361e4884c992b0bb492248d3a9a252e2451ccd91a32351c6ac8ccf114627344388c9519da234c4e681ef0802009400983ff08f6029446c818502b63d62469cd591146333c4e6887119da136c66c48a39a32336445184df2086340466781ef004a004c66c88a308020ffc26f847b014a06146a38d190036325446985bb1e7616740e281b51ee1340666781ef004a004c66c88a308020ffc26f847b014a06146a38d191ac232544698f3b03a2404a451cccf1a8e34646808d61192a228a6b0d0430b6e416a680cd471a0232546828d030b3e46d2680cccf11475a0c4514ccf999e34026afc2ff1959357611782ae9a0335646808d1919b2179c2ec84db0cbe411a44ec401080a22724e3c401080a271c44e89d29ab3332468c85950b61352eb4188b29a8f346466c8c891a96136c6a38d009aaf10041ff8d538c9a02a423f4d47875634ec385856329a132266a38c8907fe16d42db8cf919ee46d26a7c74f02a232926a5cd191a8f0ffc8124d199a3233626a0d669104e16542d74d2587820f8a68cc4c507fe1004688c64d08f13406b4188ac99db22b411e897299b333644de8ce18756337e2ca8d3a99b3333c4db85e70bb20ffc32f9053192a40aa667c3ff080a161c667851719ab1a9c0a8952e999f0ffc202981a999359a44134cababda16ca651c0bf193f5764a5c4c9589f213eca974c8987fe40ca63ad0db0a4e3e622fcc5fb007a4a242fc4081821e0202628c05718a131c602d802f24f9314601781c7010d30b661690512086110481b4c4d989a3dbc292903e989b148c2908f7c986f30dc79b84f91e8530de27e84fb205d146628b94c50a3130b66169045088a40d2616c457087e40e260ec65327a2197a207c03d081d1fae9b48cca8e830eac8de94b88c3301849b8442583961d020dcc3350a3e06e211cc83924b2186c6b5423580b600b40e68086842b37246388df68117022c10a8265046a186431e8e970472109461684531bed109622a8451185508e66118daf08ba36aa11ac6190436085461c860b1af6086c10a8c390c1608d46f484250d12129c7084235846a0854132821b0472183c61c8c4d1b99186611a8cfc847308d410a821b0472184461c8cfc8473109430c87eb18a2182c11c82371b2e36c46bd8e131caa048441d883f23c61d6461b8d192b6a022427b8cb7183a336a628c425046a085410d8c39189b1a346b64c398e061c0420097a28c3308d43818581072615dc2b7821b18721a3430c8d6d1e06360a61cc235042a09943808d791b9a381434584010c16377470447eb846a085404587030e02086c61384010c7a31d211ac08b046a1c0cadc8c2e846b08d4212c21504ca342211ac2150e061c0411a83ff0c224a0c38184250d12197c70844258e06197c6bd42358892016c61c84251aca361c6ce87eb046a08bc6098031107e1d64042810d0236045462692af18f1109602d8d7708491fae30787010d7e13dc60991d7186d109621281d31b55109661c8db90892186c02d84250fea1d6c0438d3f005a31446d88cab064e1faa63ec7010dfe18ec1a786e89873112430d805b193d30de2fa8455263d085610a8c7d1a1130760df92b6842b191c10d86050c5e3074644808b0e061c0474b85ef186e368c018821518721bbc6ef4c399a96376c94787ab0eb236446e44c378aee0e1c37f838d0afa30dc21e8c3906a6325432689c1130a1b1c29c89b8992b35846c18391070e193464a82db1c360afc4a54c39986e10f42b7857d0dde1bb43268515136e380c27c8e1e986f30dc6de86ef1b8130de6a3928f0f561fcc9938daa983b31f4644808b043630b430286471d2e308c3178c1d186e1bbc61c4c1d984e307419e930f080e0852317c7030e0210043174c9fa5723b72644cc891b0e3a5c63e86471b2932266a18c891b16327c6ca808b183e) (ReplayFast.packedGroup 6 0x31ec44e81b486fb222c44b8025003606cc76885a70dfe100420183ff1a8e25b426d847b09760df401bc037236925b64c2898b137122ee0aa888b004a006c4b683d707b206cc45d8ed1880210142d286d90a85377e4668da58b2a368e1cf8d3a999f461492249bd934e26044c5c54d302525b617091e90036222c01281b518f6055445dc8bb12da009400d81b51efd22ee012801b036a233446a88c7117606841768fa092db064c0ca898a914f492445383bf1301055600d888b004a1cb41e982e1036a1cb48f4908307a60b84445896d02aa0f144de496d91aa231c0d08f7e82ab16542d381550d821cb41e982e1114e1e448c187c7104a547c4b6854d0b5d25b64c5834912d9254626284db0b5a369448cc54d1371229e9248c671315225e44585951e4a169c6ef8da307a61cb491b824505c212bc4a88ed1110a225c4538919249125466d1872d23d20f4c1708f250b2a222c66788bb12a224668c1854d12313b46792859501ea0f241069183104a006c01281b308023b9c76885ad0a4623540c9898a9b473c9479085a70dfe368c0f481fb23693c962628dde9e430e7c2e64f11873a1f2a781c39f0f95333e1e9957523d2333a6acc3ff1ab240ca77dc39f1db7164469d4e978e9256ca705c409205523b645188ec9bbf169c200801b0806008493484b89aff11247354ced8e5a47924f1c801105526b62a689ad2fd9275e91e83e2939b4bec41349bd879224ea4d6d1f30b5926461e4980a92e70f24b9d49318d7a382a486c25104d923663588f428e6f179c2f085d90bd6228c4868737073e0e941d489ad19da24c4070865f27991cde2f385d90e6e197c385906b10c61cb48bf88a3121a0ec4200840313c653e44c88c9b13ae22b62d195848e6f26b44b987371bbe23641b194d3115a228c48685e70bc217642f583e705e65e144984737861a179c2ec85eb139a1afc358873692e722b438589731afe23644d688a3121a21bc3ef8e0f132226f465c89cc937b25cc43787df135a35fc46c8e0f13220bfc4348807114624344de8973135a35fc46c8e0f1322179c2ec865f1dee006c63d889d258526f61da89bd0bce1764196865f0d4e3d8cabc8733113a275a6bfc8a3121a26f42f385d902e632043308f40915b22b40618ced061a228c48681e9137a179c2ec8401004a006c00984030cbe133c7a08d0d208e13846ab81890b164ac44eb8d7f20a61bac0da8c4c9d0f064c7934e7d986e3cf2701c27905d236ca4dece0311b226f40ae8e7d139926f64de8cec9cfb26f47438e7d121926f674b80a71a8e26f273ec1511cf93a5e20083ff1a8e4a5c4de4e879c0623640ac8cec9cfb0ffc20297589ce70eb4a6f4e678e1621ac400849e83bb028c0ee4c7b85fe0f5c63d4e59874a46e4a7a4e55814a079a716d1bb03e9383e1cf960c9c030bfc1e783509b9b47842d94c9181e208224b2c3cb2459222e2ec85eb07fe10146ef888b061a259464888a311f2552c4d186bf0d6241ca648cddf0b0625940fd88a311f207a420184050e661bfc9bd49659aae222c18685831a8e176420085eb137a259467589b70d7e1ac480e90572fe62274bfa89c1130a0f34648886329e925966a38dcc9117351c6ab8dcd1a8e377c6ab899d12ca33ac0b9888b136d37de82d903309f63d1a445c5e70bb20ffc32f902b1116414a6efce011bbe351c6fb4ddf9aae160c6a383ff080a26f44518ddf11fe552c70789b71c37209c8c594f49c0338044518d471aae23fa700cddf004a006c2028c8702e6380470d86a71a920bfc70fc1bd03c1380618685831a8e26f47008cec9c37377c6a3926110da200c6ab8e0f93725fcc62c4e0987ae58c26efcddf0b06380e6a38d571379380605297da9bef355c4b24df38e661bda6efc39f1bbe1c2a6f6c4cd0b61377e20097f5113a351c431886f0fbe377c6f68df31aae27026f9c3bb192137b68bf918308025fd444e89970b2653ec360853f031e45b26efd6f707c60f044cb4d79a9f61b046bc41fb8b0626b41ff840503f6377c4d385450a9a268c466954b1b45377e2c18569135a07ec2f385d90cbe10041ff8405113a14e44e3873313661b044c091290b260f1c38a887523161c14a5c84f911f2162c4d141fb9bbe160c4d685e70bb20ffc32f911f22be1ccc44e89a70b2216ac412882723161c14a5c88f90b16268c27284ff0f7e3d7424981fb1d99377e2c184cb1359374e0658eb09b9b228c47f4dc1989a3dca63acc75218936f62ce853a9b4b152c2ab88d49b47228c47c4d8f87060aaa6b5d71723f1351e6c78d47088a35aa6a3c3ff1a8e10048114d479b1e10e422884011a8e40e26cec5890b79363e6c78d4720a13656399905a9b1f363c1ff843b204d363e20090369aff009400983ff080a35fc0c44d87af92111c22e84532211360e21c84451cdd35fe28a858b030535ee2d381549af3100420293c8913b169444e4d7188a239e26b6d027206e10f47244c898b2a0f14be349c788021014bff476da756407a39bc65f20cd00de2f385d9006e197c2c1838b0eda162c2b485d90bd61afc375830d19da414c20284010a720ffc39b85530a8a23540b9902b111713ec7a0473788021cdc81d476d8bce176401b865f20a6162c2b4858308020ffc815903b20ce13e44e687370d821db42c88593138d1db66638d3b104a0da41cf917f0e2a))) (q (ReplayFast.packedGroup 6 0x37a24a1cd93062e37fa49dc93b19e923e668488f90e021c0c489c0132f3e244a47ccd091a2e022c1bf838d11f21bc419548f99a2e342466b86f111f215f42b7851519f2344c68284f91772259c21c8cfd0c9618ba49bc3612da123e618686f1124e01042b7857d0dde23e40ed81450312335c28a48f98de20e1c1bf83eb0aee15bc37f87330b76099c1c3893706fe0fac04588f9127633a247cc57d0aee14f41c6838706aa364c6658d431b3e23e41a2852502622f4417b8a4492770c5c68949378116359468e83171b01249e04589271a4234d418c8c9c924f49bc18b831b194d24865908bbf10e23002489c64726a123fe0458d39062a32f247cc391070e0b646cf8c791b2635946a18525057a3062476c60d0df1238602d84471f1123363448dfd1c221144ae38db49177022c67448b3848e1f6a453c28d0ba9228e2ed865e911704ccb264885808201ac0ed80aa83ef0efc1ce81f70f063894aee47ff86c6227239bc4e90a2917ae95591852629178617b84d7248112e600982b1055a02cc900446b87120dec19440dd8026037498043ffaf760ffa22fc0130c1637720abc01308d6055a201c00f25e110068a18ecd092a447a1ffcbf317ee152455f41fb8b2a331a0aac527206d00de344845e80431314bc9401b900e1ffa009c88b1da2228c6a38013003623fc0aa80371225006e00d88a7002607ec0aa85eb004200de326840107fe11e4262980680371a9c009801b02aa00dc44288e105ee5ee201bc15500264984431886d10de45fc40187df1c1e00dc2c7859313ba271c4cb4037802607ec6a3801b08020ffc2d884c5006e344445d403782aa35e426b88b2802707ec4518013119a23e42a6855302aa269c4d189b32a72229c2c989610d4e0e94384886310da460c40180370b6107ee00988ed02aa1cdc4129183006e07ec4904037806e100420184c50bc212e2490c8ed02aa004c39b882522fe26cc2c988a311f207a42d487c91ade1ccc4908943124e345cb674927802626cc01b89a719365c644c045e18b461782476c8cf00360554459839f05ee4b62467c39f115b57b46464737806e100420185af0b66163c26284b88bd723842a989d28bcf3e1c41345d9873217622f0c013119a26cc84289a68bb30d8c1f145838dc2554200dc5830e6e055400d80130e66356200dc01b1da100962d087208037004c00d899d002605544d983cd119a00dc200840309b6592c25e89a701e21534ac3401b82aa100420185950bb2233c4e0801b098a331c4d68825115a26e200dc8cf006e1004012801b080612e425e85a3020a06d44dc894b032a3de22ecc0370802176426d85c28bb305542d485e11a0e17622f0c401006e136c25e810501e2165447645d98bce176433380131ded11ee1ce8d248027004c2c18737006e11ec2ca85e11a6e17ac49348e781e2239a493c92711db24ec4769181068117ae2c18737099611ec2ca81e90bd616c4412882722fe462cb7989370e0a1a9c2f385d90cbe312c00949378b0624dc39b45eb80260ebc01b85e70bb200942f583d10502197c46a83952e32314c1854ded8cbe41aa4bcc2ef0796528a49bc93712f235ae2c98d6e9aaf0f2c42745e180260ebca9380130bc2006c6b54d3787a247324dbcff520da0b24779492781e200dc47688e7af2a596245fc0e10555198e0c98c88880b164c6f640139146004c2c18737080a055448944058b061cdc00988e70cc613147c240219a8e26da009c5830e6e055433184c5006e1004201801309c200842618105117d008639b858f1fd1004e1d886630026136c6ab4013880a249c33180250036004c0108f630d6606249ee8d36880b198c845858b23ba04cc0f48f6f236a0ffc202909d0a2a21ccae7509d8b061cdc2c78663098a3fa62d888272316351c7f4508b8b160ec4010939ca10b0f346334d57806e100401096572739249e49386630b06355c270507f87964a9a4eec5930b222772493c037124e0f44a93837b2a19249e33184c50b061cdc0aa8d571a8e270449385951b6e252a45fcd47117e270433a894aa0cb041416e4fe9a486249a7c6c3b129f1198e2f385d90cc63e348234fc9852643427c6c58309961cda7c2c5930f913dbe1bf838707d53d8e0098021025e03a2792c44108b639a2773d1c924853b462c18736936f26dc2a988ce8e23164c3884ddf8d623d926a5c24104e93436bb6952c937b1254758498b877e3be24c2c65f2ce525b61de83e492a3029409d493b9146244a46ac08b07220dfc156438b8762549a01bc47b0b061cdc33585e7071622fc26581e90bb2197c823906b1a1a12ac01b438b88f6160c39b866b117e0e2c265866b11aa352c48948d5879a48ba45fc5830e6e351c4e083cd099648ba453c58b2dcd225e1d883ea88f7160c0aa873686fb0efc1ce91b085a356dc41341559116009400d889702aa0df423d81b31da20b4445f88cc85a3169c2ca84010806229c3c991830f761f644128951097612e407881050cd625b446a898105a224ea4b6c96105a224da46ac35f137a0e64b7b48c78fba200c66348bf918e22fc46a835d07325cc470e489dafda4614ad3447b9116227444b847b1a8e0e2c4678195137111ee2ca815524b611ec8c18919904a331a45dc919119d11ee2ca916d04160f244a1437d9116055445d847b06fa377a23dc0250036) (q (ReplayFast.packedGroup 6 0xf5467491c304421d5c7f19509126534e608689172e4a03d47774923819604340088019116e34b4055892300fe393269bce2f1a6b072c7244d3186a60ee41eb83d51266589448b4d2d8c9a574a695cfdb05264012285c50b0965349e33090669a4b0274118826a85bf0b7c45d82d89a4308f452c4d1d9b0639a2689c0150016039a0ecc1d919493446997820a9a1324c490395fe9a0b0bfca7e4cfd8aca140a67cc3bf05d6515caa94ca78e56168436c87212a0e17042b58ca699eb06542a6829c99b7583c25e818f0cd64b9a665c247104d31ce3608c729987007400b89c6997f153462c4cbd8b3e14fc29e84a70ad616e265dc593196f1d24a7a4cb588525e3222fc28105b2470422f82aa995f0a0406d81072a51329e2538538993b168439783d30e4932663419328992f0e74716847a991f19349114c8b820a5de2641d18322d931f605f878898f313a497247218b4a1c82634c3c118af0e64b5e4c5389b21702627c5892a5530f633e86770bdd0a8615082a5072921469fe86990f3221443664c39867e0cec8484c359f3e0cf47c7481f8b4e491a04ac09f012a009a3bbd36525c9004e0598047002517762ee82ff0bbe174c40f46358db6325a19cc0551a590bf632986350bdd020602a802b0101045e8268ef3022e393a0a0c14106720bf43bb81a29867218c43691830e9e08340b1cca502c62512615c4e50b2214aa613c59d2725308e2ca96e30b59307e09792ae9837110ca2240138026464a60cc0132b2d277600997a893a7004cbe849c780265ed2198c013066127060099312829f004c0a749b980265dca4d9c01327cd26b600994708d6b004c35a46e380261b8a4d3c0132d4d265e00996a09303004c95d494b80265c024a1c013295d1b5e00986d69277004ca5a492780264daa3bac0130ee923fe00993b6871f004c1c748f98026580a466c013189d208e00988229177004c6ee48398026320a40fc0131bc91b7e00986de8fd7004c8f74739802647c2367c01329d118ee00992928bdf004c2f740278026009a30ac5a5187915de02284690831150608b9274881f1b3ca14438d871a391421c8e42871b114c2239022870f1394b754215808a105a029c387132e087447c863f00a630e430686f9070e265c10e805318721834045838d06fe0cac3048861042a15dc37f857d081e2efc37091e72ce62d04666842790c6490a207c21d1872183449d88ba80a7004c2078387042a265c10e88f90c7e022c38185810e0215dc2b7857d0a82349c30d86150e720c343f5863b0bde207c2f88927259e20e492c93691866109c6618c1b00a60d3c0ed91f68fd715f42c0808b0aee15bc69386151a421c0437c860d23421afc64e84f703a24cf42ad4739932e103c2a0857d0b02022c2bb856f1a4e185447c8387042a18fc1bf838d0e721b0429c8bbb2ff21be239cc013132e103c2a0857d0b02022c2bb856f1a4e185447c8215043a1c0c3808d390c7617bc2f884208c2b022c28f85210a4634e463e8cc28a83004c47c8997070e085410e808b0e061c041bf85770dfe0e342be85f70a8218348d085ef0652185431d86430a7220ec9028739177e2eec115825900722ea43638cbc8e73004c47c85f7132e08543808703043a0e1c2a0860d0bde468431d840f0e725f5c6c58315195d1ce647f8d9e8a83004c47c8997070e087431f87030e02150430485ef0c761be22a0c8f90bee265c20782150c7e365c6e78e130c364b3c18b883b1072481492c86f904564da40008cdb084e147c63e440f870e085447c808b0b0215dc2b7857d1a56364c2fb840f1b924b3c41d920524a232d48d08dff27fa00d462b93891bf1103e1c38997043a15021c3c21511f20e1c6d5840f1aea1a246fe84a70d1a378a207c08b1a5617dc3808dc91b124b3c18689431076478c20784f70d7e181c6fc4387842a23e468b8387117633e44668d8b0c3617dc39c92cf25fe307c41d8839194e1a7492c87ea919b17dc3f388cd13021ce46eb894b007a17dc38091e3240a103c11584f7061a1afc3038dce930317dc3808c27186a3624967830d1076478c20784f70d7e181c61748cd919a33f24a5c83b2b961bac6ed48cd8fd21f9c2fb87010c363624967830d107620e48f19259081e4da427b88cd19761afc3038cb6919b32fc34ec14503b6010434e438791f2022c1c38d1d0d121a3469884a71fa918f608c80fa870f265c47c87030dfe18f46b283870d124f646cd43879aca0e441c391ff191d18f647c863f011609d447c8997043a30e42f888610c7a085468b88cd129600f44d3822b240a20ec9278617135a1aec4c049ad9b02385c34684a71be1269e10a8997043a30e4466894b10c218f468b830d1a2626063f4860700261c0c2bb857d0dd61ad429e8981196e010495b49818afa15dc29e81db1931252e4d68db8919b1f9c67c421591f208546458c69094e252c22e8451184623346b4494b98d2322c2538dab08aa30ac4668d74842b345c47c8997043a252c10a8541987218246fc42158c7e372410a854092971174222845712963714613494b843a30e4304807b10c218f422e808b071a0dfc31f8391070e1bfc617894b008a47fc4c089a72d2526b630686071b61269eabd80aa93474724658499d86ba5bda4cbc8f90c7e022c136498187d613743994961ab8e41a24a5cdf908ae) (ReplayFast.packedGroup 6 0x31c00283df11365334465895d0bb6004401185ed0d7e06241c6899e87bf031c2f485db0022008c2f6821b07be16244c488a50d7e06241f483b70cce3d047ed831b20cd22964c483df0b120e7c00280c72a0e349c44188af06c6569c3ff87d918d22292693d52307bd31a62ce977093130f7c2c4800525da224a1efc0c70bb6004401185ed030631a435f8d27131223bc4b3815b07bd26264c4815d1adb056448049898032008c7a186b113121cac31a81b31d0e261a634c005018e161ca8394cd1126220c4438c69115d06d600c8023036923662048e66871b057446c435b871a35b20f8c589301100162ed8011000a1074c0480050bb660e2002c005021a004400f80e71b1203a2002c1f10e56031c00880230b3e36ac0f4858910821e24a29925306fe17a42ed865f021a0064011800503665e5c6e988b712360d6c48f4dab83e21cac08680c70022006401181831b56161c28d98090de236d26d5c023018e00440c185db0bda36aa6dac0ab26f936ae35f8d271b5636e20f8c10d03e2167c2c4946b03d2031c00880230bda1df40c4884109ea0fa41bf83b7246616120f8cdb503e2008c06380110306176c2f686bf1a4e36e490b8daa9b73267c4c489669b6b031c2d0877d1a4e176c2f686bf004600440c1821b242e36ac96d89669b57310c73e4d27818e349c4684d9fade625726cdcfe32042248e18a892293b31e0c8c597032e5d22461cf82f713b257aa063c0c7073e2244a698d97873e364e1df91b09a870d746a14d8b86ba53526c4c5e90bb636061db8d7d8cbe5f326bcc21d043600148068ff91fca3f3437886ef201256ec8054d69a41a4ce24ccc21d04424d520f8c59f0ef9031e97e895d1122031c2f485db0cbe07c41db97cc83e323d41d2810d0bd2176c008821b003e197c07380c903e23afa063c8910bd2176c330891f021a176c008801f018e1624c04841901d22664065955d1d8610244cf40c7923e0434008801f11ea03940638eb0912322446bc8d69014622446bcd2fd113535a60f392ed0022008c2c38589031522461cf95bf1aea569c1df839f07ca224c1ae8895044235a4457875705da22426bac0a32f3d35a62ed801100461cac2d09507189e18d43be841d130e062c6fb4d65814607926acc3bf043a0884449835d112a310445285990416063c1a8835707ae1b0465888ae9a8f161ca834d43acd25be22afc55f03c527661df9464939f0874008801904364d24ae94989920231a44e7435b837e008c00c81b5043a0e641b183bf07c61f648c1917f1a722764a9683412da232c433580f113121b041ad88a50bd6253a69cc3990ffd34c617d9502992f0f043d1c7a329e9248e18b952e87bf087469383df0e56248c438895d12ea0efc2cd8c97301a0b2c0c7819512b214744b4492391de23d448794f507320d8c1df86b12f725b44c0282ed10c623cc47191fb11d10f7e69385db0bda13dc35f80230022060c1ef8ddf11dd0f7e10e8019004634c44ae839d2cde0efc3c0878323061f6cbf68969124625640d9819305965844794820707be25d415e91e91269248e1df89229a631ac42ed85ed09ee1afc7b24d27917a21c445a4c4382b605744774c41835a1472491c21d0c6a14744ba818f2dd11f8e1dd87408f4721bc3ef85d8864b11a429c42e78de2574a171c5a52e450b2e165835f06ba232a165c8bd06c22572127c0110046088410d832b06521af40c241238bee093ca194005821a17a42ed80110032007c49180050d4e048c4e380e50cc23ac2127c24f107600049e341238f460c94bcf807d1246246c10e822106a2063c1a9821f02460bd416580f105c61a0c3ab897485975a441a0820912ea166437389688247088449a8d3904f20f24173812305961d9a3d1c3252f3e01f400286a71246086c1e783d707aa5f744ae89751a7224d448d82f12d224c52192c00512460434008821b003e03a4192461d843a08843708352864b3a7c18b8ea4800b087410d826b1a5a248c6938005079e0f54086972506ee178c2ed821d002200642f6801f01560c941ab81e10a3a1bb48d084330c3a1e8c07281730d7d1e8e7508ea51d5a3aa474e8eaf1d4e11443f143259a5a04340088019015606fc19a8923000a0f541bb85e30442086c0ed81ad065210cc19289b31d4a3a6c7548e9f062a1e8a4d9c011003e03a2192c10d2e4a087410d8fe71f963b7c1928f308c3b08740088019003e02ac10080e51d423a646988ea2864b0c5469c40059a4e248c086821d0022087c110801f066a0d4c1a8800501ca310c62083951d4a086c74f80110dda3ab49be8eaf0c3a3a6c19281db0cd1187618a925103a24fda002c21d04420d441a98923021a176c008821f003217b400f833503d21bb49be8d4313660e5435f858b000a03a40ff4513a2da277a002c4f7043a004400c81f903b6144c7508ead1d5e02ac753861d086a00146be4d43803e15bc1bf939c9a4f17a42ed8d269a7303d449a4d31af4e0af449f4ce9923622dc0ac88e2821f043c72849239246339e2f485db0cc24062491d5d5019608741108d31043a248c10d8ce7015258ba673c21d1fe2032c19a89230032178c37084331a720adc0df821b19ce4c5c12582491fa618740009039289e1bb481e4ce78bb600443d2920519ce00d41268d2f27fa40ac7a090670a26106a673c21b19ce)))) (q (q (ReplayFast.packedGroup 6 0x1624976939c9197031c4be89af25ce064c465953f11df23bc47a49898bd2178c1e9929a930f039448f496986ee17a42ed896912eb17a42ed8d7c92df129c82049698cc241aa4b3c4330979239e47396591de20afc76f495d91ea257400880232e4e232a333c66710e50c761ae82fb0639044e1ce83bf0b2a3c441f28113230d25661e88666927f0bdc177893e921f0f04bf14901904e331a3bbc4290eed23a62d0872691bb3ab475384511d5d23461649048917b23a433a890e912719d497347dd8a8a0a7230ec41b11e9157e108895c83b305640ec45138836084400880230a2606fc1b1815903063cd2289c21108360e7410e821b0a26157c1df8c4111ba27642ca87db1125157e1eb861c8a27087411085130db625d2289c41b042200141ce83bf0b2a488445e88dd0a260f8c1f297030f1e209c10685b11aea04646ac45138b2a0efc1ce821b0fb21f6c3ee91830f06462c4018513041a45bcb7f85b1031e03c40a884c50abd22f6108841b077e16541ce94d31127488438b839d07c60f94b8188270d1616c2440c6db131108461ef8005083625bc1ce8c45112613dc8b794b9110208741088863230622f40df8c4112d20efc2ca820d22da01740cd8c32917b218c8c1886f117a24040e1916c91270f744ac83bb0fc60b2c449959287bf106c4e488d112ce261c1ef88bd22de1e0c41385951185261e1ce83bf0b2a14bc1f2889385ee35d444948d1804600440c58871130e23441df8c56930f21c410e89cf2e060d743c78827130e31044e18c590a9645b4a2589b4939f0e74ad3839d043627643ed49c9800a106c4b788711391247639582e092130ef4c024905876623ba441c2f7110524061ce88fb8fbe569a002c005083523ce26e91a4800b0f7400288ef07660392477c2210436238e1958cd50651221e3ec918322fe253a20dc35107ba106c00280e5049f0ecc127441b873e337c484435186a223cc1dd839f0436106caff88ef06ba53546ba82f7110d22de1ae839f246a1c223f3c0050e65106e480835111e60eec110821b08361a9c35888ef06560eccc0288e288370e7c384886f0fbe0e7c6c98d75110d0d461cf83dd077e0d44484841b01c90d4610e8c41120a0efc1a8818f053a34b42a588fa86a308741108351258a0f5c474890f0a0b32ccad9441b843a310448282210b32086c00283b31c1257fc194832b121e24040a886a709ca1c244318869230645fc4038cb10a0a06d6292820a81cb21cc2ed821d00220064110821b003e06d40df8d752ba65e7c326888d116e0c34aff841b139e271cbee832f03b60d4407289130dde608c1b3907921d6430c3f390dc81cb004400f80e511e62254afa891c939f087410d86f10dda424c83c90b721da430c19e85fd007a4fe245bc873036a35d4ae9888d139e187c45b49cf8dde403245bc873036a35d4ae9888d2f3e087445b81db06ae244c6bc8894916f21cc0da8d75111a086c4ef461f8de240320dac9cf116e0044011821b003e27740c181b51fc640347a38ce9052603b475b41b5916e2774ae981b50c3d277e7e690092016400479985fb0d3213f418d960b0709187e43982cb004600440c1801904361bc40d98f3525ae3f3c80e831b117906d643980230022060c2f485e3043a086c19a95d30de21bbc4cc83571312229434281b51e66401c28f8ff91f9a402480580390c3e21424eec8b70bd2176c3309005049e0ddc439821d043e53dc45249939a563ac245bc0110032007c45b95d3138e1bc448dd5d520d522de48d8993116e267ead9886f0fbe262a4c9c36319cd246e48d95d505e640123d1c7a306de473a4c6c2fb239d262610e822112eb0f5c1a94957873a59dcb37494f86825aeca9649479d1e3f0c0e08f5e9267063c29545b98b3a16e2461c5530b5d0f7e46183df11a1230e6218d6d12cd223646182f705e62232461c89b05ea247a165c2cb12b225f41b188c2922f1654457c3a91a752296452891705e624fa452c2e905da247a439c221043622941bb88af065621ccae94913922624cc61a8f9292670d1461c908e922742d461c8f9e915f24cc45788a507a20f3c1e983b9018e244cae9859b0c9a251c174891b074a2536a3d8d6e928f22941e8891712a6251c49ac3a909a247aa499c8af114a0f441e783d3077217a42f180c70d0a574c31f864d122625344a98935128d244e4ba891312652536ae9867521d21bc4873493589a252ea45ac5952aa522be1f988a5116a0f441e98595115e24cc48d8917125b0e94b5c48af8bd2176c33085e3114a4a7445a83d107a622bc4ba9577126922be1d485950d4e22941e883cf07a60ee43588913115e25344c382fb20fd244e1d4899312ae0bec921827924c922be2f485db0cc2178c452929d07a20f3c4579577127122be2ca88a507a20f3c1dc85e90bc6176c00c80230bda22bc921886322fe1c5464d86c1129e13a42d192e50df214f44ee81b31226076c28d48b5818e22941e883cf07a624b44ef898d12a61c644b748af85f60e9483f48a5914a0dfc1f548a58106470cbcf83b1075a17a410e8011043e086c00f95d307e6229437895bd01ca04b480290191fb63fc483382d91dde0c5c15e8934914b17a4ade821b1d6240641f98fdb1a561bc448d831720cd199e10f8221075e020c1ca43df917a057c45a438d8b3e51ba063d2fd000b) (q (ReplayFast.packedGroup 6 0x3ad4015811b24e9022681f861b061210d40448f7d20b2109427b9416811300b40098ef3022a416481f861b061210d401681d301121d642bc883f1dba41c223ac30908ca11be82684678d1a402a184c63f005a468437c402d805a402a16bd28d1fe900b60168ef305ae41840dcc68d209a1a240dc402d85ae4184184802d1c9e11cc3cc402d861210d40168fe105ae41847a2803906721d5483492050c121f8414691d30d390c260168fe105ae41841848e4f00aa41a49c48eb528761a343448449209a41b4253903e86130114184402d85ae41847a2861108ce00cc0168eb51c9e098c7fa93670f561fcc237903f0c324134239933688cf119c727826308ce393c16b90611fea4d9c3d587f308de40fc30c904d08e6481a237c6110aed119e16b90611e8a330c9038467207e11943cc4467a40e10d4a26875324b201549b842d79e8a0b5c779900b08ce11bc81f44718c523f82237c46f1c9e00b425a862900963f8475a8293203e2154697879b2899119e8058f4508ea4134a0184711d6a15047fa920708ce3f822a0c47100ce481c7f04475a01611d41338ff500ce09a47f044759e8a402c16b8ef30232393c0168443263a3fd480f823508ea1d542e2920504ca407c9f58fe088eb110c2a042d7a0b20b5c7f0862908ea40fa314c051096911d616b8fe104d2393c1328ff51e8a073c0168059088e4c4216bcf450eda3fd480582d7209a500c2548eb5207e119e149803904ce393c08d805b203e2154ac842d7a0b23d143b68ff50c52402c16b8ce900fa048422c81cf03ce27c216bcf450c52402c01c843508ea119c727903f0242073c60d8dbb0eaa41b490282d722d6407c4f482e91a5d18a601c8603021a18a421a847508ce393c81f8dbb20da4d8483446298c5233a61338e4e8c53131403e86290279330e0e6901e92c304fc9e2485583a641623b6c06720150c267ef906880cf019c81f876d1c9e0c24818846f12c241823ccc68d20991a76344906c86130c2434e904c86130c247798067207e1a2c25b906c8d3b0c247798067095240fa184c067207e017c1848119209a129c83693050f4a481417a824c86131db4727869d1d6a00fc02f82bd00ce40fc0378855209a1a348308ce9198609343cc87610c7a02b48349075004617fc37882fd0612009a674d04d0d1641b242ac76d1c9e1a7475a803f00be019c81f84a7026641b431193050f4a4814126828d01d202b442a469d80be019c81f93ef0f32467424a93050d39330e146934f20d12586033903f114f1a24346869d8d3a41b23b6c07d044660da34ec4a7209908a6253906c80cf088cc1b8067045240c421c90588453335c34e41b9895e41b2033c2291c9e06e4826806712c240c2033c2291c9e107c3b68067203d08a601788a7209a08a475a811b2639229e0178121263908a6017869d280640c42fe8eff0f3208a43f4c8a720d11a76111824304d906e60dc868d20c106e696a8ef303723ad401f8eff025a1e64a02903108ea18a69c4906883731a3483090750de23bfc83887992801019e0338f450fd24162033c62900ce1a743d287ed26ea06e4945476da07e1db47be4c6989520b7241dcf450d3a20ea621c64b2df930e637b83670df9015e02b81c925f2572a61ac45326b930ce1408c5a985703c426296be93bf1b84b8349ddab6e1e3a4ecc39d0fb21f6c8c1878322da07140fa49d79f923aea167c3d7059d274e2a28c2a8543022c15049cf888e360a4e4c44d1a310d361c0834c93870d7c90149a787aa5dba46ac2e911a916e62c385b89333003c6614989879e487a39bc5870e6d18662208618845b17f411649878b365ac21c7c383071d18d6395863486270e84189493b81c624ea1b7c36f2ae525d61ea89a69287168c4a14953a422378249fc3b513a524e62ff95c291ab0ea4acf48a3806a5102441ccfb2f3518062ff860086930f141a4438f87220e3a289c4e919690f7e1e9872d05c10d464eb85ae8047261c1a8802285731334644424f843e088437f83d30729008e0118987043e086c45197cd055e45d41cb83b7049e220c49f889a849f157c05f841b049e0ef4b5480bf043a086c4a287810f1621bc9ca8311062e1f3c15c8fca849f001420d8953136a144c49c4023930e008c12783df1146220e10d821f117e23d41579175017e25143c5886f1b3d0f7e10e8011043e086c45197cd055e0ddc1db929905b1093e127898686a30ebc4ba424f92b2228c46a4023930e0d4412781ef00460f7410f821b297221b43a78945017e0aac1d9855f1a8a220a127c5e90bb6360420d4023843e086c45f841b073a262410d821f117e0f7400880232ba65e7c12782cb030626641ef86ed1153335c28d435186a2261a44ac3d907290d466ba8d89042300141a88905042226d417b88a90a2622524dac39d1a85228e2f488a293135c7cad348bf876e22fa443c8872b4d261e439898692d30d04160952c91df0e7c17692848e3f17a42ed8dec8e3b164c69d41238e3e41bc1bb812312ea21ca091c71f043a3fcc1bb812307b20f5c38e906d11de0cf480d48ef877225f449c88cb85da564a091c733018e048c00288ee8247031c2c483e9061a086c7ee821d1fe6088480d832b0de21bac82f905520da0cf4091843508a24684816471f86ee17a42f1801f131225a438f86850e660f5446580051b12) (ReplayFast.packedGroup 6 0x5f74b32422b9d92275a003c33b0396018c15e822b0f4a1e9c3d492050ec61de43e6824d03464ef400382f101f506160239643030918f6323822f22ea180462382850d6e031a1f0c39b07c118be65485531b9918a66908bbc8c3f009c0c1818901b65d9a30ec3b70405186e1c091c4804b1cac01246198c32186c539815f1585186e0ac815d1635186657d8aa302b62ee230bc6532dbd0926099803f00d24a64072888a84570af402f824880cf0c6cb05822a800b00140334013800a004a04ac00501290bf600282fc8bfb001461e45dd800a177225cc0050971037600280dc8beb001460c45ef800a18ba2f6c005127d0cc60028330829f00140a745e9800a26e22f1c0051359176e00286b48b8b0014371455f800a25d2239c005132d106e0028980882700144a542e7800a250a165c0050dad093e002893a847300144934221800a23e210fc0051045087600286de843700143f54211800a1ce2091c0050d9d03960028838818f00142f74027800a009a011c0632631007e0e281d11f25006627e803912c100463cd8384800b087c002821b042222fc2f485db0cc2401400280c70246087c10d8211117e17a42ed821d002209bc33088a507b2008c16c8d2b025a3ac2008c0e5000a048c1088221043e086c45f80c70022006400f86f119ce22044e382ca8443087c10d8211117e246a108cd89018e17a42ed8661111a4012072c005018e087410d8d7504da3624446823901ca35e444d4123800a031c110821b0e3e1f9c1da82e70655031e6c48872800b00144398473075e0a3405f8083049e008c678866712b2048c64f88bc800b1874002841b073a031cb8f83e4818f008c14680e4800b23d400285e90bb6086c06388f5051a008c482895c818f247c3308d2b193d0016108800511ea08446ba80c7120a104a108cd750c3a08444d4889b0b2a150626b84b5999216c2108c21d043609b46ba822101ca08447e68ff90c3e402469983170abd106e20d84b5077e21cc1e2897c896b21cc44083bf0b89106e20d84b50a8217161e689ae8a8312d420d83c5110225f225ac3b9238d106e1dc828d004633c420d83dd051a178c2ed85ed0442086c01196691f9a33bc3ed89c107ce248c2af44758996213a239c21f04364d1c4394005818e54fc0024471a70207f2237d047137a40aa233c3a925a510961d4948d2485104e00288f5123e37bc44d440f8b2a33e2114d17f2306166c114820a8673135c3e44309a92e53d216bc18f2d3d096e1ec88e8847326cca924235a30645fcb668229a9ae32c20dcc2332ce5046e0e581c71c91019e35a8066821f3bd40878eb6822f4b242098e18815b13a42d1842f190902261cf8936810b094cba340678b161ce48c840598be6096a018c62900b200c4825405984d2391c1328fed00b2404c8218c350c524092018d025208609a41328e471fda404c22980311b221d4c8ce928f0dda00aa032c13f00ba1cd2016c05d015e1cf2015c065005640c4016906108a24162032c065209a00b4233906080cb407c015903100ca393c016906100ce20fc11c903f0eb212a4779805510aa1a7a033c02b206200b483085f5259e190c81f802d20c2185c1144065805a4184033903f0c3602147fa802b2062098c7f0901f00ca304c904883a80cb3df4032802d20c200ac6bb9030810b402c033903f010a4b547794085805a41840dc900a80cf402c01688a720c100b60428e4f005a019c7fa4085a03e00b47fa802b206200c404480850f561d642124085805a3fd4015903100620c2477980851efa36848054085805a3fd402c802b206200c4184807d05ae40fc11a84a7022e02143a98761209a3bcc08d8fe100f241640568f45081e1714410900a815b086c0168ff5009a051401380ad20160af431e430985ae40fc0168ff5096e41b4ad7900a85af00b47fa8059005640c4018881b1a364c5c7be82b7066a0b5c3fa875b010e02140df810d2eba3bcc08a900a85af00b416b42359fea41b44db93f4823700b43b68ff4811300ac0449030805b00ac81882671c9e00b4044c45320b100b60168f45005640c41328fe10bfa099c727901f20160874044903f00b6228c75a811b0eaa481411a411b805640c4018833918a2046a11ac02b206209947f087e904990226015903104ce393c018901f04ca3f840448755240a4ff483886f120e902260168f45005640c41338e4f0062407c80582651fc2087419c8c511de63df42548013209a125475a402d805640c41338e4f0062407c80582651fc2073460a879f0eb251347798089207e12a4826802d089e3082044c43d046900b68268e4f0242402a015c02b1c9e00b4830808904ce3fd2044c02d20c200ac727806784d2402c0338fe0805b00ac727830908e611ba015c08920c211d47f0802b0c5240fa015c02d0112418423a8fe1203e11c47be82651fea051482c81d30436111c25a8ef300e2004c75a802b1a7e49c43a9851f233a4c5c19a81bc896b11d47f0808920c209947fa9059088e407c0e9900b18520454a1f87aa88e30224830905908ea3f8480f8471207e223c1328ff488e30224830847108eb00b4044906120b2013c25a903f0af241c480f85fb005e363418b9420884b364482c4089811218fc668411b9efa004c7794089811218fc4164089a01611d481f861b043a0c2421a901f0112))) (q (ReplayFast.packedGroup 6 0x405412c897106be1a544c788231395096680a81b5076a08f4a9c93731156272c3b089ab07820d84c02898f125e1b8417f80e1236e3574ad48657260e09640634761836a549c4aa83cb0b361cd40e183fd07f64f941fb83fd0a051ce61f781b50f361d8439c89d507be26aa3b0c1b507ee0fe43f389d50ec2131426489bb09be10a42bd84ef2c42441c89b86090bf91f9e2658760893b02fc24e47d386c236623cfc17303c11e6e0da873913c11d560da890b0e73165424c43ef87de06d43aa890a8abb0fdc1fd87392b6514a61db81fc87df0fbc294955d017e0fdc1fe83fb0b3215723aac59109311b7e0d281a901b914a61f7859907ee0ff41fd85292a4a02fc2ae45298b3212640da89cb12e20fdc1fe83fb0d621b7a114c25104510fbe1f781b511ae1644294458f8d4e537a294c1b511ae12661fe83fb27750fbe2cc8872842308449a1438d8e66030a0dac58f0fa61f9c41f83ef036a276cbad8906836b14a41f7883f0f36163c1c681b512221624a2a93af017e05441fb83fd07f612620dac7e70b1e0f4c8f2858f0f360fbc1c681b511fa1e7c358953b11e114a61f7883f0fce0e340da85290a8e26fc62788fc8a530fbc41f87e70fa6276c627890687df20fc2c7838d0fa614a44ed83d32a760fbc4b583af28d224a2295c15f0a0514a62c7883f108e14a42cc852b034226541e7818f0fce0fb41bc875506a9211e2c7838d036a151c4df953b0c6a258cbc08982907f166c3cd87d08fcf1cc42c7479b907e163a294c58f193a1b042cc85288eab1b04294458f8eaa1e6c4d887d3134a165c1c681b51336151c1fe83fb0f5e1a5442385290fce21d44af818f0d8225fc6b793e312810e361c687550b1e26c46a389a0871b0e3442a4873832a14aa294c3fd07f214a242ac7d3138a4afc26285990fa1213e397939a8b1f1d542c789a10b3e1f4c3aa89a50b2e19942e7c4c50fa1163e398949d0b1e0e34481458f8fa6173c427858f0b2e51bc4e2484f8b9e0f3439883fd07f61ebc3de887510da5c2438a45cf83de1f4c3aa83fd07f626942cb87bd10da1d542e748478b2e14aa24cc4990037006c281481b8786064c07a881a8fa7211c3aa81b50fa6266c2cd84c90fa30fdc1fe83fb0fa1211e3aa87d313621f4c3cdc755036a266ca8385890f3623da3e9c59d0fa61cc46ce47d387ee06d43e9873120b640cca8a9227082e418c022845d1ca11f4e41f81b50fa623f241fc4c5257d015e22e80568a570ff41fc852a90770bb41f248398e6a20b62928cb090471b8434e482180a6161240dd4510251205620c87368fd71314929469587ee0ff4a7a86b124d914a634a85288fd3166c3df4763882e105400597e08eab1d543b187608f3f0fdc1fe83fb0a8e125c00d85008ec30fdc1fd87608ec71d8c1df81b509921fa4a5f980512491d8e0da879f12221d8c444941b05da0bcc47594f111c91fa626484cf113d1f9e1fe83fb0b2e51e464d47d387ee0fec46947a785ee57da3cfc3bf300a0ff41fd954f2b26166c17b82ed0f3e1e6e1fb83fb0f351e7e4a4889f137e53c4492479b8992234a3ccc5970e2e1de6adb88748ec30e7c3b0476d80260fa23b1c39f07ee0fec2678761a9a21c2a39ec56b2f1914ae34a880d0a551ce6435880109391cd61fe83fb0ace1e5c10541b5836a314a38dc71f01e208346a687950d8221ecb4d84d90c8710a49a0964a836b1cc40da872b0c86166c2cc89db03e2244421489b1077e1c6c4e8895702b60d84a9789950d4e1b84a17471b93b61d0461383610dc22652321c731036a1cac39a864303e223da321c3fd07f60eac3df87af0f021f64431878f194a59b46a287092492054435386430dc606540e195a71342603c4d246e3ad9a082c1df89b08c87054432196cd12ee39cc4ca464387ee0fe40e281c1204e40dc2348e488b9316242dd44df8db24b920dac1b50b3e137a2aec7bf0ff6127226fc55d09be17241fe83fb0b7616243df8863257e173ea5c88f68b93137c2e0858f0b3216ec2b5856d0b9e137c2cd92bf1361157626c98090b8215ac2b685890b92166c2cc87390aba173e26c872f0e3626922aec3ab07ee22c4267855c8b930fdc1fe83fb0f7e1fec43194b91112133c24b41b5836a314a2aec0c91ccd06d637184350b5206d4395855d102a20fc3b098090ad610d42e785c907f210a497286ef0c8640e238dd64b0e364b920dad8090b12167c26c866507fa0fec2cc87bf0f02218c93081b50e56274448884fd194906d61fd83fd0b321ebc3c78875077e06d465846e38dc61cf23a9c0a5026d1cf626c873d0ea64afc4d2475388520fe481b473d87f21cf43a9476193b61d562cd87348ea70ff41fd905b0e56276c2cd954e8e7b10a481b473991ee1cbc488473587fa0fecaa7471f8852336a371c6e30b320ff41fc83fb0e3e14ac0d088c50c6a237c1e685670f7a1e5c43d952d0cd6136463191a48e3f0ff41fd87af10191b8e2cc83fd07f20fec3e9874b0a56063c05481e48dbf51dc3e9429f853e03a236bc3d504a20b6c1c487568d9f3034596887117951ad68c1917f12d11a7e8f0970e800b02b42c581e90852001234ec0ad0b46162c0f484e90a724b94002c43100a64ac4245848d00091a561fd83fd0f5d15862a994f52dd621b42b088031185199e34a88472a59198680a833f1ee501d603a885e85e3) (q (ReplayFast.packedGroup 6 0x4c32452c08908be22944558595157a135c2d888252306492492d8bd0917b165419c48b199f62eca455c0890b2a228c044845f114a16545fc8abd09ae0ce42d88b59104a0a048c1963f2c220f545e848a7a30645fcb08894f04a22f42452c0890b2a223c451c3bf073e1782447c84d171d07de1cf840e822707dc0898111023e2b1222fc08908be228c3b2c88f07a208f45e383a5181e22941408764914b2dac6f7838b1651228e0448ba12c76303c044888f8e5a030a22fc45f2a261654044845f111e2b4426b833918ca2a22447c45f272e223a44fc4d718c9223e2ca8089111e0ce45b6488f8b2a022419c888e88bf02242ca889f08be135c2d88825230634ec92483a5170a50545bc445f909a0222150d1c10556117c18382a0913f213454c489b909a2e8a447c59309ae16c441291832c22509c5a7488d8b12541a439d19901c91dc63c787910ee21f1cb9642cb8b4e1c9436882ca909f0ecc11782ff11c51fa6bc5886c8dc70f0417691731add11d63ed8c94884f0f2c23a40898dc616545318089084e293c47787e8884f109ca4380888dc702244398a63109e1b8c527888987a61cbc8f2484f884e0224504884f149e0efc4778a2b110208340788c98910359a43c7484f8112109c1d7884e90e721cc6d18a4e90e70224bb08a09103f0eac69d47e994561eee39591e8884f286c213899f149d109e50d8089084e245c53144278e5e5b22166c2e5248902260448a2b14ca54c443a918b059a5bcc51c42cd94ca0224515867525ce54c443a918b10f652e4504887d0fbe3254527818f100621e43dd84270b360f343858cc706da298c166953f048627d4700819314891f46773953086870f348c1917f06861f3a3dec3ad0d6b0bfc6568694884f109c51c80891456299435a871d90c65bca213c0891456109c1748a1a884f0ecc0448a2b14ca54c4176867510ea293c973822f2cd22824a0a8a45032627d40b995d722f10226532871d0112286c1d482f3149e0f4413e8a4501f75a2c213408994ca1c7407d8a39074a1ef4527971d01120d7452247bd85020f443b2d63f2d3903ee9ee8a4f073e1d940f48221148a24dc07d89f48ecb28243b28a4f073a0fdc8c1917f129e094452295a529711d9650483d107560fdcb45942714891c7653287650e3a28e47698a4e8e3b1c74531873120191c763b28a39074a1c74532476594ca4f74ae68a4e84ff273466340b1994646da044c3bf01121d04504408985e6286c15b971d148a02c451c80fb011227d207dc3b7045e59cc1409633236e05cc197832907020c0418186072c4622ec46640b18b360efc1cc82fb2d66569c688866d0fb206748c187cf068202c407d876504fd1b8e3718a392a7e27d431a872b148a06dc0c983611f551b8e1cf85a10c6a1cac522835d2b4e1f6c8c594f50efa2972369c37728b11a563c7887519625a64b664567873e0bb48c7449d81ba5d5223dc39d2c190ff624e80c6836b1a540da43fb8c0617f21fcc81f18860b2a12cc6dd0da6031a122c6bd1a6507fe2749736836b06d412289ab0fa20fe44f081ff07f60ff43de887b29f61b042b387970f7e1f6423d82590dc60d044aa833f01e25d944c747d1836a0fe42cd89e084b307fc0da824513560e741fc89e107820ff41fd87bf0f7a159c3ec887b0f2e0f94bf58716848b06d41fc89e10b3607fc1fe83fb048a1ef4431887b1ade472c12c4245836a0fe412289e08b9f0e740d085991a21127627793f287f306d4a8589ab077e12742cc83f913a912760ff83fb07fa1efc1fbc86329710966497939712a907fe0da8695121609641fe83fb03fe272c1fb89d50a8e15242cc89bb11ae1efc43194f512e205cc8b543f7836a1a541fb89e107be26ac1df83f9836a26acac982ed2ab625521fbc695036a09640ff89cb07ee235c2aa89bb07fa0fec2cd83cd0f5e21d42e783ee87ef06d434a81ff1396242c1fb83fb07f2278412287fb10c653d44b8849d2a490fe60da869503fe272c1ef89ab07f225c43e881512ab6255417688652bca263a1fcc1b50d2a242c321823d115509161fe83fb0fd107fe0da86951216162c12293af13560fe40ff47ff876e03841024761813a46a439ac093004d091634a81b5121606044b883a502ea235c3ff89550e6a2784122898f03260bec1af82c30fb2542c64a89aa848b169c0da8695121606044b8817511ae1b6c12289ab0d3a34e44ea4735836a1a543ff8955121605d446b87350ec2263a39ac59b0792064c39a47ff836a1a54485818112e20e940ba88d710e6263c0c983c50ffe27842cd87348fff06d48f4955b0e5a27543ff89aa90e71a540da876124b627823b0c695036a166c1e68735031e242c12c876113aa00149a246958b2a1a52114c2290fb121562ba8dc2908f10c4bc6483f8d3a0014975978c90730d8cbd948238db21a723f3c3a519bd1f461fb83fd0d62141ea7a926b0a0d1e6e1d2871c8ec30ff41fd9479079a20e23aac39f0782164c2f04739a9b253d234ac4cb0fa1190e0b993df2a4a03740d5808d03bd0fbe38a87170d8219ac32142598e720fbc12c455d81ba54a224cc3a51a750fbe2c9849884b31ce43aa83ef04b10fe605f855c84b306d44ea870f07ee0fe412c88d70ec2272c34a8971047a4f7c4558c812a4a175406e902b207610b4be04761836a33ac6ca4259836a) (ReplayFast.packedGroup 6 0x20fc4d7c40f135e5f144d887798ef21b04b0285a92d9a1e3c8c592610d4e37ca3bcc779196126c64fc855314c126be2d48d94935b2934a7a8a32935723f430e49a5934a35424acc3b702e64f7c4ac49a98ad64f824d2d4c51ba126862b5861c933b13a4bc6499b94a61e6c51949539ae6254a190c08b0641265eabf89c91afe44124bfc685183a25fa4cac3c107965fc2324c561156e0d7455546458c8a1924063498f885e1b7429f498d8aae154c600456186c20d8c5d6415d82ba15824c1c28112f926069a0847f189125fe14282b28d4b13bc352497d876e58524bbc5732f1925d606d8928899b0a048db896b2c6613324b8c1ad27c525ae11780932ad125a62148d5292c71b840d6955092c313bc972495f873226724aec4e9000a5e32494c1ab1251256610288fd81b623f24a7c94f10491d862d18b8d080a1544412894f1715133606d8026881f103c3b094230999255e5558941159913362ca81e9158213342d88825104e460c8c588b524922e4c5ea86e104421a745db94f517e920fe274883e8ec31d543b04955876e15ac278861d07d2038c0c4494b899a3c823b0c761099a25262ca85b103fe20923b0c405104a460c8bf96cd19621b043b044d3880a20948bf952d0cd632c436091832d9a063c1a080f110561fe4413918b2de6134a3b0c18f081e16a429f8d950852600239ac06f2dd9134e5d88aa126fe10a420f8baf0812134a207c9491296248c266839f081e23dc1db82010b2a16c441288271062460c8c587df22da5ecc0c7892703ca1d845be8caf0e691d86a7a835d173e2f8465787609297252449183b7040216545db8bf5128313344a049498eaa16a46ca8923076e08044a496cd031e252a4a7c429199a15ecac2494b880a2094413917f231632c4360853f2de62ec42a88429175d25268c188250809250e14082aa9283386c2d8493f835652f249dc4310a7d24be263923a9253069c0134927834e05940f04923acba248a492c027012a551a491c17327be549448fc0db004e06ac0f0491b85560abc2ff946092230d7c4c6490b8c76237a483c3b72b611d1e3a385d08ea316543a888b4920b154c60545ad8aa210242d689e3093d23f6071802691d30e741cc8afe914f1b4420d476584a21c3222fc14b09e906d60da80890eca117c97e88a691cb0f54a8748a785ea23a222fc76525fa23943b281b508be022417b88a723ea0394129809304e60794326922700f20d6c17b8bea91cb022447281b491f3310c10f48e985ee2d62472c2ef05ee2e3a397c5d7273106d63b292fd0369199e33a8666836b117c3b2872f011206d4453953f17660e942c4949b099e1c2c706866b10d61ed4c048beb11ca2d642ea80cb052e399c228840922062fc418a81751eb9239604280e48e5f1cbc47488e501111cbe3b288e90e561684397808891d323a447c876508be54fc0449423171e2ecc5fc86752e2123e64468765836a1d9247bc3b72ead223e8e494f48ecb223c47b80890eca022447c838b09ae16542d88827231652e447e49038e86205a47ec33915c123e61e894b3112e1cb42ca8541113e2caa47bc08917ee133422f9683162a16542e68cc706720e944138b591766462cace8704913749ecac0488f8112223c044845f099e23dc44d859b2c762e842d88d3b104a0e948c18b792d9a063c3cf968315e1226e44d8c0e91ef5d8439680c32d06213457848f582e2038c359488f911e2fda475c7312965235e1e083bb17c92316380922488bf117c0dad423011101960da8064805b06d40164163836a058a419c1b52c8100260da80088e8b06d43a24817836a205a3b4c1b5106517460da85d08e8706d43a1472f85ee0e7c393d49b2b2619ac1dc872688bf1cbc22f8abd01120e2c46b445f8e5e117c55e8a9901121da453b82ef099e03240934769911203d447a8ad08e5f1da447588c508be022447c88f70e5e2caa47cc08915c217540758dd291ef58ec57883d1050258fc431870b074a4f7457f472fa4721cbc8f4866b15e203d41b648f58cea0db626782ef231e1a4c1b68369232923c68b8812491d71da4474c089114f5a0c58a4769914e1da2458c1c91efd229e22f9535011222241d8873107da06dc7bf8193170a58ec5f2476988be02243b488b103e21eec5fc84cf17d601fc47488eb05ea2d64453971d10c606dc5e8870b0e0a064c1d286a71f7a4fc45d948eb80fe166c1e684cf23a231bc475866b01e20e949da8c87176523a65f58bf1081240949088417008a3a0a458c7bb17f2022426c88e911620bd45ac88a71982218c3858705074a1a9c5d981812bf65da2458c08909b22fac3dd8bf911d60e9445848eb8b360f34267807f18de03c48e8866b0e16218c8c1917f2d9a5844658818f17a21b0416a48e997d62fc42aa8409204e206ea0e873b21011da60448b8f2c762fe417784cf1035049e07a81270ece1da48c187fd28fe554a40dc6350e5606dc5e8819310363efc03f84d917d5239617b95cd2b260ef45d148e38672490c2b1886b1002545a46fc48d1ecd235eb418a76918b5a0c04448c38b261502309c2230c2522962d888270f06355c5788d4516f1117e044845f114a2b3c5fb823d077e2f1c1c688c3174217643ec87c326be496c360834917c5230e567823d178e0d8c1cf83bf05d65352452c0890b2a228c45248ab86c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c2ca85b1104a460c105916d0239018e03c818f0b52138426580630d5612dc77480f50b2a16c4412882723061e0c105916d06d221245754063a5e65d740d980ab003a5e9201dca0d10e228f2001c02100c600ec04f803b00c610a401080032082416c28f81a7010d018e00180630042416c2ca81a28967132cb3a41a38346154450384d10969000e01d8063000610a4bfa85a32e6616a439986d91b7e4d040c78411098a592c33b85fd0c8a23b423c44118b2a16c46448825190628fa0d1ca0514aa21c451a40038b52132c270802100c616542d8882723161e0c41291830b5200ec82181bf0b460a3428f8733135a1c3c36c955b158a45b46ad802b01e201740c7960f0a7a104427186cb0f7e214c42d84890ebe1dec9ad81a31e7645bc001818b008e035475544b194c2355c5144421944e355c52d4411866a0d148f38fec881f07ac9c14205808a4c2a043c435037e02a4728805b08461fd43ad808726de00a40c58f4680c7018c01d8021040a027e65a84f103ca078404f818a840b018c2d18205007600842d48d151a2e103c299947d034e10a42d197330916123412c8645012a24a4208847e881f00ec0878062840b16a4399803b00c61b64087c0a912d219340f385790df1018e2d484e10996413c2d4803b00421ccc2d484e10996168c28f870f0db2556c0158d5b021e3dc429f80631fda479c1eb81e503c20274287406380c6189c1a286cb10b61eb49ba410f8b52163427084cb2086014c0d6810f0aa2103c2108c2d040a40d2210ccff0b4614c48f3858509663fb425888d11dd1103eb418aee821f063c2d4858d00a6168c08793410e3e12ea087ccff0b4614c48f3858509663fb42588ee90e5241241648c3116ea2e545768b8106ba34c201dc0210b52061c207883d004216a408786190852103c0c385a30a3e1b84b9987f300560cd421a8f0120b64104312925d0fda1fc48f1881900762a92087c0210b52103c39981871e8e416c0878f7f038a16544ab894b09a5043e01085a90b1a1864214840f0e66410468a8d170b465ccc21a851f021e06cc27885390b0a122c12c86450be21084831410f9a2601c4035810e8077171c34c803b20e65d2c8194619881e00840c385a90c3220f644a87f38e663d1a30cc40f0042061c2d4873309ae416c7a398010c3215442ab8a75159a0bdc1d5890e881f0084467840f085210d4373802b0b461aac33b83350e1e061c28f97330d9619142fe885310b220648f192050fe620f447d8f3f24be3ce247dc5f1086a00ac37c860f0c1a23ec8288fd724a2405247dd5cb007640a2467c40f085210d401081870b52168c14686d92ab636fc97293412e66052cbae9189036619dc2fe806b0c8a17c44c088cf282e22547978f3918e238a2467c6d91b7e4b940a581b31a2601ac710440f8042061c20797891e7a22564f28a0713e6056451b440f8042103a159d40d29b60aca207c5a92ab6061c26584e11e76186482185510aae213454b4205a44e10e48124021876e103c01084e90b1633040ba89a5040a036c3d0c92919691de630192168c3f1bfc140889487f710a4b2595f907f6120208ec3c91449008620780210db2169408e937302e6559c2fe87290702241a08ec11d099616542d88827231656cc4d6440f8042187c207442d9332597448589c6881f10b4207452980e247da216c11d0042169436c85290ef210a426f9733268215ac30e8955002610b42614779823a1de23b6c5a90ed914a6294856b25ca1de62d497890edb13842659042823b00841db811d0b163304171861f02ea24a406d82048c3f0b8c36c85a509d214e403c858b2a7233041db852902da187a294c3b707d1047601086d9023a356c294853f135210c44d5452980421b6408e8d5b035623f40c7852902e224a431d952909961c7e07897aa8a53008436c811d1ab606ac47e8528823b008436c85a50b52103c38f811d09c2132c3b680790ef2038ca0e80ab1e76410c72387a120491de6010840f0e3e0474294476d876e14e40fe84f126ca01c447e411d8b4a16a40a288850eda01e447e84e123ee047425b86aa8edb1b642d285391342004c27093648e3f1b641db92e50ad618744aa876d0b4a10a4b9986d9268216a48c4842d8cee17f432294ca881f008436c85a50a7e26a429e843109e226aa03dc1b1035e009a010c40f00421c7c03d8a5314b628f41cf84c7085a33044d289f90aae0d8c2d988fb106110b651e8a610aa21654184407b8e3e00842078959107e10b43bc86e1035a5fd462089a900f6356c4d54779919e1de41cf85932b4a266c2d884c714aa53d451a499b87822094ad18830919f0e7c1e08593191a0d444678a43197628c24acc5930e3e00842078a4b098e16c4413918b107e26b238fc021081e54e438f8a5314c2296c1cf8551098e32aa467d5ab10491c7e38f88b78b26368a3bcca430aa2290238fc0212a72254c2078a4d149610242d48733206510b6bc488ce80430edc2168201085a103c0108a5314c216541df871f147a53d4358886310da22dc8c18803149208342d881ad18551c7e491842c8043103c01087791335008621680210d82578cba289588043164c6a68cb101e221ec010871e885b103c1db89af0b163304a9c89b314a627e451e839f06c6165495083e9077e187c688842d031e064c9a28a489367) (ReplayFast.packedGroup 6 0x13142ad80870b2a10a42d88825230645fc4db85130e2226c24dbc18f0415216604388589367021c2d484e110b3132c42c4923a40e331415648599dd23ffc8098fed057a288c19d89b28cb3196442c809f1245216635786588fdb10a42d195e711be4d943f646598b46000c1d785a909c2132c1f58cff07a62164bdb938d26ca196425e485989c209ac139803110b126ce6448a22935f18ec15546858ca618ac34240b981724acc15549ad862e3d4a4d5d24917b926868008fef206e4f0c82a47118a7e25dc360866b0e2126660e38fb8930317fcb85497f8b4a1aaa08acf0b215e0454731497da54223f24b0cfff208a1a24824457d8afa25824b8c22f12db11ac8db49618b4614f442386a12cc12556274895712aa02aa4acc2830179255e02280410a2d2556035806f2961253e4a28a6a8cb319649ec494b8b461aac37389610bf9237e214938c90b3168c25e84bb2682122c42c48cf92724d8242cc633252120f642c883c8ef72c842a88b26810f021c3ad476da582595a1fac47907ea1202307c2590bb61bda269c6fb0c1e1bf21fac0452fdd021e0019397010d06ee3538704812f06ec7148e4103a23922043c76d010e1934054894a810f000c3b683af010e53e4001877b012e0ebc467864d11be09b40ab8233045e03c41d78dbf196a263c12c84f107ea0a1425c83b91a3e134c2628c108ef70ebc467864d04e601cca7c88de810f1db40018087129e02841d794f90c9a1decb49929f10b7174c9d6477b8006021c3b684290b4616a44a780a1012e0ebca7c83df045e055c3bd83eb098a0e0c1dc84e32a9202dc00e9189030606cc33592d710b5253e326894b84e6248e13a85a3085211fca0b84e929620984972457f8afe15f2487c0472e71233ea7c975c89ff39f482b84ff204d21fe43f90d08edb000c9cb876c90ff452c344914e828f07ac0a3476d8006021c1d7876d0c9621fc13488cf2ea2242ea3182ae919f1db443f82690c96000c2d484e1010e0f7c1d788cf013a4a7c60e865f11a319546e148cf89c2233a43fc5a909c2021c43f88d091f708bc476d409236d23462d484e11dc121feb38932c8edb000c26585a909c2021c1d788d10eda03c4b38974f10fe4cb493f91b705560ac430582630cbe31042f2830b2b5a0ee4608476d800616a426584e1075e3b841f58fff0eda4114a7c8ee9070623b445a82ac91db481c131902519263fb246fd1e7255a14fa468c4e1119e59c4b23932c919f3b849268d132c9922d6b49889592724eb242dd22f0ea22a7242cc5b3104a460c2ca924916e205745c1483d952e2a3c65d8a9c8feb128c2c247f3952e154454a47f19e9e42c40e18f988ef710a42d1877a8c1f183c12c44e38c16138c158477b8eee1dec25e93650dba1fb632c8684810f000c04383f28ab740047f7903725aa3baa043c5a90006156c3f683af07d60e041c194f927ba0f7c491822f1a66021c37587ac8fdb0ebca4c47ada56601c449d477b8ad610a465a92e5271a1b84bae47618ad626a4a4985388ebf5d3c08581888c170ac430582aa8ab7156c3adc3f300051c7e27489548ab7000c9cb855a8d9709740d8851c8c4b1264555457d8afa5c6c1ca455b8006156c1d792a10b16477447e895d0d3a01dc03586218dde09ca30cc02711fa02f22f8c28311bd156e00183af29f2213400181a3075e156c47a89270be2249406d828311be080c359856b196a4b940ed86ef187609ca2f8c76d0aa21f9c5ba455b89ae25542ca85b1104a460c2d18003075e16a41f58383077225f4608820b01e2063c29d8431085213840558ee0810f168c04382ad23ce24e4271c6170cbd0fd6277971b2b5a031a0d1c59509322dda087c2590d4256b204fd1e70dde18c4bb1853e810f09b413586ef0c9a191c2709647010e02ac218933a810f038c979897f10a9018622e84511cd500862ab8c2280073694010855b09c6000c2748da509ae021c2ca85b100c232d4412818f2306322445a81a323d22dfa001c10f0006138cab08da514a6168c2c98087129e331a001c003021e138c0108d171a2a46bcab08da5010e165426b85b1104e1e0c41291830346063c6df86c12456027a08ec3ab07e9043e6d2810f023a108e512842714a504766d2810f09c6047482d963b0ec1043e27180210006021c36c810f0845138e2718f0083475b340d144e3aab6138a1fac87507ea21ea2e3cbcf08122f32271cda50042138c2adcce11405138e6d284d7004216542d88825230622d4b418aea88471b649b984e30db236fc2d293730ab6108a2c6c2ff0dc20f544b893fb065a5b74077455ba5e603ba271c2ff2b521712269c42927a912ce274853900f24c0a211c3b3045e57ec19485fd2f2110469b995fb0bf90df6175896c869f192cb9541a399122f5208ec84d1725027e6358b18807700ec5304063808a3f7a030c429208210d419a92e5196a0d3c9878ff68007000c27484f70042147c0318087086a10a49728cb50dc2416c82080610fe2203c2ad81bf25e6027c3348f4680c3108c946925d00c23fdc3108ef5278241ba04fc7f1101e156c0e89020810f16a42594063800613a42d4806309be1cca031c5a90006021c0c7802100c606b426587332ab610442ca97ab191216c407a883116fe2ba43ef837c810f0b8c39940638b52132c27485a3031e1ccc199955b0a72)) (q (ReplayFast.packedGroup 6 0x2c3a389c4cb2aad03b609c813b007e03b2356c4cb0cea1c4a2d9cd2301a65222216c18f3019101626d97148043131c01041a384f251b20a7c4d70fd2490a001c4cb080a238c0d1814f0062000c1ef89b0880b068c0a780310006147c5078a7d122a5a0c56a83df167a164c2028d3b093220944138369165e460c8c58c5f245e54e438286990cda19c459b86ad0ed2214cb0886cc8347053c00187511aae00c41ef8a1f0b2a1f220a7c14f00060f7c21685950b62209c412917f23061f540d185b315222a741e284db07dd16ce2ca92490aa62e24ac18b828347000c1ef918b079e1b8444b88590aa616cc63c81a28fab22540a745b385fe5164b348af48aaf10a416b442d8b2a16c44129183029e0f24608820b01e2063c1aac4db2d7d053e001814f07be0d543f98949153a155c5cd43558b2a000c0a783df06aa2a7424c87a3282a2df21aac5950b622094001814f07be16cc1aa81ff107a220c16b8431085a2a5454b8a91081256ac807442d8b2a1f242d8882523060d040788827100a1ff492487d517022cc4b4a86a708590d562ca85b1104e462c412918329720d522d9c5950b62209400183cf137e51621aacae92c2229aa0a7c00307be053c2ca83c90b62209441391832316082c0c78d5712f6168c4ae93030dc20d54a5c8a7a86ab16542ab89aa829f0d542d988272316000c1ef83c9182203c44e089bd1aae490c1d697ad031e225c1c1814f30262a34271c0e1236d053e5a985a301c259742f8813509c601bc0a749bd8b66209c8c58d57297226f24e0cd570b2a1894c09849917590d5600183cf0dc25eb40c78355137f0de4a7c49bd961e604c53d49bb811e04ea4dccfff20920afc7f649b7845e048c3ad498da97229a24bec4a712fd1fce3f985570aa62e524bdc98d15921544566495b819e00b2481c82505af45fc8c185a32b0a5b34658857b05ad225626d90428fab58445c147a3b0262e222f3c1c30bcd186631d86188b9f0f142e7449d801e1272124c24925e91dde7c5907a8ee70d8c3d1458185ee160217ed30905f90c8e1db897c86430c8c190475d876653ca3a2c031036917761ea85dc8d57168cbcb469b877e3442297c3ab0a5d093e153824e8c8302f4013454390ea1e3c658952d2d9a0d04360866b031e03c442a43f58b4610a4b9986d909be4d04274964b0cee19141fa942e80cb0f3403240038996000a07cc1593019019621485a3230645fc106820b01e2063caf393650cd658b42a140039e4203e40328b930b2a2a4c2d88825104e460c8c5924916fe52e457580032de62dca001c7c91666000c07083cd0b6220948c1820b031e209c8c58c5f0d8248bc3358c1101e20bfc9fd963507061c149bf94e50d4e10c44e340f991de03e2087c6e1021d14761ce916f0386569a07ccd5700ca16542d88825230603e41e4924904162f540c786e10b62209c8c585a90e6634ec24c8705072e225435382ff0dea1474132832a88c310242308497038233f22e8c40d0816240a07cc5d10a3e03e22e8c0651aae2b02032cf2100c905063ef8c9481f30efc2ca85b1104a460c10588310fbe209c8c58ac501f23c0c1cf87092f660aec3ea869b06220502171c13f005901960328a930b2a16c4412918324922dfc2ca8d3b09320da45b9820b0323063c63d406580ca00c42ca87510eed019603283c90b2a30442d880f901ee20948c1820b031e0b8c3738dbf300231ec2ca85a50d5619ac289819102ba16c4415874d104e462c40287fd09321c14347895b17621aa43568641081216b424b8565090e140c2e880330e89144e24c8aa080cb0f242ca85130b6203e407b88252306082c03281618b2a16c44129183104e462c4d0924901ab490c5a44065851a063c2ca85b1104e20143fe8825230604340b0924912f659a424c8b05174e038495e8bcf0aa61b646df8bcd0b8e16b424b85650a0600cc032875d01a905860c785950b62209c40287fd11922ab4b348199093229c455080e1257a2aec36c8dbf1572600420485ad092e1594281803302c21dcc00449b389b6579a4d8ca0f1f0a28ba4d0c7c9150525960698a14912b355c5db4859a97229aa3f6cae912be2b9a3bbc7c914291d7e1cf96b88eb7242cb2888fa8e270ea4174918e8e23048c8db46dd87565ae2034c0690dba1dda32cd5371525160617782f5166515f60658b328ab74dcc35d80c6891f123cbf2451398222b14bc742fda5820bf2258c0310baa411a21accd308fd05765f4815d175d10861cf835082af09b41398043015500c60019397006102868f380a12f19042e6b78a488177011490b40b98cea2592050d1e72f61021e38196ac80631d6c00183af29f200c2034c42927661fb2018c003075e028401880730e2622548fc403181425d3c0018087075e00c4034927f256602e40ab91b70116042c21a80a908525d74289875f282e02ec26284af0a7e15f437583d3096230dc4d040bb8852168c05d410b8006028403483af017209a42d185a909c202ec26585a909c212dc4b0403184d609cc357803081770ebc38988cf017500c611980a10216000c04385a909c2132c20c83df084200c41ad40a18b5219642ad91e7277e098c133962700da5a4c38880a12666168c25e965723124dfc2c08d688e234efc8f385a92ebd156e32c89b3015210d400183af08520fac1dc83d310b2) (q (ReplayFast.packedGroup 6 0x131c04442d1876e0b52167c02100060b4416747e3893228ca167c2cf0b5b16b43f142cf884214720fdc1fb0b2215342d7882723160b4416741fb8042000c0fd47e389622dca2d6c5910a9a16bc4138561a3165bca28ec7e717650b468418020859f5bcc16841fb83f6209c3c182cf08430ebc16ac72d07d90b3e58a8d4517650916143855280430b540108003021a22540da4021848a1fe416a800300420b3c44a8be516da0d841cd88d717ca0f8c3ec918318fd0b3e16783bf0a3a06d452485910a9a0d84210451d99ea038495e85ac859f0efc2b082cf0b22153421042cf81122f24bc287731815008612287f905aa000c42c851d112a0bfc04483bf19420b3c0c780211809147628e88950fc62db242cc00305aa1fe412288950a3a2db45e483bf116617623f1c9091745147644a80890b2a0efc28e8bc904af038411791b708d60a0c2f1808f04ae538a28ec8c70bb109163fc82d50006091428e889505a9147628e8b2a848b091444a8b2b17ca0d843f1424590b2225459584cb05fe18bc1228c0a90b3216444ac5910a9a16bc41291832fd921665e4961d165520fe1c4837b06591fe62c98da305a91e8e1d98d5e8ed31754829466385fe06ec69945e7a48627ea2d9c00303690b5600185e705aa16ccac6876917f116ce001838b1f1a132c2d9854d09621e8a2d9c66317c90b5600187f905aa132c2d9882b8cc62f4216ac7f9000616cc2658593079a48ac6638d57182248bc3608825171e03c433591832d9a063c16a47f98bce164c7c68cc7104a460c2d984cb1aae164c001838b24922e123a8ccc9197d179e00185e70ea21fce2ca87698a9a16bc413918b19ea0da438547518b2a2fe45958cc7104a209c8c18783249235145f294151791179e00185b30b2a1d442f3827f0996331c6ab8b59104a2e3c8c191fb24922f423a8c5950ea21da40c984cb19111da640f8b0a8ea316543a88cc7284e20923a8d41509962292365c66b272100de08180368ca7490c56d460baf862d622f3cb19162a16ce1e68cf48b5b2414c098be48a3b5f0c5b644b1879233d21c9c221072658aa11fc6e107aa07a41da85dd05fe4dcc9f186cb0fca031c0d7855f2d4a08fc013832b050e0c82230c3bf11550d461ce8595077e22542d783510bce0a721f3c4d72b110b7e2628542815b0bcc05642d1a9722be20aec39b07322842056c39b2ef60dc42d94091815a176a01bc0910275000e0ae8003099600c416883df006d000e0ae803707be132c00182d081a329a44c58a70800700dca788002806f05742588037099600c41684037896216540ae80371b462b0201bc4cb02ba07ec412917f19621b04a96866b23060d0407896cd10621f7c41587f9079a0434258859500060adc16f84612eca00dc77c88c9155a066441f87f315762ae406885ac806f45fca96866b15062a0416b883f0fe656ac20f8a87150a0f9c2048551006d118641887df104e1e0c41283cd08c22a0c534839d1336509c54044619a463be453842df82ba12c40fd882523060d04078800322fe54b433582dd050232c436085a90e661184070817f05be14742f2883f04ca46dcb6244b182ba12c22c1c7c9151912c62ca84b100064f7431244b1899607ec4128003104e462c1e8963f0502165444b87c913190b462ca85b105a22682230c82723160b44a5c8a70869b0e744cd415d82ba556c001415d899616540ae8031000616c441288272306462c258834d248616549248b5308c22d721a6c0030b2a16c4413918b248600c42ca85b107a220948c1924916a61b841a644b18b2a16c441285a902ba12c42ab84e0869b0944aa88353031e32441a6455387aa4a1a28ec3b701c2470432f82df876e0a04070860a82ff0a0445f416d82fe05b40b0c0fd0202009a0aec595198e209c8c595b302ba132c3b481610a3a05743b48003076e0a0407091c10c16165441291832492132c32f84990ca62e9c914953917aa2f3c2a9882523060b5cb66841f08520b7c5e6415d8b2a331c0ae8003104a460c230d16d031e160a150c3d503d20edc14080e1054247b216fc82b0ff2209c40287fd08c10b3e12880a70d5d0346068802c82bb165428e87690006057466388272316132c2ca81e90f920b7c3a88b5d076a4d34ab082cf24510b7e1ea81e9076e0a0407088c52382182c16f870b01e20da460844c7876e0a0407091c10c16197c329971882bb165428e87690006331c3708595104a460c8fd96cd031e20fc6df93e302ba131c3a8c7c909322cfa28ec76900061d442ca88e3198e165441288271062460c3c187df249245b40c7851d10b224544c58ad8922b1b849f148e38b2a331c2ca8cc9115e2b6a3a8c7690006556c2ca8751198d22561ce88e313b2569c3c081cb19051d463a886e111291d462ca8281104a209c41891830f06462c3ef9249122a0efc8b685d90a3a2bdc3a88381073e4a0248ad6691609238e8b7839d13b20744ad3489587aa20944138831230647ec3c187df112a0efc8b685d9031e14749fd8b02912b59a458c4859877e17644c58ad690a70a044d3476980060e2c3b4483d8cd61fce08289b28fd30ec4c0c92a101b91f5633590648ed3000c67083df0b2a1da448c918324921f54a1388af15c91f564578ad88ed316541ef83d105024f743b4849916051da62ca963f12311d468c1963f2492) (ReplayFast.packedGroup 6 0x23ec66a846a859f0dec143939c856757a4a7d41bb9c3a19d40dd41ff86ba173a0fdd001200611447fd419da22645042298e8081a35f2c6c38d1c818303040ce80d10baa2a2cbe18a79200a0ba41c58a9a81a3067406080d103fe27dc0fd8ad3047a2aa4b7988690f82218c1d794f9156a0acc05f884515360f4412d42b385f60e941d781fd3032054456586b1063e088c6c7889684b70a04b1f41ff81a203040ce80e107162a6c0fd8ad3112e166c1c196b9236e0e9455440d18182067453c81fb15a65a0c06841fb81821cb41f980c081a30b4c068419da5fa0302088ce1d011103462cd83ab2972327cb5c886310da033c45c91830e9e5b341a082e31949030606880c102220b3c43787df192a2a6c92d8c9515362ad41dd895f285a601455489f7151608bc1d9828102fe0aac6518a78833304fc0b1411181a218d406880c102220e7c385886f0fbe3254436874f073e262c0cc8a9114fa07ec4af8a6b129e2a3c0fa80bf045e05444b6419990c6460c0cc8a811c3a1cacab08a88833352fc1cf886f0fbe5ecc436874f10c6460c0cc81f502a20f642d0872b2ac2096c3928679043e559c0ce887106ba310c558419d953e3874553419994de3874395956114ed04a60f483b70c3d04461cf870b10de1f7c64a83bf285a27a4088863513d9044643191831c3a0224062c72b2ac103060688abf018229c431a968313de52e443197c3150613748c18c9f017e2ab470e8abd0e561b6461f83f505c216e465e8ab906ee0e0c55d92f309920accb6340c18b7e03145418635018103164f787bb0cb103061db8aad13de133c3dd8a9305de03d4093836d017e19ac33786733022054406091831c3a30fc55e40c18182031405f83c5099e23243b3884310c604a434b870b2de61c147fe85f306d62a8495e8abb0d52205c3a184e70332081c39f879081a303440888ad315820efca16980513f252fc546411181a207fc2638abf0b5a2ab44f784cf0912044454180cb05ea0ea492196d91c1a218c43582d70ed610a409584551571044655684890b3a27bcb1d8a930b360f1c26783b7195e0a042d987fb10c65bcc3828aa10d4e125c43d87952d9a0d040c78199033a03c4079860b022258cc24f849b045e101c24283310e6e10c455d84bb0812136455c460ba3a219ac338866d0b1223244ae8977157610c435485d10bc61b9424f44978b3a166c55683c70b1232c4a9686c10cd61a7455d860b00a62ae4204849f092e02fc2429811081e05f42f182392ac9182e26c83ee8b67167416b8431199a13c447e87888b5b27bcb1d8a9307aa16b454182f5248620d443182770ec916b64f7963b2e3a2a4a263c1ff078216b4a1684c713d907fe06881ff2a462afa0ffc0d1078260141cf870b10c6564c17681ff0b6652fc2638a808b67131c55a41ffa84e07ee54d94bf14f903460fd80d1158229eca5c97c32d0621bc54689f90fbe32544298a9c81a307ec06881ff0b5b0f04a1698052b26279c176971d13d103460688a7129725f0c4318a8322fe47eca988a9281a30e7c1e0870b2b26218c436886f05da1d3c3ef85ad01a25c7453545ad993e07d40679183021a509c45c851dad9a0b8c1a041fb83f614745608a7b112227e228ec51d13da5a0c537451d898e07fe4f7968314e107ee08681ff03f614742448ad114f616064408e1c83f707ec2448ab3118229bc55695b3193e218c65980cf23065b341a0819b00591226b1e84c7157907fe0ff84890a3b2adc5378aad29725f0c64f8cb3150202fc8ec8a9089130f142448ac114f65f0c5469593193e0bb405f91d915391226086859b098e232453894b90756327c43196b9019e460cb668341033200b20ffc1fb091229bc54f94b910e2218c0ff8ab0891304342cd84892d9a0d0426381991542232453883a5193e5ae44ad44c7873e12c6ad295b289131e3c8c589dd2de62a82167d5b3157d07ee5608a7b077e19243a040678bf6019a0ecc3b128e906ee3ca887b0f0d06461af81d88043369401041438b02375202dc2ed247d0086010810d0fe616ca010c2cf0322016c010800302860ed424485910a9a16bc413918b03f60bfc63d8e0900ee4b0c0dd832c8913245c5ac41438fe6050a243ca071a462862167c4c70321075e360852c8323075c2c8854d0b5e209c8c5805b032200842d6925b03f7604c06a41d78322000c28e4181820a06020c8d50b0041060612895628287182c58a405b800606440fd84c709620b3c0da8a3f0b2215342d78825104e20a4418880523161dfc385870506d61a9ca12880b032e15342c8889902a206040eb8a4d09ca274c62e86a90a061efc0a1805b0d92121c24485d0859f000c07092bd2f760b3c2c885af104e462c38286a711f512c60c881fb098e000c2588021000653c416785910a9a16bc413918b0c5d131eb3f802083f70644010800303f60b3c2a684c7302628fa263d4f10b590b3e265882a83f7521c0104191804207ec1678190896306d43a88a02859f1bfcb15419183f6008400182cf098e064412b84b1144906460448b8f01c24af4bdd81912f59131e16781fb0006131c2a685910b5e209c8c586628c5f52e42588aea898f2c5426594b9075618bc4368d3b17e21d3c2b18ca511a6054420393d285a316bca478826859f50540fdc021059e07ec16887f90b22131c3f147f98006)))) (q (q (ReplayFast.packedGroup 6 0x2dc2004c39d077e165466384cb104a209c4188ac523061e0c3ef916d1c3a5f3c1f1805d03360d9405780cf00110ae60798595115e2cba08ec551138103ce48a80f30ba2047415c84c119025c5c32896690f1e5b34361c18f1ac919463e58ae915e20b5e26585930b6248ac6448825067e0d1416b91e71fcd130615c811d075a1d1426086b52c7a5a0c51144c18e8a58f41d684c10ca21f2c57782ff2e8119466758f8d17051306b1e83cd0a8a0a74630818f0d8213043cf8ae8857304742ca82b9103e2bd215ccc811f1a1d1415c8b88823b165408e86510d961b0c33886c5166d1b2e08e8595131a5f0c4618a0e8ca3165408e86510d860f341d586cb188a32940a889b11caa460c59a8825125d1b2e2ca811d0ca21b14361442d9caa02940a8842d03c91b161e683ab0b2a472c6228863194a460c0a889b08d872cf449a91cb173621b46a78e548ca35f0c1d58a0f09ae173208ec595023a194433888af166d194608e85950d8a469c0b98643100a0f3436184c51caa1944ac3922d01e21b2a402c8af16791b162ca8ad515ea24d41d487c924862bb445684c510c601942a28af0823b165408e898d02e6132c361c5950b6220948c196cd031e0782328c5450aa22e5a2e8d67f01e50b7e26b899a823b26f456a40f3922a047416f8da501e50ae6b1e81a1057228ba079c3b30b2a2e4c0798b8d18aa1af4a5397e92a7213a45758ccd07ed03ce0798c81103e2baa079cb93079a24f41d98a250e8a00c42a2981d09ca5fa4630922d053a561c41393bb05fe1b0c3628651033e066c07988051abe2bac6a486a70ba2140216fc915023a369416f48c98146538a16fc2df1902338457542df8e8a0b7c512859509ae16c4644882716fe571417f890715d51b7e09182d285bf063c0d08c7b16fd047648a85a912da0b7c1df811d0d7a1b7a3a4c17b22d6342236fc7331bb230e4c028b34823b24544b6811c87df05cc36f9524823b0b7c1df89cd0e92047446489d0823b0efc4e6839f0b2a190c1f7811d0a5e0f944cf8b3d096a1a2ca9647498b2a26340a195cc85bf2ccc5c982df171a31b4be18aea85bf2ccc2ca8749134215143e4918b05be2e3a4b6c59512ee0efc4b689c5014656640c789dd041525b64e58977077e27344dd89d112da1514bd78c7a93a3601459c49bb92ee190c36c89ba939b601459b49bb877e60144dd89dd0aa245b4b028b34939725dc4e2c14309963c0a4bbc5952f0e34ea1fdc0a507f51de63bc84808f972bd4b1e8ae887df0efc2ca8ad515de25ec4bb8af507364b643e587d90aa213148bf83ef15d925b62a2981d053a20c40d0896c9383490c2689496937f066410649bd867227f20ccc05d033207d24ddc5950b5e209c8c592432cd22b524d8c20b031e07724d5c4cb133525b63ef896c853f5b9405a829e922b24544d5802100062a642ca8cc7104a460c70e8a91079e0bfca2c967f153926ae01085951b462a4a3a4c7491343490c599496d92da2dfa4cdc1a1191126365178339167925ee1798ad492ef262c56a496d93162cc24b5cc9b14451a8e351830a92bb0ce456b495b95b62c4c58a924323be60724a8c54514e91ab635689fa929f15342a28acc92930e9c456491580422a3a482caff0a8a2bf247dc09b0279238e04c81de91af050c80648d38d8e317a2f0c39d0bc10c0e35e9741294e1bf437b83032de123262c885451d2d1f16388866b25991dc60c98771040e0af415d87c486333d4418a831920ee55ac87148c787420f2414848b98b36068436394ce916709cc135864b2e9122ae1c782da8ff3309437c47b3874a1eca188c3d70db60c3e0d2917a852b0e94358949109ca151ca7f429184f20a5418782910ff10a56a8d831125a20a5243bc06110ed2296007800b03790186452806103392296225845708b239ba44cd0531c9a073c7a048959e7a3c9c0e48e2891233a04bce84451ce921debfd8e7e884b09e42124859ad862fb20c1c00b030501a626d8068908b06a44224853834a3592422c1a50245210e05295d0905703f4ac74829860a05a4a60481799a609d21a4ccb110ee1f1c1a44137898a04da3fdc3a72a651fe6174942a8fe70684a638e1c8fc70cc406347b78c8e031a3c2c59b0f091e36264969485073554141865882c30edc47b80e103fa19b40b281608f0f04d410c860b8206009a0b3c60b02ce1d721e5c59b079606843638787254621e41b9948a8eff131426480f112a22fb2295c4e50a5500263e680088edf136c4a847678782466a3b2c2fb06ba5cfa14bc2970d2e088c9b64753a7be182a3a8c67505da43a23a1c64b046609d239fd55d02ea1b7e36f81e08e4b1edc1b7c36f0f9d1b2605186c8820309448d4810118651c461eb97208dcb05440f346c98c7a371a339c08d004d040608080fd1a4a009a338cd090cdf02948d1460b8502182a01bc4db006d19b605181348cc71324af0465982ce05dc013464989b61d4a317c18f2c6d182e4b587108be7106caa045cfab6617163c68e1c84330a0ca724217842e08643e745ad89b216b22d9c3ab1a1916b621485c325c1139e1d583a914d108ee11d8026898f1dbc00444bfacb6490a25dc4a92ec9125e22890d886270c4c3ed4489836e3e82235c10313750fd636d85c486db166cb5c436b80ea12fa198c3d504a20874b44431fae3e5eca169c22f236e) (q (ReplayFast.packedGroup 6 0x3cc14c859100b51b4e3698d5e80b716bc412917f07921ef41cf805a8f7b35bc5ae46b585fe0c3400480d50532147c1d697410d6a3164c0e87cb0f7a2b7a35ac3cf075a0bfc412882728b2357c57245dd8ce20c3406a80f307920a642c8851f001259fc0a0854b117605ec2ee839f19f21ad43a4818f0416460c3ec883a9177151428f86c50b9e2d320a0c3c90b220a742d781a1106205045a446b5a2d6285a338c30d01aa0a6407980090d6a19c445d963d2c76284a45dc84d143d1ad61e4851f115e1ad445d48c1861a035407983c90532164400489010e92063c10591830f2a1f6443d82cd1ad62c623b4c769179d22be28f88af0f9522ee05c8b5283330eac0cc489b913652923a4c0a32b310a1e431886d23061d3c14343f7877e16541fb819919050a1e1058199a306083410b819881fb0bfc12891a92c9e3ae401380fd050e316a06ac0090e9203523eec289018d1da61e2963d03421f745fa46b5ac7a06843e5829c81ab369406a45e182e60ed40f482ff07aa1f94a6f40d5801217840b994e101a917765a489ab16b1035600485e10b2a05cc35a97610cfe06d42ee876901aa151419c8a4c81ab16542d78825104e460c8c58e1d01a91da650a82df169117761ec86ff02e60ed40f482ff0bba537cb5288ba8d6b1ad40da87690b2a4f74665981d0b62135c5264769836a4f745ae963d25d22d2235ac9170ed24f742ca8b5d16ae285426b85510b621ad45aa48af8a8a58f45a647cb96d215145b646c596ae15145ac46b58852240a356d75316b9191632286f88bc316542f08ce127ba368c56d46958c96381a263c3ab0f06462cb0f81f480bb16542d78827104a0a74ac38cd90f9e0174263467fa6e61b64914867f0cf2106c2ad96c10df117862f097c327ba267c4ad891516311786be19513133e556c4ad45838b260f042f044e3aab606d2016d6cd005a0d021a6c32b011606ea122c1a10d3506ee17f964f019e19620b1c0712d69033e0f68244801306ec1868163072606ec186816309ce53c42c181bb061a058c27380210502138c00180cf0f9626ac00440cf800616540678ab315a229dc1a68cc68b070c349ee816289cf06ec186816307260c340b181bb27ba1d142c88021099616c441288272306462cad986c4801323040048a6e837706ec01088ff0b22368c35641bbacfe139c67d88ff0b220c340b183d1004206ecb1e858305fe516448c45838b2222bc54044e7804259fc001859509ce132c2c144e7875a139c34a8a8914d258f435a8a808d2b0c340b183d12486218c8c588ad230645fc34a96cd19621494b458ab2922b165492186738ce61f223e5c7cb15792406593963d161123fe0108003122e2a22471d6ef104d0346be580d11b0e273c6b845838042160a46dc2550c8e09ca464c443226922ee35b88fe8a4f3a3471c85271ced1f963f2855e8e272a0464d8a8c8c8743648ad868922b1178e89085271f5d05be0b7802687ff178c0fe419f8bae174c3744163815e0a641ff80212cfe16440cf83cf05fe190c38984f70792058c2c88cc68e270eb438986950172357c4a8471394f6253c6a046439f1a067a0ddc591129e1c4c546419f8b22067c40f81ba833f33ec32185451175058e4128827230651643c1820b2416236c53d819f0336058a45dc3c90b2216bc14e8825034245fcb0d8ab6900b0544c0647cb955a58f456043ff853202bc01083fe8d97193413a43ff91de16441ff881f14e10ffe1e4851f0b5233ec1ff829d0172063c0d08ac118f62ab2362ce1d15591ab64578a82837729ec0dd8a6e8c872ac4b1e8acc898356a4117890a896b028cbed4299815e0a640398643096a45e41e984c10b2a331c21388272cd22caa25ac5950042132c2138ad1096a0f4c6768a768c8702bc14c80730b2a109c457967f16d913ee1d382790792472c431886b10da1f3c3da874f05f22354b2481f486ab1654389429ba4860ea414d4073815e0a6400186c506aa01cc0184355800613ec32183548ce713148c5854286ab0f242ca84cb084e331c6088825104e03c48c1918b0416063c1aa94b90ce513ee2ea884d0b2a000c2d486ad234e33ac0b995250ada3d04a4291890cd64b040f0905303ce063c05d92e7205613ec53046c587be0a62356c0311202462ca5c85e68ce72b9449a8b208b6719d42d946518d5a2832317c0990ce514be00981e488cf09e4174846689f30e742ca83bd059a0fdc3ed852f23061e0c4df916c8537218c43587cf0f6a0be4a56829a898332043a2448b873e33e214cc4c1015e0f2414c88cb0b2a207c58a42998792165446581b5019e132c640952518da2d6405f8bf104f20ba41d495571cce13e414c407387664f7c9b980a30d9223244db87430cbe22ec039848b2ac9174604c8026898302bc47780af0006165426086430ba2109c40f8b188ba3130400193df0792165436c84cb0b6220948c1820b031e263c29f84310ba2048c10c865911c6009a2e8c6d926e617542e886770bfa156c32586f88ba31b642d193730e520e041bb838327da156c06397bf0df113062ca8031109a22bc50a42d781460b5a1fdcc7b16090b5e431886d23061d3c105862f19490ae626f84db0af60fea067c021157902be07982b91b4a2dcc1d780af29f22dc41f9963d0e5a2df2057c0f31b4a2dcc15c83af16f20f7ca7c8b7d05ae) (ReplayFast.packedGroup 6 0xe84044892701520e2c8b581e5265605c40c78925034654b44c3866b01e212348c441a3945e068c52443a18d8a05021c3c7692ec2016c51e87d106ab0e2c057411d80d21da41aa811d070e0a6e1ef829a870f01a41aa811d10e201a40a78355023a16541c394f5050e218c2ab81b4823b165402d83e702390d560a780690ed2016c2a583a107be1cb40da85450d620d521d0c05b0ed201a40a7854b074200ec33986498a5e5bec2a286490f0119ce2f38863050e19262ab80888a97490c431886d1006607404483df0aae28f2297c15f107d053e034814f0a5e15140da87692ec2016c45e8551146a165452d867329e914be0a7876900d2016c2a88545036a0f7c48a8920829f01a402d852f029e165449a8a348a5f165465b4355a2c655bc8af411d92ba27fa07fc52f03cd0296052852f1ca901a63b4811d2ec201a42ca854b014a07940c78e5502ca0ec4a9387c9074203fc9218d0d10c619ac8c1898709b603c432484bd0856037207fc3a10baa03fc5cf406986aa04743b4854b0a8a5d841d895271caa05940b88069014a175435884cb09b645448a986f12fde120a0d1c3c5034503fe26582e907920a4426d910080d302940f2818f00b602bc4498bc9124a03fc034454b8ed20474bb0805b06aa0ec4a93854b0b2a1f9c3e4c05b178a02bc2658db68a9715443f380af084e2efa216cd6529c2063c40241a5aa4e19ac1bd882c826f19ac416411d907604741d083550ed2016c0d288710b2a04dc216893517f910b62a5924310c6460c2ee8e1d1242420c5eb41a58a862c8c2a592431636218c05288171caa460c0f2818f034a062c023842d21062c9a2a1c5510a8a53d458e8863014a205c72a918303ca063c0d2818b008e420c595842d930e03c43244137814a165440b8e5503ca05440c781a50316011c0fa87810f06460c41382090b6203c409b411d8ed2016c21683df023a0f7c2ca92430f9224d4436918b098a1d3cbef81511caa150c490411d87521654581811d0fa2343441e80ae885b016c3b48355120a542c2168bc1178a490c44dc5dd10c510b62ca85510a8a2eec5e483cd085920fe2ca88e30b5d20ee3b4805b10620fcc05188b31aca53840d3818b008e013409a8275020a027a418d32b035a1b8462097f5079e57940528099061e5804287482d820a51ca414c9c1115a2c8208ecafd023a2bea40bce55014a5df40f287cb828a06f23dec4e112cd1da66d2805b122e1f9c59f42b98b4a10a4b9982b888cf05d4274846726851d9e0d68d648e930eecc0145058b22292c2a585ae80cb01948c1917f0a0a06d236bc0a9102e120a362c15122d51ae60d288288d6b54b433586d68d5b028cacd46a990ea1e3c41385050b5d0dd617d83751c391a7e335882a874f16542d780b9104a460cb6688270f060e9cbef97f7019a04fc016d183079a085c01646718352078a329c1ab108d17ae1eb86db264917768c1917f0a0b20b4b66424586ba091227dc2ed2e5113e60c581eb26f1122e6fa83d5061e009a18cc3192165119e0ba858b25be145c35c933684ff016c233827f168d119e26b869f0b610fde13f8a1e870f0ce457242f98a96270216ac4c5027506661cc8198853706d4143ce1b303907de58c8c9b160906661ae8766828315141c340f785da25ea06ac10502690176a9296db2fb205cc2f0867f1c3d016e186800900ba05cc1da80d501e60f2402d82792a4a02fc14d405b81ee0174186800901aa0a6402d81410a9615140cc8c6d2fb602945af4199861a035414c8545001201740b9851f01e6066435e8c552bfe24c464392b5107e08dc2758381243217f49f6821f0e51066636281f71431050602d80f7061a035407983c905320a740c78c7b0281016e02e830d01aa0a64004805b033231b41f788ae83330c3406a829900b6151407b805d0a3e03cc0cc8cb90d5a07dc50f819bac7a284a0ccc7cb0d8a17ac50c405b80b603de186800900ba05cc06a80f32ec21acc05f8f8d08ce19c202ec30d01aa03cc1e480090532164416a805d0a0a151407b819903361d240c7820b048e1e3a0cdd805162503de18680d5053214142a2854b00ba0b542c880f3001203dc0cd817b22d628140fb8b1083372c4c2458a0681ef0c3400481bf113603dc0bd916b133e292a07bca4d114213e202ed67f05aa0c3406a80f3053200240df82f907ee0cd402e854b0a8a06644848b1301ee2c420ccc30d01aa0a642a280f30792164400481bf07560a1c92140f78d7a3c046ec405d8b2216bc413883123161f7c16686530b2216bc413918b0f0620941e4829d0336561c07b8279075625140cc80cd272a1aa402e43f7861a035414c80f305aa0be427d8545001206fc2d4873311ae23041d583f70d7a376468443f78ed20b348dd83f689f70f242c8829d0b5e068441887df059a2f544a48b0485f3505418680d5053214142a283ad05aa002407984fb2bfe5d0411182f904f20f241d487cf0f62235227dc3ad09f62402282c30d01aa0a642c885af104e091c16ac30d01aa03cc1e482990b22147c2ee850518f61b6c0c7829d0416152c8c187d905aa1ad41cf883a8d6b1b146478b5485ab0eb416a45058bba0c3406a80f30532164428f86b50f7a152c2d4873311760e7c47f86bd1bb214145b248ff8dc61f2a45dc6c516aa1af46ec47bd8bba1ad402dc30d01aa))) (q (ReplayFast.packedGroup 6 0x2be16380ae829b165435440f3ac7a0edc1aa80db02ea28fc35c88fd0ce202540368505046a2092057c0af01e621340798427001205342ca80b91a760eac1cf8a0d19d608ea0a6c14d01e600242ca829d1ade19d443a887b25ce200c0c7981d2cd21e7c503429d8172298405c814d01e60f242a2829d034229242ca8e971a8208ec7c68a0c815f16541b3884d015d0d9e2ca8367015f126405743678b2a109c19cc0b9093228f211dc42301730d9c00480b90dfe016c1ec91ad23d24d7c34186eb29920ce20ddc3b3019e06ec17f93b92c9e08ea1b3c2c706ce1f9c1f387451df60d9a1f3c021007629fc9c389ea86cf0b1c3f383670b2a02e451984d7117a16c459f88250e8a460c70e925b174d02e61f387e701710f9e16380210fce0da41fc8591015e0d9c1f3884d1a76331c1d588251406460c1fb43f98fce0d9c0a6874500762a821fbc3b70e8a1f9c0578367109a38745198a3f02e653b219cc23923d90a1e2c8828706722a1a1f3c02113de213454943a7850e29321d0c2f705e628620d4c30f11fa06a4abe4387800600c401d42a18ffe05b415043698076016c53f88bd13d50d9e01094870e5a55d41ef803b00b61f9c53f8aa7153e1714921430989ce27aa162c2c506110d562c5976a866319e420988f90ded0c2617d83c50fe50c0e1ec89312bfe48c462a86110be50be635b85fc85ab50f428a42c7858e542c01b859505aa000c010800909322a9a16ac03700120084163859505aa0f443f38aab1356331c54f970d10490b5601b800900421f9c5558427015d0b1e01080371b4a16540048512814b1dbc0528842806f338401b42bb8e861b2c8ed8231242d0a6e3c5886f2b650a664ca8b9307862f52130c01d0cb21d72039cd0912a500de039803b075e00dc05180e103fa23d4115c13502ca01a606c860a806f098401d80732e2e542c0348595006e24b4587403784c200ec039950b00d2165426583a52de65ae4431886b10da1d3440182190b562cac06c80a31aca069c0d580370bd21dea034c03b00e60ebc1f583b92a16132c130822b2e2e2ba457a96f30b26218c436917f1006326c38a85ab01b22bc436085a31ab600dc03484b30ba217a2130c4cb045602bc039950b05322c0ca98867510ea21e4051918b0e9a1c1434786a70c7e09cc37c82611ac90a6601d8073075e0fac1c083f3014609fe69986f11b8d08ae01d939700e700ec1158072817323bc05740738fce36942ca803b15f201cc6638825230634ec1b4820b031e53c40a68e1d07f501ce01d8da515f20ecc2ca85a916321ccc0398cc7104a45fc8fd81f70ea62c52039cb1915f202bc0a68073017215141818b12845723dc07083b703fa05940518787007500de4218037024508668c183c905f65abc3e782bb058e1a4a104c4cb018107d62eb833080e7147c03941a58b2a1e120bcc0af16f5053618682988283053435140f3861a03ca06cc0d9043100860df8020823b15a43b04067847e163201cc03900cd01a6577855115d9019658c839915ea2c3c1768748807700ec3b4806900b601943b4803b19d6165408e83cd198e109c2658827245e30448c5866b01e205e4a5c8ad4823b12645a340658ed200ec03481a50282165408e81f52b025624ac58781098a019413f41f5834a00ec0a0811d03ea560c0da924311360e9a0fac1a5023a16541fb41a5917a1da401d806900761da408e8ceb0bce218c8bf81410ca228344fe8cb10d8203ac27985f50916280464d81b509d21e820bcc3d123fa549a08ec14100b604720a0d7c3028216543b4803b19d605e42ca8934834708ac7ea4179867228120a0c7692a161da42ca803b00b6028c0a083971aca53840c7815102f207d43c087832306209c10485b101e20b520bcc03b0ed2028c02d88b31aca01dc2f494e1048605041bd839706ee0de467581a5061209d431f864b0c8e0d9c94a80c7034647e441880a30bd233ac268829b05f205e4174866682f305e4578430999a6053c132935901a10be66b2818f01461654921817910c62cac8c187c309d24cac58783c505f6083c3e7834b01e209e4360813502762bd4a9e91ff095614e214dcb030fa2343434f80ae834b165459092431052245443185dd16390476326811c834719ec41541798b220be20b4c095232e009a0a7c2650ff10506a9383f3014653e44598d6529c201dc0bc8169037a47e404f85d31a9501a61e9872d07f100ee01d80690282286402d8b4309ae0e942e64141807601a42ca805b16861da41d2814107625d84a938b692d722cda0a0c03b00d22b7caaa8d0080d300ec2ca806909321da402d8141142221341aa414180b61da4bb08b4707621654a9380af099635ac33a887910f61d34401868f125e18fc5a0811d89b61b5a034c03b0ed204740a0829b0b2a25040344141807604744388769029e0f7c01d811d0b2a016c2a18ae10612050426881511caa2b720a7c769007604742ca887115ca53d4431917f1ade54b40d28ad4823b165402d881f15ad01a64fd8a1f00d20e8c324406993f6285c1d185510a5d00ee45e811d0ed200ec034976114c21f441c58a2880770474034876900b622f42ca893524862954431886d100616bc0a781b507be155c01d414fa306177470e803b2106290a08ec595023a053c0348339070e53d4431917f23060ea43b497610b52) (q (ReplayFast.packedGroup 6 0x2eac0858bb5272e5d845a284bf1795042e0018a3b05ee042a061c0090716030a085c3bb1c3a460c3ec921c8187000c010810b14750086004838b004100ee00180c280430084a11803b0042000c523835d05f60e9400183bb001256cca6a886305e6460c8bf87c3143a326c1408a6707b20684b5795a1068d00ee0018009004200ec92d838c8077000c00495b30b320efc431918322fe00ec533952d29f619ac018c6c12a990086001803114a20e94004802100062d6c17a838d0baa032c38584cf1c1a5b64435863f080e1ed49af82892d2e1bac309821e82170e3401dd25b001100c6001800914a20e941c6925b00062f4c1ec870b10c6460cb5780f10d0647b2004c03b293e00eca9f8009006228845b9888d16fa54fcb1e8b7110e64e1c59740318076527c018963b0062165c01d953f00121d7c519403180762234a9f8009176e0e7c01d888d001254fc0188a3c8077000c004803b02f228b402dc003047900ee004805b0076000cbb0810b047a000c523963d14cd042e0018a3b17562f2c07a86752a3903ceb2d87088077000c004803b047a002401d800314a205cc1da82012a4a297c05f80032b6621ac400866322d6296202dcf8d0006002401d83b502e6537c353805b071a000c5288a670b320e7c4a6405b876a05cc17f93b903d24d3414f95248077000c51d8bb505d6333ca52403780060ef41d28a4705da362a004c03700120f741d291f50286506201bc0092846016c01b8a290d6253d4434880709ca07c451385472dc100de02d80370b320e9401d86b100120efc1ee80f302865372079d4f510d21f04431917f0d6213942c48599074a0edc07288f707d2005400b81512dd60c742a380f302d2042a079c6e314b5016e00180370b32297c516805b14cd00de0018009111a297c51684e50b320bb4001888d0b4e0efc4328e59148e0f5c36d87110cd6231c2b38a1d006e0edc0d49510815f1ac42498506806f1ce435884910a0d002601b949f015e002401b83a5099e5bcc435880103e22e2c0798143166615f42ea8e0d092e5b62079c78923ea02fc3318b8c815f00dca4f800901ea00dc44680f3022602bcaae4113828658ec08986b117e9044eb1d8d0f16b903ce8fa963b01732fd42c483b707d2054414a81f117dd02be0a185d5290a3c2202dc88f1add002601b8009144a0ec46758889145228bca7a873110c60fb48bf896a8013166401b949f001100eeb5c8a60801300dc1d296b9001100de0018037172233acbb08b9d174a53d4431917f19363e345c34037800600dc07a83c9007633ac1c682ef23ea2d6c13c87b30f1e1ee42d396af0f8a2f4a01dc003006e03d42cc83a500765d8402d94f510c6460cb578f8d2d722f9a02dc0032d72303201dc00301ea0e941c68bf305de53d443191832d5e2f4c267918f0cd617aa01bc003074a29445168ceb0b325d8452f8a670d622532018c59919f1008600180c314a100264468a528007008400480af27ba000c01b803b006208ecb1e88b70672230c582403b815e008402d828127ba0ecc05c85a90e66345468b85528063008402d8009015e4f742d4803701721ccc68a8d17235e00c411d803b0226173c524403b8042002411d8037015e4f7405c8a5305be2f52018c021001208ec2c88037015e4f7400180b9141a228c58c4021858e00c407988c300761f9c010830881e700ec3f38003041100c601d87e7000602e451e8b03155637bc5a387450a9a00c201dc23b0b22207c3f380f3007602bc11a8003113e27fa11ac23b0b221f9c00180b9147a150458140f38fce097c079825b048e08d212fc0f304b60eac76d823a84b71f9c00189ff0eaa2be2079c7e7000602e451e80f31605091e0108583154108d63f3830906a228ca104c02114d903ce0898bb680631d146648c5880070084001810d0062096c1b44031841203cc0188009000604343a284d704b62a7c1e388d2841303cc2c98031041216c4413918b2b660a1c123803101e6000c2ea8593021a08242d8882522fe0e1c05783d50b520f346088cb12a5a08d4a2c80f10d8219ac12e825f060e0a243de85db0c890a1e018820901e60024057825b18ca2a8212dc79b01e5091e01880f30b26000c08682090b6220941c381b5015e0f54123828706d1091e079825b015d03ce2ca80b9006200243124031800603cc45b823b01e658f41e68591007602bc05c85a90062135c9158c650b62304491786c1104a03c433585dd0e6612645d382d10d4e352437a957104ca186a018c0f304760f342c880af00760a0408680310b520f5426b85b11822317c917882501e21b0433591830e1a5b3412e825f031e32bc3de830f091602540a6c17103c503cea11823b0b2200ec1db80af017203cc26b85b1093220944138bb72306462c0b98e1d0e0a163c5ea40f3a72e00ea001c2c701e605340018088829b03cc14e89e7017227e4123814c853b03cc14e80af07a202e44fc963d2c4609444f6429d817203cc4fc89ef07820a743a28354853b03cc05c89f913de0f0414e8355b00a279a14ec0f313de02e44fc83090eca27b4b8e80ae81e707a4057803b047616449cb80f3053a368c5198221067358f451f429d815e00ec9cb823b0b2202e46d18a5281e708ec079829d2b6e0532079c29d007608ec07983a6853b0c3411d8591067108ee01d80370e89) (ReplayFast.packedGroup 6 0xefc3a097352e0611d207bc00301e6019407b8b01133e13ec5a294f102f103de079831100ca169c92d8711020203da087c5a70e220c44080d7832332048a07bc003077e04045798ae301ee231c13c83e1062633ca080c003077e601427d8b3a81e7000c032839f021e2f2c5e38597133e03cc3718b45020205e2087c00300ca0efc1cf8115021e4884438980502320694089952d0e2a19ac08f80d9063e59a41ae878f014602145ef820b0436510a08fc00316a21b1c5b5411980060efc0d281130dc61c545d086c7170d045600183bf073e1ccc08a8b29165a165c3718af3020a509c3ec8c331df22b8a08ac003077e4884c0281150d6a04045b7411580060efc0d2811509f62e9208ac7150d821bdc35382d72729044e0018c0f03fe2f9a087c00316522cb43b28b0c8217000c58f887117fd03ce0018bc72c7a2eaa032d4e700c90396891921122bd01964cf806501ca03cc5e4859f09ba19944388c0a81e70f042cd842c81cb01941df85990859019603288e91656166c26e96b91a1a2bc405cc66b29dd019605c859901ca0e640328ad515ea56cc4318d0d22fe19ac64d8ae90b3e1374976866501e5019626e83990b325ae4ad9886f0fbe167c97680650cca15ac2b6856f29c2028c4299449027903ce2e180a30576502c8cc843281cb2c0c1cf96b915ce343433584dd29dd030e6268155005502e626e8c8a815f057c27294f510c621b43df874f015e519a05bd32b08da5fd2050c00300ae00840ae8a3b143a0efc0018009036a0bcc0508e5919e649e452f40a180060bcc1ae8291148e258c5164057801206d40f480570b16021c6e84057a846008400481b500ae223436c935f0141015e00180210baa508c1c6858924a613140f8881b00ae2d5c7058b5480af032c92196d920a6218c435918322fe1dac3a6805717d20bd4228869680af032c2058409081a2fbcb668cb105ea1a5c02b812a8123000c1c64087810e0242050c003296d018643b806101420674227911c8143116cbe9405980b2000c9e74071822a04640908e2680b3000c5288a1d05ca28b2010c009036a006c493939707be23d46758f8d07e624fc398805d11fa505c35991dd279a15ac2b48c1d2c0e02844b484e100e200840ed932c804313840f28269016e00844b0811f1d9623747578ea100b23a7205bc0b724ee008205bd155229a1a248694071800628ec5168a67074a0db202ec3b70c7623f4155401b801206d400d893f01c900867fc8fe51ed2400c0fd80592011006e0018009036a006c36c83b704021b041c680031476299c52f888f1961006e00481b5003623dc010403791ee0edc1f481fd12ea26a2010ccaf1ab624a449d8026803700240da801b0dc21b641ed8009036a006c37086d9076e07a401080e5002e043c96081ab0b4610c4423857b2e7a130a010c003071a008200dc009036a006c2d187ad0c3a15ac29c89a9035a12a41db81fd03b61e249968020803700240da88f7076e17c4494853f0aea26a41f48431003500860018a3b145a00dc528401b82e2059430c40098012006c01083b52a4d00860018021003654fc038800900ba0e32038c0030042006c00485e12a7e28745238071097e299a038c01b00120174010c00300360024a9f817303d2559c0109525234e59742b7838d05020f643ba91ad11990086001801b00121784a9f8a51148e0e7c0108a672b3a03ca010c003003654fc0048a51077e178452381a10b3205cc4ee820f01e2559c0f483d90eea47b200dc009004254d400d942300e202dc010888d0b12002451e8a110b2e0bccad984bf10c621ac518880b10021d340f89253018628d426280bf02165b6424d869702ea159421d84511266078205bc02100e2508c3c480bf23ea28dcad9886b100207c43318a34803701c400480211466006c59f80cb25ba22345db85890baa0bd4267870b1c1a12fcb6c886303e2494c5d3917f175e32c4228843b0d8212ec89b401b8b120edc3c491f507d202fc5d8815109ca07c45d785470812006c331407180420024a9a80210226147c05c81690352206c03881f5016e0544a118198816f02dc840419983f20d740cc9505074107e65218295148107d62ea96f310c645fc64d85c7179a2f3c2a3911e835305d4aae80b7adb607d2038c02102d202e4089888d03f201c42c480090a3e024c04e81a90b3e494c26281f502ca08e405b41f5a1020784bec81bc816f014c28f81e902ca009c27980b70b0a5e642b9866b03e901c62c48009059e147c0f381e502ca06f400a807100ee4e741bb82d883f32fbc5fa8a5316ba13541d284090196399a0d4ca4914c2287c1ae83bb0d6233ca05cc02101ca024c01080e503ca01dc03891f502d216243c480bf00120a0444682d902c60ee433580b90fd61e641cc81a903eb0e6417b918e8353296c46c8a608173008444680b90b2e5dd438b416983e2008205cd1f50171042e01081f100a6042a089c021001216240f880530186042c0ba91f503ce0b3c97a8c5a8217002401080c30b12494c2cf851f02161754144811281874204a2984f302e2059406141138042162400482cf07aa147c0f497d90226079c0b881f924662314a504113807e48cc0fa96448217167c1ea858903d20edc14080e5118a0e5400b825d021213d43fa861a8187009c1bc964e8043000c01080090186))))) (q (q (q (ReplayFast.packedGroup 6 0x11d21f0c35f06210d361a88247092e0e344e182de85c70ba41798282859f6014119429b877a3254c0287db0f4608ca13fcaed297e2cd2130c4dd0cc908a614d966e8337066c05c839f0b361b8c11495bf2f6609841f780c125d22ce44ee908484c309841c6963d05bd0986a9f81b70baa03041b08b4f032a3dda114c39f0b361b8c0cd80b90e1e06d4b1e800904c25a1c3ec918322fe4214389822914f909861ee82f702864ba4509419b873e0f041ee819b04c20b3c1f292e9028509860cd827f073e165c37183c125d210b41308a7c859f0bfc3ec86d30fb509fe27d92e91671066e1cf819b09622d3a0cdc19b0782165cb1e842d1502098644097ec833706d4ae682f7033508a61df82292d0d08de17f834d29bd02e6167826113f608dc3958ae50b361cc456d839f09ba5ae468680b915a9098616782370e62508c56d4237846e2b6c16794ab284627ea11bd2fd059d05060a08584841f1364107422ba31a52e210cc0db12520782100c491078a0d3c1d883a504320a54010820105ca0fb4a7a82fb10c61f3c13c952709150866248834f12220fb4a85825f0692270c360869d03690836211891102f107f6205855507c106aeb3187d72de50556422815482c70bbc4b9412f846e0ff2057c8cb052102661d594b91a02327c43180332306085c10582e3041901ce10c80d90132028c0fe807301e603dc1638369062653c40d283ab04de02bc68683a70cd617a40b181e480e707f4051809904320ecc1158167045e371ca71860110c206ac48d80730d92037c32f8261025e185c2d387330b95098609d846b04c201a2115c0a301b219bc26d8e550cb205dc2158779242506ae152835509f608d204cc0a303ca03640d589290132037c0d68135020a079c02682af10b647e4692421984320ebc1f5838301b23594a70890f125108661d783eb07a607f4a939717034a08641fc84130dba108a10cc3af07d60f4c0d280a507020fcc0fe9527045608642a08cb110ea462cb1e851284330aec1b3824529720eac05184c910c621ac3a6821904fe0c422a0c6c70dba0dba115c25b050e1b1c148825b134652e20fec8f7014603841db822b03f914be43f868b0d1a4592289d4b906dd042e085823a8a0f12842c2450586f23bb2281c3691c3a0fea280c8110861000619e869910a21b34000935689eb414429190388007000cb8944e780062162060c0030181135e00186ce89a3000c31444cd80062382265c003280d130e00196d48977000cb9a44b980064cc224cc00317c5125e0018a8a8923000c523448b800628b223ac003167511c60018a9a88db000c528443180061562213c0031811108e0018b868827000c586440d80062eaa205c00317b50fee0018bd287f3000c5f343f780062ffa1f6c00314bd0f9e0018aca87c3000c5ef43a780062fca1d0c00317390e560018c0c871b000c5b543878006300a1b7c00316510da60018bf686cf000c607435b80062afa1aac00317d90d460018b44869f000c51d433b80062aa219cc00317850c760018bc68627000c5da431180062f2a184c00315690c1e0018ad28603000c53c42eb80062b1a172c00314390b7e0018b5085af000c5ad42d180062d9a167c00315c50b1e0018b168577000c59642a580062c7a151c00316010a7e0018b24853b000c5054295800627da148c00315e50a1e0018ba08507000c5c8426f80062fea12fc00314cd096e0018ba4848f000c5b742458006301a11ec00314b108ee0018bbc846b000c5cc423380062d8a043c0872321083e2cd871a8413002c00b84710c3907d60fa9719041e18ac4c093b10411083e0fa971903522434152823306f209441ea83530c66082614487e283eb07d40ffc3d5076e0a040f488c52e3209441a7847283f33944458905a83eb09440fa82a3186609ac059c0b3025a55220fad7191866094414081050166344cb3392992a9212e411893610bfe09ba0d4c281103a470208bc589234e015a00ac015091a045a0cec503295214020ccc7010e06031a0bad77f18d505a626c908682bb1cac0ae83d928690576453954282ab08bc1d991b705064ee208fc37727950466037843281eb471cb8b83f3272e0e0c07a822f2fba45d437888b481eb000c8e383b9272e0f4cb8b8115023201f4054811f02aa0bbc7fc90070cea2cb45e58c0701ea5c0c42541558006055208fc003277e055400182ef1ff23f94b1d8b2d17ce2f2c07a97030676577a08cc003022a5c5c8e383d3272e0ee43a1811f023209cc357868503ce07949e680131dc2129c99b835b173258ec603411f8006047c0aad68315e5047e00182ef1ff2401c33a8b2d179603d4b81878f2a41046631b91f900ee52f208ac10d021f0084004890702e606d4180952511ee247a080c021120e0c0426640f7800603cc5da8b1707462e4407b810116b609e40878bd31bf61ec43fd410f80062d6c13c83c907461b6c1eb85a70e2219ac17491cb0f66218c3dc836e8203000c5c88bf7176a043c5e98003074652e4431886b23061d34b57877f043103de00180f317222fdc2cc8b17176a0e8cb5c8bfa81e7000c03280f701e62c045e38581175503ce07b806501e6040408c94f102290466001839f16522c342cc8244822b000c1df874106ba267c5a841018006019407b83bf02022c34579835d02270bb4b0b41018006) (q (ReplayFast.packedGroup 6 0x285c14082a5016228d2152c00512be0314205429b80ca0014a7880fc83630a6c03281b1078200141ee839f0e16564c43791d523561f7c00d81f507c603041b082b2853706c41e0980505360accb0c8a170682564a14dc3c1285a0f04c0281b1142e327c3a080bf06ba0b4c51a427ba846289a0d8c1b1073a166c371810d078202620d8c0052a460192002c3bf000a50b411e4005877e001403982ce800b09ec12282eb07760efc002838718ce460c3ec8181054900160d883f709d209ec12283bb0dce16941758539133e00141198d6700ca08d414d858e83630eec13d8245077e0bac3b9823b18f6184c0d781b1300a019436f823287770bac2d582b2854b325411a427b87820e7caca839f05d624dc159859b07ba16c417f87570dc608d20afce1504f6482a0adc1c10181000e00183010676057c1f340038006056c151427fa8d606d20cdc523207901960328b1125fa0a92032c27f00ca0eec15282b30816066a032c4b116420eec159839f054a16742cd86e315da01942748ccd0fb25c74215406589622c841dd82b3073e166c3718aed00ca29cc1e083dd0bc22becc02839315b901961dd82b30ece0a941dd82b308160192258c2a5077610b631a82b287770e7c1dd84b116410eee1dd9593300a0bb456e94f115d910ae1df839f192a5ecc4c583e5166a2b748d595b310c645fc21582b30d6a06045b2442b86ba383c2158b4081fb0efc1cf95bf07ca267c1768b3501fa07bcadb88750f1e10b4159819b0d6a359c5b2442d877e383c70e8a8516c20314216859b16c9066e0cd806501fb46aca0d406587ba01944cf941b05da03f459a440b8566066c02983dd0036102c032962b077e138c4658aec89c7213c159440b8566506c1a0c2f723aa5c74b8c868314b509fe1df942d1409006ea5f953f0035066e02983bf0682102c27195bf192a262c2ec827f09f62d0431a819b16c913eea5f962b15f5138e1df8a73297e6014542440b836a03041df8053073e5fb469c91830fb20f9417b91ab23aa58ac51a4341877e60141a08a8509f62a5431a971d15910d061df980518ae56dc3c797ed16c2213c5dd42b38816138c2e48bcd06822abc1598bd92fda267c3c78b4b297e59a458342b38b922f341df8341081618941598bdd018a232c5c0462589c6137420545c9a5fa102a271c62509c62f3420585c9160e22245ee8a412c7623ac5c0462594822d2c17a96a28b9329042e48b810c4a20bc5a546258b922e04520963b09c62f34a438bdc8b93102c2718bcd0e621724a598b4a8b9337bc52044e3873e290420584e30b421cac17b872689c7138ca16434188160f741a095230816045c5204341877e267c1a0942d14810d062058b4b09ba102c1a08bdd0b422c1c1df866517ae564c43882ed1752059c5c04341960e0efc3d3858285672abc1598341106e2774b66434186c62ea42cd840b0b3a0e7c1e098050dc62d2c5c083b3045e250c05f8c9f0b910ace2cd8aaf07820e7c312889d07c60accb598bd90fb21b048c1834101e219ac42a46258b36063c34d4623883234f420b45c98b922c1a271c3bb07822f721e3c05b0539086610c8471077e0c341e383a109c650b424544e387ba1cfc4ef80f2878f086423883bf07ba0c3443894f50522218c050918301464cac14386c31c2908661df8c571a720a4414387730dc21a741d0420184020a7207ac073043203d414e421980e623d4010800902e6549410c81b487730ee41dd83c708da59f412f429d89c6097c1e685830539138e271950b11de11b2271c48b2a26138c92d849089c711b4adb878f1c3a138a30ed3dd0915186e1cf83a905ad18661ec841b1155184e1da81e905fe4d34373897f260e18dc32d860b8ab604bc195460193860fea2fac05b2e1e0c4a0d5c485035515f60b995e48acf11b404883130b860e941eb856705de0bd414181f505ad15ceb4182c68acf11b404886d9258e526a2a9c5530ae6159c2be8e768be70f441f5837b134d17c697382468bcf179c40a45eb8c464dda2f4c7f1003f007c79581cb1e91179e39b804f301d17865888b1b192e2c822edc0970181175e2c392b08ba30bbc17b8b8c8b9f136402940018c4e00022e6d3850b79172e2e58fb521f6071c73b45cb8b963e940e48e608b97072c0e98e348b8b0d841b1840c8b870c4c1d3891107f516c6175823b06c60d5225cc87106022444209420d88e208341d043398972315a0adc15b067116be06480cb017116aeadf8e0e8b53032458941e38e76105c02281e28b2b5a0c236459385c6564a2c8c2ed0b1a0a422c7c58d073e0a4415182ed077a0d8ca6a458d873e1c2c680858d10de05443ef8c9508f631dc211458d873e1c2c680886f02b21f7c64a81788b070eac1b680998b3602622c0cfa71cc6072487e457d8ae6110474445738aa6159c22b843f1cf1159e22d84591191159639582ca8ab30b1c1d3815b1a01155e70487328aa72244bce845d088e44ba2a8c56b27ad153634c87468a8b15144cb89c91e4907160e98f72838322540e281c1039e3dca0e2ce49038a38ba2a5c1b72d0a13c426f422b899208aa2a2c9970a8a113c21b8e788a8b39bc22191088a870efc1e482828a8315b49d345139352494a235c1511a0110aea9f80c085670f0415943fd85da12e41488c5702f10fbe1ad82ed08e10b8e17182d705da) (ReplayFast.packedGroup 6 0x1b6430a82e107020ddc2fe97bf27b508862aa8004840300ec01b412180b600da08dcc750a4614847cf40c381863702045cf9718ea1494865407f8b3a1732038c07f000901460458071240e1194308857700a204ec01b40518c220144903859f083a11942dd41158a5e048486f408ba82e022c0288cdd022a142c30885770295045630885770a22052a038d20708ca18442bb932d00e2014408d810d01824abc08a9298824321fc34390e0823718442bb920708ca3b82038d20708ca18442bb8201023604840e680711ff1048608d920708ca18442bb85810442048485881c91f25073600980968237080490384650c2215dc11981b11dc2046c00981d3039a3d62119d20708ca18442bb8ee1023604840e990008237046c100d20708ca18442bb932c823718442bb809702360802110c6110aee3902100c0131c5d077e04d808f004d052e0f385da829305240a5815b83be056a0ecc123135d06c60d881d3133103fe07f813c80c3018424180048377132400241b19cfe072c71b41ab8af613c44ac8026832f01bc25085d7086505d61ee873302ea028c34a935f0baa0a2410f4175877e0f742c9412b8e6631ec28f855700ee4b0c7998ff903a24002085c1b709963e6a084c09b011e04c40998640820306841b440cf80e600da058c30906ba0cea050c4810aa60012042c31306d21804137406788fa1514002406581a2001202cc409000900de01b829d010a019402c8c7b1c12184c03b92c3010a0a7401b8cb907da019414a80a100b2184c04483b508da537c35392610202218a02cc25f010a0a7401b80a108da0bfc1da81e901620b9402c86a724c221bc3ef806709160f543f2406781420b34236405984be028423680b105ca01941e08085006e0bfc14e83b52d1e0cac1118067091601642124067810a00dc14e83b505fe0cac045829519720fb4067806707aa271c0448d0504ba1524272818f18e6487a058c085053a00dc0f482210916166c050875f08d9019601b8085053a15f403240a1810a0284b3f825e814300dc1e780850162042407a80a1036a19d4973818f24e5042605887d105c904060ca85992306202cbbb91b32bde122a050c295032a166401b908304be5b343ca887b010a35bc30e4037810a028401b967f08d900de01b8089020256dc4064037810a028414e83df0db211b4084829502e619fc24595b310d61ed401b9525286e0b92084c49101420f7c2d5846c8203124404283b9053a002414a81010d8204243e9846c821335ec050410189220a740048295032e04041f685992365040614e8cfb0109028612f8085014202c43e8953105ca21d48c587050d4e08bc07ed7dd22f102c630e80848143097c236839f0b36124405080b108c20a52058c39f0b360a74b5c810109150286236849105ca028414a829d010a05cc032839f1a1a19aca9291a703ce15b497a9188814311b42cd839b08c10216042846d069e0a74050829506c60e64adf95a6810b0a747c6820080cb0a740048088800b02c4002806514960d5407e94e717dd019600280b106aa03f45f7806517d60434618891c80cb001405880fd17de0d5431a80b1000a0d5407e8bef010a0194159872b02ea52ac5254103a35a06ea07ec005010a02c407e8a4b2d06019207ec10d010a0194062c3cd0b0502c697e80b101fa031415983c5010a01943968583048902c606282b3078a02c41758193010a019408482450b66166c11a80f907a2040a084c0c505660f1405882eb010a01941e982e1070e602c081d51f04750316042806501fa08f405882eb0be608d41e485b3048a031492583873016546411d40c581fa0214032823d0be608d42d980c481fb02c4175808500ca043401d84d102b232946f7878104661cb48c183af048a53e4b0882b2816302c41f940c58e5a0912058c72d0e62021403280c52396218c64f83ab01620acc12283432b560a3c7fc40c581ea08ca058c73101620f3c042957b13be0bfc08540b18e6203d4119808500ca0e1c39682452396218c8bf961b046a17cc6f7829c810b02140028355018a08d4058830d09a20ec407e80e101b20ffc081808f026903f611980cb8baa0ba480240c5810a00141aa93dd0163021411d800506aa0e94058823506da542c12240b1800a0d541d894f905660e940ec83d10e5a5bccb5b8244810b52743988005010a2e2c058953716aa0bbc2678c7d024d02c600280b0810b001404280b1aa46292a042c1e9000a043408b80c1016232bc2cf83b700a616243c483e9017e038c0428109047217b40a48baf03561612042c005021a045c06080b1195e162464c8bef03ea0accb0881930f1e4b9c8c5866b2de602142f68bae816300142678b550baa032c92182f510c621ac41a91830ed620041b8812b2cc6158c10581c920a500160d880b1000a0194ad9886f018a327c68087df017e054464a829b12e22dd2002c1b101fa16fc00241b1816206c44778b9a81fb23bc13d80b1877e601405840c5800a03f415240b1a84606c40588a5b16ca0014a5f81b1018a533449040c5800a52fc03281b107260c7c159836102ce2b22058c005016207bc37f83dd077e0a94a5f801b13e20e7c06285d92c1a28d4b1582b2818b0014a5f83dd003627c41df87d92306319c06281b4854b0014adf842a853700144af842c81630194adb87db0536))) (q (ReplayFast.packedGroup 6 0x2e401d82c703ea0a441de80ae852f03441b7427d80760b1c01b805b0546257c3ed918b007656cc16341d58076267c16340518142014403040fb81465de409a84c5017e0a5a01dc27d05220f440ea83e5017200ec209951301f509f61f9827d0546075405c803b08261cb438c82ba84fb0eb41f583d305760e041d681d5017209e41f2803b08260d0c22741d581ea0c041d7803b067607549ee829111260fc415d41d5807603d4180841305460bec1d2835f04fa0a440ea8ff884fb112c01d8413078a03d4180833b07a20a8c1af82fb2c221e443e383470486588a07dc0fb057500ee22482910be600dc01d872d04f911262249717017209e417483c90899113e3d8886311aa57c4383444d8f6621d4a98844baa160aea224d4150545111e18c827b227502c6058844306b510ee19d810d032610ec261858307f110ee0df80d109950f9e070891a8677064c209429fa72e108a001c00306020f9c438833a8007000c14f8447081a0a8c6548781230610ecb08831d01a2135a223c00309720a7e680829e86eb40d4812828f20890dc61ba8371051e0c64862444586ee4cfa221c0b107f60d7c1894441962616a41d588f1109110fe722827b1c8510f625382dc884b011c94c42359d823b1c18c8ec48243048407a842505ea0f4407a88972d0602e2090c42b024207d421b4121821a0cb40da82f70242015c1fd82c71c3a1e3c3c1823484fb09f415d443b9c3a103221cc0090369019e139827510c2019a21bc2f505ee0b5a190c321031510b61778aea88570bdc1778282884b0bbc17a8474883b397c16790d48823249c0da43ff83a203021e5c045083208542e98196868b1bbc050402380460d1499143b5a0520ed482842c98cea0f2a160c2c907fe0b0415e8f9087ff3b5415f8ed885933e3c7ce82c91dad0c962ce85870b7a13a4c0785170c1a1bac0a5832507fd102e16685268813390480a81c91ed50ffe20c91a112ae052a13fc589001209fa081c3d502050fde898827b22290fb6728903305ca413a1f2c3ab075202e2168c2d10fa20e521f1c99f05a10c1e1b3825b2eee0c1a1efc0d309350f1e02c852a878726a4a3543c1986e13fa0cdd05703363dea1ccc3992072414413d902887730ee417083bb8632410a1dcd027047a40921dac12320890e6e82d90330632418a1ccc39905420c648114399a06e0a3c8134393b012136446f43878b0e14621bad0bf218e09ec86b4371a17a0a8485c43558bc6441a1a7c4f51ee90d06068838c865b0344048432b818606d2002c46300090ca62298004863f1154002431988a20012175c4d500090b96227800485c3113400242cf88b20012166c54f00090ae62a380048567112400242a5888e0012150c44500090a762218004853711040024299887e001214ac43d00090a3e21d800484f710e4002425f886e001212ec45d0009091622d8004847b115c002423b878a0dd211ad5eb0be908261db820881e70f7407940df81be23ea119c58b054108ae02f85ea822f043408b4057821a015a10cd7fd053107ee005849c83ab0f0c3b841af861a0c620c8c589210201044204183802e060a091c44b00090346653812301a2508c01b417d8a36335c0f340d1824600dc06885a507be05f402b835b0ace208c0bec3df058e048c2ca40b18b8a02c20b9d50104e904e62e1835a8247556c0b980730246034436c813902f211c40b5820d06721a74148413991de048e0b980d10b4a0f7c36c8283062601cc1ad817d12fe048c1d386b129ea21a4435886d100e20043a78d45058e1e34002871f25c9048e98184e9096606bc29c8123096e129c09c417d87be0d6c0688313074a0f2436c83fb0b860bec1af819309d21a7426f82c7000a1dc40c8822b08ba07520b9c17307be0b8c14182d701a20c4c4638ff882e703441ef81fb02fa0d4424b836305c605ca0fdc3df05c6028c0df80d10db205f41a8876703f60d7416f417d921205f20fdd0b1216a396c26690ad23ce09ac3578cd3000a114c855417d81a205ac25d839f077e0f7c17194d482e70efc1ef861b29a905ae10c817881a3329c0908ca701a216941ef86d92ab605f4394838106ee0ca40b5822f05c505ae36c817d0e421694394837701a20e0419686f10d7a0ca44bf817302d60014a0681fa836308bc2ea417d81a210420b9d4e101a3329c06881210572329c06881210db253ac9b9894b0bfa05ae36c89b30a9636fa068d55b01a1019ea068066825f06c42c040d181a2054465385a507be1b64097816b02e64c0c27484b30a7225f48fb416b994e0344090816b0db2184c08e8d070baa08ea0b5c6d9244604bc65380d1000a05441ef84e10e7605cc0be82e30baa430486f84551cba04cc0b5417d87be329c0a880d10db2488c0b983b5025e13840709439098105ce0608559077e02bc652839d0f061f6c1f2859105c505ae36c92230c2605ac0be811d108104be36c812f02e619f433b855b0df105ee7ed8ff10002419a0b9c6d9025e03444bf93730df21aec19382e70a52263cb49412f8466169436c86f102e61ca41c083832fba34cc3239413025d05ce9b9823481a3329c0b983c700e605ec00293730b4a1b6439d85d504761be435d85fd0e520e0c9f680c7085e263c0ed80d084774dcc2d286d9046a1ca41c0837707065efc9f687b6846b192c2fe4233a6e6) (q (ReplayFast.packedGroup 6 0x15c399803700e6193410085d502aa481c1de8105087908063268057006e01cc64582e30839048602b803700e604341328050821b015c01b84db10c2175490383bc819f015c01b80730e6617540aa80a30512457c74a88db019e193420240cf84ba0ca48b491290c96183c913404b80ae033a022c045009503a613783f906c20302006c00d001600fc1084091842200fc19180e880b703c41d182fb254a1b1c64d94cf10ea090c19b918b05b2472c23a405780ae030402d80f502425a8a02dc32d021a015c0608439052d015e02d810d00ae024402dc29700b604341008277036a06fc7c684cb036e3da417a82ef0e5a0d347b583e1053d09de13b82971f1a0cb213bc32d00b60fac068831107f20bec1af819309860e9438e82c30f9e096c13b83d12cf50fae19682972c76016c0df83b107d61a741c5820c87d71c3c360842b06920fac1e884228857103452b831087c358f41f044099c5e34d420441c584d609cc0269544825301f420481c70389015e01b829701a206d401b805b00ae030425b82f7085610dc1d383b7025207d495086a126bd12de01b805b00ae030406881b5089600dc02d80d1036a0c4c25c925b050612dca5244b986260fec70e84b78ac21e3a24aceb32096125481740bb8c1202ea11bc3b3020608dc381855e896313c46de449ba7fe126c50182ed13f9126e17b93ff08590cee24881ad03c61ae42749707302e4b8c2c388470942014c29a81ed004e086c4ab91be83c71244af2932b013a06b40f187670b4606fc19a97f518821b846ad833b28d6263caa8826304ce15d428987310df2129c24b818b0a1e0c342ad83830cba1754146849d0962405c814849b1fb112c618c801fa01e3f441b28813003d127681390151fae126e9fb824c892f006c0a180088923125c3b38490892f0f3c1f583792af512461968036883b107486e448b859e0a640918e6888bb03145304457948621c451842d5a7520b5428d44118baa0eb21d0d2fd006d012e025813c82bf1d0420880c1074228f4b81878f0fb6057c64a8a2e82bf09440af8c410111104662b8a3d109e601450f43a1933e213c50f437f85423aa2113c86f0fbe218c8c1960d2c2209ba10ec285043a4c1a0b8c0590741007e2fb82268013548c00f8cd720020024060849108ae07440e58171110a3e5413d8f9682e33d3413d8f4a8013002401f817121010026a9180210baa007c6b0805319ae00241bf84a708b90026a91800908721044013892900de122a1bfc4390b12167c0f4848d091e161432584ef0f6d007ea91801f08720dfc10a804513490dfea91801f004216242cf85bd0baa10e46a884972846267c1bf8a18892f10e46a880210baa1cc408b8a4d06ff0164860401faa4616242cf81e90182400416681b512aa08541b8806f26965934c08837f092e483400f4497892e048c18c90ce892f42ec11e90be804354fc010449180de4e8c060934b0156593413398110bd20de41bb92f30a6e0d4a245d5230b1210e429f86ef28d502661e6809889070d8c1a843a7874e358c189445b84420b3421343f787265d342d642db8baa0a3a08dc50d281d022e08d808a82f7099c16d413182620fdc134845b2746120c24586f104ce05ea245c13108b6454c09191288907440409190f482f7147c377817b20d1116e09883f704d24e8c28f908904ce4294881915f0dde41a4378800122b90fde22d83f702460a64885445ba286447c12f91368263111c099847704d2129c1338131090611744c9845a888f129c053828e86df04c425b8114851f0a3c223836f0542442a147d11f22b20a3c89b4483a05609ec81d4481a20643d41948e6488fb4834bf3447184ce0dec1bb82db095e1112236d0f121fa0ca4731445388a6445a232cf0b1e0a3c5c0008f1888c70ddca40445da182432413d90d888b7447c84491371e36388c852443f887e39248138295206d10fe21f8329054a408a22cd0151c820ca48074457a15642b413d90b08047189c011445588aa444473582a52209115622a8329052a44b222ace7504f639fa229ce8506524512228c5b71041113e0c98bd0889b09141ba922722b10d161a2853888975fb41cf91830fb237aa224c0651fbe104e209844905420acc74544499cf6097489b44139d224564152913a829b22940a643f19ca240cc14a9040877b3a5489e829522510ed61da8e8b1ce20c6474843b5876a447c12e9124876b0c7c1949158875b0eb473d8e8b04f639c21d6c3ad223e0a9488543ad86520a5489b437585ca0b3c88f436f888e44921a3cfd52bb600f473543439c920a84722433b8ad215ac9c74301a83a085409e41cd825a0732170c39b0b6e0ee41da429b86ea0a6c814825f20710a6e170829b20450b1ea8c803b201a213c17142bb857607d40b542bb909e00ea151c84f062105562ea82e321c904ae095803b02aa0a8c92d8283297221ac3da80730ff60b5a151c1550ae600da0aac155006e0a5eb41803a82ab496c09580d101ee31ec14b815505c50a5e01d8291873a5c7c6f5412ba4b604aa0eacd45063904ae060803b01a2075413e83bf300a213c171838d0256403213ec28306d20f244408c6683ab00ec06880af11de05aa057c35b05060c4c4c883688077075405c827d00e60c04057803b058e104c1b0839f126e227414b82ba84fb09f420980af83aa) (ReplayFast.packedGroup 6 0x23e01d83fb01f20a4202dc057006e542ca93839706f6016c04783f880b7015c01b950b2a4e0dec1cb805b06ce023e09b8d0c80b7015c01b8047014609cc121950b27ba549c1bd83d101ea09d402d82470622130c0d091cb05f6012643191830f865abc1a580f10d8219b4024817280b7326c2cb887510f6462c3ca91cb01620d4402d96ae8117030403bc0d1010a015c01b80f5008e028ca70893f1aca01a413a804d029e4ab429b93dd086a1122034c04700ae00dc0518272808f011c06080d5011601a41328267008e18c402b8037011e0ec41c583e707e647e404f85d500ee132c0e240d5811602140348267008e034406084cb036e04a4717409b842617ec2a693fc8117022ca0a808b00d2094402b803701360b1c806825705c5026e04582ff00d20994378917702a1022e0348251066a022c04d82e300d209947e68267201a3fe471f86f1005e4004bea9008813701a4132809b011601a4128826504ce011c01d8151025640348108e5107de071c6cd811c8117022c7c6808f807601a4133846b012d022e0608047808e124403482670c9a21843258057006e538402b803700e6215c208404780d218c402b80370116023c37886ef29c23594325814500ee06f48fc83d12a4e0de41bd86a501aa011c23988cc81ab01a402b80370c62359403b91f904ce0352047c3f3011701a404782530116015c01b8d650f965382067c0b105e604041fd40b185be06841c6408f80d2099c31891f900ee0792045c0d1010901a6045806900ae00dc0518269011e03440609487013600eca78858d04f9026e02b8037076e0f9a047c057006e01a404d8269011e022c32580b1010a0ebc0ec83e7014e028c1f99397238e520c37883832fba1a141558003026604b49c484ed27221452058c057006e087445f803b2e2e1cccb348d9b10ea0a8cb4d87332e320b1c10083128117022c1f980b10116033c1ea8154819f01a4058808b0c8e192c0bf8155071e05ec9a7906a8163022c0348057006e028c323864b0162021406880c1019e132c0db82e31f560f6430c9231088502c61f9808b80ae00dc034808f0146193413486f10dde047c0ac808b2ec20e2c3f480fd0baa335c060820d02620b4411090d9214a0afc8ad408b80d21bbc08f815900ae00dc05186470c9a192c39980d101824e8c26581b701160b8c30c83d901620372045c9130116126206ec6ef0e5e4a5422d8fc0816301a4377811f02b2015c01b80a30e6603440db84cb018207a404786470c9a192c1bc8389028e03740fe872f263602c47d441fd8c320c2c17192bd122607f47cc414787120de40cc81472c5217a430c82e282b3015c01b80a306ae3e3439983d701a20d4c182939e823f1bbc08f822702a304ac399411f80d2015c01b80a3018201a413486ef0de2015c01b80a3042200ec135811f087609dc1428d0102a205641978350850b0a4c64f42778eee3e0208fc057006e0b7c1848183133e0fec21d872d023e0fe2135c913061211ac2f44227879e45f2108c06b23ee0cbc454800284031ccc0b587510271074e30d8247110e0b5a0a4c08501a200ec0a4804b08ea5ca416b41c59c763ea40e98fc08293472c4319183133e140a08fc057006e1f54973411d8622224c0bc4069823e01a402b803704d604742ff864702920a9c06a4149ad1a5aac39786570c322394042411f80d209ac08e811f0e6619340a482a702a9052602b8733006e04f409a84a9240e0fc208fc069023a047ca7185ff00ae00dc068865f0bca01cc1fa80c1016206dc26581291c61047e2ea811c80d304742ea8057006e0fcc135811d01ea0a9c11897170c9a1bbc09e81350fde12a403484ad0182052c0a481450a7a04a4100411d84d6047c1f9811d0dde41a40a581c50c9a4f744c49207090240140c1833d1cae4294194909a83070b7c1748422823f015c08e8037023e1bbc399814b01a2071432686470aae481c1d697e726be3594171810a823f5b2408ec60500ae00dc323864d0c7a08c4903811f2e2e03d49e683f30182038437786f10006052c16a86690306047409484330403132c2e58e3304f638e208fc63d0c9a191c08f820100ae00dc03980c1044e04ac39983ec8403191c326811f00ae00dc31e80730182080410884a7044e04ac39983f0844f015c01b8085016210ec06896d68423015c01b8073018200ec47382dd050605e415d83388403193425483ac823f015c01b83b701c2341c09e8135023e0ac42b484af050a087406380850da21ca20eed78502d905fe36a968882db0d6c1d3836882cf015c0ee803682c3162c8f6816d0ffd04e6042813904b61ccc176900c82730efc02b8037020a30ccc02824681f3015c01b82f305be05840b380f281d3118416f40858e660212067c4cb09110216261808501d2033cc0282de819f03a404280cf0182186c49b8227040103a6042861b019e030407c83fa810b03a41fd80cf0182015c01b8085045e0ecc07c83ab007603840bf8d5d1272242a07cc2270e150216137859b07f6064c06784c3062604e4042834901f21b0434e803a81d3130c6cc900d019e030402b803701d20d84058822f05da0314211817f0075080692182468243217c00593a8819f015c01b80a30402048402b8733019e00dc03986cb10c2175474a913d054a457a100c26b02431ccc067812104e6)))) (q (q (ReplayFast.packedGroup 6 0xb63c48002803b6024001c01d00964e5c001401d808e015c00e825b005a026401d402d803a012c0168003009206fc02b80371f1a5e14106401d8096011c001804900ae00dc028803b1f1a5e1400e83a506da0fe44888394803b015c01b804b0006014401d80e10d66011c7c68049037e00b410491f71a0e15a400e871f081a0c440c9953110f61e5429d898723ce4f3407888cf05810146023802d00a216cc1884051ac3a0122025c047010a00b4001804b04de0c4c02891fb0e390146023804b04de00b418983a50b365ae4141404b808e021401683bf0096232c0b5404b808e04e4042971d00050076023802d0006069400e83dd010a04e41cf86e302d647ecb4e401d808e00b40018049037e015c01b804b003a0da4137816d032a016c4498233050500760258047009206fc02b80370be600740288781230645fc1838c672a620a1a028c04b00ae00dc7c6803b0be600b40248051032a0752028c047005a01246a2811c8097011c0d28003009206fc02b8037010a132c261820b0f1e1e548c5887b00960144a9892e72c7a19aca4a828680a3011c01696f30621012e01696f30819011e001804708420344024804b074a014403383692abe5dda033c3c9009601241b1811280a3012c02b80370006011c210812b01c20edc06883d7005a01240338d390ee605ac028842680cf015c01b8003008e108409580e1076e03441eb802d009206fc141816d00a306a40b0404b81a2000c0238057006e1084016804906260c7422582ed030205aa023c003290e000c02b803729e201240df802d088603442a180471b32012c02b802d000601240df81dd006d012e0168049037e00ec1fe80ae808f01240df81b709963da2016c00300ae00dc117802d017e038464f803a805b000c1d9875a803b0f241e6825a8007012c01696cb07a245e40168057006e000c02596cb020a007401695272d95007601683d100ae00dc2f98049037e0dec1d8813b01da595400e96f503664b5a001c04b2d9600b41e88057006e17cc2ea8105009206fc02384db00a20e2c033800306f20dec222947323fe01a4099841280d312ac251866b00ae00dc26d80530096020c0168105008e13cc09a81df04c6111c96494c1031e264c2f84067aa4e00b2028c04b2d964f74016404b805a015c01b804b009206fc023868326be175408a84db2a26034436d833309ce132c7e0402d80a2012c01682e30506019c02480d10b4e09e41e4861b037e1754085870b07ae1b6c38888630cd61c92033c2e31b9500b6028806700e6096c0168069007500b61d4804900ae472c64f8d0110c603340a9802c80e701241e9872d23ca547c01d961d02f101a602883b10baa53e403380692ec2096a034c0572486218c8bf91830092108c0c983a9037e011c01b8d0d097e261c658866b050e03c436089b30d3a05c4106888321821a2489240678196014602582d70092011c02885d5200a41743448f8d05be064cbb085f080a311d41e4804900760f942d982470e16218c8c18c670681012e02580d1133e019c1df8051009211d41c68ccf18cd019e025925b00a201240df80670baa042a033d55b0095014602583dd00920b8c179861b00a203a42cc955b071901461ee82e30096015c0c0803680970f7402480850272012c17182f304a24ba424181d280970f746e54049818201240238057006e028c13a804b19f6505c028404b80ae00dc051804704ea012c669805180ae00dc02380a304e6014402585d5022a012403380690d5a094c042807707b20534415802702ca5382034c057006e019c17184db00d1014602b803700e6015c3358067008e00dc04580a304ea09cc02884c50c36463a045c05700ce011c01b82e30d5a1a0c0424069808e437c72e831f2181019e0248057006e030407a85d5076207ec67588970706019c0b2806900ae00dc05280c080d3011c02b8037082e0ed4147808d0c5e0dbc2ae406780ae00dc1d884b52a1607ec3598e5507d2035c033892902cd019e1d88057006e549c67594f903f603d40238057006e028c034806704ea479c60f876d048101260238057006e0124060808b02a259e402580a304e609d40868050811700ec0238057006e17cc418950b01ea022c12d82471c06088caac408b80ae00dca7c837b072e0de407a85f3079e011c1b684752396218c4358d0d230645fc400866b1962516c05286c101e20c3c1138861097a131406983df2db21214203810900c9016e01d83ab008e0544831900d0d123432024c08b018200ec0238057006e028c13982750486088c024805b2a1603d41d5808f0306027c174836d048d027e1438475097e096a047c08f050e11d4211825b11720dcc6d9408f9c060b7c12382c90719016e0248057006e011c05180f71b8e0b8c0a440498076016c0478057006e027c079807300b60da40d0831305f60f1402b8037008e028c139824304ea0b5c02491ca813f00ec02d808f010a0f6402b80370146011c6e38695013e033c05882f302ea0e3470e9231060616643c7879108360f8c263874b0e4613940eb40b180b6015c01b80a3008e371c1b482d72396218c43691830e9e5abc078866d017e1b940f9409f80ae00dc05180471b8e016c04283d9013e0da416b91cb10c621ac8c187b50e9a5abc07880fa813f015c01b80a30d2a011c6e381750595) (q (ReplayFast.packedGroup 6 0x4ac13382690a3e595c02f85371fc63fdc82d900d000e3dfa02fc8e701d2028c0b581db1bee40342e88a28800b001437890328047017c9a94005a05e008c81980b1010602cc05480930dde00b40bc809d00fa18fc26280050fee1ff42ea849f017e06ac25490228047192c323819904ce09a405980a90126027428f8147010a1bbc07a90f721de42546c28699004611f47d1414781ba192c05980a30dee096414481472c72050c8614147894e408a07ac1990162147c04286ef005a103c01381ed02f213bc063848f094e41f484b8001221902ce054851f011e02cc07a826904ce1bbc37881bb223243c47ea90990002445a07ac0b1011602a40ba40b3815206ec06780b281a7016452140b581ea43c2059c0a3016605440548059140e085401d80b501d628640d180d304d208d205ac0a301520cec52181510076051c15780b52a91051e134822f146e03d41ae83a1149903d687f831921f902d605a8151140e00ec0c082ad146e0ebc4da8a4c816702a410a80a3013a00ec0a881bf05d603d413482671faa409402c8147051a118c157824d2cce552405980b503021e7416c818b101e404c0a78f1521423d6418a8b77057a43320a7c51f0861051e05481510076028c10a82eb01ea09a481280591faa147c0df80eb0802068c280824c81eb02a410a80f5028e00ec05482eb2229051e05482eb077503d605482eb208903ce115828d1b5102ee07a80f709d202c43298cb50436014c00a814e809f0e746f5404d81a20bb41798033a30602fc1d583bf042e00cc50f815f05a629244af8a3c806700cc28e403b819e00ec066804f009a01840ed8137196a05d2026c0cd011e17540a480f3007615c406781510bfe1bbc32f81470cae069c0d680bb009a0a9c1908191125102ee04786ef028e069c01d81db026e02c406680f3019e013c2b7813302a202eca24813d011e1bc40a4864d265a06ec7ea845308da0c5c5198a3d13fe0efc2c140bb811e1bbc0a381ad034e00ec0ed8137016214e403c85ff0cbe17949d885d5051a216c0a480cf009e05440df830d02ee0ecc0ec80bb2bf206ec1738239068e3f548fc82250f3a1f340c980590307117450340bb8bfe197c2f293b105ce004c996403b811e060c37880cf03ce02ec01d4193a1e2446484c833d06c900ee066803b02e9064627983da8307060c0d8832e8307079c0f081a7031e57940a880f3029217540c185ff276209a432f85e505ce027407880b30472246c10c83970313557c1034183819e03340f380bb02ea079c0f080cf017611e429b86f9004255b2027c04f241d060607580b522e9059e4ce84e903b6059a001c4b1000505fe24b800280130024001417988a2000a0bac2e1000505ce192800282e309fc001416d8726000a0b5c3c3000505a61e5800282cf0e1c00141659f06000a0b0cc53000505760c8800282b3065c001407f80fe000a0aad2a90005006e00d800282a7188c00141519ac2000a0a7c5e7000505362eb80028293421c00141478a26000a0a2cd470005050610780028273159400141378aa2000a09ad523000504ce2a08002825751ac001411f82d2000a08ec8f30005045e0ae8002822b045c0014113aa86000a086c81b0005042e3dd8002804b009400141098492000a080c5b9000503f631a800281f7313c00140f9984e000a07bc737000503d6c07800281e74afc00140edaa7e000a074d5150005038e3be800281c3541c00140dda5fa000a06dd0810005035e42e800281ab4bb400140cfa5c6000a066d2530005032e33280028163167400140af8b3e000a052c5870005027e26c800281331cac00140918e62000a047c5c1000502362de8002811716ec00140858b6e000a03bc5b5000501ce2c4800280d301a481a827b204901a614c81232045019e167915880bb098400140478b9e000a01bc4dd000500b62509340804317fc30386f8802f005c12a8251008e00b402e80370dd217940cf83b70042098c4c2403780060edc2c481e90dfe16840a0861e8043000ca5f8021018209440db803680bb000c00b8251297e008402381b7005a0edc060805d2ce6098c01b405d800619543dd819f0cbd011e001801704a6011c12894bf00420edc2c496d3000652fc01080370181011e001859d04a6260ca5f8021076e16240f4826704c602ac4a1967300ba13c49b192f700770fdc001402d807600b4001859d002e094c12894bf00420edc2c488fd09e25b4c29e403b8006005c12894bf004206dc12983b70502162403480c10382019c01d864d008d00ee001803b30122182034c003002e094c1db94bf04ce098c37c89432ce6181c06d865f0bca0244ba1404790be011a033c9230af250ba025d4c30005005e001804b00ce167400b81ff297e00841db858904060fa42de80e3006e47dc95b86210965019e00181ff297e00840db81b5002e03040338003297e008406081950369019e0948e390d5e0b32032c94700ca597c71e4065839e07247964057894e31a2025c003297e00840604017800652fc01083b703d2167c4c1805b304a02ac16e801700de1a040d48065049e012c02b818910ce217427584a308a1019613493b12ce5016e0f8800280af06e43ee4051a02a3dac29190108097000c1db94c28093483496140478a7e172c0da82cd08160a541aa403b88fe019201bc1290811) (ReplayFast.packedGroup 6 0x30bc68592071ca6008c27b80391c5600a605784a12591008e9038e531d161cec71584fd0071004e2508028802340ac008824504ba342c6fc9143002612840a6873b1131004e6fc8d0b015e12843b192c911310046122825d0002450c0088861214a12a42538f1b0182481c8ad8439211234a43d287ab240a00bc3ac87e101020a340758ecc8023097412291431bf2342c0588011014a13a42834011a40e4224a0e8ecd09521cec78d8d731eba0204008915c800302bc000803701960c02000c03700c2023c09b8001005604ec09e805f01621bbc29e8013029500060318037011e012403080230086017c13486f10a3e3bf413386ef1e3a3c1c78f80011e19012601b808f00da0304166806900c2008c37886ef009209a47ea806300ae1192024c03700da03040348049027a0734097406d806e028c07f804880d3048c1678e430246008c7728063806e023c096800308dd01860ba80d4804700dc03080232f41018603080f1023a4ec4098406181e20122011c0f1006e04ec03080230146030403181d1006e404a031c0371e75008e01b80f100c2008c03183b92225018e01b80f100c2008c18c90448047008c01b806880c303c401b806100c601a4011c0a3006e4e8c01181350c96061c9b982e7012604c2031c23d024640a2030c0a30182018409181d11e6d0186091900e80af00dc09d8057047a048c05180c100c2099c7ab81d121e5018605180c100da00dc020826721e60a6c6d78dad039621840578fb1026a018a02bc0370092028c03680c104ce0a6c43080af026a018402b8041016a072c66e8041053601dc18c8de700c63eea03bc0411b4e3eb4031c53101de19a4052809a80c3074405a40579eaa0c647ad4049806e04ea021cf0f1e26097c78a40238046040201dd13d225209ec8af402982f20232013c40324ad002603c8048800f1754134891a8007009c0308063000600241cc86ef000e0caa010c53f0dde0e62004c06100d6009c0048021080602aa010c009004e0184442802900ee517401085ff0de205f432f80830caa117c0bc402180c2000c03183988013009c03080030052021403b8091013200ec442817303c6069c03185d5021e01ac0c7807d00a6027431d80090042197c30b80f1021208e410c83db279205cc0dd85d512e2581c2bf83970782081c3c991830ed61f640c18125019211041be87ec8077018400180630076099c1cc403b80520184035888b004e02ac02185d50a0a003c0ab891b0dde0ddc1a99652800700a4042802700c2018c42d8053083e0464001803b010611f201dc06f26964b5c060402980c2018c06680290dde05d2014c061019a018c0ba80270376018403d806f10b6046401d80ab00863f54014934b2c9a175402b80630bfe1bc49d882670cbe584c485864f0cae0ddc0bd8495135a01fc61b89b916ed01fe03f90fc80f7018403180b280c3009c2ea814b28be01ec03086ef0de24ec40a5945f0056015c0998061015e03341b58073007626a40c280ef030e08c4476407b8296517c42d8053010a116421f807b08fa079406081291a6d01ee67b8c170652340a02ec34304ba0acc81b4027806e02f401380af017603540ba81370dde14f402f40278122026442d80bd01765f9c06a81750bfe009c0828092804f216c06a82fd272203c42ea80af00ba5f9c01d80c10a6e01e40c780d9039a04f401396070df209a448d80df072e01ec10c8188817b02ec059c0b3053502ee0228fde81674ec40aa409b8b0a255c0b2848d02dd009e1d996132c12009a049c65f26c2234203fd147228a4284313809a80eb02c40528954805711542458455005639b412f8e7680bf4e8c03a813a80af0294066402d859a06d2015c455053a0b94883401f800602a404e8153082e15e40ed80ba800b0454076810f1422267c5194003816600b400280a90126027405880a3037e000c146810f00be014c02b84a1081e009c0f6920d0a6a078427c830d045e007c015807f06323dd47ec822d0f3a1f3480b833f06c901fe330849c803f403c8148f6d00560cfc00f4057800a015a02fc0b3000a02a4042839a805b02a404e802d02cd002605889290a6607b415a40038152175400182db094e0024321905d06321a2489340038baa028c054805f067603ac00181ed091a13cc0a18371094e12a421791e7091e54a4b49838906f60e4426980850a6a1be4305892a800702c40548093013a24a401381eb09e2000c25081790735017e05480910735015e0548398805b02a404980b109d205940ed821b00a64c0c0f6863902b1008e37880f6800f14fcbc686ef0ad604aa002c00501ba099c13480b30146001c8088ff91fce3f3c25384a900ae050c80d80f31dc5001e13380b3000e0adc02b802d1fd6008c015402d8dde4102011c51f0d820cf4313824b0f522064366869900fe1bc481e4007800a192c323819901ba03441338269016602a4049809d0162147c00380850dde1bc4016802b01ee103c01381ed02f213bc063805f0046123c2538feb1fa6000481e40238146192c27780c70516099c054833b004602f419e85c705ee034a05ed21b1fd5008e133826901520cec05181bf01e202f41ed80bf0baa05fc154857f061a126c34c80231fde17e47e5405f9f9a3f940009008800f017c00280dd0166410425480071de9017e4b780b2800f))) (q (ReplayFast.packedGroup 6 0x6600a8005018252e44319183210900160008015002e00140628a02802b000400b80dd14a6026407d800101ba005c50180d1011202640a28a4d002a28cca7a886902c2201c01c40158002037400b8145149a280c1d5801901a2022407e8099002a00bc1c095a90066009417c86f68067000400c802f0702034404480990d8200cc431928080671664272880b0a5a058415c402f8132015c09c40198002037400b8033005e006407585d51d7900be2ea800101fa034421c81b7002e0374060802f1f82047c0164033800203740858142802f005c0608005000200ccad98863230600f407e80d10222280201ec0010066283400080332b66218c8bf953113fa0efc1cf98052b4a02e4b8e8a00806756fc000804f2b66327c6808863230600cc70e804d036900ce0008c9f017e56cc4318d01018a013c17680ad077e00fc0198a231426026408982d30662115a00bc001015e06fcad9886310de460c3ef80171a02010405283bf24c6010c0e881b509d2020c9b19052802f0144023839f2b66218c8c1886f0fbe00f400095b310de1f7c431918307ba325402a805d01fa01242ec9805002e284202ec0012b6621bc3ef839f2c1a20e45184055800254e4bf68088807b00041ee8a07077e5fb46f585d92c1a06d401e8a37047e290a020c0012b6621bc3ef886d0e9e011c0f7847b1a8a0154020884f090d015600095b310de1f7c056847b192a284451881f51441011e114804700a30004ad9886f0fbe0e7c4c5960d192a02e450081f513f9012e00f81b4808f01cc27b801d00b208840869026802f00044ff8017144100fe00080fd02be283201ac0352e0900e615c83c6805702dc19d400f801a003a00dc0dd0229001600080dd003605c4039801d007200ac06d8151008e07a40098439241a1754233810d051e012c2388005007e050c0d7404980020f341df8a52803300042d78018808b000407e8b0501a206d404c804515f20e942678e1d04761e3c3c9918b0e9a495435391e9085a2bac37e863f0dee1a4436082c4808b01140858054808b000402e8aeb008a133c06880fd036a01442cc80491012058c3c7807d045e57fc58984e50f5e124c0ce82b90c9a027c13880a080bb026408b80578d76192c37e4055899e10b40938aea808b000402240518f2e012600086ff1c3a52945828aeb0206011607585d50b5e3ac2018c78b18d61f7c3cb8d970b36133c4bc8aeb00620bd405c81f5008900c62cd84cf12f22bac01883a507ca2be411b8045ac7a2c12018c4cf0b364744335897915d61c3c385886322fe32c401881f68087319c06040418002290cb418b08807b00042e88a2905da2932016c00101a200b4060403b8006414a01cc003001500de0528053256100d6052920d01f1007e1e681408003000401b801f23b6029c000401f806e052400080af0196011490b801f08d2035c0aa81052581007e01b8045015e032c90b8603282e09d2003c01f007600e401a8007018100ee01a802b0182007c81081cb20b500e681081c31e8d00d60fc81e50181007e01c8fbf013e3f0c00f8fc700723efc6718ce506320a8412e8fb31f6e05a471e401f80723efc01d847719ae3ecc7e1827b1f6e00d400f93a2807700e47df809f1c7a338c6728fc306520a947d98fb7244e048405286aa807313140474035806e3f0c01a873500823cb41ff8faa806b3f0c71e832904ba3ecc7e3944700ca0302007c00f007e0572017c195089d00ae0ed8006802b068451f401383ca001e0548007083e01bc00f88610232217c1ac85df0ba602bc37c81e100824ccc08d80150d7e029400980ca802b0c9c1364007800e005437780a3005500560518015005714fc1954015800e000c0578053014606fc1cc8205082e481c20c899d0c1a06d421c819b069e4e9404c819f03c2014419a8015289e039c01a837f20a5001e0038037011d001e003801f0256107c39e400783c206d4054802f06b200ac0da8007015200bc1ac805103c20cd404e8171037e192c376826904ce066c9d282f1015e215ca2780e3007a00d40c596671d4d001e0da8007005f1bec9d180c280570e648d086fc800f06d4054835902e20784003819f10ae0e6431686e928ba00ea003c0e1005605143688359042a0e643258139043e17f41bb818d2cae1094003402b811e4b2c25380c2805301747259051054a40e2011c075042900664b28a02802304d40da400b8016104c1d694470295002e726800b0652414a005c011001638146d886030bdd002e00580111a160064250902b004600a4217814d005e489c015847d010a1bca014cd0b0046481c25484a710c21d8c0908029007100be6858023240e12a4250814d283a1cec91391591d9e3d848468f2322ce3f1409f81cf0426015418d88328033006400583752229006600580111a160064017814d244e452c167844c8033002c0088019005f04840174039a11a3c8c8b290a922ce3d84115919f070900662b6800b0022342c00c802f80ce452a00cd227288e021a005c0111a1639c47488c2f0c06105420c80a50016217c95884a10199004668580111ce230bc745823d1d06006474980239ae602bc250850880333a2c11e8e83000230bc685802320d212949ac8e3b240e394c250802b0ec64b240da8e2b059a0062015c4a126b2053439d815a80471a64745823d1d06) (q (ReplayFast.packedGroup 4 0x1cc009818f001658ecb668aeb0f1e1e548c5887b24865bcc3828cb101722be435386c1001a1bdc0018c4a80030014267800f0016000400380a500e62c4c00882210a92012a008d05b010a410a006c0010ad6004c00681b5015e058404f816d0852069c08380950689003600283cd0e1e15bc039803110fa21bc0fb96f32c562be2003c0070019003eb0c8004801b02bc000801d011a000c04580e101ba00240058b1900764064006886323061774ad596cd036a2c140e5802b0181003606e92432de61c1405c8af90d4e312a005d68300090026a118004800f0074002800100360304004800b00220b34007800d015601ac01d8006801f002400580050036030400882cd00e23922005c001000a006c02981e901d2033c01b8075006a12843778028801302bc00080050036002c00e810d011a022c004800f0e6a02ac0358020801302bc002801d0116006c0608071021a014c0f48097087e39040048d3680170074002801b018200441668005000201c40ca8e49004e3dca002c0dd0002005c00280c1003206d40128a4d002a088402c80e50006002c011911e802b000400c81b5003e0052012c0af000200640da8005014a03a400e800312aa002a00cc001002e0064501805b0002001406082cd002e009400c8a02804b02bc039803b0119) (ReplayFast.packedGroup 1 0x3740048005099e0004003807300060524008809f005a5a0c022400380e6002c58c4001800a001c00080c1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39324 : (runProg 6 (evenMask 217) (s39324,get4 s39324 0) p39324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h15 h16 h38 h56 h62 h64 h79 h80 h84 h88 h92 h102 h103 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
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
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R (R (R (R Z7427 u16 16) u80 80) u88 88) u108 108),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4756,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5773,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6648 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3923,(R Z7532 u108 108),(R Z162 u20 20)⟩,⟨(R u93 Z1070 93),Z4954,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),Z6138,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u103 Z2832 103),Z6857,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z332,Z4162,(R (R Z7707 u54 54) u92 92),Z332⟩,⟨(R u93 Z1286 93),Z5122,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u46 46),(R (R Z6320 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7091,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z504,Z4472,Z504,Z504⟩,⟨(R u93 Z1489 93),Z5522,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6484 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,Z7307,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4813,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),Z5990,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2587 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4021,(R Z7605 u108 108),(R u84 Z183 84)⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨(R u103 Z2004 103),(R Z6186 u88 88),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z372,Z4328,(R Z7752 u108 108),Z372⟩,⟨Z1341,Z5156,Z1341,Z1341⟩,⟨Z2197,(R Z6360 u92 92),Z2197,Z2197⟩,⟨Z3258,(R (R Z7157 u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u15 Z531 15),Z4527,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1505 29),Z5572,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6534,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3496,(R (R Z7342 u64 64) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z934,Z4839,Z934,Z934⟩,⟨Z1824,(R (R Z6042 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u56 Z2634 56),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u38 Z251 38),Z4073,(R (R Z7647 u54 54) u88 88),(R u38 Z251 38)⟩,⟨Z1158,Z5011,Z1158,Z1158⟩,⟨(R u103 Z2028 103),Z6238,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2999,Z6993,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z420 1),Z4379,(R Z7797 u108 108),(R u1 Z420 1)⟩,⟨Z1374,Z5433,Z1374,Z1374⟩,⟨(R Z2240 u108 108),(R Z6404 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3324,(R (R (R Z7197 u16 16) u54 54) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z567,Z4588,Z567,Z567⟩,⟨(R u29 Z1557 29),Z5632,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6568 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3566,(R (R Z7378 u54 54) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R (R Z7477 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z988,Z4888,Z988,Z988⟩,⟨Z1840,Z6094,Z1840,Z1840⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6830 u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z287,Z4120,(R (R Z7678 u54 54) u88 88),Z287⟩,⟨(R Z1199 u88 88),Z5096,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6288,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3035 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z480,Z4428,(R (R Z7829 u64 64) u108 108),Z480⟩,⟨Z1419,Z5467,Z1419,Z1419⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,(R Z7278 u54 54),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4707,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1628 u64 64),Z5692,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R Z6602 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R (R Z7409 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4762,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u38 Z1723 38),Z5838,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3979,(R (R Z7547 u54 54) u108 108),(R Z166 u20 20)⟩,⟨(R u93 Z1083 93),Z4960,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6148,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u56 Z2847 56),(R Z6863 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u103 Z345 103),Z4170,Z7735,(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),Z5131,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,(R (R Z6328 u16 16) u80 80),Z2170,Z2170⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7113 u54 54) u88 88),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,Z4490,Z509,Z509⟩,⟨(R u93 Z1493 93),Z5531,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z6498 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3456,Z7316,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R (R Z7447 u16 16) u80 80),Z35⟩,⟨(R Z906 u20 20),Z4819,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1796 103),Z5998,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4030,(R Z7618 u54 54),(R u84 Z187 84)⟩,⟨Z1141,Z4986,Z1141,Z1141⟩,⟨(R u103 Z2010 103),Z6194,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2952 62),(R (R Z6937 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4347,(R (R Z7762 u54 54) u64 64),(R Z378 u16 16)⟩,⟨(R Z1354 u92 92),Z5178,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2210,(R Z6374 u108 108),Z2210,Z2210⟩,⟨Z3263,Z7175,Z3263,Z3263⟩⟩,⟨⟨Z546,Z4534,Z546,Z546⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5588,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,(R Z6542 u108 108),Z2435,Z2435⟩,⟨Z3503,(R (R Z7348 u54 54) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R (R Z7464 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z957 u20 20),Z4848,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1828,(R Z6054 u88 88),Z1828,Z1828⟩,⟨(R u124 Z2668 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u38 Z262 38),Z4077,(R (R Z7655 u54 54) u88 88),(R u38 Z262 38)⟩,⟨Z1167,Z5020,Z1167,Z1167⟩,⟨(R u56 (R u38 Z2042 38) 56),(R Z6248 u88 88),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨Z3019,(R Z7011 u54 54),Z3019,Z3019⟩⟩,⟨⟨(R u65 Z441 65),Z4383,(R (R Z7802 u64 64) u108 108),(R u65 Z441 65)⟩,⟨Z1383,Z5443,Z1383,Z1383⟩,⟨Z2246,Z6414,Z2246,Z2246⟩,⟨Z3331,(R (R Z7227 u88 88) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z574,Z4654,Z574,Z574⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5642,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2493 49),(R Z6576 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3581,(R Z7396 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R (R (R Z7481 u16 16) u54 54) u80 80),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),Z4906,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,Z6108,Z1848,Z1848⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6839,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4134,(R (R Z7684 u64 64) u88 88),(R Z296 u102 102)⟩,⟨(R u56 Z1205 56),Z5103,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2110 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3051,(R (R Z7074 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z489,Z4446,(R (R Z7836 u54 54) u64 64),Z489⟩,⟨(R u29 Z1468 29),Z5493,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z6456 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4737,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5710,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6612 u54 54),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,(R (R Z7413 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z22 65)⟩,⟨Z830,Z4800,Z830,Z830⟩,⟨Z1754,Z5954,Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z6676 u54 54),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z3994,(R Z7576 u88 88),Z174⟩,⟨Z1101,Z4967,Z1101,Z1101⟩,⟨(R u38 Z1925 38),Z6158,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u56 (R Z2863 u54 54) 56),(R Z6869 u54 54),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z356,Z4187,(R Z7741 u108 108),Z356⟩,⟨Z1311,Z5138,Z1311,Z1311⟩,⟨Z2180,(R (R Z6336 u16 16) u80 80),Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7136 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z513 15),Z4496,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1497 93),Z5537,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R (R Z6506 u92 92) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z7328,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R (R Z7451 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u84 Z921 84),Z4826,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1809 103),Z6014,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),(R Z6768 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4047,(R (R (R Z7636 u88 88) u92 92) u108 108),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),Z4995,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2015 103),Z6202,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2965 62),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z386,Z4352,(R Z7771 u54 54),Z386⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨Z2230,Z6388,Z2230,Z2230⟩,⟨(R u124 Z3309 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z558,Z4551,Z558,Z558⟩,⟨(R u93 Z1529 93),Z5601,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6552 u54 54),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3527,Z7356,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3850,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z967 84),Z4854,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1832,Z6064,Z1832,Z1832⟩,⟨(R u49 Z2693 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u38 Z266 38),Z4094,(R (R Z7662 u54 54) u88 88),(R u38 Z266 38)⟩,⟨Z1172,Z5046,Z1172,Z1172⟩,⟨(R u56 Z2047 56),Z6262,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3026 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z459,Z4400,(R Z7809 u54 54),Z459⟩,⟨(R Z1407 u92 92),Z5449,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2253,(R Z6422 u108 108),Z2253,Z2253⟩,⟨Z3339,(R (R Z7233 u54 54) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z581,Z4671,Z581,Z581⟩,⟨(R u93 Z1581 93),Z5657,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6586,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R (R Z7401 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R (R Z7486 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4910,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1856,Z6120,Z1856,Z1856⟩,⟨(R u56 Z2792 56),(R Z6843 u54 54),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z300,Z4139,(R Z7689 u92 92),Z300⟩,⟨Z1215,Z5109,Z1215,Z1215⟩,⟨(R u109 Z2122 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3089 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z496,Z4451,Z496,Z496⟩,⟨(R u29 Z1474 29),Z5509,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R Z6464 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3410,(R (R Z7299 u16 16) u80 80),Z3410,Z3410⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4741,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5732,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6620,Z2522,Z2522⟩,⟨Z3647,(R (R (R Z7418 u16 16) u54 54) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R (R (R (R Z7439 u16 16) u54 54) u80 80) u92 92),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4806,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u102 102),Z5974,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2577 49),Z6694,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z178,Z4005,Z7589,Z178⟩,⟨(R Z1119 u54 54),Z4973,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6176 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u49 Z2895 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z363,Z4316,Z7746,Z363⟩,⟨Z1323,Z5147,Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6350,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3237 u61 61),Z7150,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u15 Z524 15),Z4514,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1501 29),Z5546,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6518 u92 92),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3488,(R (R Z7336 u88 88) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R (R Z7455 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z925 84),Z4832,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1820,(R Z6028 u64 64),Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R Z6772 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4065,(R Z7643 u88 88),(R u65 Z232 65)⟩,⟨Z1149,Z5002,Z1149,Z1149⟩,⟨(R u103 Z2024 103),Z6218,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z2986 124),(R Z6954 u54 54),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4374,(R (R Z7781 u64 64) u108 108),(R (R Z403 u80 80) u88 88)⟩,⟨Z1363,Z5425,Z1363,Z1363⟩,⟨(R Z2236 u108 108),Z6396,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,(R (R Z7193 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z562,Z4568,Z562,Z562⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R Z2482 u108 108),Z6560,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3538,(R Z7370 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3856,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u1 Z91 1)⟩,⟨(R u84 Z971 84),Z4863,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1836,(R Z6076 u108 108),Z1836,Z1836⟩,⟨(R u113 Z2719 113),(R Z6817 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z4104,(R (R (R Z7668 u54 54) u88 88) u108 108),Z276⟩,⟨(R Z1195 u88 88),Z5090,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2061 103),Z6272,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3031 124),Z7064,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z471,Z4422,(R (R Z7818 u54 54) u108 108),Z471⟩,⟨(R Z1411 u92 92),Z5458,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2265 u60 60),(R Z6432 u54 54),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3357,(R Z7265 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z588 u16 16),Z4690,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1594 93),Z5666,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z6594,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R (R Z7405 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R (R Z7511 u64 64) u88 88),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4916,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),(R Z6128 u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2828,Z6850,Z2828,Z2828⟩⟩,⟨⟨(R u15 Z317 15),Z4148,(R (R Z7696 u64 64) u92 92),(R u15 Z317 15)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z2150,(R (R Z6312 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7084 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z500,Z4468,Z500,Z500⟩,⟨(R u93 Z1485 93),Z5515,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z6472 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,(R (R Z7303 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z714,Z4750,Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5742,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6636 u54 54) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3656,(R (R (R (R Z7423 u16 16) u80 80) u88 88) u92 92),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z5 1)⟩,⟨(R Z721 u80 80),Z4757,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5774,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z163,Z3974,Z7533,Z163⟩,⟨(R u93 Z1076 93),Z4955,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),(R Z6142 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2833 103),(R Z6858 u54 54),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4163,(R (R (R Z7713 u54 54) u92 92) u108 108),(R u103 Z333 103)⟩,⟨(R u93 Z1287 93),Z5126,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u46 46),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7094 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z506,Z4475,Z506,Z506⟩,⟨(R u93 Z1490 93),Z5525,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6488 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7309 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7444 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z883,Z4814,Z883,Z883⟩,⟨(R Z1787 u39 39),Z5992,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6730 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4024,(R Z7611 u64 64),(R u84 Z184 84)⟩,⟨Z1138,Z4981,Z1138,Z1138⟩,⟨(R u103 Z2006 103),(R Z6188 u88 88),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4330,(R (R Z7753 u64 64) u108 108),(R Z374 u16 16)⟩,⟨Z1350,Z5172,Z1350,Z1350⟩,⟨Z2198,Z6362,Z2198,Z2198⟩,⟨Z3259,(R Z7158 u54 54),Z3259,Z3259⟩⟩,⟨⟨Z536,Z4528,Z536,Z536⟩,⟨(R u29 Z1506 29),Z5576,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6536,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3498,(R Z7343 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨Z936,Z4842,Z936,Z936⟩,⟨Z1825,(R (R Z6044 u16 16) u80 80),Z1825,Z1825⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6783 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z258,Z4074,(R (R Z7651 u64 64) u88 88),Z258⟩,⟨Z1160,Z5014,Z1160,Z1160⟩,⟨(R u103 Z2029 103),Z6240,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3011,(R Z6996 u54 54),Z3011,Z3011⟩⟩,⟨⟨(R Z429 u13 13),Z4380,(R (R Z7798 u54 54) u108 108),(R Z429 u13 13)⟩,⟨Z1376,Z5436,Z1376,Z1376⟩,⟨Z2241,(R Z6408 u92 92),Z2241,Z2241⟩,⟨Z3325,(R (R Z7199 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z568,Z4650,Z568,Z568⟩,⟨(R u29 Z1564 29),Z5633,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6570,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3572,(R (R Z7382 u64 64) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),Z4889,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1841,(R Z6098 u64 64),Z1841,Z1841⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6831 u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z290,Z4130,(R (R Z7679 u54 54) u88 88),Z290⟩,⟨Z1200,Z5097,Z1200,Z1200⟩,⟨Z2083,(R Z6290 u64 64),Z2083,Z2083⟩,⟨Z3038,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3038,Z3038⟩⟩,⟨⟨Z483,Z4431,(R (R Z7831 u64 64) u108 108),Z483⟩,⟨Z1425,Z5468,Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R Z6446 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3385,(R (R Z7286 u54 54) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4708,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5693,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6604 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4763,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u38 Z1729 38),Z5842,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2555 113),Z6662,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3980,(R (R Z7551 u64 64) u108 108),(R Z167 u20 20)⟩,⟨(R u93 Z1088 93),Z4961,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6152 u54 54),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2850 56),(R (R Z6864 u54 54) u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z347 u79 79),Z4171,(R Z7736 u54 54),(R Z347 u79 79)⟩,⟨Z1304,Z5132,Z1304,Z1304⟩,⟨Z2171,(R (R (R Z6330 u16 16) u54 54) u80 80),Z2171,Z2171⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R Z7120 u92 92),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z510,Z4492,Z510,Z510⟩,⟨(R u93 Z1494 93),Z5532,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R Z6500 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7318,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R (R (R Z7448 u16 16) u54 54) u80 80),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),Z4820,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1798 103),(R Z6004 u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2602 113),(R Z6759 u54 54),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z4031,(R (R Z7633 u88 88) u92 92),Z189⟩,⟨(R Z1142 u88 88),Z4990,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2011 103),Z6196,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 Z2953 62),(R (R Z6938 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z379 u16 16),Z4349,(R Z7767 u64 64),(R Z379 u16 16)⟩,⟨(R Z1355 u92 92),Z5182,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2211,(R Z6376 u108 108),Z2211,Z2211⟩,⟨(R u124 Z3296 124),(R Z7176 u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z547,Z4535,Z547,Z547⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5593,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6544 u108 108),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3505,(R (R Z7352 u64 64) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R (R Z7465 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z958 u20 20),Z4849,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1829,(R Z6058 u92 92),Z1829,Z1829⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6787 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u38 Z263 38),Z4078,(R Z7658 u88 88),(R u38 Z263 38)⟩,⟨Z1169,Z5037,Z1169,Z1169⟩,⟨(R u56 (R u38 Z2044 38) 56),(R Z6252 u92 92),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R Z3022 u60 60),(R Z7015 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R Z7803 u54 54),(R u65 Z447 65)⟩,⟨Z1386,Z5444,Z1386,Z1386⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨Z3333,(R Z7228 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z575,Z4655,Z575,Z575⟩,⟨(R u29 Z1568 29),Z5646,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),Z6578,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3582,(R (R Z7398 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),Z4907,(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1850,(R (R Z6110 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2787,Z6840,Z2787,Z2787⟩⟩,⟨⟨(R Z297 u102 102),Z4135,(R (R Z7686 u64 64) u88 88),(R Z297 u102 102)⟩,⟨Z1209,Z5104,Z1209,Z1209⟩,⟨(R u109 Z2115 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z491,Z4447,Z491,Z491⟩,⟨(R u29 Z1469 29),Z5494,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),(R Z6458 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4738,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),Z5711,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2518 113),Z6614,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,(R (R Z7414 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1758,Z5958,Z1758,Z1758⟩,⟨Z2574,(R Z6680 u54 54),Z2574,Z2574⟩⟩,⟨⟨(R u84 Z175 84),Z3998,(R (R Z7577 u64 64) u88 88),(R u84 Z175 84)⟩,⟨Z1107,Z4968,Z1107,Z1107⟩,⟨(R u38 Z1931 38),Z6160,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R Z6875 u54 54),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z357,Z4188,Z7742,Z357⟩,⟨Z1316,Z5141,Z1316,Z1316⟩,⟨Z2182,(R (R Z6340 u16 16) u80 80),Z2182,Z2182⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7138 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),Z4510,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1498 93),Z5541,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R (R Z6508 u92 92) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3464,(R (R Z7332 u88 88) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R u84 Z922 84),Z4827,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1815,Z6018,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z6769,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4048,(R (R (R Z7638 u54 54) u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1146,Z4996,Z1146,Z1146⟩,⟨(R u103 Z2016 103),(R Z6206 u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2970 u60 60),(R (R Z6943 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z392,Z4366,(R Z7775 u64 64),Z392⟩,⟨(R Z1359 u92 92),Z5420,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2231,Z6390,Z2231,Z2231⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z559 u79 79),Z4552,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1531 93),Z5602,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6554,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3528,(R Z7361 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3852,(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),Z88⟩,⟨(R u84 Z968 84),Z4858,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1833,Z6066,Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R Z6801 u54 54),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4096,(R Z7664 u88 88),(R u38 Z267 38)⟩,⟨Z1173,Z5050,Z1173,Z1173⟩,⟨Z2048,(R Z6266 u108 108),Z2048,Z2048⟩,⟨(R u124 Z3028 124),Z7054,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z460,Z4402,(R (R Z7811 u54 54) u64 64),Z460⟩,⟨(R Z1408 u92 92),Z5453,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2255,(R Z6424 u108 108),Z2255,Z2255⟩,⟨Z3351,(R Z7240 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z585,Z4672,Z585,Z585⟩,⟨(R u93 Z1583 93),Z5658,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3595,(R (R Z7402 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),Z4911,(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1857,(R Z6122 u88 88),Z1857,Z1857⟩,⟨(R u56 Z2794 56),(R Z6847 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u15 Z302 15),Z4142,(R Z7691 u92 92),(R u15 Z302 15)⟩,⟨(R u56 Z1216 56),Z5110,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2128 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7080 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z497,Z4452,Z497,Z497⟩,⟨(R u29 Z1477 29),Z5510,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R Z6466 u88 88) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z4744,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5733,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3649,(R (R Z7419 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4807,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z5976,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4006,(R Z7592 u54 54),(R u84 Z179 84)⟩,⟨(R Z1120 u54 54),Z4974,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6178,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u49 Z2902 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z365,Z4318,(R Z7747 u64 64),Z365⟩,⟨Z1327,Z5150,Z1327,Z1327⟩,⟨(R Z2186 u108 108),(R Z6354 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3242,(R (R Z7153 u54 54) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u15 Z525 15),Z4515,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1502 29),Z5550,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6520 u92 92),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3489,(R (R Z7338 u54 54) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R (R (R Z7456 u16 16) u54 54) u80 80),(R u1 Z44 1)⟩,⟨Z926,Z4833,Z926,Z926⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z6774 u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4068,(R Z7644 u88 88),(R u65 Z233 65)⟩,⟨Z1151,Z5005,Z1151,Z1151⟩,⟨(R u103 Z2025 103),Z6224,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2987 124),(R Z6974 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4376,(R Z7782 u54 54),(R (R Z404 u80 80) u88 88)⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨(R Z2237 u108 108),(R Z6398 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,(R (R Z7194 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z563 u79 79),Z4571,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1554 29),Z5611,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6562,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3540,Z7371,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3857,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u1 Z92 1)⟩,⟨(R u84 Z972 84),Z4867,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1837,Z6078,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R (R Z6818 u88 88) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z4117,(R (R Z7671 u88 88) u108 108),Z281⟩,⟨(R Z1196 u88 88),Z5091,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2063 103),(R Z6276 u54 54),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3032 124),(R Z7067 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z472,Z4425,(R (R Z7823 u54 54) u108 108),Z472⟩,⟨Z1412,Z5459,Z1412,Z1412⟩,⟨(R Z2266 u60 60),Z6434,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3359,Z7266,Z3359,Z3359⟩⟩,⟨⟨Z593,Z4691,Z593,Z593⟩,⟨(R Z1604 u79 79),Z5667,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2510 113),Z6596,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R (R (R Z7406 u16 16) u54 54) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R Z7520 u92 92),(R u65 Z130 65)⟩,⟨(R u29 Z1056 29),Z4920,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1866 u108 108),Z6130,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2829 103),(R Z6851 u54 54),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4150,(R (R Z7698 u92 92) u108 108),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R (R Z6314 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7086,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z501,Z4469,Z501,Z501⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R (R Z6476 u54 54) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3430,(R (R Z7304 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z715,Z4753,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6638 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3671,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3708,(R (R (R (R Z7429 u16 16) u54 54) u80 80) u88 88),(R u1 Z11 1)⟩,⟨Z722,Z4758,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5778,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6656 u54 54),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3976,(R Z7538 u64 64),(R Z164 u20 20)⟩,⟨(R u93 Z1077 93),Z4956,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z6144 u108 108),Z1871,Z1871⟩,⟨(R Z2835 u120 120),Z6860,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4166,Z7733,(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),Z5127,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u46 46),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z7099,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z507,Z4476,Z507,Z507⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6494 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,Z7311,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R (R Z7445 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z904 u20 20),Z4815,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1788 u39 39),Z5994,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z185,Z4026,(R (R Z7613 u54 54) u108 108),Z185⟩,⟨Z1139,Z4984,Z1139,Z1139⟩,⟨(R u103 Z2008 103),(R Z6190 u92 92),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2942,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),Z4331,(R Z7754 u54 54),(R Z375 u16 16)⟩,⟨Z1352,Z5173,Z1352,Z1352⟩,⟨Z2199,Z6366,Z2199,Z2199⟩,⟨Z3260,(R Z7171 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z541,Z4531,Z541,Z541⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5580,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2420 109),Z6538,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3500,(R Z7344 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R (R Z7462 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z953,Z4843,Z953,Z953⟩,⟨Z1826,Z6046,Z1826,Z1826⟩,⟨(R u124 Z2662 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u38 Z260 38),Z4075,(R (R Z7653 u88 88) u108 108),(R u38 Z260 38)⟩,⟨Z1161,Z5015,Z1161,Z1161⟩,⟨Z2030,Z6242,Z2030,Z2030⟩,⟨Z3016,(R Z7009 u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z434 65),Z4381,(R Z7800 u108 108),(R u65 Z434 65)⟩,⟨Z1380,Z5438,Z1380,Z1380⟩,⟨Z2243,Z6410,Z2243,Z2243⟩,⟨Z3327,(R (R Z7200 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z569,Z4651,Z569,Z569⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5637,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2490 49),Z6572,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,(R Z7383 u54 54),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R (R (R Z7479 u16 16) u54 54) u80 80),(R u1 Z103 1)⟩,⟨(R u84 Z1019 84),Z4893,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1845,Z6102,Z1845,Z1845⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z6834 u54 54) u92 92),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z294,Z4131,(R (R (R Z7681 u54 54) u64 64) u88 88),Z294⟩,⟨Z1203,Z5101,Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R Z6292 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3043,(R (R Z7072 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z486,Z4432,(R Z7833 u54 54),Z486⟩,⟨(R (R Z1437 u20 20) u60 60),Z5472,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),(R (R Z6452 u88 88) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3388,(R Z7291 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4733,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5697,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6606,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z20 65)⟩,⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4767,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u38 Z1730 38),Z5846,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2556 113),Z6666,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,Z3990,(R Z7552 u54 54),Z172⟩,⟨Z1095,Z4965,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6154,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2859 56),(R Z6867 u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z353,Z4172,Z7739,Z353⟩,⟨Z1307,Z5133,Z1307,Z1307⟩,⟨Z2172,(R (R (R Z6332 u16 16) u54 54) u80 80),Z2172,Z2172⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R (R Z7121 u92 92) u108 108),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z511,Z4494,Z511,Z511⟩,⟨(R u93 Z1495 93),Z5535,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6502 u92 92),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3460,(R Z7319 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R (R Z7449 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z908,Z4821,Z908,Z908⟩,⟨Z1800,Z6008,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R Z6763 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z4032,(R (R Z7634 u88 88) u92 92),Z194⟩,⟨(R Z1143 u88 88),Z4991,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2012 103),Z6198,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 Z2963 62),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z380,Z4350,(R Z7769 u108 108),Z380⟩,⟨(R Z1356 u92 92),Z5186,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R u124 Z3297 124),(R Z7187 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z548,Z4536,Z548,Z548⟩,⟨(R u93 Z1527 93),Z5597,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6546,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3506,Z7354,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R (R Z7466 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z959 u20 20),Z4852,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1830,(R Z6060 u92 92),Z1830,Z1830⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z264,Z4080,(R (R Z7660 u88 88) u108 108),Z264⟩,⟨Z1170,Z5041,Z1170,Z1170⟩,⟨(R u38 Z2045 38),Z6254,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3023 u60 60),(R (R Z7017 u54 54) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4394,Z7805,(R u65 Z452 65)⟩,⟨Z1400,Z5447,Z1400,Z1400⟩,⟨Z2249,Z6418,Z2249,Z2249⟩,⟨Z3335,(R Z7229 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z579,Z4656,Z579,Z579⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5653,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2496 49),Z6580,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3585,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R (R Z7484 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),Z4908,(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1851,Z6114,Z1851,Z1851⟩,⟨(R u56 Z2789 56),(R Z6841 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4136,(R (R Z7687 u64 64) u88 88),(R Z298 u102 102)⟩,⟨(R u56 Z1210 56),Z5105,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2116 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z492,Z4448,Z492,Z492⟩,⟨(R u29 Z1470 29),Z5498,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),(R Z6460 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,(R (R Z7297 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4739,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5712,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2519 113),Z6616,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,(R (R Z7415 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3730,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4802,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u102 102),Z5962,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2575,Z6690,Z2575,Z2575⟩⟩,⟨⟨Z176,Z4002,(R Z7578 u92 92),Z176⟩,⟨(R Z1117 u54 54),Z4969,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u38 Z1937 38),Z6164,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z6877 u54 54) u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z359,Z4313,(R Z7743 u54 54),Z359⟩,⟨Z1321,Z5142,Z1321,Z1321⟩,⟨(R Z2183 u108 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7145 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),Z4511,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1499 93),Z5544,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6512 u92 92),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3465,(R Z7333 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R (R Z7453 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z923 84),Z4828,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1818,Z6020,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6770,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4050,(R (R Z7641 u88 88) u92 92),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z4997,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6208 u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2975 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4370,(R Z7776 u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,Z5421,Z1360,Z1360⟩,⟨Z2232,Z6392,Z2232,Z2232⟩,⟨Z3317,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z560 u79 79),Z4562,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1532 93),Z5603,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z6556,Z2469,Z2469⟩,⟨Z3531,(R Z7363 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u1 Z89 1)⟩,⟨(R u84 Z969 84),Z4861,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1834,Z6070,Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R Z6805 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z268,Z4100,(R (R Z7666 u64 64) u88 88),Z268⟩,⟨Z1187,Z5088,Z1187,Z1187⟩,⟨(R u56 Z2049 56),(R Z6268 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3029 124),Z7055,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z465,Z4403,Z7812,Z465⟩,⟨(R Z1409 u92 92),Z5454,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2257,Z6426,Z2257,Z2257⟩,⟨Z3352,Z7249,Z3352,Z3352⟩⟩,⟨⟨(R Z586 u16 16),Z4675,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1590 93),Z5662,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6590,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,(R (R Z7403 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z4914,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z1860,(R Z6124 u88 88),Z1860,Z1860⟩,⟨(R u56 Z2796 56),Z6848,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u15 Z308 15),Z4146,(R (R Z7692 u54 54) u92 92),(R u15 Z308 15)⟩,⟨(R u56 Z1217 56),Z5114,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2133,(R (R (R Z6308 u16 16) u80 80) u92 92),Z2133,Z2133⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z498,Z4466,Z498,Z498⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5511,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2319 109),(R (R Z6468 u88 88) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R (R Z7301 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4745,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z5737,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2525 49),(R Z6630 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3651,(R (R Z7421 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4808,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u102 102),Z5980,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6698 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4008,(R Z7596 u64 64),(R u84 Z181 84)⟩,⟨(R Z1121 u54 54),Z4978,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6180,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u113 Z2921 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4322,(R Z7748 u108 108),Z366⟩,⟨Z1330,Z5151,Z1330,Z1330⟩,⟨(R Z2188 u108 108),(R Z6356 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3244,(R Z7155 u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z529 15),Z4516,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1503 29),Z5567,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z6524 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,(R Z7339 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R (R Z7458 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z927,Z4837,Z927,Z927⟩,⟨Z1822,Z6034,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z6778 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4070,(R (R Z7645 u88 88) u108 108),Z244⟩,⟨Z1154,Z5006,Z1154,Z1154⟩,⟨(R u103 Z2026 103),Z6228,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z2988 124),(R (R Z6977 u54 54) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4377,(R (R Z7790 u54 54) u64 64),(R (R Z405 u80 80) u88 88)⟩,⟨Z1369,Z5430,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z6400 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3321,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z564 u79 79),Z4572,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1555 29),Z5612,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6564,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3555,(R Z7372 u54 54),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R (R (R Z7474 u16 16) u54 54) u80 80),(R u1 Z99 1)⟩,⟨Z979,Z4883,Z979,Z979⟩,⟨Z1838,Z6086,Z1838,Z1838⟩,⟨Z2731,(R (R Z6824 u54 54) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z284,Z4118,(R (R (R Z7672 u64 64) u88 88) u108 108),Z284⟩,⟨(R Z1197 u88 88),Z5092,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2065 103),Z6278,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3033 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z475,Z4426,(R (R Z7824 u54 54) u108 108),Z475⟩,⟨Z1414,Z5463,Z1414,Z1414⟩,⟨(R Z2267 u60 60),Z6436,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3372,(R (R Z7273 u54 54) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4692,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1606,Z5671,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6598 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,(R (R Z7407 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3886,Z7522,Z141⟩,⟨(R u29 Z1057 29),Z4952,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1867,Z6132,Z1867,Z1867⟩,⟨(R u103 Z2830 103),(R Z6855 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z329,Z4151,(R (R Z7705 u92 92) u108 108),Z329⟩,⟨Z1278,Z5120,Z1278,Z1278⟩,⟨Z2152,(R (R Z6316 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7088 u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z502,Z4470,Z502,Z502⟩,⟨(R u93 Z1487 93),Z5520,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6478 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R (R Z7305 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z718 u80 80),Z4754,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5768,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6640 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3672,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z12 1)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4761,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6658,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3978,(R Z7546 u108 108),(R Z165 u20 20)⟩,⟨(R u93 Z1082 93),Z4959,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6146,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u56 Z2846 56),(R Z6862 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z342 103),Z4167,(R Z7734 u108 108),(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),Z5128,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2161 u46 46),(R (R Z6326 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z7100 u108 108),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,Z4486,Z508,Z508⟩,⟨(R u93 Z1492 93),Z5527,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R Z6496 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R Z7315 u54 54),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z34 65)⟩,⟨(R Z905 u20 20),Z4816,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z6737 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z186 84),Z4028,(R (R Z7617 u64 64) u108 108),(R u84 Z186 84)⟩,⟨Z1140,Z4985,Z1140,Z1140⟩,⟨(R u103 Z2009 103),(R Z6192 u92 92),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,(R (R Z6936 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),Z4332,(R Z7759 u54 54),(R Z377 u16 16)⟩,⟨Z1353,Z5177,Z1353,Z1353⟩,⟨Z2209,Z6368,Z2209,Z2209⟩,⟨Z3261,(R (R Z7173 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z542,Z4532,Z542,Z542⟩,⟨(R u29 Z1508 29),Z5587,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6540,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3501,(R Z7345 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R (R (R Z7463 u16 16) u54 54) u80 80),(R u65 Z66 65)⟩,⟨Z954,Z4844,Z954,Z954⟩,⟨Z1827,Z6050,Z1827,Z1827⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z261,Z4076,(R Z7654 u88 88),Z261⟩,⟨Z1164,Z5016,Z1164,Z1164⟩,⟨(R u38 Z2041 38),(R Z6246 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3018,Z7010,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4382,(R Z7801 u108 108),(R u65 Z440 65)⟩,⟨Z1381,Z5442,Z1381,Z1381⟩,⟨Z2244,Z6412,Z2244,Z2244⟩,⟨Z3328,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z573,Z4652,Z573,Z573⟩,⟨(R u29 Z1566 29),Z5638,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),(R Z6574 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3575,(R Z7387 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R (R (R Z7480 u16 16) u54 54) u80 80),(R u1 Z104 1)⟩,⟨(R u84 Z1025 84),Z4897,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,Z6106,Z1847,Z1847⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6838 u64 64) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4132,(R Z7682 u88 88),(R Z295 u102 102)⟩,⟨Z1204,Z5102,Z1204,Z1204⟩,⟨(R u45 Z2090 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3044,(R (R Z7073 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z488,Z4442,(R Z7834 u54 54),Z488⟩,⟨(R (R Z1438 u20 20) u60 60),Z5489,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z6454 u88 88),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3392,(R (R Z7293 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4736,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5701,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6608,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u65 Z21 65)⟩,⟨(R u15 (R Z750 u13 13) 15),Z4799,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1736,Z5856,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6668,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3992,(R (R Z7567 u88 88) u92 92),(R u84 Z173 84)⟩,⟨Z1098,Z4966,Z1098,Z1098⟩,⟨(R u109 Z1917 109),Z6156,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R Z6868 u64 64) u108 108),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z354,Z4186,(R Z7740 u64 64),Z354⟩,⟨Z1309,Z5137,Z1309,Z1309⟩,⟨Z2179,(R (R Z6334 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3211,(R Z7130 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z512,Z4495,Z512,Z512⟩,⟨(R u93 Z1496 93),Z5536,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R Z6504 u92 92),Z2382,Z2382⟩,⟨Z3462,(R Z7320 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R Z7450 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z920 84),Z4825,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u103 Z1808 103),(R Z6012 u54 54),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4046,(R (R Z7635 u88 88) u92 92),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z4992,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2013 103),Z6200,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2964 62),(R (R Z6940 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z383,Z4351,Z7770,Z383⟩,⟨(R Z1357 u92 92),Z5418,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2229,Z6386,Z2229,Z2229⟩,⟨Z3300,(R (R Z7188 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z554,Z4550,Z554,Z554⟩,⟨(R u93 Z1528 93),Z5598,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6548,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3524,(R Z7355 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R Z960 u20 20),Z4853,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1831,Z6062,Z1831,Z1831⟩,⟨Z2681,(R (R Z6791 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u38 Z265 38),Z4084,(R Z7661 u88 88),(R u38 Z265 38)⟩,⟨Z1171,Z5042,Z1171,Z1171⟩,⟨(R u56 (R u38 Z2046 38) 56),Z6260,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R Z3024 u60 60),(R Z7022 u54 54),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z455,Z4398,(R Z7808 u54 54),Z455⟩,⟨Z1406,Z5448,Z1406,Z1406⟩,⟨Z2251,Z6420,Z2251,Z2251⟩,⟨Z3337,(R (R Z7231 u88 88) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z580,Z4670,Z580,Z580⟩,⟨(R u93 Z1580 93),Z5656,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),(R Z6584 u54 54),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3589,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4909,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1854,Z6118,Z1854,Z1854⟩,⟨(R u56 Z2791 56),Z6842,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z299 u102 102),Z4138,(R Z7688 u92 92),(R Z299 u102 102)⟩,⟨(R u56 Z1211 56),Z5108,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2121 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z495,Z4450,Z495,Z495⟩,⟨(R u29 Z1473 29),Z5502,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R Z6462 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3405,(R (R Z7298 u16 16) u80 80),Z3405,Z3405⟩⟩,⟨⟨Z671,Z4740,Z671,Z671⟩,⟨(R (R Z1655 u80 80) u92 92),Z5716,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),Z6618,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4803,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u102 102),(R (R Z5970 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4004,Z7588,(R u84 Z177 84)⟩,⟨(R Z1118 u54 54),Z4972,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R Z6174 u16 16) u80 80),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R Z6882 u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z360,Z4314,Z7745,Z360⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7149,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4512,Z522,Z522⟩,⟨Z1500,Z5545,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R (R Z6516 u54 54) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3467,(R Z7334 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z924 84),Z4831,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1819,Z6024,Z1819,Z1819⟩,⟨(R u113 Z2614 113),Z6771,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R (R (R Z7642 u64 64) u88 88) u92 92),(R u65 Z227 65)⟩,⟨Z1148,Z5001,Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R Z6216 u54 54),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2976 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4372,(R (R Z7777 u54 54) u108 108),(R Z401 u80 80)⟩,⟨Z1362,Z5424,Z1362,Z1362⟩,⟨Z2235,Z6394,Z2235,Z2235⟩,⟨Z3318,(R (R Z7192 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z561 u79 79),Z4564,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1534 93),Z5607,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z6558,Z2475,Z2475⟩,⟨Z3536,(R Z7369 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3855,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u1 Z90 1)⟩,⟨(R u84 Z970 84),Z4862,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1835,(R Z6074 u108 108),Z1835,Z1835⟩,⟨(R u113 Z2714 113),(R Z6813 u54 54),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z275,Z4103,(R (R Z7667 u88 88) u108 108),Z275⟩,⟨Z1193,Z5089,Z1193,Z1193⟩,⟨(R u56 Z2050 56),Z6270,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3030 124),(R Z7056 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z466,Z4418,(R Z7816 u64 64),Z466⟩,⟨(R Z1410 u92 92),Z5457,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2260,Z6428,Z2260,Z2260⟩,⟨Z3355,Z7251,Z3355,Z3355⟩⟩,⟨⟨(R Z587 u16 16),Z4676,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1592 93),Z5665,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z6592,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R (R Z7507 u54 54) u88 88),(R u65 Z128 65)⟩,⟨Z1042,Z4915,Z1042,Z1042⟩,⟨Z1863,(R Z6126 u92 92),Z1863,Z1863⟩,⟨(R u103 Z2827 103),(R Z6849 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u15 Z314 15),Z4147,(R Z7695 u92 92),(R u15 Z314 15)⟩,⟨(R u56 Z1221 56),Z5115,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2136,(R (R Z6310 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7082,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z499,Z4467,Z499,Z499⟩,⟨(R u93 Z1484 93),Z5514,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R Z6470 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,(R (R (R Z7302 u16 16) u54 54) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4746,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6632 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3653,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4812,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5988 u92 92),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R Z6708 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z182,Z4011,(R Z7604 u64 64),Z182⟩,⟨Z1127,Z4979,Z1127,Z1127⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6184,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u113 Z2933 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z369,Z4326,(R (R Z7749 u54 54) u108 108),Z369⟩,⟨Z1332,Z5152,Z1332,Z1332⟩,⟨Z2189,(R Z6358 u92 92),Z2189,Z2189⟩,⟨Z3246,(R Z7156 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z530 15),Z4526,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5571,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6528 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3495,(R Z7341 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R Z7459 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z929,Z4838,Z929,Z929⟩,⟨Z1823,Z6038,Z1823,Z1823⟩,⟨Z2628,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z247,Z4072,(R Z7646 u88 88),Z247⟩,⟨Z1155,Z5007,Z1155,Z1155⟩,⟨(R u103 Z2027 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2997 u126 126),(R (R Z6987 u54 54) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4378,(R Z7795 u64 64),(R u1 Z408 1)⟩,⟨Z1370,Z5432,Z1370,Z1370⟩,⟨(R Z2239 u108 108),(R Z6402 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,(R (R Z7196 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z565,Z4587,Z565,Z565⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5616,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2485 u80 80),(R Z6566 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3559,(R Z7376 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R (R Z7475 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z980,Z4884,Z980,Z980⟩,⟨Z1839,Z6090,Z1839,Z1839⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6828 u64 64) u88 88),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z285,Z4119,(R (R Z7673 u54 54) u88 88),Z285⟩,⟨(R Z1198 u88 88),Z5095,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2074,Z6280,Z2074,Z2074⟩,⟨(R u124 Z3034 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,Z4427,(R (R (R Z7826 u54 54) u64 64) u108 108),Z478⟩,⟨Z1416,Z5466,Z1416,Z1416⟩,⟨(R Z2268 u60 60),Z6440,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3373,(R (R Z7277 u64 64) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4706,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1627 u16 16),Z5688,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),(R Z6600 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R (R Z7408 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z3922,(R Z7530 u64 64),Z159⟩,⟨Z1065,Z4953,Z1065,Z1065⟩,⟨(R Z1868 u108 108),Z6134,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2831,(R Z6856 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z330 103),Z4152,(R Z7706 u92 92),(R u103 Z330 103)⟩,⟨(R u93 Z1281 93),Z5121,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z6318 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7089,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z503,Z4471,Z503,Z503⟩,⟨(R u93 Z1488 93),Z5521,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z6480 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z719 u80 80),Z4755,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5769,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6644 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3674,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39324 ok39324)
